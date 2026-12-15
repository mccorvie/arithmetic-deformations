module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Cochains

/-!
Complete, Theorems I.1.6.3.1, pp. 44–45 and I.3.1.3.1, p. 77.
Normalized polynomial cohomology and its functoriality for maps of presentations.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}

/-- Normalized polynomial cycles. -/
def cycles (i : T →ₗ[K] E) (n : ℤ) : Submodule K (E → List E → K) where
  carrier := {F | Cochain i n F ∧ delta F = 0}
  zero_mem' := ⟨cochain_zero, delta_zero⟩
  add_mem' := by
    rintro f g ⟨hf, ef⟩ ⟨hg, eg⟩
    rw [← sub_neg_eq_add, ← zero_sub g]
    exact ⟨hf.sub (cochain_zero.sub hg), by simp only [delta_sub, delta_zero, ef, eg, sub_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, ef⟩
    exact ⟨hf.smul _, by rw [delta_smul, ef, smul_zero]⟩

theorem mem_cycles : f ∈ cycles i n ↔ Cochain i n f ∧ delta f = 0 := Iff.rfl

/-- A boundary admits a normalized polynomial primitive on the same quotient. -/
@[expose] def Boundary (i : T →ₗ[K] E) (n : ℤ) (F : E → List E → K) : Prop :=
  ∃ q, Cochain i (n-1) q ∧ delta q = F

theorem Boundary.sub (hf : Boundary i n f) (hg : Boundary i n g) : Boundary i n (f - g) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p - q, hp.sub hq, delta_sub p q⟩

theorem boundary_zero : Boundary i n 0 := ⟨0, cochain_zero, delta_zero⟩

/-- The submodule by which we divide the cycles. -/
def boundaries (i : T →ₗ[K] E) (n : ℤ) : Submodule K (cycles i n) where
  carrier := {F | Boundary i n F.val}
  zero_mem' := boundary_zero
  add_mem' := by
    intro f g hf hg
    change Boundary i n (f.val + g.val)
    rw [← sub_neg_eq_add, ← zero_sub g.val]
    exact Boundary.sub hf (boundary_zero.sub hg)
  smul_mem' := by
    rintro c f ⟨q, hq, he⟩
    exact ⟨c • q, hq.smul c, by rw [delta_smul, he]; rfl⟩

theorem mem_boundaries {F : cycles i n} : F ∈ boundaries i n ↔ Boundary i n F.val := Iff.rfl

local notation "H[" j "," k "]" => (cycles (j) (k) ⧸ boundaries (j) (k))

/-- Class of a normalized polynomial cocycle. -/
def cls (hf : Cochain i n f) (he : delta f = 0) : H[i,n] :=
  (boundaries i n).mkQ ⟨f, mem_cycles.mpr ⟨hf, he⟩⟩

theorem cls_mk (hf : Cochain i n f) (he : delta f = 0) :
    cls hf he = (boundaries i n).mkQ ⟨f, mem_cycles.mpr ⟨hf, he⟩⟩ := by rfl

theorem cls_eq (hf : Cochain i n f) (he : delta f = 0) (hg : Cochain i n g) (eg : delta g = 0) :
    cls hf he = cls hg eg ↔ Boundary i n (f - g) := by
  rw [cls, cls, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact mem_boundaries

theorem cls_surj (x : H[i,n]) : ∃ f, ∃ hf : Cochain i n f, ∃ he : delta f = 0, cls hf he = x := by
  obtain ⟨f, rfl⟩ := (boundaries i n).mkQ_surjective x
  obtain ⟨hf, he⟩ := mem_cycles.mp f.property
  exact ⟨f, hf, he, rfl⟩

section Pullback

variable {S D : Type*} [AddCommGroup S] [Module K S] [AddCommGroup D] [Module K D]
variable {j : S →ₗ[K] D} {u : E →ₗ[K] D}

/-- The condition ensuring vertexwise substitution descends through the diagonal. -/
@[expose] def Compatible (i : T →ₗ[K] E) (j : S →ₗ[K] D) (u : E →ₗ[K] D) : Prop :=
  ∀ t, ∃ s, u (i t) = j s

/-- Pull a function back at every vertex. -/
@[expose] def pull (u : E →ₗ[K] D) (F : D → List D → K) (b : E) (xs : List E) : K :=
  F (u b) (xs.map u)

theorem Cochain.pull {F : D → List D → K} (hf : Cochain j n F) (hu : Compatible i j u) :
    Cochain i n (pull u F) where
  degree b xs h := hf.degree _ _ (by rwa [List.length_map])
  normal b xs h := hf.normal _ _ (List.mem_map.mpr ⟨_, h, map_zero u⟩)
  invariant t b xs := by
    obtain ⟨s, hs⟩ := hu t
    rw [TangentNerve.pull, map_add, hs, hf.invariant, TangentNerve.pull]
  poly := by
    intro m b hb l hl
    have h := hf.poly _ (hb.map u) (l.map (fun x a => u (x a))) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact (hl x hx).map u)
    simpa only [TangentNerve.pull, List.map_map, Function.comp_def] using h

private theorem rest_map (u : E →ₗ[K] D) (p : List D → K) (xs : List E) :
    rest (fun ys => p (ys.map u)) xs = rest p (xs.map u) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [rest, List.map_cons, rest]
    simp only [List.map_cons, ih (fun ys => p (u x :: ys))]
    cases xs <;> simp [merge]

theorem delta_pull (u : E →ₗ[K] D) (F : D → List D → K) :
    delta (pull u F) = pull u (delta F) := by
  funext b xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold pull
    rw [delta, map_add, rest_map, List.map_cons, delta]

private def pullCycles (hu : Compatible i j u) (n : ℤ) : cycles j n →ₗ[K] cycles i n where
  toFun F := ⟨pull u F.val, mem_cycles.mpr (by
    obtain ⟨hf, he⟩ := mem_cycles.mp F.property
    exact ⟨hf.pull hu, by rw [delta_pull, he]; rfl⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vertexwise substitution on cohomology. -/
def pullH (hu : Compatible i j u) (n : ℤ) : H[j,n] →ₗ[K] H[i,n] :=
  Submodule.mapQ _ _ (pullCycles hu n) (by
    intro F hF
    obtain ⟨q, hq, he⟩ := mem_boundaries.mp hF
    exact mem_boundaries.mpr ⟨pull u q, hq.pull hu, by rw [delta_pull, he]; rfl⟩)

theorem pullH_cls (hu : Compatible i j u) {F : D → List D → K}
    (hf : Cochain j n F) (he : delta F = 0) :
    pullH hu n (cls hf he) = cls (hf.pull hu) (by rw [delta_pull, he]; rfl) := by rfl

theorem pullH_retract (hu : Compatible i j u) {v : D →ₗ[K] E}
    (hv : Compatible j i v) (h : v.comp u = LinearMap.id) (x : H[i,n]) :
    pullH hu n (pullH hv n x) = x := by
  obtain ⟨f, hf, he, rfl⟩ := cls_surj x
  rw [pullH_cls, pullH_cls, cls_eq]
  have h' : (v ∘ u) = id := funext (fun a => LinearMap.congr_fun h a)
  have eq : pull u (pull v f) = f := by
    funext b xs
    rw [pull, pull, List.map_map, h', List.map_id, show v (u b) = b from congrFun h' b]
  rw [eq, sub_self]
  exact boundary_zero

end Pullback

end Masullo.ADII.Hab.TangentNerve
