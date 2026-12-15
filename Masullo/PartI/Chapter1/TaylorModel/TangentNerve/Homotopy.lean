module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Coordinates

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3033–3038).
Complete, Theorems I.1.6.3.1, pp. 44–45 (1:thm:hab-independence, lines 3130–3176)
and I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5725–5730).

Pullback on coordinate rings and the prism identity in the normalized
symmetric algebras themselves. All maps use arbitrary compatible linear
maps on vertices, so in particular they allow repetition of labels.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}
variable {S D : Type*} [AddCommGroup S] [Module K S] [AddCommGroup D] [Module K D]
variable {j : S →ₗ[K] D} {u : E →ₗ[K] D}
local notation "Pts[" M "," a "," t "]" =>
  ((Fin ((t)+1) → (M)) ⧸ diagonal (a) (t))
local notation "Fun[" M "," a "," t "]" => SymmetricAlgebra K (Module.Dual K Pts[M,a,t])
variable {r s : ℕ}

/-- Apply a linear map to all lifts of the orbit. -/
def onPoints (hu : Compatible i j u) (r : ℕ) : Pts[E,i,r] →ₗ[K] Pts[D,j,r] :=
  (diagonal i r).mapQ _ (LinearMap.pi fun a => u.comp (LinearMap.proj a)) (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨t', ht⟩ := hu t
    exact ⟨t', funext fun _ => ht.symm⟩)

theorem onPoints_mk (hu : Compatible i j u) (y : Fin (r+1) → E) :
    onPoints hu r ((diagonal i r).mkQ y) = (diagonal j r).mkQ (u ∘ y) := by rfl

/-- Substitution on the symmetric algebra. -/
def onFunctions (hu : Compatible i j u) (r : ℕ) : Fun[D,j,r] →ₐ[K] Fun[E,i,r] :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp (onPoints hu r).dualMap)

theorem value_onFunctions (hu : Compatible i j u) (w : Fun[D,j,r]) (x : Pts[E,i,r]) :
    value x (onFunctions hu r w) = value (onPoints hu r x) w := by
  suffices (value x).comp (onFunctions hu r) = value (onPoints hu r x) from
    DFunLike.congr_fun this w
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change value x (onFunctions hu r (SymmetricAlgebra.ι K _ l)) =
    value (onPoints hu r x) (SymmetricAlgebra.ι K _ l)
  rw [onFunctions, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, value_ι, value_ι]
  rfl

/-- Naturality for all vertex selections, including cofaces and codegeneracies. -/
theorem onFunctions_reindex (hu : Compatible i j u) (a : Fin (r+1) → Fin (s+1))
    (w : Fun[D,j,r]) :
    onFunctions hu s (reindex j a w) = reindex i a (onFunctions hu r w) := by
  suffices (onFunctions hu s).comp (reindex j a) = (reindex i a).comp (onFunctions hu r) from
    DFunLike.congr_fun this w
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change onFunctions hu s (reindex j a (SymmetricAlgebra.ι K _ l)) =
    reindex i a (onFunctions hu r (SymmetricAlgebra.ι K _ l))
  simp only [onFunctions, reindex, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal i s).mkQ_surjective z
  change l (select j a (onPoints hu s ((diagonal i s).mkQ y))) =
    l (onPoints hu r (select i a ((diagonal i s).mkQ y)))
  rw [onPoints_mk, select_mk, select_mk, onPoints_mk, Function.comp_assoc]

theorem onFunctions_coboundary (hu : Compatible i j u) (w : Fun[D,j,r]) :
    onFunctions hu (r+1) (coboundary j r w) = coboundary i r (onFunctions hu r w) := by
  simp only [coboundary, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_sum, map_smul, onFunctions_reindex]

theorem Normalized.onFunctions (hu : Compatible i j u) {w : Fun[D,j,r]} (hw : Normalized j r w) :
    Normalized i r (onFunctions hu r w) := by
  intro y a h
  rw [value_onFunctions, onPoints_mk]
  exact hw _ a (congrArg u h)

theorem expand_onFunctions (hu : Compatible i j u) {w : Fun[D,j,r]} (hw : Normalized j r w) :
    expand i r (onFunctions hu r w) = pull u (expand j r w) := by
  apply cochain_ext (expand_cochain (hw.onFunctions hu)) ((expand_cochain hw).pull hu)
  intro y
  have he : u ∘ diff y = diff (u ∘ y) := by
    funext a
    rw [Function.comp_apply, diff, map_sub, diff]
    rfl
  rw [vertices_expand, value_onFunctions, onPoints_mk, ← vertices_expand, vertices, vertices,
    pull, List.map_ofFn, he]
  rfl

/-- The section followed by restriction gives the identity on the tangent side. -/
theorem onFunctions_retract (p : E →ₗ[K] T) (h : p.comp i = LinearMap.id)
    (w : Fun[T,(LinearMap.id : T →ₗ[K] T),r]) :
    onFunctions (tangentCompatible i) r (onFunctions (projectionCompatible i p) r w) = w := by
  suffices (onFunctions (tangentCompatible i) r).comp (onFunctions (projectionCompatible i p) r) =
      AlgHom.id K _ from DFunLike.congr_fun this w
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change onFunctions _ r (onFunctions _ r (SymmetricAlgebra.ι K _ l)) = SymmetricAlgebra.ι K _ l
  simp only [onFunctions, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal (LinearMap.id : T →ₗ[K] T) r).mkQ_surjective z
  change l (onPoints (projectionCompatible i p) r (onPoints (tangentCompatible i) r _)) = _
  rw [onPoints_mk, onPoints_mk, ← Function.comp_assoc,
    show p ∘ i = id from funext fun a => LinearMap.congr_fun h a, Function.id_comp]

theorem Normalized.sub {x y : Fun[E,i,r]} (hx : Normalized i r x) (hy : Normalized i r y) :
    Normalized i r (x - y) := fun v a e => by rw [map_sub, hx v a e, hy v a e, sub_zero]

theorem Normalized.smul {x : Fun[E,i,r]} (hx : Normalized i r x) (c : K) :
    Normalized i r (c • x) := fun v a e => by rw [map_smul, hx v a e, smul_zero]

section Prism

variable [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E] (p : E →ₗ[K] T)

/-- Vanishing at repeated vertices is the intersection of the kernels of
the algebra codegeneracies. Faithfulness of evaluation is used on the target
of each codegeneracy. -/
theorem normalized_iff_codegeneracies (h : p.comp i = LinearMap.id) (w : Fun[E,i,r+1]) :
    Normalized i (r+1) w ↔ ∀ a : Fin (r+1), reindex i a.predAbove w = 0 := by
  constructor
  · intro hw a
    let := projective_quotient p h r
    apply value_ext
    intro z
    obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
    rw [value_reindex, select_mk, map_zero]
    exact hw _ a (by simp)
  · intro hw y a ha
    have he : (y ∘ a.succ.succAbove) ∘ a.predAbove = y := by
      funext b
      by_cases hb : b = a.succ
      · subst b
        simp only [Function.comp_apply, Fin.predAbove_succ_self, Fin.succAbove_succ_self, ha]
      · simp only [Function.comp_apply, Fin.succ_succAbove_predAbove hb]
    have hz := congrArg (value ((diagonal i r).mkQ (y ∘ a.succ.succAbove))) (hw a)
    rwa [value_reindex, select_mk, he, map_zero] at hz

private theorem inserted (h : p.comp i = LinearMap.id) {w : Fun[E,i,r+1]}
    (hw : Normalized i (r+1) w) :
    Cochain i r (insert (i.comp p) (expand i (r+1) w 0)) := by
  simpa only [Nat.cast_succ, add_sub_cancel_right] using (expand_cochain hw).insert p h

/-- The actual coordinate polynomial of the signed insertion sum. -/
def homotopy (h : p.comp i = LinearMap.id) {w : Fun[E,i,r+1]}
    (hw : Normalized i (r+1) w) : Fun[E,i,r] :=
  (expand_unique p h (inserted p h hw)).choose

theorem homotopy_normalized (h : p.comp i = LinearMap.id) {w : Fun[E,i,r+1]}
    (hw : Normalized i (r+1) w) : Normalized i r (homotopy p h hw) :=
  (expand_unique p h (inserted p h hw)).choose_spec.1.1

theorem expand_homotopy (h : p.comp i = LinearMap.id) {w : Fun[E,i,r+1]}
    (hw : Normalized i (r+1) w) :
    expand i r (homotopy p h hw) = insert (i.comp p) (expand i (r+1) w 0) :=
  (expand_unique p h (inserted p h hw)).choose_spec.1.2


private theorem expand_sub (x y : Fun[E,i,r]) :
    expand i r (x - y) = expand i r x - expand i r y := map_sub (expansion i r) x y

theorem homotopy_sub (h : p.comp i = LinearMap.id) {x y : Fun[E,i,r+1]}
    (hx : Normalized i (r+1) x) (hy : Normalized i (r+1) y) :
    homotopy p h (hx.sub hy) =
      homotopy p h hx - homotopy p h hy := by
  apply expand_injective p h r
  rw [expand_sub, expand_homotopy, expand_homotopy, expand_homotopy, expand_sub]
  funext b l
  exact insert_sub _ _ _ _ _

theorem homotopy_smul (h : p.comp i = LinearMap.id) {x : Fun[E,i,r+1]}
    (hx : Normalized i (r+1) x) (c : K) :
    homotopy p h (hx.smul c) =
      c • homotopy p h hx := by
  apply expand_injective p h r
  rw [expand_homotopy, ← expansion_apply, ← expansion_apply, map_smul, map_smul,
    expansion_apply, expansion_apply, expand_homotopy]
  funext b l
  exact insert_smul _ _ _ _ _

/-- The homotopy equation on normalized coordinate rings in positive degree. -/
theorem homotopy_succ (h : p.comp i = LinearMap.id) {x : Fun[E,i,r+1]}
    (hx : Normalized i (r+1) x) :
    homotopy p h hx.coboundary + coboundary i r (homotopy p h hx) =
      x - onFunctions (projectionCompatible i p) (r+1)
        (onFunctions (tangentCompatible i) (r+1) x) := by
  apply expand_injective p h _
  rw [show ∀ a b, expand i (r+1) (a + b) = expand i (r+1) a + expand i (r+1) b from
        map_add (expansion i (r+1)), expand_sub, expand_homotopy,
    expand_coboundary (homotopy_normalized p h hx), expand_homotopy, expand_coboundary hx,
    expand_onFunctions _ (hx.onFunctions _), expand_onFunctions _ hx]
  exact prism p (expand_cochain hx)

/-- Degree zero has only the homotopy applied after the differential. -/
theorem homotopy_zero (h : p.comp i = LinearMap.id) {x : Fun[E,i,0]} (hx : Normalized i 0 x) :
    homotopy p h hx.coboundary =
      x - onFunctions (projectionCompatible i p) 0 (onFunctions (tangentCompatible i) 0 x) := by
  apply expand_injective p h 0
  rw [expand_homotopy, expand_coboundary hx, expand_sub,
    expand_onFunctions _ (hx.onFunctions _), expand_onFunctions _ hx]
  have hz : insert (i.comp p) (expand i 0 x 0) = 0 :=
    funext fun b => funext fun xs => ((expand_cochain hx).insert p h).degree b xs (by omega)
  simpa only [hz, delta_zero, add_zero] using prism p (expand_cochain hx)

end Prism

section Naturality

theorem onFunctions_coordinate (hu : Compatible i j u) (a : Fin r) (l : Module.Dual K D) :
    onFunctions hu r (coordinate j a l) = coordinate i a (l.comp u) := by
  rw [coordinate, coordinate, onFunctions, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
  change l (difference j a (onPoints hu r ((diagonal i r).mkQ y))) =
    l (u (difference i a ((diagonal i r).mkQ y)))
  rw [onPoints_mk, difference_mk, difference_mk, diff, diff, map_sub u]
  rfl

theorem onFunctions_cycle (hu : Compatible i j u) (w : functionCycles j r) :
    onFunctions hu r w.val ∈ functionCycles i r := by
  obtain ⟨hw, he⟩ := mem_functionCycles.mp w.property
  exact mem_functionCycles.mpr ⟨hw.onFunctions hu, by rw [← onFunctions_coboundary, he, map_zero]⟩

variable [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E]
    [Module.Finite K T] [Module.Projective K T] [Module.Finite K D] [Module.Projective K D]
    [Module.Finite K S] [Module.Projective K S]

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), pp. 44–45. A map of
presentations acts on cohomology by the dual tangent map. In particular
a map fixing the tangent module acts as the identity in exterior coordinates. -/
theorem functionEquiv_natural (hu : Compatible i j u)
    (p : E →ₗ[K] T) (hp : p.comp i = LinearMap.id)
    (q : D →ₗ[K] S) (hq : q.comp j = LinearMap.id) (v : T →ₗ[K] S)
    (hv : u.comp i = j.comp v) (w : functionCycles j r) :
    functionEquiv p hp r ((functionBoundaries i r).mkQ
      ⟨onFunctions hu r w.val, onFunctions_cycle hu w⟩) =
      exteriorPower.map r v.dualMap (functionEquiv q hq r ((functionBoundaries j r).mkQ w)) := by
  obtain ⟨hw, he⟩ := mem_functionCycles.mp w.property
  have hc := expand_cochain hw
  have hz := (coboundary_closed q hq hw).mp he
  have hl : delta (pull u (expand j r w.val)) = 0 := by rw [delta_pull, hz]; rfl
  rw [functionEquiv_mk p hp _ (hc.pull hu) hl (expand_onFunctions hu hw),
    functionEquiv_mk q hq w hc hz rfl]
  have e := exteriorEquiv_natural p hp q hq v hv (cls hc hz)
  erw [pullH_cls] at e
  exact e

end Naturality

end Masullo.ADII.Hab.TangentNerve
