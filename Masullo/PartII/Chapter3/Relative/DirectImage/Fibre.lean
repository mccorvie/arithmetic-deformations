module

public import Masullo.PartII.Chapter3.Relative.MixedDiagonal

/-! Complete, Part II, Chapter 3.

ADIV v1, (4.2.2). The two independent factorial truncations and their substitutions. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.Fibre
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry
universe u

section Quotients

private def cut (B : DividedPowerRing.{u}) (n : ℕ+) : Ideal B :=
  truncationIdeal B ⟨n.val.factorial, Nat.factorial_pos _⟩ n

/-- Factorial truncation of the distinguished divided power ideal. -/
@[expose] public def tr (B : DividedPowerRing.{u}) (n : ℕ+) : DividedPowerRing.{u} :=
  Cris.pdQuotient B (.mk' (truncationIdeal_isSubDPIdeal B ⟨n.val.factorial, Nat.factorial_pos _⟩ n))

private def mk (B : DividedPowerRing.{u}) (n : ℕ+) : B →+* tr B n :=
  Ideal.Quotient.mk (cut B n)

private theorem mk_dp (B : DividedPowerRing.{u}) (n : ℕ+) :
    B.dividedPowers.IsDPMorphism (tr B n).dividedPowers (mk B n) :=
  let h := truncationIdeal_isSubDPIdeal B ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  DividedPowers.Quotient.isDPMorphism B.dividedPowers ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

open scoped Pointwise in
/-- The induced powers on a factorial quotient satisfy the same factorial bound. -/
public theorem bound (B : DividedPowerRing.{u}) (n : ℕ+) :
    (pdSystem (tr B n).dividedPowers).level n.val = ⊥ := by
  change (n.val.factorial : tr B n) • (tr B n).dividedPowers.pdFiltration n.val = ⊥
  rw [← (mk_dp B n).map_pdFiltration_eq (show B.ideal.map (mk B n) = (tr B n).ideal from rfl) n.val,
    ← map_natCast (mk B n), ← Ideal.map_pointwise_smul]
  exact Ideal.map_quotient_self _

private theorem trunc_map {B D : DividedPowerRing.{u}} {r : B →+* D}
    (hr : B.dividedPowers.IsDPMorphism D.dividedPowers r) {m n : ℕ+} (h : n ≤ m) :
    ∃ v : tr B m →+* tr D n,
      (tr B m).dividedPowers.IsDPMorphism (tr D n).dividedPowers v ∧
      v.comp (mk B m) = (mk D n).comp r := by
  have hk : cut B m ≤ (cut D n).comap r :=
    (pd_le hr m.val).trans (Ideal.comap_mono ((pdSystem D.dividedPowers).anti h))
  let v : tr B m →+* tr D n := Ideal.quotientMap (cut D n) r hk
  have e : v.comp (mk B m) = (mk D n).comp r :=
    Ideal.quotientMap_comp_mk _
  refine ⟨v, DividedPowers.IsDPMorphism.of_comp _ _ _ (mk B m) _ rfl (mk_dp B m) ?_, e⟩
  rw [e]
  exact (mk_dp D n).comp _ hr

private theorem trunc_factor (B : DividedPowerRing.{u}) {m n : ℕ+} (h : n ≤ m) :
    (tr B m).dividedPowers.IsDPMorphism (tr B n).dividedPowers
      (Ideal.Quotient.factor ((pdSystem B.dividedPowers).anti (show n.val ≤ m.val from h))) := by
  apply DividedPowers.IsDPMorphism.of_comp _ _ _ (mk B m) _ rfl (mk_dp B m)
  exact mk_dp B n

variable {B D : DividedPowerRing.{u}} {R S σ τ : Type u} [CommRing R] [CommRing S]
  {b : B →+* R} {d : D →+* S} {x : σ → R} {y : τ → S}

private theorem constant_dp (hd : D.ideal ≤ RingHom.ker d)
    (T : CompatibleTarget D MvPolynomial.C (RingHom.ker (MvPolynomial.eval₂Hom d y))) :
    D.dividedPowers.IsDPMorphism T.object.dividedPowers (T.map.comp MvPolynomial.C) := by
  have h : D.ideal.map MvPolynomial.C ≤ RingHom.ker (MvPolynomial.eval₂Hom d y) := by
    refine Ideal.map_le_iff_le_comap.mpr fun z hz => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.eval₂Hom_C]
    exact RingHom.mem_ker.mp (hd hz)
  have hk := (Ideal.map_mono (f := T.map) h).trans T.carries
  rw [Ideal.map_map] at hk
  obtain ⟨δ, hD, hT⟩ := T.compat
  refine ⟨hk, fun z hz => ?_⟩
  exact (hT.dpow_comp _ (hk (Ideal.mem_map_of_mem _ hz))).symm.trans (hD.dpow_comp z hz)

private theorem compatible_of_dp {v : B →+* D}
    (hv : B.dividedPowers.IsDPMorphism D.dividedPowers v) : B.IsCompatible D v := by
  have e := Ideal.add_eq_sup.trans (sup_eq_left.mpr hv.ideal_comp)
  show ∃ δ : DividedPowers (D.ideal + B.ideal.map v), _
  rw [e]
  exact ⟨D.dividedPowers, hv, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem trunc_ext {E : CompatibleTarget B MvPolynomial.C
      (RingHom.ker (MvPolynomial.eval₂Hom b x))} (hE : IsCompatibleEnvelope _ _ _ E)
    (hb : B.ideal ≤ RingHom.ker b)
    {m : ℕ+} {k l : tr E.object m →+* D}
    (hk : (tr E.object m).dividedPowers.IsDPMorphism D.dividedPowers k)
    (hl : (tr E.object m).dividedPowers.IsDPMorphism D.dividedPowers l)
    (e : k.comp ((mk E.object m).comp E.map) = l.comp ((mk E.object m).comp E.map)) :
    k = l := by
  let q := mk E.object m
  have hu := hk.comp _ (mk_dp E.object m)
  let V : CompatibleTarget B MvPolynomial.C (RingHom.ker (MvPolynomial.eval₂Hom b x)) :=
    { object := D
      map := (k.comp q).comp E.map
      carries := by rw [← Ideal.map_map]; exact (Ideal.map_mono E.carries).trans hu.ideal_comp
      compat := compatible_of_dp (hu.comp _ (constant_dp hb E)) }
  have he : k.comp q = l.comp q :=
    (hE V).unique ⟨rfl, hu⟩ ⟨e.symm, hl.comp _ (mk_dp E.object m)⟩
  exact DFunLike.ext _ _ fun z => by
    obtain ⟨w, rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) z
    exact RingHom.congr_fun he w

-- The arrow of residue rings and the chosen lifts of the positions specify
-- a unique map even when both precision indices change.
private theorem substitute {E : CompatibleTarget B MvPolynomial.C
      (RingHom.ker (MvPolynomial.eval₂Hom b x))}
    (hE : IsCompatibleEnvelope _ _ _ E)
    (T : CompatibleTarget D MvPolynomial.C (RingHom.ker (MvPolynomial.eval₂Hom d y)))
    (hb : B.ideal ≤ RingHom.ker b) (hd : D.ideal ≤ RingHom.ker d) {r : B →+* D}
    (hr : B.dividedPowers.IsDPMorphism D.dividedPowers r)
    (s : σ → τ) (v : R →+* S) (hc : d.comp r = v.comp b) (hx : y ∘ s = v ∘ x)
    {m n : ℕ+} (h : n ≤ m) :
    let i := (mk E.object m).comp E.map
    let j := (mk T.object n).comp T.map
    ∃! k : tr E.object m →+* tr T.object n,
      (tr E.object m).dividedPowers.IsDPMorphism (tr T.object n).dividedPowers k ∧
      (∀ z, k (i (MvPolynomial.C z)) = j (MvPolynomial.C (r z))) ∧
      ∀ z, k (i (MvPolynomial.X z)) = j (MvPolynomial.X (s z)) := by
  intro i j
  let p := MvPolynomial.eval₂Hom (MvPolynomial.C.comp r) (MvPolynomial.X ∘ s)
  have hev : (MvPolynomial.eval₂Hom d y).comp p = v.comp (MvPolynomial.eval₂Hom b x) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [p, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hc z
    · intro z
      simp only [p, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Function.comp_apply]
      exact congrFun hx z
  have hj : (RingHom.ker (MvPolynomial.eval₂Hom b x)).map p ≤
      RingHom.ker (MvPolynomial.eval₂Hom d y) := by
    refine Ideal.map_le_iff_le_comap.mpr fun z hz => ?_
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun hev z).trans (by
      rw [RingHom.comp_apply, RingHom.mem_ker.mp hz, map_zero]))
  have hp : B.dividedPowers.IsDPMorphism T.object.dividedPowers
      ((T.map.comp p).comp MvPolynomial.C) := by
    have e : p.comp MvPolynomial.C = MvPolynomial.C.comp r :=
      RingHom.ext fun z => MvPolynomial.eval₂Hom_C _ _ _
    rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc]
    exact (constant_dp hd T).comp _ hr
  let U : CompatibleTarget B MvPolynomial.C (RingHom.ker (MvPolynomial.eval₂Hom b x)) :=
    { object := T.object
      map := T.map.comp p
      carries := by rw [← Ideal.map_map]; exact (Ideal.map_mono hj).trans T.carries
      compat := compatible_of_dp hp }
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hE U
  obtain ⟨k, hk, he⟩ := trunc_map (B := E.object) (D := T.object) hw' h
  have he' : k.comp i = j.comp p := by
    refine RingHom.ext fun z => (RingHom.congr_fun he (E.map z)).trans ?_
    exact congrArg (mk T.object n) (RingHom.congr_fun hw z)
  have hC (z) : k (i (MvPolynomial.C z)) = j (MvPolynomial.C (r z)) :=
    (RingHom.congr_fun he' _).trans
      (congrArg j (MvPolynomial.eval₂Hom_C (MvPolynomial.C.comp r) (MvPolynomial.X ∘ s) z))
  have hX (z) : k (i (MvPolynomial.X z)) = j (MvPolynomial.X (s z)) :=
    (RingHom.congr_fun he' _).trans
      (congrArg j (MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp r) (MvPolynomial.X ∘ s) z))
  refine ⟨k, ⟨hk, hC, hX⟩, ?_⟩
  rintro k' ⟨hk', hC', hX'⟩
  exact trunc_ext (D := tr T.object n) hE hb hk' hk (MvPolynomial.ringHom_ext
    (fun z => (hC' z).trans (hC z).symm) (fun z => (hX' z).trans (hX z).symm))

end Quotients

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
variable (C : DiagonalChart g) (a : SimplexCategory)

local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C (SimplexCategory.len a))
local notation "F" => pdSystem (DividedPowerRing.dividedPowers D)
local notation "aug " n:arg => Exists.choose (ExistsUnique.exists (pdAugmentation_exists C a n))
local notation "J" => ((ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory) ×
  (ℕ+ × ℕ+)ᵒᵈ

private theorem aug_ker (n : ℕ+) :
    RingHom.ker ((aug n).comp (Ideal.Quotient.mk ((F).level n.val))) = (D).ideal := by
  erw [← RingHom.comap_ker, (pdAugmentation_exists C a n).exists.choose_spec.1]
  let q := Ideal.Quotient.mk ((F).level n.val)
  change Ideal.comap q (Ideal.map q (D).ideal) = _
  dsimp only [q]
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  exact sup_eq_left.mpr
    (truncationIdeal_isSubDPIdeal (D) ⟨n.val.factorial, Nat.factorial_pos _⟩ n).isSubideal

private theorem aug_factor {m n : ℕ+} (h : n ≤ m) :
    (aug n).comp (Ideal.Quotient.factor ((F).anti (show n.val ≤ m.val from h))) = aug m := by
  let q := Ideal.Quotient.mk ((F).level m.val)
  let p := (aug n).comp (Ideal.Quotient.factor ((F).anti (show n.val ≤ m.val from h)))
  have e : p.comp q = (aug n).comp (Ideal.Quotient.mk ((F).level n.val)) := rfl
  refine (pdAugmentation_exists C a m).unique (y₁ := p) ⟨?_, ?_⟩
    (pdAugmentation_exists C a m).exists.choose_spec
  · erw [← Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective (RingHom.ker p),
      RingHom.comap_ker, e, aug_ker]
    rfl
  · exact (pdAugmentation_exists C a n).exists.choose_spec.2

local notation "L " i:arg => finiteRelativeEnvelope C a (Prod.fst i) (Prod.fst (Prod.snd i))
local notation "Q " i:arg => tr (CompatibleTarget.object (L i)) (Prod.snd (Prod.snd i))

/-- The polynomial generators in the second truncation. -/
@[expose] public def parameters (i : J) :
    MvPolynomial (Fin (i.1.2.len+1) × i.1.1.obj.V) (factorialPDBase C a i.2.1) →+* Q i :=
  (Ideal.Quotient.mk ((pdSystem (L i).object.dividedPowers).level i.2.2.val)).comp (L i).map

local notation "P " i:arg => parameters C a i

/-- Pullback of the fibre generators and reindexing of their copies. -/
@[expose] public def positions {i j : J} (t : i ⟶ j) :
    Fin (i.1.2.len + 1) × i.1.1.obj.V → Fin (j.1.2.len + 1) × j.1.1.obj.V :=
  let h : i.1.1.obj.Refines j.1.1.obj := leOfHom t.1.1.hom
  fun z => (t.1.2.toOrderHom z.1,
    ⟨(X.presheaf.map (homOfLE h.subset).op) z.2.val, h.members _ z.2.property⟩)

/-- Scalar action via the first truncation. -/
@[expose] public def scalar (i : J) : C.completedPD a.len →+* Q i :=
  (P i).comp (MvPolynomial.C.comp ((Pi.evalRingHom
    (fun k => (D) ⧸ (F).level k) i.2.1.val).comp (F).limit.subtype))

/-- The divided-power arrow is determined by scalars and fibre variables. -/
public theorem arrow {i j : J} (t : i ⟶ j) :
    ∃! k : Q i →+* Q j,
      (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
      (∀ z, k (scalar C a i z) = scalar C a j z) ∧
      ∀ z, k ((P i) (MvPolynomial.X z)) = (P j) (MvPolynomial.X (positions C t z)) := by
  let h : i.1.1.obj.Refines j.1.1.obj := leOfHom t.1.1.hom
  let v := (X.presheaf.map (homOfLE h.subset).op).hom
  have hm : j.2.1 ≤ i.2.1 := (leOfHom t.2).1
  have hk : j.2.2 ≤ i.2.2 := (leOfHom t.2).2
  let r := Ideal.Quotient.factor ((F).anti (show j.2.1.val ≤ i.2.1.val from hm))
  let b (i : J) := (f.appLE C.U i.1.1.obj.U i.1.1.property).hom.comp (aug i.2.1)
  have hd (j : J) : (factorialPDBase C a j.2.1).ideal ≤ RingHom.ker (b j) := by
    rw [← (pdAugmentation_exists C a j.2.1).exists.choose_spec.1]
    intro x hx
    dsimp only [b]
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have hc : (b j).comp r = v.comp (b i) := by
    dsimp only [b, r, v]
    erw [RingHom.comp_assoc, aug_factor C a hm]
    exact RingHom.ext fun x => (congrArg
      (fun p : Γ(Y, C.U) ⟶ Γ(X, j.1.1.obj.U) => p ((aug i.2.1) x))
      (Scheme.Hom.appLE_map f (U := C.U) i.1.1.property (homOfLE h.subset).op)).symm
  have e := substitute (finiteRelativeEnvelope_universal C a i.1 i.2.1)
    (L j) (hd i) (hd j) (trunc_factor (D) hm) (positions C t) v hc rfl hk
  obtain ⟨k, h₁, h₂, h₃⟩ := e.exists
  refine ⟨k, ⟨h₁, fun z => ?_, h₃⟩, ?_⟩
  · exact (h₂ (z.val i.2.1.val)).trans (congrArg (fun w => (P j) (MvPolynomial.C w))
      ((F).compat z (show j.2.1.val ≤ i.2.1.val from hm)))
  · rintro w ⟨hw, hc', hx⟩
    refine e.unique (y₁ := w) ⟨hw, fun z => ?_, hx⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hc' ((F).of x)


private theorem positions_id (i : J) (z) : positions C (𝟙 i) z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (X.presheaf.map (𝟙 (op i.1.1.obj.U))) z.2.val = z.2.val
  rw [X.presheaf.map_id]
  rfl

private theorem positions_comp {i j l : J} (s : i ⟶ j) (t : j ⟶ l) (z) :
    positions C (s ≫ t) z = positions C t (positions C s z) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  let h : i.1.1.obj.Refines j.1.1.obj := leOfHom s.1.1.hom
  let k : j.1.1.obj.Refines l.1.1.obj := leOfHom t.1.1.hom
  let p := (homOfLE h.subset).op
  let q := (homOfLE k.subset).op
  change X.presheaf.map (p ≫ q) z.2.val = X.presheaf.map q (X.presheaf.map p z.2.val)
  rw [Functor.map_comp]
  rfl

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. Existence of the two-order resolution
with its scalar maps and divided-power substitutions on every fibre chart. -/
public theorem resolution :
    ∃ (Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len)) (e : ∀ i, Z.obj i ≃+* Q i),
      (∀ i x, e i (algebraMap _ _ x) = scalar C a i x) ∧
      ∀ {i j : J} (t : i ⟶ j),
        let k := (e j).toRingHom.comp ((Z.map t).hom.toRingHom.comp (e i).symm.toRingHom)
        (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
        ∀ z, k ((P i) (MvPolynomial.X z)) = (P j) (MvPolynomial.X (positions C t z)) := by
  let φ {i j : J} (t : i ⟶ j) := (arrow C a t).exists.choose
  have hφ {i j : J} (t : i ⟶ j) := (arrow C a t).exists.choose_spec
  have hid (i : J) : φ (𝟙 i) = RingHom.id _ := by
    refine (arrow C a (𝟙 i)).unique (hφ _) ⟨(DividedPowers.DPMorphism.id _).isDPMorphism,
      fun _ => rfl, fun z => ?_⟩
    rw [positions_id]; rfl
  have hcomp {i j l : J} (s : i ⟶ j) (t : j ⟶ l) : φ (s ≫ t) = (φ t).comp (φ s) := by
    refine (arrow C a (s ≫ t)).unique (hφ _) ⟨(hφ t).1.comp _ (hφ s).1, fun x => ?_, fun z => ?_⟩
    · exact (congrArg (φ t) ((hφ s).2.1 x)).trans ((hφ t).2.1 x)
    · rw [positions_comp]
      exact (congrArg (φ t) ((hφ s).2.2 z)).trans ((hφ t).2.2 _)
  let (i : J) : Algebra (C.completedPD a.len) (Q i) := (scalar C a i).toAlgebra
  let obj (i : J) := CommAlgCat.of (C.completedPD a.len) (Q i)
  let arr {i j : J} (t : i ⟶ j) : obj i ⟶ obj j :=
    CommAlgCat.ofHom { φ t with commutes' := (hφ t).2.1 }
  let Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len) :=
    { obj := obj
      map := arr
      map_id := fun i => CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun (hid i) x)
      map_comp := fun s t => CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun (hcomp s t) x) }
  exact ⟨Z, fun i => RingEquiv.refl _, fun _ _ => rfl, fun {_ _} t => ⟨(hφ t).1, (hφ t).2.2⟩⟩

end Diagram
end Masullo.ADIV.RelativeDiagonal.Fibre
