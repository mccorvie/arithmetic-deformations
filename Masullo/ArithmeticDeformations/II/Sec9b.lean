module

public import Masullo.ArithmeticDeformations.II.Sec9a
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.ArithmeticDeformations.II.Sec9b_Imports
import Masullo.ArithmeticDeformations.II.Sec9b_Limits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! ADII v1, §9.1, pp. 23–24. The integral operation `q ↦ q^b` for an integer `b`
invertible in `A` (Proposition 9.1.2, Conjecture 6.2). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Masullo.ADII.Affine Higher
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. For an integer `b`, the
data of a `q ↦ q^b` operation on the integral common cosimplicial algebra `K(A)`:
a ring automorphism in every cosimplicial degree, for every smooth `A` in which `b`
is invertible. -/
structure QPowerData (b : ℤ) where
  s (A : SmoothZ) (hb : IsUnit (b : A.obj)) (n : SimplexCategory) :
    (common A).obj n ≃+* (common A).obj n

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. The laws of the operation:
it commutes with every cosimplicial operator (hence is an algebra map on the
totalization), is natural in maps between algebras in which `b` is invertible, is
semilinear for `q ↦ q^b`, and is the identity modulo `h`. On the graded pieces
`hʲ𝒟/hʲ⁺¹` it is therefore multiplication by `bʲ`. -/
structure QPowerData.Laws {b : ℤ} (F : QPowerData b) : Prop where
  cosimplicial (A : SmoothZ) (hb : IsUnit (b : A.obj)) {n m : SimplexCategory} (g : n ⟶ m)
    (x : (common A).obj n) : F.s A hb m ((common A).map g x) = (common A).map g (F.s A hb n x)
  natural {A B : SmoothZ} (f : A ⟶ B) (hA : IsUnit (b : A.obj)) (hB : IsUnit (b : B.obj))
    (n : SimplexCategory) (x : (common A).obj n) :
    F.s B hB n ((commonMap f).app n x) = (commonMap f).app n (F.s A hA n x)
  semilinear (A : SmoothZ) (hb : IsUnit (b : A.obj)) (n : SimplexCategory) (c : Sh) :
    F.s A hb n (algebraMap Sh _ c) = algebraMap Sh _ (qPow b c)
  mod_h (A : SmoothZ) (hb : IsUnit (b : A.obj)) (n : SimplexCategory) (x : (common A).obj n) :
    F.s A hb n x - x ∈ Ideal.span {algebraMap Sh ((common A).obj n) (algebraMap S Sh h)}

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. The operation `q ↦ q^b`:
data satisfying the laws. -/
structure QPowerAction (b : ℤ) extends QPowerData b where
  laws : toQPowerData.Laws

section ConstantActionAux

private theorem ca_mem_iff {T : Type*} [CommRing T] (c : T) (n : ℕ) (x : T) :
    x ∈ (Ideal.span {c} ^ n • ⊤ : Submodule T T) ↔ ∃ a, x = c ^ n * a := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩

private theorem ca_step {T : Type*} [CommRing T] (c : T) (F : T →+* T) (v : T)
    (hc : F c = c * v) (hK : ∀ y, F y - y ∈ Ideal.span {c}) (n : ℕ) (a : T) :
    ∃ a', F (c ^ n * a) = c ^ n * (v ^ n * a) + c ^ (n + 1) * a' := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (hK a)
  refine ⟨v ^ n * k, ?_⟩
  have ha : F a = a + k * c := by rw [hk]; ring
  rw [map_mul, map_pow, hc, ha]
  ring

private theorem ca_bijective {T : Type*} [CommRing T] (c : T)
    [IsAdicComplete (Ideal.span {c}) T] (F : T →+* T) (v w : T) (hvw : v * w = 1)
    (hc : F c = c * v) (hK : ∀ y, F y - y ∈ Ideal.span {c}) : Function.Bijective F := by
  have hu (n : ℕ) : v ^ n * w ^ n = 1 := by rw [← mul_pow, hvw, one_pow]
  have hHaus : ∀ x : T, (∀ n : ℕ, ∃ a, x = c ^ n * a) → x = 0 := fun x hx =>
    IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {c}) T) x fun n =>
      SModEq.zero.mpr ((ca_mem_iff c n x).mpr (hx n))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hHaus
    intro n
    induction n with
    | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨a, rfl⟩ := ih
      obtain ⟨a', ha'⟩ := ca_step c F v hc hK n a
      rw [hx] at ha'
      exact ⟨-(a' * w ^ n), by linear_combination (-(w ^ n)) * ha' - (c ^ n * a) * hu n⟩
  · intro y
    have hstep : ∀ (n : ℕ) (x : T), (∃ a, y - F x = c ^ n * a) →
        ∃ x', (∃ a, y - F x' = c ^ (n + 1) * a) ∧ ∃ d, x' - x = c ^ n * d := by
      rintro n x ⟨a, ha⟩
      obtain ⟨a', ha'⟩ := ca_step c F v hc hK n (w ^ n * a)
      refine ⟨x + c ^ n * (w ^ n * a), ⟨-a', ?_⟩, ⟨w ^ n * a, by ring⟩⟩
      rw [map_add, ha']
      linear_combination ha - (c ^ n * a) * hu n
    let g : (n : ℕ) → {x : T // ∃ a, y - F x = c ^ n * a} := fun n =>
      Nat.rec ⟨0, y, by rw [map_zero, sub_zero, pow_zero, one_mul]⟩
        (fun n p => ⟨(hstep n p.1 p.2).choose, (hstep n p.1 p.2).choose_spec.1⟩) n
    have hg (n : ℕ) : ∃ d, (g (n + 1)).1 - (g n).1 = c ^ n * d :=
      (hstep n (g n).1 (g n).2).choose_spec.2
    have hcauchy : ∀ m n, m ≤ n → ∃ d, (g n).1 - (g m).1 = c ^ m * d := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact ⟨0, by rw [sub_self, mul_zero]⟩
      | succ n hmn ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨e, he⟩ := hg n
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact ⟨d + c ^ k * e, by linear_combination hd + he⟩
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {c}) T)
      (f := fun n => (g n).1) (fun {m n} hmn => by
        rw [SModEq.sub_mem, ca_mem_iff]
        obtain ⟨d, hd⟩ := hcauchy m n hmn
        exact ⟨-d, by linear_combination -hd⟩)
    refine ⟨L, ?_⟩
    rw [← sub_eq_zero]
    apply hHaus
    intro n
    obtain ⟨e, he⟩ := (ca_mem_iff c n _).mp (SModEq.sub_mem.mp (hL n))
    obtain ⟨a, ha⟩ := (g n).2
    obtain ⟨a', ha'⟩ := ca_step c F v hc hK n e
    have hd : F (g n).1 - F L = c ^ n * (v ^ n * e) + c ^ (n + 1) * a' := by
      rw [← map_sub, he, ha']
    exact ⟨-(v ^ n * e) - c * a' - a, by linear_combination -hd - ha⟩

end ConstantActionAux

section ParameterAction
open CategoryTheory.Limits

-- Use h-adic completeness before passing to the filtered colimit.
private theorem parameter_operation (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation d R)
    (hu : ∀ s ∈ Parameter.scalars A.obj, IsUnit (U.polynomial (algebraMap S _ s))) :
    Nonempty (Parameter.Operation U (qPow b)) := by
  let t : U.coeff := U.polynomial (algebraMap S _ h)
  obtain ⟨f, hc, hm, ⟨w, hw⟩, hx, hq⟩ := Parameter.extend_loc U A.obj hu b hb ha
  have : IsAdicComplete (Ideal.span {t}) U.coeff := Parameter.complete U
  have hf := ca_bijective t f w ↑w⁻¹ (Units.mul_inv w) hw
    (fun z => Ideal.mem_span_singleton.mpr (hm z))
  exact ⟨⟨RingEquiv.ofBijective f hf, hc, hx,
    Parameter.semilinear U f _ b (qPow_X b) hq ⟨w, hw⟩, hm⟩⟩

private def parameterOp (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) :=
  Classical.choice (parameter_operation b hb A ha ((stage A V).blocks n.len)
    (Parameter.stage_units A V n))

private def stageEquiv (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) :
    ((stages A).obj V).obj n ≃+* ((stages A).obj V).obj n :=
  (parameterOp b hb A ha V n).s

private theorem operation_substitution {b : ℤ} {d k : ℕ} {R T : Type}
    [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
    (U : ToricPresentation d R) (V : ToricPresentation k T)
    (f : R ⧸ hIdeal(R) →+* T ⧸ hIdeal(T)) (v : Fin d → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i))))
    (n : SimplexCategory) (u : Parameter.Operation (U.blocks n.len) (qPow b))
    (w : Parameter.Operation (V.blocks n.len) (qPow b)) (x : (finiteCech U).obj n) :
    w.s ((substitution U V f v hv).app n x) =
      (substitution U V f v hv).app n (u.s x) := by
  obtain ⟨g, hg, he⟩ := substitution_spec U V f v hv n
  let B := U.blocks n.len
  let C := V.blocks n.len
  let m := B.localCompletedMap C.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ g
  have hp (y : B.coeff) : (substitution U V f v hv).app n y = m y := RingHom.congr_fun he y
  exact (congrArg w.s (hp x)).trans
    ((Parameter.natural B C u w g _ hg x).trans (hp _).symm)

private theorem stageEquiv_map (b : ℤ) (hb : b ≠ 0) {A B : SmoothZ}
    (ha : IsUnit (b : A.obj)) (hb' : IsUnit (b : B.obj))
    (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (n : SimplexCategory) (x : ((stages A).obj V).obj n) :
    stageEquiv b hb B hb' W n (((stageMap f V W hw).app n) x) =
      ((stageMap f V W hw).app n) (stageEquiv b hb A ha V n x) := by
  exact operation_substitution (stage A V) (stage B W) _ (labelMap f V W hw)
    (labelMap_eval f V W hw) n (parameterOp b hb A ha V n) (parameterOp b hb B hb' W n) x

private theorem stageEquiv_simplex (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) {n m : SimplexCategory} (g : n ⟶ m)
    (x : ((stages A).obj V).obj n) :
    stageEquiv b hb A ha V m (((stages A).obj V).map g x) =
      ((stages A).obj V).map g (stageEquiv b hb A ha V n x) := by
  let U := stage A V
  let r := ToricPresentation.blockIndex (e := V.val.card) g.toOrderHom
  let f := (U.blocks n.len).exists_rename (U.blocks m.len) r (U.blockIndex_eval g.toOrderHom)
  exact Parameter.natural _ _ (parameterOp b hb A ha V n) (parameterOp b hb A ha V m)
    f.choose r f.choose_spec x

private def stageTwist (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) :
    (stages A).obj V ⟶ (stages A).obj V ⋙ restrictAlg (qPow b) where
  app n := CommAlgCat.ofHom (R := Sh)
    (X := (((stages A).obj V).obj n : Type))
    (Y := ((restrictAlg (qPow b)).obj (((stages A).obj V).obj n) : Type))
    { toRingHom := (stageEquiv b hb A ha V n).toRingHom
      commutes' := fun z => (parameterOp b hb A ha V n).scalar z }
  naturality _ _ g := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (stageEquiv_simplex b hb A ha V g)

private theorem stageTwist_map (b : ℤ) (hb : b ≠ 0) {A B : SmoothZ}
    (ha : IsUnit (b : A.obj)) (hb' : IsUnit (b : B.obj))
    (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap f V W hw ≫ stageTwist b hb B hb' W =
      stageTwist b hb A ha V ≫ Functor.whiskerRight (stageMap f V W hw) (restrictAlg (qPow b)) := by
  apply NatTrans.ext
  funext n
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact stageEquiv_map b hb ha hb' f V W hw n x

private def twistCocone (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj)) :
    Cocone (stages A) where
  pt := common A ⋙ restrictAlg (qPow b)
  ι :=
    { app := fun V => stageTwist b hb A ha V ≫
        Functor.whiskerRight (colimit.ι (stages A) V) (restrictAlg (qPow b))
      naturality := by
        intro V W i
        erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc]
        have he : (stages A).map i ≫ stageTwist b hb A ha W =
            stageTwist b hb A ha V ≫ Functor.whiskerRight ((stages A).map i) (restrictAlg (qPow b)) :=
          stageTwist_map b hb ha ha (𝟙 A) V W (fun _ hx => leOfHom i hx)
        erw [he, Category.assoc, ← Functor.whiskerRight_comp, colimit.w] }

private def twist (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj)) :
    common A ⟶ common A ⋙ restrictAlg (qPow b) :=
  colimit.desc (stages A) (twistCocone b hb A ha)

private theorem twist_natural (b : ℤ) (hb : b ≠ 0) {A B : SmoothZ} (f : A ⟶ B)
    (ha : IsUnit (b : A.obj)) (hb' : IsUnit (b : B.obj)) :
    commonMap f ≫ twist b hb B hb' =
      twist b hb A ha ≫ Functor.whiskerRight (commonMap f) (restrictAlg (qPow b)) := by
  apply colimit.hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  erw [← Category.assoc, ι_commonMap f V W hw, Category.assoc, ← Category.assoc _ (twist _ _ A _)]
  dsimp only [twist]
  erw [colimit.ι_desc, colimit.ι_desc]
  dsimp only [twistCocone]
  erw [← Category.assoc, stageTwist_map b hb ha hb', Category.assoc, Category.assoc,
    ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, ι_commonMap f V W hw]
  rfl

private def twistHom (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) : (common A).obj n →+* (common A).obj n :=
  ((twist b hb A ha).app n).hom.toRingHom

private theorem twist_ι (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (V : generatingSets A.obj) (n : SimplexCategory) (x : ((stages A).obj V).obj n) :
    twistHom b hb A ha n ((colimit.ι (stages A) V).app n x) =
      (colimit.ι (stages A) V).app n (stageEquiv b hb A ha V n x) := by
  have he : colimit.ι (stages A) V ≫ twist b hb A ha = (twistCocone b hb A ha).ι.app V :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he n) x

-- Equal images of two representatives agree at a common larger stage,
-- where the inverse is already available.
private theorem twist_bijective (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) : Function.Bijective (twistHom b hb A ha n) := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj n
  let D := stages A ⋙ E
  let c : Cocone D := E.mapCocone (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  let f : c.pt →+* c.pt := twistHom b hb A ha n
  let s (V : generatingSets A.obj) : D.obj V ≃+* D.obj V := stageEquiv b hb A ha V n
  have ht (V) (x : D.obj V) : f (c.ι.app V x) = c.ι.app V (s V x) := twist_ι b hb A ha V n x
  have hd {V W : generatingSets A.obj} (i : V ⟶ W) (x : D.obj V) :
      s W (D.map i x) = D.map i (s V x) :=
    stageEquiv_map b hb ha ha (𝟙 A) V W (fun _ hx => leOfHom i hx) n x
  change Function.Bijective f
  constructor
  · intro x y hxy
    obtain ⟨V, u, rfl⟩ := Concrete.isColimit_exists_rep D hc x
    obtain ⟨W, v, rfl⟩ := Concrete.isColimit_exists_rep D hc y
    rw [ht, ht] at hxy
    obtain ⟨Z, i, j, he⟩ := Concrete.isColimit_exists_of_rep_eq D hc _ _ hxy
    exact Concrete.isColimit_rep_eq_of_exists D u v
      ⟨Z, i, j, (s Z).injective ((hd i u).trans (he.trans (hd j v).symm))⟩
  · intro y
    obtain ⟨V, u, rfl⟩ := Concrete.isColimit_exists_rep D hc y
    exact ⟨c.ι.app V ((s V).symm u),
      (ht _ _).trans (congrArg (c.ι.app V) ((s V).apply_symm_apply u))⟩

private theorem twist_mod_h (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    (n : SimplexCategory) (x : (common A).obj n) :
    twistHom b hb A ha n x - x ∈ Ideal.span {algebraMap Sh ((common A).obj n) (algebraMap S Sh h)} := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj n
  let D := stages A ⋙ E
  let c : Cocone D := E.mapCocone (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  obtain ⟨V, y, rfl⟩ := Concrete.isColimit_exists_rep D hc x
  let U := (stage A V).blocks n.len
  let t : D.obj V ≃+* D.obj V := stageEquiv b hb A ha V n
  have hs : algebraMap Sh (D.obj V) (algebraMap S Sh h) = U.polynomial (algebraMap S _ h) :=
    Parameter.scalar_poly U h
  have hd : algebraMap Sh (D.obj V) (algebraMap S Sh h) ∣ t y - y :=
    (congrArg (fun a : D.obj V => a ∣ t y - y) hs).mpr ((parameterOp b hb A ha V n).mod_h y)
  have he := map_dvd (c.ι.app V).hom hd
  rw [map_sub, AlgHom.commutes] at he
  apply Ideal.mem_span_singleton.mpr
  have ht : twistHom b hb A ha n (c.ι.app V y) = c.ι.app V (t y) := twist_ι b hb A ha V n y
  rw [ht]
  exact he

private def parameterAction (b : ℤ) (hb : b ≠ 0) : QPowerAction b := by
  let F : QPowerData b := ⟨fun A ha n =>
    RingEquiv.ofBijective (twistHom b hb A ha n) (twist_bijective b hb A ha n)⟩
  refine ⟨F, ?_⟩
  constructor
  · intro A ha n m g x
    exact ConcreteCategory.congr_hom ((twist b hb A ha).naturality g) x
  · intro A B f ha hb' n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (twist_natural b hb f ha hb') n) x
  · intro A ha n s
    exact ((twist b hb A ha).app n).hom.commutes s
  · exact twist_mod_h b hb

-- A section of the surjection onto the finite set of variable values
-- gives a substitution back to the original presentation over the completed base.
private theorem lift_units {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation d R) (A : SmoothZ) (φ : R ⧸ hIdeal(R) ≃+* A.obj)
    (n : SimplexCategory) (s : S) (hs : s ∈ Parameter.scalars A.obj) :
    IsUnit ((U.blocks n.len).polynomial (algebraMap S _ s)) := by
  obtain ⟨W, v, hv, hsurj, -, -⟩ := exists_liftStage U A φ
  choose w hw using hsurj
  let f := φ.trans (fiberEquiv A).symm
  have he (i) : f.symm.toRingHom (Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (w i))) := by
    have hval := hv (w i)
    rw [hw] at hval
    exact f.symm_apply_eq.mpr hval.symm
  let g := (substitution (stage A W) U f.symm.toRingHom w he).app n
  let t := algebraMap S Sh s
  have hu : IsUnit (algebraMap Sh ((finiteCech (stage A W)).obj n) t) :=
    (congrArg IsUnit (Parameter.scalar_poly ((stage A W).blocks n.len) s)).mpr
      (Parameter.stage_units A W n s hs)
  have h := hu.map g.hom
  rw [AlgHom.commutes] at h
  exact (congrArg IsUnit (Parameter.scalar_poly (U.blocks n.len) s)).mp h

/-- Paper: Proposition 9.1.2, pp. 23–24. The operation admits compatible
actions on the blocks of any finite presentation of a lift of A. -/
private theorem parameterAction_lift (b : ℤ) (hb : b ≠ 0) (A : SmoothZ) (ha : IsUnit (b : A.obj))
    {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation d R)
    (φ : R ⧸ hIdeal(R) ≃+* A.obj) (n : SimplexCategory) :
    ∃ u : Parameter.Operation (U.blocks n.len) (qPow b), ∀ x : (finiteCech U).obj n,
      (parameterAction b hb).s A ha n ((liftMap U A φ).app n x) =
        (liftMap U A φ).app n (u.s x) := by
  obtain ⟨u⟩ := parameter_operation b hb A ha (U.blocks n.len) (lift_units U A φ n)
  obtain ⟨W, v, hv, -, hl, -⟩ := exists_liftStage U A φ
  refine ⟨u, fun x => ?_⟩
  rw [hl]
  let g := substitution U (stage A W) _ v hv
  exact (twist_ι b hb A ha W n (g.app n x)).trans
    (congrArg ((colimit.ι (stages A) W).app n)
      (operation_substitution U (stage A W) _ v hv n u (parameterOp b hb A ha W n) x))

end ParameterAction

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. For each nonzero integer `b`
the substitution `q ↦ q^b` on the constant presentations induces the operation on
every smooth algebra in which `b` is invertible. -/
theorem exists_qPowerAction (b : ℤ) (_ : b ≠ 0) : Nonempty (QPowerAction b) := by
  exact ⟨parameterAction b (by assumption)⟩

section Point
open CategoryTheory.Limits

private theorem point_scalar (t : Site.Stage) (hm : t.m = 1) :
    t.projection (algebraMap Sh _ (algebraMap S Sh h)) = 0 := by
  let P := MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S
  let B := t.presentation.toAmbient.Bf t.presentation.J
  have he : algebraMap Sh ((finiteCech (stage t.A t.V)).obj t.a) (algebraMap S Sh h) =
      t.presentation.polynomial (algebraMap S P h) := Parameter.scalar_poly t.presentation h
  rw [he]
  refine (Parameter.proj_polynomial t.presentation (t.m, t.n) (algebraMap S P h)).trans ?_
  change Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m, t.n)) (parameter B) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, hm]
  apply Ideal.mem_sup_left
  change parameter B ∈ Ideal.span {parameter B} ^ (1 : ℕ)
  rw [pow_one]
  exact Ideal.mem_span_singleton_self _

-- A vanishing scalar would vanish at a finite stage. Its residue at the
-- augmentation of the first thickening is 2 in the integral point.
private theorem point_nonzero (A : SmoothZ) (e : A.obj ≃+* ℤ) :
    algebraMap Sh ((common A).obj ⦋0⦌) (algebraMap S Sh h + 2) ≠ 0 := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋0⦌
  let D := stages A ⋙ E
  let c : Cocone D := E.mapCocone (colimit.cocone (stages A))
  let hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generatingSets A.obj)
  let s := algebraMap S Sh h + 2
  intro hs
  have he : c.ι.app V (algebraMap Sh (D.obj V) s) = c.ι.app V 0 :=
    ((c.ι.app V).hom.commutes s).trans (hs.trans (map_zero (c.ι.app V).hom).symm)
  obtain ⟨W, f, g, hw⟩ := Concrete.isColimit_exists_of_rep_eq D hc _ _ he
  have hh : algebraMap Sh (D.obj W) s = 0 :=
    ((D.map f).hom.commutes s).symm.trans (hw.trans (map_zero (D.map g).hom))
  let t : Site.Stage := ⟨A, W, ⦋0⦌, 1, 1⟩
  have hz : t.projection (algebraMap Sh _ s) = t.projection 0 := congrArg t.projection hh
  simp only [s, map_add, map_ofNat, point_scalar t rfl, zero_add, map_zero] at hz
  have h2 : (2 : ℤ) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (e.toRingHom.comp t.augmentation) hz
  omega

end Point

/-- Paper: Proposition 9.1.2, p. 23. Non-vacuity witness: `b = -1` is invertible
in every ring, and on the integral point the operation moves `q` in degree zero. -/
theorem qPowerAction_witness (F : QPowerAction (-1)) :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* ℤ) (hb : IsUnit ((-1 : ℤ) : A.obj)),
      let q := algebraMap Sh ((common A).obj ⦋0⦌) (algebraMap S Sh Polynomial.X)
      F.s A hb ⦋0⦌ q ≠ q := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, (inferInstance : Algebra.Smooth ℤ ℤ)⟩
  have hb : IsUnit ((-1 : ℤ) : A.obj) := by
    exact isUnit_one.neg
  refine ⟨A, RingEquiv.refl _, hb, ?_⟩
  let i := algebraMap Sh ((common A).obj ⦋0⦌)
  let q := algebraMap S Sh Polynomial.X
  intro _ hfix
  obtain ⟨u, hu⟩ := qPow_X (-1)
  have hq : q * qPow (-1) q = 1 := by
    rw [show qPow (-1) q = _ from hu, zpow_neg_one]
    exact Units.mul_inv u.unit
  have hsq : i q * i q = 1 := by
    have he : i (qPow (-1) q) = i q := (F.laws.semilinear A hb ⦋0⦌ q).symm.trans hfix
    exact (congrArg (i q * ·) he.symm).trans
      ((map_mul i _ _).symm.trans ((congrArg i hq).trans (map_one i)))
  apply point_nonzero A (RingEquiv.refl _)
  apply common_h_regular A 0
  dsimp only
  rw [smul_zero, Algebra.smul_def]
  have hh : algebraMap S Sh h = q - 1 := by
    exact (map_sub (algebraMap S Sh) Polynomial.X 1).trans (by rw [map_one])
  rw [hh, map_add, map_sub, map_one, map_ofNat]
  dsimp only [i] at hsq
  linear_combination hsq

section ConstantActionAux

private theorem ca_tensor_ext {A T : Type*} [CommRing A] [CommRing T] (g₁ g₂ : S ⊗[ℤ] A →+* T)
    (hX : g₁ (Polynomial.X ⊗ₜ 1) = g₂ (Polynomial.X ⊗ₜ 1))
    (hA : ∀ a : A, g₁ (1 ⊗ₜ a) = g₂ (1 ⊗ₜ a)) : g₁ = g₂ := by
  have hS : g₁.comp Algebra.TensorProduct.includeLeftRingHom =
      g₂.comp Algebra.TensorProduct.includeLeftRingHom :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) hX
  refine RingHom.ext fun r => ?_
  induction r using TensorProduct.inductionOn with
  | tmul p a =>
    have hp : (p ⊗ₜ[ℤ] a : S ⊗[ℤ] A) = (p ⊗ₜ 1) * (1 ⊗ₜ a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hp, map_mul, map_mul, hA]
    exact congrArg (· * g₂ (1 ⊗ₜ a)) (RingHom.congr_fun hS p)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem ca_zpow {T : Type*} [CommRing T] (c : T) (u : Tˣ) (hq1 : (u : T) = c + 1) (b : ℤ) :
    ∃ v k : T, ((u ^ b : Tˣ) : T) - 1 = c * v ∧ v - (b : T) = c * k := by
  induction b using Int.induction_on with
  | zero =>
    exact ⟨0, 0, by rw [zpow_zero, Units.val_one, sub_self, mul_zero],
      by rw [Int.cast_zero, sub_zero, mul_zero]⟩
  | succ i ih =>
    obtain ⟨v, k, hv, hk⟩ := ih
    refine ⟨v * u + 1, k * u + i, ?_, ?_⟩
    · rw [zpow_add_one, Units.val_mul]
      linear_combination (u : T) * hv + hq1
    · push_cast at hk ⊢
      linear_combination (u : T) * hk + (i : T) * hq1
  | pred i ih =>
    obtain ⟨v, k, hv, hk⟩ := ih
    have hr : (u : T) * ((u⁻¹ : Tˣ) : T) = 1 := Units.mul_inv u
    refine ⟨(v - 1) * ((u⁻¹ : Tˣ) : T), k * ((u⁻¹ : Tˣ) : T) + (i + 1) * ((u⁻¹ : Tˣ) : T), ?_, ?_⟩
    · rw [zpow_sub_one, Units.val_mul]
      linear_combination ((u⁻¹ : Tˣ) : T) * hv - ((u⁻¹ : Tˣ) : T) * hq1 + hr
    · push_cast at hk ⊢
      linear_combination ((u⁻¹ : Tˣ) : T) * hk - ((i : T) + 1) * hr +
        ((i : T) + 1) * ((u⁻¹ : Tˣ) : T) * hq1

private theorem ca_complete {R : Type} [CommRing R] [Algebra S R] :
    IsAdicComplete (Ideal.span {algebraMap S hat(R) h}) hat(R) := by
  have hI : Ideal.span {algebraMap S hat(R) h} = (hIdeal(R)).map (algebraMap R hat(R)) := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  rw [hI, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem ca_ker {R : Type} [CommRing R] [Algebra S R] :
    RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(R))).toRingHom =
      Ideal.span {algebraMap S hat(R) h} := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map (hIdeal(R)) (Submodule.fg_span_singleton _), Ideal.map_span,
    Set.image_singleton, ← IsScalarTower.algebraMap_apply S R hat(R) h]

private theorem ca_extend {R : Type} [CommRing R] [Algebra S R] (f : R →+* hat(R)) (v w : hat(R))
    (hvw : v * w = 1) (hfh : f (algebraMap S R h) = algebraMap S hat(R) h * v)
    (hfι : ∀ r, f r - algebraMap R hat(R) r ∈ Ideal.span {algebraMap S hat(R) h}) :
    ∃ F : hat(R) →+* hat(R), (∀ r, F (algebraMap R hat(R) r) = f r) ∧ Function.Bijective F ∧
      (∀ y, F y - y ∈ Ideal.span {algebraMap S hat(R) h}) ∧
      ∀ s' : hat(R) →+* hat(R), (∀ r, s' (algebraMap R hat(R) r) = f r) → s' = F := by
  have hcomp := ca_complete (R := R)
  have hof : ∀ x : R, algebraMap R hat(R) x = AdicCompletion.of (hIdeal(R)) R x := fun x => by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hcι : algebraMap S hat(R) h = algebraMap R hat(R) (algebraMap S R h) :=
    IsScalarTower.algebraMap_apply S R hat(R) h
  have hfI : (hIdeal(R)).map f.toIntAlgHom ≤ Ideal.span {algebraMap S hat(R) h} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
    exact ⟨v, hfh⟩
  obtain ⟨F, hF⟩ := AdicCompletion.exists_algHom_of_isAdicComplete (hIdeal(R))
    (Ideal.span {algebraMap S hat(R) h}) f.toIntAlgHom hfI
  have hF' : ∀ r, F (algebraMap R hat(R) r) = f r := fun r => by rw [hof]; exact hF r
  have hFc : F (algebraMap S hat(R) h) = algebraMap S hat(R) h * v := by
    rw [hcι, hF', hfh, ← hcι]
  have hker := ca_ker (R := R)
  have hK : ∀ y, F y - y ∈ Ideal.span {algebraMap S hat(R) h} := by
    intro y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (hIdeal(R)) y)
    have hy : y - algebraMap R hat(R) r ∈ Ideal.span {algebraMap S hat(R) h} := by
      rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hr.symm.trans ((AdicCompletion.evalOneₐ (hIdeal(R))).commutes r).symm
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : F y - f r = F d * (algebraMap S hat(R) h * v) := by
      rw [← hF', ← map_sub, ← hd, map_mul, hFc]
    have hFy : F y - y = algebraMap S hat(R) h * (F d * v - d) + (f r - algebraMap R hat(R) r) := by
      linear_combination h1 + hd
    rw [hFy]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (hfι r)
  refine ⟨F, hF', ca_bijective _ (F : hat(R) →+* hat(R)) v w hvw hFc hK, hK, ?_⟩
  intro s' hs'
  have hext := AdicCompletion.algHom_ext_of_isHausdorff (hIdeal(R)) (Submodule.fg_span_singleton _)
    (Ideal.span {algebraMap S hat(R) h}) s'.toIntAlgHom F
    (fun x => by rw [← hof]; exact (hs' x).trans (hF' x).symm)
    (fun x hx => by
      rw [← hof]
      have hx' : f x ∈ Ideal.span {algebraMap S hat(R) h} := hfI (Ideal.mem_map_of_mem _ hx)
      rw [← hs' x] at hx'
      exact hx')
  exact RingHom.ext fun y => AlgHom.congr_fun hext y

private theorem ca_exists (A : Type) [CommRing A] (b : ℤ) (hb : IsUnit (b : A)) :
    ∃ s : hat(S ⊗[ℤ] A) ≃+* hat(S ⊗[ℤ] A),
      ((∀ a : A, s (algebraMap (S ⊗[ℤ] A) _ (1 ⊗ₜ a)) = algebraMap (S ⊗[ℤ] A) _ (1 ⊗ₜ a)) ∧
        ∃ hq : IsUnit (algebraMap S hat(S ⊗[ℤ] A) Polynomial.X),
          s (algebraMap S hat(S ⊗[ℤ] A) Polynomial.X) = ((hq.unit ^ b : hat(S ⊗[ℤ] A)ˣ) : _)) ∧
      (∀ y, s y - y ∈ Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h}) ∧
      ∀ s' : hat(S ⊗[ℤ] A) ≃+* hat(S ⊗[ℤ] A),
        ((∀ a : A, s' (algebraMap (S ⊗[ℤ] A) _ (1 ⊗ₜ a)) = algebraMap (S ⊗[ℤ] A) _ (1 ⊗ₜ a)) ∧
          ∃ hq : IsUnit (algebraMap S hat(S ⊗[ℤ] A) Polynomial.X),
            s' (algebraMap S hat(S ⊗[ℤ] A) Polynomial.X) =
              ((hq.unit ^ b : hat(S ⊗[ℤ] A)ˣ) : _)) → s' = s := by
  have hcomp := ca_complete (R := S ⊗[ℤ] A)
  have hh : (h : S) = Polynomial.X - 1 := rfl
  have hq1 : algebraMap S hat(S ⊗[ℤ] A) Polynomial.X = algebraMap S hat(S ⊗[ℤ] A) h + 1 :=
    (congrArg (algebraMap S hat(S ⊗[ℤ] A)) (by rw [hh, sub_add_cancel] : Polynomial.X = h + 1)).trans
      (by rw [map_add, map_one])
  have hjac := IsAdicComplete.le_jacobson (Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h})
  have hcj := hjac (Ideal.mem_span_singleton_self _)
  have hq : IsUnit (algebraMap S hat(S ⊗[ℤ] A) Polynomial.X) := by
    rw [hq1]
    have := Ring.mem_jacobson_iff.mp hcj 1
    rwa [mul_one] at this
  obtain ⟨v, k, hv, hk⟩ := ca_zpow (algebraMap S hat(S ⊗[ℤ] A) h) hq.unit
    (hq.unit_spec.trans hq1) b
  let jA : A →+* hat(S ⊗[ℤ] A) := (algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A)).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] S ⊗[ℤ] A).toRingHom
  have hbT : IsUnit ((b : ℤ) : hat(S ⊗[ℤ] A)) := by
    have := hb.map jA
    rwa [map_intCast] at this
  obtain ⟨b', hb'⟩ := hbT.exists_right_inv
  have h1 := Ring.mem_jacobson_iff.mp hcj (k * b')
  have hvu : IsUnit v := by
    have : v = (b : hat(S ⊗[ℤ] A)) * (algebraMap S hat(S ⊗[ℤ] A) h * (k * b') + 1) := by
      linear_combination hk - algebraMap S hat(S ⊗[ℤ] A) h * k * hb'
    rw [this]; exact hbT.mul h1
  obtain ⟨w, hw⟩ := hvu.exists_right_inv
  let f : S ⊗[ℤ] A →ₐ[ℤ] hat(S ⊗[ℤ] A) := Algebra.TensorProduct.lift
    (Polynomial.aeval ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A))) jA.toIntAlgHom
    (fun _ _ => Commute.all _ _)
  have hfX : f (Polynomial.X ⊗ₜ 1) = ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A)) := by
    rw [Algebra.TensorProduct.lift_tmul, Polynomial.aeval_X, map_one, mul_one]
  have hfA : ∀ a : A, f (1 ⊗ₜ a) = algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A) (1 ⊗ₜ a) := fun a => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hSR : ∀ p : S, algebraMap S hat(S ⊗[ℤ] A) p =
      algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A) (p ⊗ₜ 1) := fun p => by
    rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] A) hat(S ⊗[ℤ] A)]; rfl
  have hfh : f (algebraMap S (S ⊗[ℤ] A) h) = algebraMap S hat(S ⊗[ℤ] A) h * v := by
    have e1 : Polynomial.aeval ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A)) h =
        ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A)) - 1 :=
      (congrArg (Polynomial.aeval ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A))) hh).trans
        (by rw [map_sub, Polynomial.aeval_X, map_one])
    have e2 : f (h ⊗ₜ 1) = Polynomial.aeval ((hq.unit ^ b : (hat(S ⊗[ℤ] A))ˣ) : hat(S ⊗[ℤ] A)) h *
        jA.toIntAlgHom 1 := Algebra.TensorProduct.lift_tmul _ _ _ h 1
    exact (e2.trans (by rw [e1, map_one, mul_one])).trans hv
  have hmem : f (Polynomial.X ⊗ₜ 1) - algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A) (Polynomial.X ⊗ₜ 1) ∈
      Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h} := by
    rw [hfX, ← hSR]
    exact Ideal.mem_span_singleton'.mpr ⟨v - 1, by linear_combination -hv + hq1⟩
  have key := ca_tensor_ext
    ((Ideal.Quotient.mk (Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h})).comp
      (f : S ⊗[ℤ] A →+* hat(S ⊗[ℤ] A)))
    ((Ideal.Quotient.mk (Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h})).comp
      (algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A)))
    (Ideal.Quotient.eq.mpr hmem) (fun a => congrArg _ (hfA a))
  have hfι : ∀ r, f r - algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A) r ∈
      Ideal.span {algebraMap S hat(S ⊗[ℤ] A) h} :=
    fun r => Ideal.Quotient.eq.mp (RingHom.congr_fun key r)
  obtain ⟨F, hF, hbij, hK, huniq⟩ := ca_extend (f : S ⊗[ℤ] A →+* hat(S ⊗[ℤ] A)) v w hw hfh hfι
  refine ⟨RingEquiv.ofBijective F hbij, ⟨fun a => (hF _).trans (hfA a), hq, ?_⟩, hK, ?_⟩
  · exact (congrArg F (hSR Polynomial.X)).trans ((hF _).trans hfX)
  · rintro s' ⟨hs'A, hq', hs'q⟩
    have hX' : ((s' : hat(S ⊗[ℤ] A) →+* hat(S ⊗[ℤ] A)).comp
        (algebraMap (S ⊗[ℤ] A) hat(S ⊗[ℤ] A))) (Polynomial.X ⊗ₜ 1) = f (Polynomial.X ⊗ₜ 1) := by
      rw [RingHom.comp_apply, ← hSR, hfX]
      exact hs'q
    have hs' : (s' : hat(S ⊗[ℤ] A) →+* hat(S ⊗[ℤ] A)) = F :=
      huniq _ (fun r => RingHom.congr_fun (ca_tensor_ext _ (f : S ⊗[ℤ] A →+* hat(S ⊗[ℤ] A)) hX'
        (fun a => (hs'A a).trans (hfA a).symm)) r)
    exact RingEquiv.ext fun y => RingHom.congr_fun hs' y

private theorem ca_etale_ext {B A T : Type*} [CommRing B] [CommRing A] [CommRing T]
    (g : B →+* A) (hg : g.Etale) (J : Ideal T) [IsHausdorff J T]
    (ψ₁ ψ₂ : A →+* T) (hB : ψ₁.comp g = ψ₂.comp g) (hJ : ∀ x, ψ₁ x - ψ₂ x ∈ J) : ψ₁ = ψ₂ := by
  let : Algebra B A := g.toAlgebra
  have : Algebra.Etale B A := hg
  refine RingHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff J T) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  let : Algebra B (T ⧸ J ^ n) := ((Ideal.Quotient.mk (J ^ n)).comp (ψ₁.comp g)).toAlgebra
  let g₁ : A →ₐ[B] T ⧸ J ^ n :=
    { (Ideal.Quotient.mk (J ^ n)).comp ψ₁ with commutes' := fun r => rfl }
  let g₂ : A →ₐ[B] T ⧸ J ^ n :=
    { (Ideal.Quotient.mk (J ^ n)).comp ψ₂ with
      commutes' := fun r => congrArg (Ideal.Quotient.mk (J ^ n)) (RingHom.congr_fun hB r).symm }
  have hnil : IsNilpotent (J.map (Ideal.Quotient.mk (J ^ n))) :=
    ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  have hg12 : g₁ = g₂ := Algebra.FormallyUnramified.ext (J.map (Ideal.Quotient.mk (J ^ n))) hnil
    (fun y => Ideal.Quotient.eq.mpr (by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ n)) (hJ y)
      rw [map_sub] at this
      exact this))
  exact Ideal.Quotient.eq.mp (AlgHom.congr_fun hg12 x)

private theorem ca_shift {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (E : EtaleFrame d R)
    (s : hat(R) →+* hat(R)) (b : ℤ) (hq : IsUnit (algebraMap S hat(R) Polynomial.X))
    (hsq : s (algebraMap S hat(R) Polynomial.X) = ((hq.unit ^ b : (hat(R))ˣ) : hat(R)))
    (hst : ∀ j, s (E.t j) = E.t j)
    (hsJ : ∀ y, s y - y ∈ Ideal.span {algebraMap S hat(R) h})
    (i : Fin d) (x : hat(R)) :
    (⇑(E.shift i))^[(-b).toNat] (s (E.shift i x)) = (⇑(E.shift i))^[b.toNat] (s x) := by
  have hcomp := ca_complete (R := R)
  have hγJ : ∀ y, E.shift i y - y ∈ Ideal.span {algebraMap S hat(R) h} := fun y => by
    rw [← ca_ker, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact E.shift_mod_h i y
  have hiterJ : ∀ (n : ℕ) y,
      (⇑(E.shift i))^[n] y - y ∈ Ideal.span {algebraMap S hat(R) h} := by
    intro n
    induction n with
    | zero => intro y; rw [Function.iterate_zero, id, sub_self]; exact zero_mem _
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply']
      have := add_mem (hγJ ((⇑(E.shift i))^[n] y)) (ih y)
      rw [sub_add_sub_cancel] at this
      exact this
  have hfixS : ∀ p : S, E.shift i (algebraMap S hat(R) p) = algebraMap S hat(R) p :=
    (E.shift i).commutes
  have hu : E.shift i ((hq.unit ^ b : (hat(R))ˣ) : hat(R)) =
      ((hq.unit ^ b : (hat(R))ˣ) : hat(R)) := by
    have h1 : Units.map (E.shift i : hat(R) →* hat(R)) hq.unit = hq.unit :=
      Units.ext (hfixS Polynomial.X)
    have h2 := congrArg (fun u : (hat(R))ˣ => (u : hat(R)))
      (map_zpow (Units.map (E.shift i : hat(R) →* hat(R))) hq.unit b)
    rw [h1] at h2
    exact h2
  have hiterfix : ∀ (n : ℕ) (y : hat(R)), E.shift i y = y → (⇑(E.shift i))^[n] y = y :=
    fun n y hy => Function.iterate_fixed hy n
  have hitert : ∀ n : ℕ, (⇑(E.shift i))^[n] (E.t i) =
      algebraMap S hat(R) Polynomial.X ^ n * E.t i := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero, id, pow_zero, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hfixS, E.shift_t, ite_eq_left rfl]
      ring
  let γ : hat(R) →+* hat(R) := (E.shift i : hat(R) →+* hat(R))
  have hiter_mul : ∀ (n : ℕ) (a c : hat(R)), (⇑(E.shift i))^[n] (a * c) =
      (⇑(E.shift i))^[n] a * (⇑(E.shift i))^[n] c := fun n a c => by
    have := map_mul (γ ^ n) a c
    simpa only [RingHom.coe_pow, γ, RingHom.coe_coe] using this
  let φ₁ : hat(R) →+* hat(R) := ((γ ^ (-b).toNat).comp s).comp γ
  let φ₂ : hat(R) →+* hat(R) := (γ ^ b.toNat).comp s
  have hφ₁ : ∀ y, φ₁ y = (⇑(E.shift i))^[(-b).toNat] (s (E.shift i y)) := fun y => by
    simp only [φ₁, γ, RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe]
  have hφ₂ : ∀ y, φ₂ y = (⇑(E.shift i))^[b.toNat] (s y) := fun y => by
    simp only [φ₂, γ, RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe]
  have hφ₁q : φ₁ (algebraMap S hat(R) Polynomial.X) = ((hq.unit ^ b : (hat(R))ˣ) : hat(R)) := by
    rw [hφ₁, hfixS, hsq]; exact hiterfix _ _ hu
  have hφ₂q : φ₂ (algebraMap S hat(R) Polynomial.X) = ((hq.unit ^ b : (hat(R))ˣ) : hat(R)) := by
    rw [hφ₂, hsq]; exact hiterfix _ _ hu
  have hS : ∀ p : S, φ₁ (algebraMap S hat(R) p) = φ₂ (algebraMap S hat(R) p) := fun p =>
    RingHom.congr_fun (Polynomial.ringHom_ext' (f := φ₁.comp (algebraMap S hat(R)))
      (g := φ₂.comp (algebraMap S hat(R))) (Subsingleton.elim _ _) (hφ₁q.trans hφ₂q.symm)) p
  have hpow : ((hq.unit ^ b : (hat(R))ˣ) : hat(R)) * algebraMap S hat(R) Polynomial.X ^ (-b).toNat =
      algebraMap S hat(R) Polynomial.X ^ b.toNat := by
    have e : hq.unit ^ b * hq.unit ^ (-b).toNat = hq.unit ^ b.toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 1
      omega
    have := congrArg (fun u : (hat(R))ˣ => (u : hat(R))) e
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hq.unit_spec] using this
  have hX : ∀ j, φ₁ (E.t j) = φ₂ (E.t j) := by
    intro j
    rw [hφ₁, hφ₂, hst, E.shift_t]
    by_cases hj : j = i
    · rw [hj, ite_eq_left rfl, map_mul, hsq, hst, hiter_mul, hiterfix _ _ hu, hitert, hitert,
        ← mul_assoc, hpow]
    · have hfix : E.shift i (E.t j) = E.t j := by rw [E.shift_t, ite_eq_right hj]
      rw [ite_eq_right hj, hst, hiterfix _ _ hfix, hiterfix _ _ hfix]
  have hB : (φ₁.comp (algebraMap R hat(R))).comp E.g.toRingHom =
      (φ₂.comp (algebraMap R hat(R))).comp E.g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      have e : algebraMap R hat(R) (E.g (MvPolynomial.C p)) = algebraMap S hat(R) p := by
        rw [← MvPolynomial.algebraMap_eq, E.g.commutes, ← IsScalarTower.algebraMap_apply]
      exact (congrArg φ₁ e).trans ((hS p).trans (congrArg φ₂ e).symm)
    · intro j
      exact hX j
  have hφ₁J : ∀ y, φ₁ y - y ∈ Ideal.span {algebraMap S hat(R) h} := fun y => by
    rw [hφ₁]
    have := add_mem (add_mem (hiterJ (-b).toNat (s (E.shift i y))) (hsJ (E.shift i y))) (hγJ y)
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at this
    exact this
  have hφ₂J : ∀ y, φ₂ y - y ∈ Ideal.span {algebraMap S hat(R) h} := fun y => by
    rw [hφ₂]
    have := add_mem (hiterJ b.toNat (s y)) (hsJ y)
    rw [sub_add_sub_cancel] at this
    exact this
  have hψ := ca_etale_ext E.g.toRingHom E.etale (Ideal.span {algebraMap S hat(R) h})
    (φ₁.comp (algebraMap R hat(R))) (φ₂.comp (algebraMap R hat(R))) hB (fun r => by
      have := sub_mem (hφ₁J (algebraMap R hat(R) r)) (hφ₂J (algebraMap R hat(R) r))
      rw [sub_sub_sub_cancel_right] at this
      exact this)
  have hof : ∀ x : R, algebraMap R hat(R) x = AdicCompletion.of (hIdeal(R)) R x := fun x => by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hext := AdicCompletion.algHom_ext_of_isHausdorff (hIdeal(R)) (Submodule.fg_span_singleton _)
    (Ideal.span {algebraMap S hat(R) h}) φ₁.toIntAlgHom φ₂.toIntAlgHom
    (fun r => by rw [← hof]; exact RingHom.congr_fun hψ r)
    (fun r hr => by
      rw [← hof]
      have hιr : algebraMap R hat(R) r ∈ Ideal.span {algebraMap S hat(R) h} := by
        have := Ideal.mem_map_of_mem (algebraMap R hat(R)) hr
        rw [Ideal.map_span, Set.image_singleton,
          ← IsScalarTower.algebraMap_apply S R hat(R) h] at this
        exact this
      have := add_mem (hφ₁J (algebraMap R hat(R) r)) hιr
      rw [sub_add_cancel] at this
      exact this)
  have hx := AlgHom.congr_fun hext x
  rw [← hφ₁, ← hφ₂]
  exact hx

end ConstantActionAux

/-- Paper: Proposition 9.1.2, p. 23. In degree zero on the constant lift
`S ⊗ A`, the operation is the identity on `A` and sends `q` to `q^b`, negative
powers being taken in the h-adic completion. Such a ring automorphism of the
completed constant lift exists and is unique when `b` is invertible in `A`. -/
theorem exists_constantAction (A : SmoothZ) (b : ℤ) (_ : IsUnit (b : A.obj)) :
    ∃! s : hat(S ⊗[ℤ] A.obj) ≃+* hat(S ⊗[ℤ] A.obj),
      (∀ a : A.obj, s (algebraMap (S ⊗[ℤ] A.obj) _ (1 ⊗ₜ a)) = algebraMap (S ⊗[ℤ] A.obj) _ (1 ⊗ₜ a)) ∧
      ∃ hq : IsUnit (algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X),
        s (algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X) = ((hq.unit ^ b : hat(S ⊗[ℤ] A.obj)ˣ) : _) := by
  obtain ⟨s, hs, -, hu⟩ := ca_exists A.obj b ‹_›
  exact ⟨s, hs, hu⟩

/-- Paper: Proposition 9.1.2, p. 23. The degree-zero operation `s_b` on the
completed constant lift. -/
def constantAction (A : SmoothZ) (b : ℤ) (hb : IsUnit (b : A.obj)) :
    hat(S ⊗[ℤ] A.obj) ≃+* hat(S ⊗[ℤ] A.obj) :=
  (exists_constantAction A b hb).exists.choose

/-- Paper: Proposition 9.1.2, p. 23. The degree-zero operation fixes `A` and
sends `q` to `q^b`. -/
theorem constantAction_spec (A : SmoothZ) (b : ℤ) (hb : IsUnit (b : A.obj)) :
    (∀ a : A.obj, constantAction A b hb (algebraMap (S ⊗[ℤ] A.obj) _ (1 ⊗ₜ a)) =
      algebraMap (S ⊗[ℤ] A.obj) _ (1 ⊗ₜ a)) ∧
    ∃ hq : IsUnit (algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X),
      constantAction A b hb (algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X) =
        ((hq.unit ^ b : hat(S ⊗[ℤ] A.obj)ˣ) : _) :=
  (exists_constantAction A b hb).exists.choose_spec

section ConstantActionModH

private theorem ca_constantAction_mod (A : SmoothZ) (b : ℤ) (hb : IsUnit (b : A.obj))
    (y : hat(S ⊗[ℤ] A.obj)) :
    constantAction A b hb y - y ∈ Ideal.span {algebraMap S hat(S ⊗[ℤ] A.obj) h} := by
  obtain ⟨s, -, hK, huniq⟩ := ca_exists A.obj b hb
  rw [huniq _ (constantAction_spec A b hb)]
  exact hK y

end ConstantActionModH

/-- Paper: proof of Proposition 9.1.2, p. 24. In constant étale parameters the
degree-zero operation converts the individual dilation `γᵢ` into `γᵢ^b`:
`s_b γᵢ = γᵢ^b s_b`, written with nonnegative iterates so that it also covers
`b < 0`. Dividing by `(q^b - 1) xᵢ` gives `∂_{q^b,i} = Lᵢ ∂_{q,i}` with
`Lᵢ = [b]_{qγᵢ}/[b]_q`. -/
theorem constantAction_shift (A : SmoothZ) (b : ℤ) (hb : IsUnit (b : A.obj)) {d : ℕ}
    (E : EtaleFrame d (S ⊗[ℤ] A.obj)) (_ : ∀ i, ∃ a : A.obj, E.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (i : Fin d) (x : hat(S ⊗[ℤ] A.obj)) :
    (⇑(E.shift i))^[(-b).toNat] (constantAction A b hb (E.shift i x)) =
      (⇑(E.shift i))^[b.toNat] (constantAction A b hb x) := by
  rename_i hconst
  obtain ⟨hA, hq, hsq⟩ := constantAction_spec A b hb
  refine ca_shift E (constantAction A b hb : hat(S ⊗[ℤ] A.obj) →+* hat(S ⊗[ℤ] A.obj)) b hq hsq
    (fun j => ?_) (ca_constantAction_mod A b hb) i x
  obtain ⟨a, ha⟩ := hconst j
  have ht : E.t j = algebraMap (S ⊗[ℤ] A.obj) hat(S ⊗[ℤ] A.obj) (1 ⊗ₜ a) := congrArg _ ha
  rw [ht]
  exact hA a

section ConstantActionLine

private theorem ca_line_bijective :
    Function.Bijective (MvPolynomial.aeval
      (fun _ : Fin 1 => (1 : S) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ)) :
      MvPolynomial (Fin 1) S →ₐ[S] S ⊗[ℤ] Polynomial ℤ) := by
  let g : MvPolynomial (Fin 1) S →ₐ[S] S ⊗[ℤ] Polynomial ℤ :=
    MvPolynomial.aeval (fun _ : Fin 1 => (1 : S) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ))
  let k : S ⊗[ℤ] Polynomial ℤ →ₐ[S] MvPolynomial (Fin 1) S :=
    Algebra.TensorProduct.lift (Algebra.ofId S (MvPolynomial (Fin 1) S))
      (Polynomial.aeval (MvPolynomial.X 0)) (fun _ _ => Commute.all _ _)
  have hkX : k (1 ⊗ₜ Polynomial.X) = MvPolynomial.X 0 := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, Polynomial.aeval_X]
  have hk1 : k (Polynomial.X ⊗ₜ 1) =
      algebraMap S (MvPolynomial (Fin 1) S) Polynomial.X := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hkg : k.comp g = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro j
    exact ((congrArg k (MvPolynomial.aeval_X _ j)).trans hkX).trans
      (congrArg MvPolynomial.X (Subsingleton.elim 0 j))
  have hA' : ((g.comp k : S ⊗[ℤ] Polynomial ℤ →ₐ[S] S ⊗[ℤ] Polynomial ℤ) :
        S ⊗[ℤ] Polynomial ℤ →+* S ⊗[ℤ] Polynomial ℤ).comp
        (Algebra.TensorProduct.includeRight : Polynomial ℤ →ₐ[ℤ] S ⊗[ℤ] Polynomial ℤ).toRingHom =
      (Algebra.TensorProduct.includeRight : Polynomial ℤ →ₐ[ℤ] S ⊗[ℤ] Polynomial ℤ).toRingHom :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      ((congrArg g hkX).trans (MvPolynomial.aeval_X _ 0))
  have hgk := ca_tensor_ext
    ((g.comp k : S ⊗[ℤ] Polynomial ℤ →ₐ[S] S ⊗[ℤ] Polynomial ℤ) :
      S ⊗[ℤ] Polynomial ℤ →+* S ⊗[ℤ] Polynomial ℤ) (RingHom.id _)
    ((congrArg g hk1).trans (g.commutes Polynomial.X)) (fun a => RingHom.congr_fun hA' a)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨k, AlgHom.congr_fun hkg, fun r => RingHom.congr_fun hgk r⟩

private theorem ca_line_q_ne :
    algebraMap S hat(S ⊗[ℤ] Polynomial ℤ) Polynomial.X *
      algebraMap S hat(S ⊗[ℤ] Polynomial ℤ) Polynomial.X ≠ 1 := by
  intro hqq
  let ρ : S ⊗[ℤ] Polynomial ℤ →ₐ[S] S :=
    Algebra.TensorProduct.lift (AlgHom.id S S) (Polynomial.aeval (0 : S))
      (fun _ _ => Commute.all _ _)
  have hle : hIdeal(S ⊗[ℤ] Polynomial ℤ) ^ 2 ≤ (Ideal.span {(h : S) ^ 2}).comap ρ.toRingHom := by
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_comap, map_pow]
    have hρ : ρ.toRingHom (algebraMap S (S ⊗[ℤ] Polynomial ℤ) h) = h := ρ.commutes h
    rw [hρ]
    exact Ideal.mem_span_singleton_self _
  let θ : hat(S ⊗[ℤ] Polynomial ℤ) →+* S ⧸ Ideal.span {(h : S) ^ 2} :=
    (Ideal.quotientMap (Ideal.span {(h : S) ^ 2}) ρ.toRingHom hle).comp
      (AdicCompletion.evalₐ (hIdeal(S ⊗[ℤ] Polynomial ℤ)) 2).toRingHom
  have e1 : algebraMap S hat(S ⊗[ℤ] Polynomial ℤ) Polynomial.X =
      algebraMap (S ⊗[ℤ] Polynomial ℤ) hat(S ⊗[ℤ] Polynomial ℤ)
        (algebraMap S (S ⊗[ℤ] Polynomial ℤ) Polynomial.X) :=
    IsScalarTower.algebraMap_apply S (S ⊗[ℤ] Polynomial ℤ) hat(S ⊗[ℤ] Polynomial ℤ) Polynomial.X
  have e2 : AdicCompletion.evalₐ (hIdeal(S ⊗[ℤ] Polynomial ℤ)) 2
      (algebraMap (S ⊗[ℤ] Polynomial ℤ) hat(S ⊗[ℤ] Polynomial ℤ)
        (algebraMap S (S ⊗[ℤ] Polynomial ℤ) Polynomial.X)) =
      Ideal.Quotient.mk _ (algebraMap S (S ⊗[ℤ] Polynomial ℤ) Polynomial.X) :=
    (AdicCompletion.evalₐ (hIdeal(S ⊗[ℤ] Polynomial ℤ)) 2).commutes _
  have hθ : θ (algebraMap S hat(S ⊗[ℤ] Polynomial ℤ) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {(h : S) ^ 2}) Polynomial.X :=
    (congrArg (Ideal.quotientMap (Ideal.span {(h : S) ^ 2}) ρ.toRingHom hle)
      ((congrArg (AdicCompletion.evalₐ (hIdeal(S ⊗[ℤ] Polynomial ℤ)) 2) e1).trans e2)).trans
      (Ideal.quotientMap_mk.trans (congrArg (Ideal.Quotient.mk _) (ρ.commutes Polynomial.X)))
  have hmk := congrArg θ hqq
  rw [map_mul, hθ, map_one, ← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(h : S) ^ 2})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmk
  obtain ⟨k, hk⟩ := hmk
  have hh : (h : S) = Polynomial.X - 1 := rfl
  rw [hh] at hk
  have hne : (Polynomial.X - 1 : S) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have h1 : (Polynomial.X - 1 : S) * (Polynomial.X + 1) =
      (Polynomial.X - 1) * ((Polynomial.X - 1) * k) := by linear_combination hk
  have h3 := congrArg (Polynomial.eval 1) (mul_left_cancel₀ hne h1)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_sub, sub_self, zero_mul] at h3
  omega

end ConstantActionLine

/-- Paper: Proposition 9.1.2, p. 23. Non-vacuity witness on the integral line
with `b = -1`: the constant frame `t` exists, the operation fixes `t` and moves `q`. -/
theorem constantAction_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (hb : IsUnit ((-1 : ℤ) : A.obj))
      (E : EtaleFrame 1 (S ⊗[ℤ] A.obj)),
      (∀ i, ∃ a : A.obj, E.g (MvPolynomial.X i) = 1 ⊗ₜ a) ∧
      constantAction A (-1) hb (E.t 0) = E.t 0 ∧
      constantAction A (-1) hb (algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X) ≠
        algebraMap S hat(S ⊗[ℤ] A.obj) Polynomial.X := by
  let A : SmoothZ := ⟨CommRingCat.of (Polynomial ℤ),
    (⟨inferInstance, inferInstance⟩ : Algebra.Smooth ℤ (Polynomial ℤ))⟩
  have hb : IsUnit ((-1 : ℤ) : A.obj) := by
    rw [Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg
  let E : EtaleFrame 1 (S ⊗[ℤ] A.obj) :=
    ⟨MvPolynomial.aeval (fun _ : Fin 1 => (1 : S) ⊗ₜ[ℤ] (Polynomial.X : Polynomial ℤ)),
      RingHom.Etale.of_bijective ca_line_bijective⟩
  obtain ⟨hA, hq, hsq⟩ := constantAction_spec A (-1) hb
  refine ⟨A, RingEquiv.refl _, hb, E,
    fun j => ⟨Polynomial.X, MvPolynomial.aeval_X _ j⟩, ?_, ?_⟩
  · have ht : E.t 0 = algebraMap (S ⊗[ℤ] A.obj) hat(S ⊗[ℤ] A.obj) (1 ⊗ₜ Polynomial.X) :=
      congrArg _ (MvPolynomial.aeval_X _ 0)
    exact (congrArg (constantAction A (-1) hb) ht).trans ((hA Polynomial.X).trans ht.symm)
  · intro hne
    apply ca_line_q_ne
    have hmul := Units.mul_inv hq.unit
    rw [zpow_neg_one] at hsq
    rw [← hsq, hne] at hmul
    exact hmul

/-! ### Proposition 9.1.2, Conjecture 6.2: the operation on the totalization -/

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. Semilinear cosimplicial
morphism induced by `F : QPowerAction b`: the levelwise `s` as a map of cosimplicial
Ŝ-algebras into the common algebra with scalars restricted along `q ↦ q^b`. -/
@[expose] def QPowerAction.toCosimplicialHom {b : ℤ} (F : QPowerAction b) (A : SmoothZ)
    (hb : IsUnit (b : A.obj)) :
    common A ⟶ common A ⋙ restrictAlg (qPow b) where
  app n := CommAlgCat.ofHom
    { toRingHom := (F.s A hb n).toRingHom
      commutes' := fun s => F.laws.semilinear A hb n s }
  naturality n m g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact F.laws.cosimplicial A hb g x

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), p. 23. Induced `q ↦ q^b` semilinear
automorphism on the totalized E∞-algebra `(algebraFunctor T).obj A`. -/
theorem qPowerAction_totalization {M : DiscreteModel} (T : Totalization M)
    {b : ℤ} (F : QPowerAction b) (A : SmoothZ) (hb : IsUnit (b : A.obj)) :
    IsIso (T.total.map (F.toCosimplicialHom A hb)) := by
  have happ : ∀ n, IsIso ((F.toCosimplicialHom A hb).app n) := by
    intro n
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (F.s A hb n).bijective
  have : IsIso (F.toCosimplicialHom A hb) := NatIso.isIso_of_isIso_app _
  infer_instance

section CochainAction
open SimplexCategory HomologicalComplex

private theorem normalized_mem {b : ℤ} (F : QPowerAction b) (A : SmoothZ)
    (hb : IsUnit (b : A.obj)) (n : ℕ) (x : normalizedTerm (common A) n) :
    F.s A hb ⦋n⦌ x.val ∈ normalizedTerm (common A) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      at hx ⊢
    intro i
    rw [← F.laws.cosimplicial, hx i, map_zero]

private def normalized_component {b : ℤ} (F : QPowerAction b) (A : SmoothZ)
    (hb : IsUnit (b : A.obj)) (n : ℕ) :
    (cochains.obj A).X n ⟶ (ModuleCat.restrictScalars (qPow b)).obj ((cochains.obj A).X n) :=
  ModuleCat.ofHom (X := ((cochains.obj A).X n : Type))
    (Y := ((ModuleCat.restrictScalars (qPow b)).obj ((cochains.obj A).X n) : Type))
    { toFun := fun x => ⟨F.s A hb ⦋n⦌ x.val, normalized_mem F A hb n x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x => by
        apply Subtype.ext
        change F.s A hb ⦋n⦌ (c • x.val) = qPow b c • F.s A hb ⦋n⦌ x.val
        erw [Algebra.smul_def, map_mul, F.laws.semilinear, Algebra.smul_def] }

private theorem cochains_d_val (A : SmoothZ) (n : ℕ) (x : (cochains.obj A).X n) :
    ((cochains.obj A).d n (n + 1) x).val =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (common A).map (δ i) x.val := by
  have hd : (cochains.obj A).d n (n + 1) =
      ModuleCat.ofHom (X := (cochains.obj A).X n) (Y := (cochains.obj A).X (n+1))
        (differential (common A) n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm (common A) j))
      (fun j => ModuleCat.ofHom (differential (common A) j)) n
  rw [hd]
  have he (y : normalizedTerm (common A) n) :
      (differential (common A) n y).val =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (common A).map (δ i) y.val := by
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

private def normalized_action {b : ℤ} (F : QPowerAction b) (A : SmoothZ)
    (hb : IsUnit (b : A.obj)) :
    cochains.obj A ⟶ ((ModuleCat.restrictScalars (qPow b)).mapHomologicalComplex (.up ℕ)).obj
      (cochains.obj A) :=
  CochainComplex.ofHom (normalized_component F A hb) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    change ((cochains.obj A).d n (n + 1) (normalized_component F A hb n x)).val =
      F.s A hb ⦋n+1⦌ (((cochains.obj A).d n (n + 1) x).val)
    erw [cochains_d_val, cochains_d_val, map_sum]
    simp only [map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : (common A).obj ⦋n+1⦌ => (-1 : ℤ)^i.val • z)
      (F.laws.cosimplicial A hb (δ i) x.val).symm)

/-- Paper: Proposition 9.1.2, pp. 23–24. Normalization and extension by zero
carry the operation to a semilinear map with the specified coefficients. -/
theorem QPowerAction.exists_cochainMap {b : ℤ} (F : QPowerAction b) (A : SmoothZ)
    (hb : IsUnit (b : A.obj)) :
    let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
    let extC := (cochains.obj A).extend ComplexShape.embeddingUpNat
    ∃ qCoh : extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC,
      ∀ (n : ℕ) (x : (cochains.obj A).X n),
        (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
          (qCoh.f (n : ℤ)
            (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
          F.s A hb ⦋n⦌ x.val := by
  let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
  let e := ComplexShape.embeddingUpNat
  let K := cochains.obj A
  let f := normalized_action F A hb
  refine ⟨extendMap f e ≫ (mapHomologicalComplexExtendIso Rσ K e).hom, ?_⟩
  intro n x
  have h : e.f n = (n : ℤ) := rfl
  rw [extendMap_mapHomologicalComplexExtendIso_f Rσ K f e h]
  let i := K.extendXIso e h
  change (i.hom (i.inv (f.f n (i.hom (i.inv x))))).val = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  rfl

end CochainAction

/-- Paper: Proposition 9.1.2 (Conjecture 6.2), pp. 23–24. Existence of a `QPowerAction b`
whose induced action on `cochains.obj A` intertwines via `framedEquiv` with a `q ↦ q^b`
semilinear cochain map on the Aomoto–Jackson complex `Hh(P.L)` acting in degree zero as
`constantAction A b hb` (fixing `A` and sending `q ↦ q^b`). -/
theorem exists_qPowerAction_framed (b : ℤ) (_ : b ≠ 0) :
    ∃ F : QPowerAction b,
      ∀ (A : SmoothZ) (hb : IsUnit (b : A.obj)) {d k : ℕ}
        (P : FramedPresentation d k (S ⊗[ℤ] A.obj))
        (_ : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
        let extL := ((Hh).obj P.L).extend ComplexShape.embeddingUpNat
        let extC := (cochains.obj A).extend ComplexShape.embeddingUpNat
        let e := framedEquiv P A (fiberEquiv A)
        ∃ (qCoh : extC ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extC)
          (ψ : extL ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extL),
          (∀ (n : ℕ) (x : (cochains.obj A).X n),
            (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (qCoh.f (n : ℤ)
                (((cochains.obj A).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.s A hb ⦋n⦌ x.val) ∧
          (∀ x : hat(S ⊗[ℤ] A.obj),
            (((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => x)))) =
              AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => constantAction A b hb x)) ∧
          DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extL ≫ Rσ.mapDerivedCategory.map e.hom =
            e.hom ≫ DerivedCategory.Q.map qCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extC := by
  sorry

end Masullo.ADII.Scholze
