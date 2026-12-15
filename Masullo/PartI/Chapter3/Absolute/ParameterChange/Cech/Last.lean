module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Action

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
The normalized lift and the last arrow of the affine zigzag (I.3.2.4.1). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech

open CategoryTheory Masullo.ADII.Affine SimplexCategory
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "res(" f ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) (ComplexShape.up ℕ)

section Normalization

variable {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} {τ : Sh →+* Sh}
  (a : D ⟶ D ⋙ restrictAlg τ)

private def op (n : SimplexCategory) : D.obj n →+* D.obj n := (a.app n).hom.toRingHom

private theorem op_map {n m : SimplexCategory} (f : n ⟶ m) (x : D.obj n) :
    op a m (D.map f x) = D.map f (op a n x) :=
  ConcreteCategory.congr_hom (a.naturality f) x

private theorem op_mem (n : ℕ) (x : normalizedTerm D n) :
    op a ⦋n⦌ x.val ∈ normalizedTerm D n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      at hx ⊢
    intro i
    rw [← op_map, hx i, map_zero]

private def component (n : ℕ) :
    (normalize D).X n ⟶ (ModuleCat.restrictScalars τ).obj ((normalize D).X n) :=
  ModuleCat.ofHom (X := ((normalize D).X n : Type))
    (Y := ((ModuleCat.restrictScalars τ).obj ((normalize D).X n) : Type))
    { toFun := fun x => ⟨op a ⦋n⦌ x.val, op_mem a n x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x => by
        apply Subtype.ext
        have hs : op a ⦋n⦌ (algebraMap Sh _ c) = algebraMap Sh _ (τ c) :=
          (a.app ⦋n⦌).hom.commutes c
        change op a ⦋n⦌ (c • x.val) = τ c • op a ⦋n⦌ x.val
        erw [Algebra.smul_def, map_mul, hs, Algebra.smul_def] }

private theorem d_val (n : ℕ) (x : (normalize D).X n) :
    ((normalize D).d n (n+1) x).val =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x.val := by
  have hd : (normalize D).d n (n+1) =
      ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1)) (differential D n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm D j))
      (fun j => ModuleCat.ofHom (differential D j)) n
  rw [hd]
  have he (y : normalizedTerm D n) :
      (differential D n y).val = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) y.val := by
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

/-- Normalize a semilinear cosimplicial endomorphism over the completed base. -/
def normalized : normalize D ⟶ res(τ).obj (normalize D) :=
  CochainComplex.ofHom (component a) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    refine (d_val (D := D) n (component a n x)).trans ?_
    refine Eq.trans ?_ (congrArg (op a ⦋n+1⦌) (d_val (D := D) n x)).symm
    rw [map_sum]
    simp only [map_zsmul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : D.obj ⦋n+1⦌ => (-1 : ℤ)^i.val • z) (op_map a (δ i) x.val).symm)

/-- The normalized map acts on the underlying coefficient by the given operation. -/
theorem normalized_apply (n : ℕ) (x : (normalize D).X n) :
    ((normalized a).f n x).val = a.app ⦋n⦌ x.val := by
  rfl

/-- A cosimplicial square with a scalar twist induces the corresponding cochain square. -/
theorem normalized_square (c : E ⟶ E ⋙ restrictAlg τ) (f : D ⟶ E)
    (hf : f ≫ c = a ≫ Functor.whiskerRight f (restrictAlg τ)) :
    normalizeMap f ≫ normalized c = normalized a ≫ res(τ).map (normalizeMap f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (normalized_apply c n _).trans ?_
  refine Eq.trans ?_ (normalizeMap_apply_val f n _).symm
  refine (congrArg (op c ⦋n⦌) (normalizeMap_apply_val f n x)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hf ⦋n⦌) x.val).trans ?_
  exact congrArg (f.app ⦋n⦌) (normalized_apply a n x).symm

end Normalization

section Common

variable {b : ℤ} (F : QPowerAction b) (A : SmoothZ)

/-- Paper: Proposition I.3.5.2.2, p. 101. The nonnegative cochain action of
any integral operation on the common complex. -/
def commonAction (hb : IsUnit (b : A.obj)) :
    cochains.obj A ⟶ res(qPow b).obj (cochains.obj A) :=
  normalized (F.toCosimplicialHom A hb)

/-- The underlying coefficients of the cochain action recover exactly F.s. -/
theorem commonAction_apply (hb : IsUnit (b : A.obj)) (n : ℕ) (x : (cochains.obj A).X n) :
    ((commonAction F A hb).f n x).val = F.s A hb ⦋n⦌ x.val := by
  exact normalized_apply (F.toCosimplicialHom A hb) n x

/-- Paper: Proposition I.3.5.2.2, p. 101. Naturality on normalized common
cochains for all algebra maps on which the operation is defined. -/
theorem commonAction_natural {B : SmoothZ} (f : A ⟶ B)
    (ha : IsUnit (b : A.obj)) (hb : IsUnit (b : B.obj)) :
    cochains.map f ≫ commonAction F B hb =
      commonAction F A ha ≫ res(qPow b).map (cochains.map f) := by
  refine normalized_square (F.toCosimplicialHom A ha) (F.toCosimplicialHom B hb) (commonMap f) ?_
  apply NatTrans.ext
  funext n
  exact CommAlgCat.hom_ext (AlgHom.ext (F.laws.natural f ha hb n))

end Common

section Last

variable {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R)
  (A : SmoothZ) (φ : red(R) ≃+* A.obj) (b : ℤ)

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized lift commutes with
the integral action before localization. -/
theorem normalized_liftMap (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    normalizeMap (liftMap U A φ) ≫ commonAction (action b h₀) A hb =
      normalized (finiteAction U A φ b h₀ hb) ≫ res(qPow b).map (normalizeMap (liftMap U A φ)) :=
  normalized_square _ _ _ (liftMap_square U A φ b h₀ hb)

/-- Paper: Proposition I.3.5.2.2, p. 101. The integral Čech action on the §I.1.7.1
source of the final arrow, transported via the specified finite identification. -/
def cechAction (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    let C := (Hh).obj (normalizedCochains U.cech)
    C ⟶ res(qPow b).obj C :=
  let e := (exists_finiteIdentification U).exists.choose
  e.hom ≫ normalized (finiteAction U A φ b h₀ hb) ≫ res(qPow b).map e.inv

/-- Paper: Proposition I.3.5.2.2, p. 101. The operation restricts to normalized
old coefficients because it commutes with folding adjacent factors. -/
def onCoeff (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (n : ℕ)
    (x : normalizedCoeff U.cech n) : normalizedCoeff U.cech n :=
  ⟨(toric (U.blocks n) A φ b h₀ hb).s x.val, by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      apply (mem_normalizedCoeff U.cech n _).mpr
      intro i
      refine (simplex U A φ b h₀ hb (σ i) x.val).symm.trans ?_
      have hx : (finiteCech U).map (σ i) x.val = 0 :=
        (mem_normalizedCoeff U.cech n _).mp x.property i
      rw [hx]
      exact map_zero (toric (U.blocks n) A φ b h₀ hb).s⟩

/-- The normalized coefficient of the toric action. -/
theorem onCoeff_val (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (n : ℕ)
    (x : normalizedCoeff U.cech n) :
    (onCoeff U A φ b h₀ hb n x).val = (toric (U.blocks n) A φ b h₀ hb).s x.val := by
  rfl

/-- The finite identification introduces no change on coefficients of
the action, even in positive degrees. -/
theorem cechAction_of (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (n : ℕ)
    (x : normalizedCoeff U.cech n) :
    (cechAction U A φ b h₀ hb).f n
        (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x) =
      AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n)
        (onCoeff U A φ b h₀ hb n x) := by
  let e := (exists_finiteIdentification U).exists.choose
  let i := AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n)
  let f := normalized (finiteAction U A φ b h₀ hb)
  let y := onCoeff U A φ b h₀ hb n x
  have he (z : normalizedCoeff U.cech n) : (e.hom.f n (i z)).val = z.val :=
    (exists_finiteIdentification U).exists.choose_spec n z
  have hxy : f.f n (e.hom.f n (i x)) = e.hom.f n (i y) := by
    apply Subtype.ext
    refine (normalized_apply (finiteAction U A φ b h₀ hb) n _).trans ?_
    refine (finiteAction_apply U A φ b h₀ hb ⦋n⦌ _).trans ?_
    exact (congrArg (toric (U.blocks n) A φ b h₀ hb).s (he x)).trans
      ((onCoeff_val U A φ b h₀ hb n x).symm.trans (he y).symm)
  change e.inv.f n (f.f n (e.hom.f n (i x))) = i y
  rw [hxy]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.hom_inv_id n) (i y)

/-- Paper: Proposition I.3.5.2.2, p. 101. The last arrow of (I.3.2.4.1) intertwines
the Čech action with the single common action. This is a strict square on
the actual complexes over the completed base. -/
theorem lastArrow_square (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    lastArrow U A φ ≫ commonAction (action b h₀) A hb =
      cechAction U A φ b h₀ hb ≫ res(qPow b).map (lastArrow U A φ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (U.termwise_h_complete (normalizedCochains U.cech) (Or.inl rfl) n).surjective y
  apply Subtype.ext
  let i := AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n)
  change ((commonAction (action b h₀) A hb).f n ((lastArrow U A φ).f n (i x))).val =
    ((lastArrow U A φ).f n ((cechAction U A φ b h₀ hb).f n (i x))).val
  erw [commonAction_apply, cechAction_of U A φ b h₀ hb n x, lastArrow_apply_val U A φ n x,
    lastArrow_apply_val U A φ n (onCoeff U A φ b h₀ hb n x), onCoeff_val]
  exact liftMap_apply U A φ b h₀ hb ⦋n⦌ (toric (U.blocks n) A φ b h₀ hb) x.val

end Last

end Masullo.ADII.Scholze.QPowerCech
