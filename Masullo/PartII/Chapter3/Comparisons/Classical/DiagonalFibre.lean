module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Derived reduction of the marked
diagonal along the structural quotient to the Hodge–Tate fibre.

* `diagonalFibreIso` and `diagonalFibreHomologyIso` compute the derived
  object and its cohomology from the reduced cosimplicial algebras.
* `affine_hodgeTate_iff_symbols` isolates the comparison of ordinary classes.
* `markedStructure_bijective_iff` treats degree zero and
  `markedContinuousOneForms` constructs the oriented degree-one map. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Marked

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (GlobalPrism.J G p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "dₚ" => toCompletedBase G p (Normalization.d N p)

private theorem completedGenerator_regular (N : Normalization G) (p : Nat.Primes) :
    IsRegular (toCompletedBase G p (N.d p)) := by
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A (CompletedBase G p) :=
    Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  exact isLeftRegular_iff_isRegular.mp ((N.denom_regular p 0).isSMulRegular.of_flat
    (S := CompletedBase G p))

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. In every degree the extended Cartier
equation generates the ideal of the marked prism. Its invertibility as an
ideal gives regularity, without assuming flatness over the completed base. -/
theorem markedGenerator_regular (D : MarkedDiagram N V p) (a : SimplexCategory) :
    IsSMulRegular (D.algebras.obj a) dₚ := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let T := D.algebras.obj a
  let := (D.point a).delta
  let P := (D.point a).prism
  have hP : P.ideal = Ideal.span {algebraMap B T dₚ} := by
    rw [show P.ideal = (J).map (algebraMap B T) from (D.point a).ideal_eq,
      ← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  let o : TauCeti.Prism.Orientation P := ⟨_, hP⟩
  exact (isSMulRegular_algebraMap_iff T).mp o.isRegular.isSMulRegular

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The canonical map from derived
extension along π to the alternating cofaces modulo J is an isomorphism
for every marked diagram, in particular for the completed Adams diagonal. -/
theorem isIso_markedFibreComparison (D : MarkedDiagram N V p) :
    IsIso ((affineFibreComparison J).app D.algebras) := by
  apply isIso_affineFibreComparison J dₚ _ (completedGenerator_regular N p) _ (markedGenerator_regular D)
  rw [← N.generates p, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Computation in D(C), retaining the
quotient algebra diagram. The marking alone suffices for this step. -/
def diagonalFibreIso (D : MarkedDiagram N V p) :
    (scalarExtension π).obj (affineComplex D.algebras) ≅
      affineComplex (D.algebras ⋙ cartierFibre J) :=
  @asIso _ _ _ _ ((affineFibreComparison J).app D.algebras) (isIso_markedFibreComparison D)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Ordinary reduction also computes the
derived fibre over every B/Jⁿ, in particular the first order thickening
B/J² used in the Bockstein construction. -/
def diagonalThickeningIso (D : MarkedDiagram N V p) (n : ℕ) :
    (scalarExtension (Ideal.Quotient.mk ((J) ^ n))).obj (affineComplex D.algebras) ≅
      affineComplex (D.algebras ⋙ cartierFibre ((J) ^ n)) :=
  have hJn : (J) ^ n = Ideal.span {dₚ ^ n} := by
    rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  have : IsIso ((affineFibreComparison ((J) ^ n)).app D.algebras) :=
    isIso_affineFibreComparison _ _ hJn ((completedGenerator_regular N p).pow n)
      D.algebras (fun a => (markedGenerator_regular D a).pow n)
  @asIso _ _ _ _ ((affineFibreComparison ((J) ^ n)).app D.algebras) this

/-- Naturality holds for all maps of the underlying cosimplicial algebras. -/
theorem diagonalFibreIso_naturality {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V' : Chart G R'} (D : MarkedDiagram N V p) (D' : MarkedDiagram N V' p)
    (f : D.algebras ⟶ D'.algebras) :
    (scalarExtension π).map ((affineComplexFunctor B).map f) ≫ (diagonalFibreIso D').hom =
      (diagonalFibreIso D).hom ≫ (affineComplexFunctor C).map
        (Functor.whiskerRight f (cartierFibre J)) :=
  (affineFibreComparison J).naturality f

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The right side of the affine
comparison in degree j is the cohomology of the ordinary quotient cochains. -/
def diagonalFibreHomologyIso (D : MarkedDiagram N V p) (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (j : ℤ)).obj
      ((scalarExtension π).obj (affineComplex D.algebras)) ≅
      ((affineCochains C).obj (D.algebras ⋙ cartierFibre J)).homology j :=
  let K := (affineCochains C).obj (D.algebras ⋙ cartierFibre J)
  (DerivedCategory.homologyFunctor _ (j : ℤ)).mapIso (diagonalFibreIso D) ≪≫
    (DerivedCategory.homologyFunctorFactors _ (j : ℤ)).app (K.extend ComplexShape.embeddingUpNat) ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat rfl

private theorem isIso_affineComplex_map_iff {S : Type u} [CommRing S]
    {D D' : CosimplicialObject (CommAlgCat.{u} S)} (f : D ⟶ D') :
    IsIso ((affineComplexFunctor S).map f) ↔ QuasiIso ((affineCochains S).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap ((affineCochains S).map f)
    ComplexShape.embeddingUpNat)).trans (quasiIso_extendMap_iff _ _)

/-- Paper: ADIV Theorems 5.1.2 and 5.4.1, pp. 28–32. The actual evaluation
of the Čech–Alexander resolution on the Adams diagonal is still a
quasi-isomorphism on the ordinary quotient cofaces over C. -/
theorem p_comparison_cartierFibre (F D : MarkedDiagram N V p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal)
    (α : F.algebras ⟶ D.algebras) (hα : IsEvaluation (F := F) (D := D) α) :
    QuasiIso ((affineCochains C).map (Functor.whiskerRight α (cartierFibre J))) := by
  have : IsIso ((affineComplexFunctor B).map α) :=
    (isIso_affineComplex_map_iff α).mpr (p_comparison F D hF hD α hα)
  apply (isIso_affineComplex_map_iff _).mp
  apply (isIso_comp_left_iff (diagonalFibreIso F).hom
    ((affineComplexFunctor C).map (Functor.whiskerRight α (cartierFibre J)))).mp
  rw [← diagonalFibreIso_naturality F D α]
  exact (isIso_comp_right_iff _ (diagonalFibreIso D).hom).mpr
    ((scalarExtension π).map_isIso ((affineComplexFunctor B).map α))

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. A computation on any ordinary
Čech–Alexander fibre gives the cohomology of the derived Adams fibre.
The isomorphism uses the unique evaluation preserving the chosen lifts. -/
def cechAlexanderFibreHomologyIso (F D : MarkedDiagram N V p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal) (j : ℕ) :
    ((affineCochains C).obj (F.algebras ⋙ cartierFibre J)).homology j ≅
    (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (j : ℤ)).obj
      ((scalarExtension π).obj (affineComplex D.algebras)) :=
  let e := (evaluation_existsUnique F D hF).exists
  let f := (affineCochains C).map (Functor.whiskerRight e.choose (cartierFibre J))
  have : QuasiIso f := p_comparison_cartierFibre F D hF hD e.choose e.choose_spec
  isoOfQuasiIsoAt f j ≪≫ (diagonalFibreHomologyIso D j).symm

/-- For each actual Adams diagonal, one may take the same ordinary
Čech–Alexander model in every cohomological degree. -/
theorem exists_cechAlexanderFibre (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal) :
    ∃ F : MarkedDiagram N V p, F.IsCechAlexander ∧
      Nonempty ((scalarExtension π).obj (affineComplex D.algebras) ≅
        affineComplex (F.algebras ⋙ cartierFibre J)) := by
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F D hF).exists
  let f := Functor.whiskerRight α (cartierFibre J)
  have : IsIso ((affineComplexFunctor C).map f) :=
    (isIso_affineComplex_map_iff f).mpr (p_comparison_cartierFibre F D hF hD α hα)
  exact ⟨F, hF, ⟨diagonalFibreIso D ≪≫ (asIso ((affineComplexFunctor C).map f)).symm⟩⟩

end Marked

section Orientation

variable {S : Type u} [CommRing S]

/-- The class of a regular generator is a basis of the conormal. -/
private def orientedConormal (I : Ideal S) (d : S) (hI : I = Ideal.span {d}) (hd : IsRegular d) :
    (S ⧸ I) ≃ₗ[S ⧸ I] I.Cotangent :=
  let e : S ≃ₗ[S] I := LinearEquiv.ofInjective (LinearMap.toSpanSingleton S S d) hd.right ≪≫ₗ
    LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton d).trans hI.symm)
  let c : (S ⧸ I) ⊗[S] I ≃ₗ[S ⧸ I] I.Cotangent :=
    (TensorProduct.quotTensorEquivQuotSMul I I).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  (TensorProduct.AlgebraTensorModule.rid S (S ⧸ I) (S ⧸ I)).symm ≪≫ₗ
    e.baseChange S (S ⧸ I) _ _ ≪≫ₗ c

private def trivialPower {M : Type u} [AddCommGroup M] [Module S M] (e : M ≃ₗ[S] S)
    (n : ℕ) : TensorPower S n M ≃ₗ[S] S := by
  induction n with
  | zero => exact PiTensorProduct.isEmptyEquiv (Fin 0)
  | succ n ih =>
    let one : TensorPower S 1 M ≃ₗ[S] M := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
    exact TensorPower.mulEquiv.symm ≪≫ₗ TensorProduct.congr ih (one ≪≫ₗ e) ≪≫ₗ
      TensorProduct.rid S S

/-- In the orientation d, the negative j-th power of the conormal line
is free of rank one. This choice is only used for the symbol criterion. -/
def orientedConormalTwist (I : Ideal S) (d : S) (hI : I = Ideal.span {d}) (hd : IsRegular d)
    (j : ℕ) : linePower (ModuleCat.of (S ⧸ I) I.Cotangent) (-(j : ℤ)) ≃ₗ[S ⧸ I] (S ⧸ I) := by
  cases j with
  | zero => exact LinearEquiv.refl _ _
  | succ j =>
    let e := (orientedConormal I d hI hd).dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf _ _ _
    exact trivialPower e (j+1)

end Orientation

section Criterion

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Exact reduction of the affine
module comparison to the ordinary closed classes condition. The chosen
orientation absorbs the dual conormal power on the symbol side. -/
theorem affine_hodgeTate_iff_symbols (D : MarkedDiagram N V p) (j : ℕ) :
    let K := affineComplex D.algebras
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let Ωj := TensorProduct A₀ C (⋀[R]^j (KaehlerDifferential A₀ R))
    let L := linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(j : ℤ))
    let W := AdicCompletion (Ideal.span {(p.val : C)}) Ωj
    Nonempty ((W ⊗[C] L) ≃ₗ[C]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (j : ℤ)).obj
        ((scalarExtension π).obj K) : ModuleCat.{u} C)) ↔
    let T := (affineCochains C).obj (D.algebras ⋙ cartierFibre J)
    let red := fun a : SimplexCategory => Ideal.Quotient.mk ((J).map (algebraMap B (D.algebras.obj a)))
    ∃ σ : W →ₗ[C] T.opcycles j, Function.Injective σ ∧
      ∀ x : D.algebras.obj ⦋j⦌, T.pOpcycles j (red ⦋j⦌ x) ∈ LinearMap.range σ ↔
        red ⦋j+1⦌ (diagonalDifferential D.algebras j x) = 0 := by
  intro K Ωj L W
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  let T := (affineCochains C).obj (D.algebras ⋙ cartierFibre J)
  have hJ : J = Ideal.span {toCompletedBase G p (N.d p)} := by
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  let l : L ≃ₗ[C] C := orientedConormalTwist J _ hJ (completedGenerator_regular N p) j
  let e : W ⊗[C] L ≃ₗ[C] W :=
    TensorProduct.congr (LinearEquiv.refl C W) l ≪≫ₗ TensorProduct.rid C W
  let t := (diagonalFibreHomologyIso D j).toLinearEquiv
  constructor
  · rintro ⟨f⟩
    let g : W ≃ₗ[C] T.homology j := e.symm ≪≫ₗ f ≪≫ₗ t
    let ι := (T.homologyι j).hom
    have hi : Function.Injective ι := (ModuleCat.mono_iff_injective _).mp inferInstance
    refine ⟨ι.comp g.toLinearMap, hi.comp g.injective, fun x => ?_⟩
    rw [LinearMap.range_comp_of_range_eq_top _ g.range]
    exact mem_fibreHomology_iff J D.algebras j x
  · rintro ⟨σ, hi, hr⟩
    exact ⟨e ≪≫ₗ fibreHomologyEquivOfSymbols J D.algebras j σ hi hr ≪≫ₗ t.symm⟩

end Criterion

section Action

private def actionOnClasses {S U T W H : Type u} [CommRing S] [CommRing U] [CommRing T]
    [Algebra S U] [Algebra S T] [AddCommGroup W] [Module S W] [AddCommGroup H] [Module S H]
    (t : U →ₐ[S] T) (q : T →ₗ[S] W) (hq : Function.Surjective q)
    (ι : H →ₗ[S] W) (hi : Function.Injective ι)
    (m : U → Module.End S H)
    (hm : ∀ y c x, ι c = q x → ι (m y c) = q (t y * x)) :
    U →ₐ[S] Module.End S H where
  toFun := m
  map_zero' := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, hx⟩ := hq (ι c)
    apply hi
    rw [hm _ _ _ hx.symm, map_zero, zero_mul, map_zero, LinearMap.zero_apply, map_zero]
  map_add' y z := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, hx⟩ := hq (ι c)
    apply hi
    rw [hm _ _ _ hx.symm, map_add, add_mul, map_add, LinearMap.add_apply, map_add,
      hm y _ _ hx.symm, hm z _ _ hx.symm]
  map_one' := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, hx⟩ := hq (ι c)
    apply hi
    rw [hm _ _ _ hx.symm, map_one, one_mul, hx, one_apply_eq_self]
  map_mul' y z := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, hx⟩ := hq (ι c)
    apply hi
    rw [hm _ _ _ hx.symm, map_mul t, mul_assoc, mul_apply_eq_comp,
      hm y _ _ (hm z _ _ hx.symm)]
  commutes' s := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, hx⟩ := hq (ι c)
    apply hi
    change ι (m (algebraMap S U s) c) = ι (s • c)
    rw [hm _ _ _ hx.symm, t.commutes, ← Algebra.smul_def, map_smul, hx, map_smul]

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
variable (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (GlobalPrism.J G p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "K" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D ⋙ cartierFibre J)
local notation "T" a:arg => D.algebras.obj a ⧸ Ideal.map (algebraMap B (D.algebras.obj a)) J

private def markedCoefficient (a : SimplexCategory) : Y →ₐ[C] (T a) :=
  { (D.point a).mark with
    commutes' := fun c => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (D.point a).over b }

private theorem markedCoefficient_map {a b : SimplexCategory} (θ : a ⟶ b) (y : Y) :
    ((D.algebras ⋙ cartierFibre J).map θ).hom (markedCoefficient D a y) =
      markedCoefficient D b y := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (markedCoefficient D a y)
  rw [← hw]
  exact ((D.compatible θ).2 y w hw.symm).symm

private theorem differential_mul_of_compatible {S : Type u} [CommRing S]
    (E : CosimplicialObject (CommAlgCat.{u} S)) (v : ∀ a, E.obj a)
    (hv : ∀ {a b} (θ : a ⟶ b), (E.map θ).hom (v a) = v b) (i : ℕ) (z : E.obj ⦋i⦌) :
    diagonalDifferential E i (v ⦋i⦌ * z) = v ⦋i+1⦌ * diagonalDifferential E i z := by
  rw [diagonalDifferential_apply, diagonalDifferential_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, hv]
  exact (mul_smul_comm _ _ _).symm

private def markedMul (y : Y) : (K) ⟶ (K) where
  f n := ModuleCat.ofHom (LinearMap.mul C (T ⦋n⦌) (markedCoefficient D ⦋n⦌ y))
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let E := D.algebras ⋙ cartierFibre J
    let v : ∀ a, E.obj a := fun a => markedCoefficient D a y
    have h := differential_mul_of_compatible E v (fun θ => markedCoefficient_map D θ y) i x
    exact (affineCochains_d_apply E i _).trans (h.trans
      (congrArg (fun w : E.obj ⦋i+1⦌ => v ⦋i+1⦌ * w) (affineCochains_d_apply E i x).symm))

private theorem markedMul_apply (j : ℕ) (y : Y) (c : (K).homology j) (x : T ⦋j⦌)
    (hx : (K).homologyι j c = (K).pOpcycles j x) :
    (K).homologyι j (homologyMap (markedMul D y) j c) =
      (K).pOpcycles j (markedCoefficient D ⦋j⦌ y * x) := by
  rw [← ConcreteCategory.comp_apply, homologyι_naturality, ConcreteCategory.comp_apply, hx]
  exact ConcreteCategory.congr_hom (p_opcyclesMap (markedMul D y) j) x

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Functions on the Adams pullback act on
fibre cohomology by multiplication by their markings on representatives. -/
def markedAction (j : ℕ) : Y →ₐ[C] Module.End C ((K).homology j) :=
  actionOnClasses (markedCoefficient D ⦋j⦌) ((K).pOpcycles j).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) ((K).homologyι j).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
    (fun y => (homologyMap (markedMul D y) j).hom) (markedMul_apply D j)

theorem markedAction_apply (j : ℕ) (y : Y) (c : (K).homology j) (x : T ⦋j⦌)
    (hx : (K).homologyι j c = (K).pOpcycles j x) :
    (K).homologyι j (markedAction D j y c) =
      (K).pOpcycles j ((D.point ⦋j⦌).mark y * x) :=
  markedMul_apply D j y c x hx

end Action

section Marking

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
variable (D : MarkedDiagram N V p)
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (GlobalPrism.J G p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "dₚ" => algebraMap A B (Normalization.d N p)
local notation "red" a:arg =>
  Ideal.Quotient.mk (Ideal.map (algebraMap B (D.algebras.obj a)) J)
local notation "K" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D ⋙ cartierFibre J)
local notation "δ" => diagonalDifferential (MarkedDiagram.algebras D)

/-- The two residues of a lift of a marked function coincide. -/
theorem marked_zero_closed (y : Y) (w : D.algebras.obj ⦋0⦌)
    (hw : (red ⦋0⦌) w = (D.point ⦋0⦌).mark y) :
    (red ⦋1⦌) (δ 0 w) = 0 := by
  have h (i : Fin 2) : (red ⦋1⦌) ((D.algebras.map (SimplexCategory.δ i)).hom w) =
      (D.point ⦋1⦌).mark y :=
    ((D.compatible (SimplexCategory.δ i)).2 y w hw.symm).symm
  rw [diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    map_add, map_neg, h, add_neg_cancel]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The marking defines the degree-zero
structure map to ordinary fibre cohomology, with its representative in
degree zero prescribed by the marked point. -/
theorem markedStructure_existsUnique :
    ∃! f : Y →ₗ[C] (K).homology 0, ∀ y : Y,
      (K).homologyι 0 (f y) = (K).pOpcycles 0 ((D.point ⦋0⦌).mark y) := by
  let t := markedCoefficient D ⦋0⦌
  let g : Y →ₗ[C] (K).opcycles 0 := ((K).pOpcycles 0).hom.comp t.toLinearMap
  let ι := ((K).homologyι 0).hom
  have hi : Function.Injective ι := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hm (y : Y) : g y ∈ LinearMap.range ι := by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((D.point ⦋0⦌).mark y)
    change (K).pOpcycles 0 ((D.point ⦋0⦌).mark y) ∈ LinearMap.range ι
    rw [← hw]
    exact (mem_fibreHomology_iff J D.algebras 0 w).mpr (marked_zero_closed D y w hw)
  let f := (LinearEquiv.ofInjective ι hi).symm.toLinearMap.comp (g.codRestrict _ hm)
  have hf (y : Y) : ι (f y) = g y := LinearEquiv.ofInjective_symm_apply (h := hi) ι ⟨g y, hm y⟩
  exact ⟨f, hf, fun f' hf' => LinearMap.ext fun y => hi ((hf' y).trans (hf y).symm)⟩

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. In the chosen orientation, the degree-one
class of a marked function is represented by the unique quotient of the
alternating difference of any lift by the image of dₚ. -/
theorem markedBockstein_exists :
    ∃ β : Y →ₗ[C] (K).homology 1, ∀ (y : Y) (w : D.algebras.obj ⦋0⦌),
      (red ⦋0⦌) w = (D.point ⦋0⦌).mark y →
      ∃! b : D.algebras.obj ⦋1⦌, δ 0 w = algebraMap B (D.algebras.obj ⦋1⦌) dₚ * b ∧
        (K).homologyι 1 (β y) = (K).pOpcycles 1 ((red ⦋1⦌) b) := by
  have hJ : J = Ideal.span {dₚ} := by
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  obtain ⟨f, hf⟩ := (markedStructure_existsUnique D).exists
  let β := fibreBockstein J D.algebras dₚ hJ (markedGenerator_regular D) 0
  refine ⟨β.comp f, fun y w hw => ?_⟩
  have hx : (K).homologyι 0 (f y) = fibreProjection J D.algebras 0 w := by
    rw [fibreProjection_apply, hf, hw]
  obtain ⟨b, hb, _, hβ⟩ := fibreBockstein_mod_square J D.algebras dₚ hJ
    (markedGenerator_regular D) 0 (f y) w hx
  rw [Algebra.smul_def] at hb
  refine ⟨b, ⟨hb, hβ.trans (fibreProjection_apply J D.algebras 1 b)⟩, fun b' h => ?_⟩
  exact (isSMulRegular_algebraMap_iff (D.algebras.obj ⦋1⦌)).mpr (markedGenerator_regular D ⦋1⦌)
    (h.1.symm.trans hb)

private theorem difference_product (w w' : D.algebras.obj ⦋0⦌)
    (b b' : D.algebras.obj ⦋1⦌)
    (hb : δ 0 w = algebraMap B (D.algebras.obj ⦋1⦌) dₚ * b)
    (hb' : δ 0 w' = algebraMap B (D.algebras.obj ⦋1⦌) dₚ * b') :
    δ 0 (w * w') = algebraMap B (D.algebras.obj ⦋1⦌) dₚ *
      ((D.algebras.map (SimplexCategory.δ (0 : Fin 2))).hom w * b' +
       (D.algebras.map (SimplexCategory.δ (1 : Fin 2))).hom w' * b) := by
  let f := (D.algebras.map (SimplexCategory.δ (0 : Fin 2))).hom
  let g := (D.algebras.map (SimplexCategory.δ (1 : Fin 2))).hom
  have h (z : D.algebras.obj ⦋0⦌) : δ 0 z = f z - g z := by
    rw [diagonalDifferential_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      sub_eq_add_neg, f, g]
  have aux (a u v s t : D.algebras.obj ⦋1⦌) (hu : u - v = a * b)
      (hs : s - t = a * b') : u * s - v * t = a * (u * b' + t * b) := by
    rw [mul_add, mul_left_comm a u, mul_left_comm a t, ← hs, ← hu, mul_sub, mul_sub,
      mul_comm t u, mul_comm t v, sub_add_sub_cancel]
  rw [h, map_mul, map_mul]
  exact aux _ _ _ _ _ ((h w).symm.trans hb) ((h w').symm.trans hb')

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The degree-one Bockstein of functions
is a C-derivation with values in first fibre cohomology, for the module
structure given by multiplication by marked functions. -/
theorem markedBockstein_derivation :
    letI := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
    ∃ β : Derivation C Y ((K).homology 1), ∀ (y : Y) (w : D.algebras.obj ⦋0⦌),
      (red ⦋0⦌) w = (D.point ⦋0⦌).mark y →
      ∃! b : D.algebras.obj ⦋1⦌, δ 0 w = algebraMap B (D.algebras.obj ⦋1⦌) dₚ * b ∧
        (K).homologyι 1 (β y) = (K).pOpcycles 1 ((red ⦋1⦌) b) := by
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  obtain ⟨f, hf⟩ := markedBockstein_exists D
  refine ⟨Derivation.mk' f ?_, hf⟩
  intro y z
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((D.point ⦋0⦌).mark y)
  obtain ⟨w', hw'⟩ := Ideal.Quotient.mk_surjective ((D.point ⦋0⦌).mark z)
  obtain ⟨b, hb, hy⟩ := (hf y w hw).exists
  obtain ⟨b', hb', hz⟩ := (hf z w' hw').exists
  obtain ⟨t, ht, ht'⟩ := (hf (y * z) (w * w') (by rw [map_mul, map_mul, hw, hw'])).exists
  have hreg := (isSMulRegular_algebraMap_iff (D.algebras.obj ⦋1⦌)).mpr
    (markedGenerator_regular D ⦋1⦌)
  have he := hreg (ht.symm.trans (difference_product D w w' b b' hb hb'))
  have h0 := (D.compatible (SimplexCategory.δ (0 : Fin 2))).2 y w hw.symm
  have h1 := (D.compatible (SimplexCategory.δ (1 : Fin 2))).2 z w' hw'.symm
  apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
  change (K).homologyι 1 (f (y * z)) =
    (K).homologyι 1 (markedAction D 1 y (f z) + markedAction D 1 z (f y))
  rw [ht', he, map_add, map_mul, map_mul, ← h0, ← h1, map_add,
    markedAction_apply D 1 y _ _ hz, markedAction_apply D 1 z _ _ hy]
  exact ((K).pOpcycles 1).hom.map_add _ _

end Marking

section DegreeZero

open AdicCompletion

private theorem coefficientPowers (S U : Type u) [CommRing S] [CommRing U] [Algebra S U]
    (p n : ℕ) : (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S U) =
      (Ideal.span {(p : U)} ^ n • (⊤ : Submodule U U)).restrictScalars S := by
  have h : Ideal.span {(p : U)} = (Ideal.span {(p : S)}).map (algebraMap S U) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [h, ← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
    Submodule.restrictScalars_top]

/-- The p-adic module completion of U over S and its ring completion
use the same congruence at each precision. -/
private def coefficientCompletion (S U : Type u) [CommRing S] [CommRing U] [Algebra S U]
    (p : ℕ) : AdicCompletion (Ideal.span {(p : S)}) U ≃ₗ[S]
      AdicCompletion (Ideal.span {(p : U)}) U := by
  let I : Ideal S := Ideal.span {(p : S)}
  let J : Ideal U := Ideal.span {(p : U)}
  have he (n : ℕ) : (I ^ n • ⊤ : Submodule S U) =
      (J ^ n • (⊤ : Submodule U U)).restrictScalars S := coefficientPowers S U p n
  let e (n : ℕ) := Submodule.quotEquivOfEqRestrictScalars _ _ (he n)
  let f (n : ℕ) := (e n).symm.toLinearMap.comp ((eval J U n).restrictScalars S)
  have hf {m n : ℕ} (h : m ≤ n) : (transitionMap I U h).comp (f n) = f m := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := mk_surjective J U x
    change transitionMap I U h ((e n).symm (Submodule.Quotient.mk (a n))) =
      (e m).symm (Submodule.Quotient.mk (a m))
    rw [Submodule.quotEquivOfEqRestrictScalars_symm_mk,
      Submodule.quotEquivOfEqRestrictScalars_symm_mk]
    have hc : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule S U)] := by
      rw [he, SModEq.restrictScalars]
      exact a.property h
    exact hc.symm
  let g : AdicCompletion J U →ₗ[S] AdicCompletion I U := AdicCompletion.lift I f hf
  refine (LinearEquiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro x y h
    exact AdicCompletion.ext fun n => (e n).symm.injective (congrArg (eval I U n) h)
  · intro y
    obtain ⟨a, rfl⟩ := mk_surjective I U y
    have ha : IsAdicCauchy J U a.val := by
      intro m n h
      rw [← SModEq.restrictScalars S, ← he m]
      exact a.property h
    refine ⟨AdicCompletion.mk J U ⟨a.val, ha⟩, AdicCompletion.ext fun n => ?_⟩
    exact Submodule.quotEquivOfEqRestrictScalars_symm_mk _ _ (he n) (a n)

private theorem coefficientCompletion_of (S U : Type u) [CommRing S] [CommRing U] [Algebra S U]
    (p : ℕ) (x : U) :
    coefficientCompletion S U p (AdicCompletion.of (Ideal.span {(p : S)}) U x) =
      algebraMap U (AdicCompletion (Ideal.span {(p : U)}) U) x := by
  apply (coefficientCompletion S U p).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  apply AdicCompletion.ext
  intro n
  exact Submodule.quotEquivOfEqRestrictScalars_symm_mk _ _ (coefficientPowers S U p n) x

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (GlobalPrism.J G p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p

variable (G R p) in
/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. The completed coefficient module of
degree-zero forms is the coordinate ring of the Adams pullback. -/
def completedZeroFormsEquiv :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    AdicCompletion (Ideal.span {(p.val : C)}) (C ⊗[A₀] (⋀[R]^0 (KaehlerDifferential A₀ R))) ≃ₗ[C]
      Y := by
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  let e := (exteriorPower.zeroEquiv R (KaehlerDifferential A₀ R)).restrictScalars A₀
  let t := e.baseChange A₀ C _ _
  exact ((AdicCompletion.congr (Ideal.span {(p.val : C)}) t).restrictScalars C) ≪≫ₗ
    coefficientCompletion C (C ⊗[A₀] R) p.val

variable (D : MarkedDiagram N V p)
local notation "K" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D ⋙ cartierFibre J)
local notation "red" a:arg =>
  Ideal.Quotient.mk (Ideal.map (algebraMap B (D.algebras.obj a)) J)

/-- The structure map is an isomorphism precisely when the marking
identifies the pullback with the equalizer of the two reduced cofaces. -/
theorem markedStructure_bijective_iff (f : Y →ₗ[C] (K).homology 0)
    (hf : ∀ y : Y, (K).homologyι 0 (f y) = (K).pOpcycles 0 ((D.point ⦋0⦌).mark y)) :
    Function.Bijective f ↔ Function.Injective (D.point ⦋0⦌).mark ∧
      ∀ w : D.algebras.obj ⦋0⦌, (red ⦋1⦌) (diagonalDifferential D.algebras 0 w) = 0 →
        (red ⦋0⦌) w ∈ Set.range (D.point ⦋0⦌).mark := by
  have hι := (ModuleCat.mono_iff_injective ((K).homologyι 0)).mp inferInstance
  have hp := (ModuleCat.mono_iff_injective ((K).pOpcycles 0)).mp inferInstance
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun x y h => hi (hι ?_), fun w hw => ?_⟩
    · rw [hf, hf, h]
    · obtain ⟨z, hz⟩ := (mem_fibreHomology_iff J D.algebras 0 w).mpr hw
      obtain ⟨y, rfl⟩ := hs z
      exact ⟨y, hp ((hf y).symm.trans hz)⟩
  · rintro ⟨hi, hr⟩
    refine ⟨fun x y h => hi (hp ?_), fun z => ?_⟩
    · rw [← hf, ← hf, h]
    · obtain ⟨r, hrz⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles 0)).mp inferInstance
        ((K).homologyι 0 z)
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective
        (I := (J).map (algebraMap B (D.algebras.obj ⦋0⦌))) r
      obtain ⟨y, hy⟩ := hr w ((mem_fibreHomology_iff J D.algebras 0 w).mp ⟨z, hrz.symm⟩)
      exact ⟨y, hι (by rw [hf, hy]; exact hrz)⟩

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. Reduction of the degree-zero comparison
to descent of ordinary functions through the marked equalizer. -/
theorem affine_hodgeTate_zero_of_equalizer (hi : Function.Injective (D.point ⦋0⦌).mark)
    (hr : ∀ w : D.algebras.obj ⦋0⦌, (red ⦋1⦌) (diagonalDifferential D.algebras 0 w) = 0 →
      (red ⦋0⦌) w ∈ Set.range (D.point ⦋0⦌).mark) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let Ω₀ := TensorProduct A₀ C (⋀[R]^0 (KaehlerDifferential A₀ R))
    let L := linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(0 : ℤ))
    Nonempty ((AdicCompletion (Ideal.span {(p.val : C)}) Ω₀ ⊗[C] L) ≃ₗ[C]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj
        ((scalarExtension (Ideal.Quotient.mk J)).obj (affineComplex D.algebras)) :
          ModuleCat.{u} C)) := by
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  intro Ω₀ L
  obtain ⟨f, hf⟩ := (markedStructure_existsUnique D).exists
  let e := LinearEquiv.ofBijective f ((markedStructure_bijective_iff D f hf).mpr ⟨hi, hr⟩)
  exact ⟨TensorProduct.rid C _ ≪≫ₗ completedZeroFormsEquiv G R p ≪≫ₗ e ≪≫ₗ
    (diagonalFibreHomologyIso D 0).symm.toLinearEquiv⟩

end DegreeZero

section OneForms

/-- Extend a map out of a finite projective module by extending its
coordinates to the completed coefficient algebra. The target module
itself need not have any completeness property. -/
private theorem extendProjectiveForms {A R S U H M : Type u} [CommRing A] [CommRing R]
    [CommRing S] [CommRing U] [Algebra A R] [Algebra A S] [Algebra S U]
    [AddCommGroup H] [Module S H] [Module R H]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower A R M]
    [Module.Finite R M] [Module.Projective R M] (I : Ideal S)
    (u : AdicCompletion I (S ⊗[A] R) →ₗ[S] U) (m : U →ₐ[S] Module.End S H)
    (hu : ∀ t h, m (u (AdicCompletion.of I _ (1 ⊗ₜ[A] t))) h = (t : R) • h)
    (k : M →ₗ[R] H) :
    ∃ σ : AdicCompletion I (S ⊗[A] M) →ₗ[S] H, ∀ x : M,
      σ (AdicCompletion.of I _ (1 ⊗ₜ[A] x)) = k x := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := Pi.basisFun R (Fin n)
  let a (i : Fin n) := (e.coord i).comp g
  let b (i : Fin n) := f (e i)
  have hs (x : M) : ∑ i, a i x • b i = x := by
    have h := congrArg f (e.sum_repr (g x))
    rw [map_sum, ← LinearMap.comp_apply, hfg, LinearMap.id_apply] at h
    simp only [map_smul] at h
    exact h
  let c (i : Fin n) := ((a i).restrictScalars A).baseChange S
  let v (i : Fin n) := (AdicCompletion.map I (c i)).restrictScalars S
  let w (i : Fin n) := (LinearMap.applyₗ (R := S) (k (b i))).comp m.toLinearMap
  refine ⟨∑ i, (w i).comp (u.comp (v i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  conv_rhs => rw [← hs x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change m (u (AdicCompletion.map I (c i) (AdicCompletion.of I _ (1 ⊗ₜ[A] x)))) (k (b i)) =
    k (a i x • b i)
  rw [AdicCompletion.map_of, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
    hu, map_smul]

private theorem continuousOneFormLift {A R S U H : Type u} [CommRing A] [CommRing R]
    [CommRing S] [CommRing U] [Algebra A R] [Algebra A S] [Algebra S U]
    [Module.Finite R (KaehlerDifferential A R)] [Module.Projective R (KaehlerDifferential A R)]
    [AddCommGroup H] [Module S H] (I : Ideal S)
    (u : AdicCompletion I (S ⊗[A] R) →ₗ[S] U) (r : R →+* U)
    (hu : ∀ t, u (AdicCompletion.of I _ (1 ⊗ₜ[A] t)) = r t)
    (hr : ∀ a, r (algebraMap A R a) = algebraMap S U (algebraMap A S a))
    (m : U →ₐ[S] Module.End S H) (β : U →ₗ[S] H)
    (hβ : ∀ y z, β (y * z) = m y (β z) + m z (β y)) :
    ∃ σ : AdicCompletion I (S ⊗[A] (⋀[R]^1 (KaehlerDifferential A R))) →ₗ[S] H, ∀ x t : R,
      σ (AdicCompletion.of I _
        (1 ⊗ₜ[A] (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A R x)))) =
        m (r t) (β (r x)) := by
  let := Module.compHom H (algebraMap A S)
  let := Module.compHom H (m.toRingHom.comp r)
  let : IsScalarTower A R H := IsScalarTower.of_algebraMap_smul fun a v => by
    change m (r (algebraMap A R a)) v = (algebraMap A S a) • v
    rw [hr, m.commutes]
    rfl
  let l : R →ₗ[A] H :=
    { toFun := fun x => β (r x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        change β (r (a • x)) = (algebraMap A S a) • β (r x)
        rw [Algebra.smul_def, map_mul r, hr, ← Algebra.smul_def, map_smul] }
  let d := Derivation.mk' l (by
    intro x y
    change β (r (x*y)) = m (r x) (β (r y)) + m (r y) (β (r x))
    rw [map_mul, hβ])
  let e := exteriorPower.oneEquiv R (KaehlerDifferential A R)
  let k := d.liftKaehlerDifferential.comp e.toLinearMap
  let := Module.Finite.equiv e.symm
  let := Module.Projective.of_equiv e.symm
  obtain ⟨σ, hσ⟩ := extendProjectiveForms I u m (fun t h => by rw [hu]; rfl) k
  refine ⟨σ, fun x t => ?_⟩
  rw [hσ, map_smul,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_ιMulti,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
variable (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "Bₚ" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A Bₚ) (GlobalPrism.J G p)
local notation "C" => Bₚ ⧸ J
local notation "Y" => adamsPullback G R p
local notation "K" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D ⋙ cartierFibre J)
local notation "red" a:arg =>
  Ideal.Quotient.mk (Ideal.map (algebraMap Bₚ (D.algebras.obj a)) J)
local notation "rₚ" => pullbackCoordinate G R p

private theorem pullbackCoordinate_base (x : A₀) :
    rₚ (algebraMap A₀ R x) = algebraMap C Y (completedResidue G p x) := by
  let := (completedResidue G p).toAlgebra
  let Z := C ⊗[A₀] R
  let Z' := AdicCompletion (Ideal.span {(p.val : Z)}) Z
  rw [show rₚ (algebraMap A₀ R x) = algebraMap Z Z' (algebraMap A₀ Z x) from
    congrArg (algebraMap Z Z')
      ((Algebra.TensorProduct.includeRight (A := C) (B := R)).commutes x)]
  rw [IsScalarTower.algebraMap_apply A₀ C Z, ← IsScalarTower.algebraMap_apply C Z Z']
  rfl

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. A C-linear map on continuous
one-forms obtained by extending the algebraic derivation. In the
chosen orientation the representative for t dx is the marking of t
times the divided coboundary of a lift of x. -/
theorem markedContinuousOneForms :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let M := C ⊗[A₀] (⋀[R]^1 (KaehlerDifferential A₀ R))
    let I := Ideal.span {(p.val : C)}
    ∃ σ : AdicCompletion I M →ₗ[C] (K).homology 1,
      ∀ (x : R) (w : D.algebras.obj ⦋0⦌), (red ⦋0⦌) w = (D.point ⦋0⦌).mark (rₚ x) →
        ∃ b : D.algebras.obj ⦋1⦌,
          diagonalDifferential D.algebras 0 w =
            algebraMap Bₚ (D.algebras.obj ⦋1⦌) (algebraMap A Bₚ (N.d p)) * b ∧
          ∀ t : R, (K).homologyι 1 (σ (AdicCompletion.of I M (1 ⊗ₜ[A₀]
            (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x))))) =
            (K).pOpcycles 1 ((D.point ⦋1⦌).mark (rₚ t) * (red ⦋1⦌) b) := by
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  intro M I
  let : Algebra.Smooth A₀ R := V.smooth
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  let Z := C ⊗[A₀] R
  let u : AdicCompletion I Z →ₗ[C] Y := (coefficientCompletion C Z p.val).toLinearMap
  have hu (x : R) : u (AdicCompletion.of I Z (1 ⊗ₜ[A₀] x)) = rₚ x :=
    coefficientCompletion_of C Z p.val (1 ⊗ₜ[A₀] x)
  obtain ⟨β, hβ⟩ := markedBockstein_derivation D
  obtain ⟨σ, hσ⟩ := continuousOneFormLift (A := A₀) I u rₚ hu pullbackCoordinate_base
    (markedAction D 1) β.toLinearMap (fun y z => β.leibniz y z)
  refine ⟨σ, fun x w hw => ?_⟩
  obtain ⟨b, hb, h⟩ := (hβ (rₚ x) w hw).exists
  refine ⟨b, hb, fun t => ?_⟩
  rw [hσ]
  exact markedAction_apply D 1 (rₚ t) _ _ h

end OneForms

end Masullo.ADIV.PrimeComparison
