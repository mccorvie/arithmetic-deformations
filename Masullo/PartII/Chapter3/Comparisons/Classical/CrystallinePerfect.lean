module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import Mathlib.CategoryTheory.Monoidal.Tor
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeTorAmplitude
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.Homology.Perfect.BaseChange
import StacksFrontier.Homology.Perfect.LargeUniverse
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
ADIV v1, Theorem 5.3.1, pp. 30–31, and Complete, Theorem II.3.8.2.1, p. 208.
The finite scalar extensions of the global crystalline source use the ordinary
map A → B → S → S/pᵐ. Reduction of the completion identifies these with
successive quotients by I and pᵐ. Both steps are perfect, including at m = 0.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits StacksDraft.Perfect
attribute [local instance] HasDerivedCategory.standard

universe u

section PerfectQuotient

variable {R T : Type u} [CommRing R] [CommRing T]

private theorem perfect_free_single (R : Type u) [CommRing R] :
    IsPerfect (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  let U := ModuleCat.of R R
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj U
  have h (i : ℤ) : Module.Finite R (K.X i) ∧ Module.Projective R (K.X i) := by
    by_cases hi : i = 0
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).symm.toLinearEquiv
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e⟩
    · have : Subsingleton (K.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 U i hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨K, 0, 0, inferInstance, inferInstance, fun i => (h i).1, fun i => (h i).2, ⟨Iso.refl _⟩⟩

private theorem perfect_quotient (I : Ideal R)
    (hI : I = ⊥ ∨ ∃ d : R, IsLeftRegular d ∧ I = Ideal.span {d}) :
    IsPerfectModule (R := R) (R ⧸ I) := by
  let U := ModuleCat.of R R
  let V := ModuleCat.of R (R ⧸ I)
  let F := HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0
  refine isPerfect_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app V) ?_
  rcases hI with h | ⟨d, hd, rfl⟩
  · exact isPerfect_of_iso (DerivedCategory.Q.mapIso
      (F.mapIso (Submodule.quotEquivOfEqBot I h).toModuleIso)) (perfect_free_single R)
  let J := Ideal.span {d}
  let f : U ⟶ U := ModuleCat.ofHom (LinearMap.mulLeft R d)
  let g : U ⟶ ModuleCat.of R (R ⧸ J) := ModuleCat.ofHom J.mkQ
  have hex : Function.Exact f g := by
    intro x
    change Ideal.Quotient.mk J x = 0 ↔ ∃ y, d * y = x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  let C := ShortComplex.mk f g (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)
  have hc : C.ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex hd J.mkQ_surjective
  have : Mono C.f := hc.mono_f
  have : Epi C.g := hc.epi_g
  exact (isPerfect_of_distinguished _ (DerivedCategory.triangleOfSES_distinguished (hc.map F))).1
    (perfect_free_single R) (perfect_free_single R)

-- Apply perfect-complex transitivity to the complex concentrated in degree zero.
private theorem perfect_restrict (f : R →+* T)
    (hf : letI := f.toAlgebra; IsPerfectModule (R := R) T)
    (M : ModuleCat.{u} T) (hM : IsPerfectModule (R := T) M) :
    IsPerfectModule (R := R) ((ModuleCat.restrictScalars f).obj M) := by
  let F := ModuleCat.restrictScalars.{u} f
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} T) 0).obj M
  have hK : IsPerfect (DerivedCategory.Q.obj K) :=
    isPerfect_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm hM
  exact isPerfect_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (F.obj M) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app M).symm)
    (isPerfect_restrictScalars_of_isPerfectModule f hf K hK)

private theorem perfect_transport {V : Type u} [CommRing V]
    (f : R →+* T) (g : R →+* V) (e : T ≃+* V) (he : e.toRingHom.comp f = g)
    (hf : letI := f.toAlgebra; IsPerfectModule (R := R) T) :
    letI := g.toAlgebra
    IsPerfectModule (R := R) V := by
  let := f.toAlgebra
  let := g.toAlgebra
  let i : T ≃ₐ[R] V := AlgEquiv.ofCommutes e (RingHom.congr_fun he)
  exact isPerfect_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
    i.symm.toLinearEquiv.toModuleIso) hf

end PerfectQuotient

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation "ρ" => Ideal.quotientMap IB aB (Ideal.le_comap_map (I := G.I))
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "red" m:arg => Ideal.Quotient.mk (pIdeal S ^ m)
local notation:max "aRed" m:arg => RingHom.comp (red m) (RingHom.comp π aB)

section Reduction

private theorem reduction_le (m : ℕ) : pIdeal A₀ ^ m ≤ (pIdeal S ^ m).comap ρ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]

private theorem reduction_bijective (N : Normalization G) (m : ℕ)
    (h : pIdeal A₀ ^ m ≤ (pIdeal S ^ m).comap ρ) :
    Function.Bijective (Ideal.quotientMap (pIdeal S ^ m) ρ h) := by
  obtain ⟨σ, hσ⟩ := crystallineBase_completion p N
  let j := algebraMap A₀ (AdicCompletion (pIdeal A₀) A₀)
  let L := (pIdeal A₀).map j
  have hj : pIdeal A₀ ^ m ≤ (L ^ m).comap j := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  let e := RingEquiv.ofBijective (Ideal.quotientMap (L ^ m) j hj)
    (AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton _) m)
  have hL : pIdeal S ^ m = (L ^ m).map σ.toRingHom := by
    dsimp only [L]
    rw [Ideal.map_pow, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  let t := e.trans (Ideal.quotientEquiv (L ^ m) (pIdeal S ^ m) σ hL)
  have ht : t.toRingHom = Ideal.quotientMap (pIdeal S ^ m) ρ h := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.quotientEquiv_mk _ _ σ hL (j y)).trans
      (congrArg (red m) (RingHom.congr_fun hσ y))
  rw [← ht]
  exact t.bijective

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At every precision the ordinary map A/I → S
induces an equivalence (A/I)/pᵐ ≃ S/pᵐ. -/
public def crystallineBaseModEquiv (N : Normalization G) (m : ℕ) :
    (A₀ ⧸ pIdeal A₀ ^ m) ≃+* (S ⧸ pIdeal S ^ m) :=
  RingEquiv.ofBijective _ (reduction_bijective p N m (reduction_le p m))

/-- The equivalence is induced by the ordinary coefficient map on A/I. -/
public theorem crystallineBaseModEquiv_mk (N : Normalization G) (m : ℕ) (x : A₀) :
    crystallineBaseModEquiv p N m (Ideal.Quotient.mk _ x) = red m (ρ x) :=
  Ideal.quotientMap_mk (H := reduction_le (G := G) p m)

/-- The map from A is exactly the composite used by `crystallineSourceModIso`. -/
public theorem crystallineBaseModEquiv_comp (N : Normalization G) (m : ℕ) :
    (crystallineBaseModEquiv p N m).toRingHom.comp
      ((Ideal.Quotient.mk (pIdeal A₀ ^ m)).comp (Ideal.Quotient.mk G.I)) = aRed m :=
  RingHom.ext fun x => (crystallineBaseModEquiv_mk p N m (Ideal.Quotient.mk G.I x)).trans
    (congrArg (red m) Ideal.quotientMap_mk)

/-- The equivalences commute with all maps from a finer to a coarser precision. -/
public theorem crystallineBaseModEquiv_transition (N : Normalization G) {m n : ℕ} (h : n ≤ m) :
    (Ideal.Quotient.factorPow (pIdeal S) h).comp (crystallineBaseModEquiv p N m).toRingHom =
      (crystallineBaseModEquiv p N n).toRingHom.comp (Ideal.Quotient.factorPow (pIdeal A₀) h) := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (congrArg (Ideal.Quotient.factorPow (pIdeal S) h)
    (crystallineBaseModEquiv_mk p N m y)).trans (crystallineBaseModEquiv_mk p N n y).symm

end Reduction

section Perfection

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. S is perfect over B via the ordinary
projection. A regular generator stays regular by flatness of completion. -/
public theorem crystallineBase_perfect (N : Normalization G) :
    IsPerfectModule (R := B) S := by
  apply perfect_quotient
  rcases N.principal with h | ⟨d, hd, he⟩
  · exact Or.inl (by rw [h, Ideal.map_bot])
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  refine Or.inr ⟨aB d, hd.isSMulRegular.of_flat («S» := B), ?_⟩
  rw [he, Ideal.map_span, Set.image_singleton]

private theorem ordinary_power_regular (N : Normalization G) (m : ℕ) :
    IsLeftRegular ((p.val : A₀) ^ m) := by
  let : IsAddTorsionFree A₀ := N.torsionFree
  have hr : IsLeftRegular (p.val : A₀) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  exact hr.pow m

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The finite coefficient ring of
`crystallineSourceModIso` is perfect over A for its specified scalar map
A → B → S → S/pᵐ, also when I = 0 or p is invertible. -/
public theorem crystallineSourceMod_perfect (N : Normalization G) (m : ℕ) :
    letI := (aRed m).toModule
    IsPerfectModule (R := A) (S ⧸ pIdeal S ^ m) := by
  let M := ModuleCat.of A₀ (A₀ ⧸ pIdeal A₀ ^ m)
  have hM : IsPerfectModule (R := A₀) M :=
    perfect_quotient _ (.inr ⟨_, ordinary_power_regular p N m, Ideal.span_singleton_pow _ _⟩)
  exact perfect_transport _ _ (crystallineBaseModEquiv p N m)
    (crystallineBaseModEquiv_comp p N m)
    (perfect_restrict (Ideal.Quotient.mk G.I) (perfect_quotient G.I N.principal) M hM)

end Perfection

section Discrete

open CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

variable {R T : Type u} [CommRing R] [CommRing T] (r : R →+* T)
-- Use the two adjunctions and the fully faithful embedding of modules
-- in degree zero to detect ordinary base change by derived base change.
private theorem ordinary_map_isIso {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (hg : IsIso ((scalarExtension r).map ((DerivedCategory.singleFunctor _ 0).map g))) :
    IsIso ((ModuleCat.extendScalars r).map g) := by
  let D := totalDerivedExtensionScalars.{u,u,0} r
  let L := ModuleCat.extendScalars.{u,u,u} r
  let U := ModuleCat.restrictScalars.{u} r
  let sR := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  let sT := DerivedCategory.singleFunctor (ModuleCat.{u} T) 0
  apply isIso_of_coyoneda_map_bijective
  intro Y
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} r
  let b := D.adjunction
  let i := (U.mapDerivedCategorySingleFunctor 0).app Y
  let j := Functor.FullyFaithful.ofFullyFaithful (sR)
  let e (Z : ModuleCat.{u} R) :
      (L.obj Z ⟶ Y) ≃ ((scalarExtension r).obj (sR.obj Z) ⟶ sT.obj Y) :=
    (a.homEquiv Z Y).trans (j.homEquiv.trans
      (i.symm.homToEquiv.trans (b.homEquiv _ _).symm))
  have he (k : L.obj N ⟶ Y) :
      e M (L.map g ≫ k) = (scalarExtension r).map (sR.map g) ≫ e N k := by
    change (b.homEquiv _ _).symm (sR.map (a.homEquiv M Y (L.map g ≫ k)) ≫ i.inv) =
      D.functor.map (sR.map g) ≫
        (b.homEquiv _ _).symm (sR.map (a.homEquiv N Y k) ≫ i.inv)
    rw [a.homEquiv_naturality_left, Functor.map_comp, Category.assoc, b.homEquiv_naturality_left_symm]
  apply (Function.Bijective.of_comp_iff' (e M).bijective _).mp
  change Function.Bijective (fun k => e M (L.map g ≫ k))
  rw [funext he]
  exact ((isIso_iff_coyoneda_map_bijective _).mp hg _).comp (e N).bijective

private theorem comparison_of_flat_map {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (hM : Module.Flat R M) (hg : IsIso ((scalarExtension r).map ((DerivedCategory.singleFunctor _ 0).map g))) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} r).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N)) := by
  let D := totalDerivedExtensionScalars.{u,u,0} r
  let L := ModuleCat.extendScalars.{u,u,u} r
  let s := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  have hi : IsIso (L.map g) := ordinary_map_isIso r g hg
  have hj : IsIso ((L.mapHomologicalComplex (.up ℤ)).map (s.map g)) :=
    (NatIso.isIso_map_iff (HomologicalComplex.singleMapHomologicalComplex (L) (.up ℤ) 0) g).mpr
      (by dsimp only [Functor.comp_map]; infer_instance)
  have hc : IsIso (D.comparison.app (s.obj M)) :=
    D.comparison_isIso_of_kFlat _ (AlgebraicGeometry.BaseChangeTorAmplitude.single_kFlat_of_flat M hM)
  have hl : IsIso ((Q ⋙ D.functor).map (s.map g)) := hg
  have ht : IsIso ((Q ⋙ D.functor).map (s.map g) ≫ D.comparison.app (s.obj N)) := by
    rw [D.comparison.naturality]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hc (Functor.map_isIso Q
      ((L.mapHomologicalComplex (.up ℤ)).map (s.map g)))
  exact IsIso.of_isIso_comp_left ((Q ⋙ D.functor).map (s.map g)) _

open MonoidalCategory

-- Read the positive homology of a tensored projective resolution as
-- negative cohomology of the derived extension, restricted back to R.
private theorem tor_zero_of_comparison (M : ModuleCat.{u} R)
    (hc : IsIso ((totalDerivedExtensionScalars.{u,u,0} r).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M))) (i : ℕ) (hi : 0 < i) :
    IsZero (((Tor (ModuleCat.{u} R) i).obj
      ((ModuleCat.restrictScalars r).obj (ModuleCat.of T T))).obj M) := by
  let D := totalDerivedExtensionScalars.{u,u,0} r
  let L := ModuleCat.extendScalars.{u,u,u} r
  let U := ModuleCat.restrictScalars.{u} r
  let F := tensorLeft (U.obj (ModuleCat.of T T))
  let P := projectiveResolution M
  let K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  let W := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (U.obj (L.obj M))
  let s := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  have : IsIso (D.comparison.app P.cochainComplex) :=
    D.comparison_isIso_of_projective P.cochainComplex 0
  let e : Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} T) 0).obj (L.obj M) :=
    (asIso (D.comparison.app P.cochainComplex)).symm ≪≫ D.functor.mapIso (asIso (Q.map P.π')) ≪≫
      asIso (D.comparison.app (s.obj M)) ≪≫
      Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app M)
  let t : L ⋙ U ≅ F := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let j : Q.obj (K.extend ComplexShape.embeddingDownNat) ≅ W :=
    Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso F P.complex
      ComplexShape.embeddingDownNat) ≪≫
    Q.mapIso ((Functor.mapHomologicalComplexCompIso t (.up ℤ)).symm.app P.cochainComplex) ≪≫
    U.mapDerivedCategoryFactors.symm.app _ ≪≫ U.mapDerivedCategory.mapIso e ≪≫
    (U.mapDerivedCategorySingleFunctor 0).app (L.obj M)
  apply (DerivedCategory.isZero_of_isGE W 0 (-(i : ℤ)) (by omega)).of_iso
  exact P.isoLeftDerivedObj F i ≪≫
    (K.extendHomologyIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f i)).symm ≪≫
    (DerivedCategory.homologyFunctorFactors _ (-(i : ℤ))).symm.app _ ≪≫
    (DerivedCategory.homologyFunctor _ (-(i : ℤ))).mapIso j

end Discrete

section FiniteCharts

open AlgebraicGeometry CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry

local notation:max "pComp" T:arg => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)
local notation:max "η" T:arg => completionUnit (pIdeal T) (Submodule.fg_span_singleton _)

-- A map inverted by derived p-completion already becomes invertible after
-- extension to any target where p is nilpotent.
private theorem finite_inverts {T : Type u} [CommRing T] (r : A →+* T)
    (hp : IsNilpotent (p.val : T)) {X Y : DerivedCategory (ModuleCat.{u} A)} (g : X ⟶ Y)
    (hg : IsIso ((pComp A).map g)) : IsIso ((scalarExtension r).map g) := by
  let L := scalarExtension r
  have h (Z) : IsIso (L.map ((η A).app Z)) := isIso_scalarExtension_pCompletion_unit p r hp Z
  have e : L.map g ≫ L.map ((η A).app Y) =
      L.map ((η A).app X) ≫ L.map ((pComp A).map g) := by
    rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map ((η A).naturality g)
  have : IsIso (L.map g ≫ L.map ((η A).app Y)) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right (L.map g) (L.map ((η A).app Y))

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (C : DiagonalChart f) (a : ℕ)

local notation "E" => C.envelope a N
local notation "Ê" => C.completedEnvelope a N

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The canonical A-linear map from the diagonal
envelope to the factorial completion occurring in the global diagram. -/
@[expose] public def crystallineChartMap : ModuleCat.of A E ⟶ ModuleCat.of A Ê :=
  let g : E →ₐ[A] Ê := { (C.precisionSystem a N).of with commutes' := fun _ => rfl }
  ModuleCat.ofHom g.toLinearMap

-- Use the same generators and polynomial λ-structure so the two jet maps
-- are choices from the same unique-existence statement.
private theorem chart_completeMap [Smooth f] :
    IsIso (completeMap p (algebraMap A E) (C.precisionSystem a N).of) := by
  let := (openScalars f C.U).toAlgebra
  have hs : (openScalars f C.U).Smooth :=
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  have hv : Algebra.adjoin A₀ (C.V : Set Γ(X, C.U)) = ⊤ := by
    have hr : (MvPolynomial.aeval (R := A₀) (Subtype.val : C.V → Γ(X, C.U))).range = ⊤ :=
      (AlgHom.range_eq_top _).mpr C.generates
    rwa [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype, Finset.setOfPred_mem] at hr
  let V : Chart G Γ(X, C.U) :=
    { smooth := hs
      generators := C.V
      generate := hv
      toric := fun i => C.polynomialLambda i N
      adams := fun i k hk => (C.lambda_exists i N).exists.choose_spec ⟨k, Nat.pos_of_ne_zero hk⟩ }
  have e : C.precisionSystem a N = V.factorialSystem N a := by rfl
  rw [e]
  exact p_factorial N V p a

private theorem chart_map_complete [Smooth f] :
    IsIso ((pComp A).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (crystallineChartMap N C a))) :=
  chart_completeMap p N C a

/-- Paper: Complete Lemma II.3.7.1.1, p. 201, applied to Theorem 5.3.1, p. 30.
The completed chart and the flat diagonal envelope agree after derived
extension along the finite map of the global source. -/
public theorem crystallineSourceMod_chartMap_isIso [Smooth f] (m : ℕ) :
    IsIso ((scalarExtension (aRed m)).map
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (crystallineChartMap N C a))) := by
  refine finite_inverts p _ ?_ _ (chart_map_complete p N C a)
  refine ⟨m, ?_⟩
  rw [← map_natCast (red m), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)

/-- The canonical map from derived to ordinary scalar extension is invertible
on each completed chart, for the actual finite map of the crystalline source. -/
public theorem crystallineSourceMod_chart_comparison [Smooth f] (m : ℕ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (aRed m)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A Ê))) :=
  comparison_of_flat_map (aRed m) (crystallineChartMap N C a) (C.envelope_flat a N)
    (crystallineSourceMod_chartMap_isIso p N C a m)

/-- Every positive Tor group of S/pᵐ with the completed chart vanishes. -/
public theorem crystallineSourceMod_chart_tor [Smooth f] (m i : ℕ) (hi : 0 < i) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj ((ModuleCat.restrictScalars (aRed m)).obj
      (ModuleCat.of (S ⧸ pIdeal S ^ m) (S ⧸ pIdeal S ^ m)))).obj (ModuleCat.of A Ê)) :=
  tor_zero_of_comparison (aRed m) (ModuleCat.of A Ê)
    (crystallineSourceMod_chart_comparison p N C a m) i hi

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At every finite precision the derived
extension of the full completed diagram is the ordinary extension in
degree zero, naturally for all chart refinements and simplex maps. -/
public def crystallineSourceMod_diagramIso (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] (m : ℕ) :
    PrismaticOpen.completedDiagram f N ⋙ DerivedCategory.singleFunctor _ 0 ⋙
      scalarExtension (aRed m) ≅
    PrismaticOpen.completedDiagram f N ⋙ ModuleCat.extendScalars (aRed m) ⋙
      DerivedCategory.singleFunctor _ 0 := by
  let F := PrismaticOpen.completedDiagram f N
  let L := ModuleCat.extendScalars.{u,u,u} (aRed m)
  let s := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let D := totalDerivedExtensionScalars.{u,u,0} (aRed m)
  let c := Functor.whiskerLeft (F ⋙ s) D.comparison
  have h (i : DiagonalChart f × SimplexCategory) : IsIso (c.app i) :=
    crystallineSourceMod_chart_comparison p N i.1 i.2.len m
  have := NatIso.isIso_of_isIso_app c
  let e := asIso c
  exact e ≪≫ Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
    (HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0) DerivedCategory.Q)

end FiniteCharts

end Masullo.ADIV.PrimeComparison
