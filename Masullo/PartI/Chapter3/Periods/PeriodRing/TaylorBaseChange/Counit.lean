module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.RingTheory.Regular.Flat

/-!
# Derived extension through a common principal quotient

Complete, Theorem I.3.5.3.1, p. 102, proof of the first equivalence.
Let f : R → S induce an isomorphism modulo r, where r and f(r) are
regular. The derived counit S ⊗ᴸ_R Y → Y becomes invertible over every
S-algebra annihilating r. We use unbounded derived categories throughout.
-/

noncomputable section
namespace Masullo.ADII.Hab.TaylorBaseChange

open CategoryTheory CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section Adjunctions

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {L : C ⥤ D} {U : D ⥤ C} {T : D ⥤ E} {V : E ⥤ D}

private theorem map_counit_iso (a : L ⊣ U) (b : T ⊣ V) (M : D)
    (h : ∀ N, Function.Bijective (U.map : (M ⟶ V.obj N) → _)) :
    IsIso (T.map (a.counit.app M)) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (b.homEquiv (L.obj (U.obj M)) N).trans (a.homEquiv _ _)
  have he (x : T.obj M ⟶ N) :
      e (T.map (a.counit.app M) ≫ x) = U.map (b.homEquiv _ _ x) := by
    dsimp only [e, Equiv.trans_apply]
    rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right,
      ← a.homEquiv_symm_id]
    dsimp only [Functor.id_obj]
    rw [Equiv.apply_symm_apply, Category.id_comp]
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  have eq : (e ∘ fun x => T.map (a.counit.app M) ≫ x) =
      (U.map ∘ b.homEquiv M N) := funext he
  rw [eq]
  exact (h N).comp (b.homEquiv M N).bijective

end Adjunctions

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]

local notation "U(" f ")" => ModuleCat.restrictScalars f
local notation "E(" f ")" => ModuleCat.extendScalars f

section Ordinary

-- An R-linear map into a module killed by r already respects all S-scalars.
private theorem restrict_bijective (f : R →+* S) (r : R)
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b) (M N : ModuleCat.{0} S)
    (hN : ∀ y : N, f r • y = 0) :
    Function.Bijective ((U(f)).map : (M ⟶ N) → _) := by
  refine ⟨(U(f)).map_injective, fun u => ?_⟩
  let w : M →+ N := u.hom.toAddMonoidHom
  have hu (a : R) (x : M) : w (f a • x) = f a • w x :=
    u.hom.map_smul a x
  let v : M →ₗ[S] N :=
    { toFun := w
      map_add' := fun x y => u.hom.map_add x y
      map_smul' := fun s x => by
        obtain ⟨a, b, rfl⟩ := hd s
        change w ((f a + f r * b) • x) = (f a + f r * b) • w x
        rw [add_smul, mul_smul, map_add, hu, hu, hN, add_smul, mul_smul, hN] }
  exact ⟨ModuleCat.ofHom v, rfl⟩

private theorem ordinary_counit (f : R →+* S) (r : R)
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b) (g : S →+* B) (hg : g (f r) = 0)
    (M : ModuleCat.{0} S) :
    IsIso ((E(g)).map ((ModuleCat.extendRestrictScalarsAdj f).counit.app M)) := by
  apply map_counit_iso (ModuleCat.extendRestrictScalarsAdj f)
    (ModuleCat.extendRestrictScalarsAdj g)
  intro N
  apply restrict_bijective f r hd
  intro y
  rw [ModuleCat.restrictScalars.smul_def, hg, zero_smul]
  rfl

private theorem complex_counit (f : R →+* S) (r : R)
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b) (g : S →+* B) (hg : g (f r) = 0)
    (P : CochainComplex (ModuleCat.{0} S) ℤ) :
    IsIso (((E(g)).mapHomologicalComplex (.up ℤ)).map
      (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).counit.app P)) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro i
  exact ordinary_counit f r hd g hg (P.X i)

end Ordinary

section Derived

-- Both comparisons on the left of the composition formula must be kept
-- together. The first one alone need not be an isomorphism.
private theorem composite_comparison (f : R →+* S) (g : S →+* B)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app K)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map
        ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K) ≫
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app
        (((E(f)).mapHomologicalComplex (.up ℤ)).obj K)) := by
  erw [← isIso_comp_right_iff _ ((extensionOfScalarsComplexComp.{0,0} f g).inv.app K),
    Category.assoc, totalDerivedExtensionScalarsComp_comparison]
  exact IsIso.comp_isIso' inferInstance hc

private theorem derived_counit_on_complex (f : R →+* S) (r : R)
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b) (g : S →+* B) (hg : g (f r) = 0)
    (P : CochainComplex (ModuleCat.{0} S) ℤ) (hP : P.KFlat)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app
      (((U(f)).mapHomologicalComplex (.up ℤ)).obj P))) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map
      ((totalDerivedExtensionScalars.{0,0,0} f).adjunction.counit.app
        (DerivedCategory.Q.obj P))) := by
  let F := totalDerivedExtensionScalars.{0,0,0} f
  let G := totalDerivedExtensionScalars.{0,0,0} g
  let K := ((U(f)).mapHomologicalComplex (.up ℤ)).obj P
  let c := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).counit.app P
  let i := (U(f)).mapDerivedCategoryFactors.inv.app P
  have hi : IsIso i := inferInstance
  have he : F.functor.map i ≫ F.adjunction.counit.app (DerivedCategory.Q.obj P) =
      F.comparison.app K ≫ DerivedCategory.Q.map c :=
    @derivedExtensionScalarsAdjunction_counit_app.{0,0,0} _ _ _ _ _ _ _ F.functor
      F.comparison F.isLeftDerived P
  have hG := G.comparison_isIso_of_kFlat P hP
  have h₁ := composite_comparison f g K hc
  have h₂ : IsIso ((extensionOfScalarsComplexGeneral.{0,0,0} g).map c) :=
    have : IsIso (((E(g)).mapHomologicalComplex (.up ℤ)).map c) :=
      complex_counit f r hd g hg P
    DerivedCategory.Q.map_isIso _
  change IsIso (G.functor.map (F.adjunction.counit.app (DerivedCategory.Q.obj P)))
  erw [← isIso_comp_left_iff (G.functor.map (F.functor.map i)), ← G.functor.map_comp,
    he, G.functor.map_comp, ← isIso_comp_right_iff _ (G.comparison.app P),
    Category.assoc, G.comparison.naturality c, ← Category.assoc]
  exact IsIso.comp_isIso' h₁ h₂

-- Resolve over S. The terms are regular for f(r), so restricting to R
-- still gives a complex on which derived reduction modulo r can be
-- computed termwise. No flatness of S over R is needed.
private theorem quotient_counit (f : R →+* S) (r : R)
    (hr : IsRegular r) (hf : IsRegular (f r))
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b)
    (q : S →+* R ⧸ Ideal.span {r}) (hq : q.comp f = Ideal.Quotient.mk _)
    (Y : DerivedCategory (ModuleCat.{0} S)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} q).functor.map
      ((totalDerivedExtensionScalars.{0,0,0} f).adjunction.counit.app Y)) := by
  obtain ⟨P, p, hP, hflat, hp, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage Y)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y
  let v := Functor.whiskerRight (totalDerivedExtensionScalars.{0,0,0} f).adjunction.counit
    (totalDerivedExtensionScalars.{0,0,0} q).functor
  apply (NatTrans.isIso_app_iff_of_iso v e).mp
  have hqr : q (f r) = 0 := by
    rw [← RingHom.comp_apply, hq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  apply derived_counit_on_complex f r hd q hqr P hP
  rw [hq]
  apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ r rfl hr
  intro i
  have := hflat i
  have hreg : IsSMulRegular (P.X i) (f r) := Module.Flat.isSMulRegular_of_isRegular hf
  exact hreg

private theorem isIso_iterated (f : R →+* S) (g : S →+* B)
    {X Y : DerivedCategory (ModuleCat.{0} R)} (u : X ⟶ Y) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map
      ((totalDerivedExtensionScalars.{0,0,0} f).functor.map u)) ↔
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).functor.map u) := by
  let e := totalDerivedExtensionScalarsComp.{0,0} f g
  change IsIso (((totalDerivedExtensionScalars.{0,0,0} f).functor ⋙
      (totalDerivedExtensionScalars.{0,0,0} g).functor).map u) ↔ _
  rw [← isIso_comp_right_iff _ (e.hom.app Y), e.hom.naturality, isIso_comp_left_iff]

private theorem factor (f : R →+* S) (r : R)
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b)
    (q : S →+* R ⧸ Ideal.span {r}) (hq : q.comp f = Ideal.Quotient.mk _)
    (g : S →+* B) (hg : g (f r) = 0) :
    ∃ k : (R ⧸ Ideal.span {r}) →+* B, g = k.comp q := by
  have h : Ideal.span {r} ≤ RingHom.ker (g.comp f) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hg))
  let k := Ideal.Quotient.lift _ (g.comp f) (fun x hx => RingHom.mem_ker.mp (h hx))
  have hk (x : R) : k (q (f x)) = g (f x) := by
    change k ((q.comp f) x) = _
    rw [hq]
    rfl
  refine ⟨k, RingHom.ext fun s => ?_⟩
  obtain ⟨a, b, rfl⟩ := hd s
  rw [RingHom.comp_apply, map_add, map_mul, map_add, map_mul, map_add, map_mul, hk, hk,
    hg, zero_mul, zero_mul]

/-- Reconstruction: Complete, Theorem I.3.5.3.1, p. 102, lines 7910–7916.
Suppose f identifies the quotients by r, expressed by the projection q
back to R/(r) and the existence of representatives. If u is invertible
after derived extension to R/(r), its adjoint over S becomes invertible
after derived extension to every S-algebra annihilating r. -/
public theorem isIso_baseChange_transpose (f : R →+* S) (r : R)
    (hr : IsRegular r) (hf : IsRegular (f r))
    (hd : ∀ s : S, ∃ a b, s = f a + f r * b)
    (q : S →+* R ⧸ Ideal.span {r}) (hq : q.comp f = Ideal.Quotient.mk _)
    (g : S →+* B) (hg : g (f r) = 0)
    {X : DerivedCategory (ModuleCat.{0} R)} {Y : DerivedCategory (ModuleCat.{0} S)}
    (u : X ⟶ (U(f)).mapDerivedCategory.obj Y)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0}
      (Ideal.Quotient.mk (Ideal.span {r}))).functor.map u)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map
      (((totalDerivedExtensionScalars.{0,0,0} f).adjunction.homEquiv X Y).symm u)) := by
  obtain ⟨k, rfl⟩ := factor f r hd q hq g hg
  apply (isIso_iterated q k _).mp
  apply +allowSynthFailures Functor.map_isIso
  rw [Adjunction.homEquiv_counit, Functor.map_comp]
  refine IsIso.comp_isIso' ((isIso_iterated f q u).mpr ?_) (quotient_counit f r hr hf hd q hq Y)
  rw [hq]
  exact hu

end Derived

end Masullo.ADII.Hab.TaylorBaseChange
