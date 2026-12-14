module

public import Masullo.GeneralBases.Sec6b
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.AB
import Masullo.GeneralBases.Sec6_Forms_Imports

/-! # Coherent cohomology of the individual terms in GB Corollary 6.2.4

The differential is only linear over the base. We use the module structure
over the source scheme separately in each degree.
-/

public section
noncomputable section
namespace Masullo.GlobalCris

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct
universe u

variable {H : Situation.{u}}

private theorem chartAround (x : H.X) (U : H.X.Opens) (V : H.S.scheme.Opens)
    (hx : x ∈ U) (hf : H.f x ∈ V) :
    ∃ c : Chart H, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 ≤ V := by
  obtain ⟨W, hW, hw, he⟩ := exists_isAffineOpen_mem_and_subset hf
  obtain ⟨T, hT, ht, hd⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ H.f ⁻¹ᵁ W) (x := x) ⟨hx, hw⟩
  exact ⟨⟨⟨W, hW⟩, ⟨T, hT⟩, hd.trans inf_le_right⟩, ht, hd.trans inf_le_left, he⟩

section
open TopologicalSpace

private theorem standardAt {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (q : PrimeSpectrum B) :
    ∃ r : B, r ∉ q.asIdeal ∧ Algebra.IsStandardSmooth R (Localization.Away r) :=
  Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q.asIdeal

private theorem standardChart [Smooth H.f] (x : H.X) (U : H.X.Opens) (hx : x ∈ U) :
    ∃ c : Chart H, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ Algebra.IsStandardSmooth c.A c.base.R := by
  obtain ⟨c, hx', hu, _⟩ := chartAround (H := H) x U ⊤ hx trivial
  have : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  obtain ⟨r, hr, hstd⟩ := @standardAt c.A c.base.R _ _ c.base.alg _ (c.U.2.primeIdealOf ⟨x, hx'⟩)
  have hrx : x ∈ H.X.basicOpen r := by
    have h : c.U.2.fromSpec (c.U.2.primeIdealOf ⟨x, hx'⟩) ∈ H.X.basicOpen r := by
      change _ ∈ c.U.2.fromSpec ⁻¹ᵁ H.X.basicOpen r
      rw [c.U.2.fromSpec_preimage_basicOpen r]
      exact (PrimeSpectrum.mem_basicOpen r _).mpr hr
    rwa [c.U.2.fromSpec_primeIdealOf] at h
  let d : Chart H := ⟨c.V, ⟨_, c.U.2.basicOpen r⟩, (H.X.basicOpen_le r).trans c.over⟩
  refine ⟨d, hrx, (H.X.basicOpen_le r).trans hu, ?_⟩
  let : Algebra c.A d.base.R := d.base.alg
  let : Algebra c.base.R d.base.R :=
    (H.X.presheaf.map (homOfLE (H.X.basicOpen_le r)).op).hom.toAlgebra
  have : IsScalarTower c.A c.base.R d.base.R :=
    IsScalarTower.of_algebraMap_eq (R := c.A) (S := c.base.R) (A := d.base.R) fun a ↦
      (ConcreteCategory.congr_hom (H.f.appLE_map c.over (homOfLE (H.X.basicOpen_le r)).op) a).symm
  have : IsLocalization.Away r d.base.R := c.U.2.isLocalization_basicOpen r
  change Algebra.IsStandardSmooth c.A d.base.R
  exact Algebra.IsStandardSmooth.of_algEquiv
    ((IsLocalization.algEquiv (.powers r) (Localization.Away r) d.base.R).restrictScalars c.A)

private theorem wedge_zero_of_dimension {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.IsStandardSmooth A R] (q : Spec (.of R)) (k : ℕ)
    (h : let g := Spec.map (CommRingCat.ofHom (algebraMap A R))
         topologicalKrullDimAt (g.fiber (g q)) (g.asFiber q) < (k : WithBot ℕ∞)) :
    Subsingleton (⋀[R]^k (KaehlerDifferential A R)) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth A R).out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let : P.toPresentation.IsRelativeGlobalCompleteIntersection := P.isRelativeGlobalCompleteIntersection
  have hd := (fiberDimensionAt_eq_card_sub_card P.toPresentation q).symm.trans_lt h
  have hd' : Nat.card ι - Nat.card σ < k := by exact_mod_cast hd
  apply exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ P.basisKaehler.span_eq
  simpa only [Nat.card_eq_fintype_card, Fintype.card_compl_set,
    Set.card_range_of_injective P.map_inj] using hd'

private theorem chart_wedge_zero (c : Chart H) [Algebra.IsStandardSmooth c.A c.base.R]
    (x : H.X) (hx : x ∈ c.U.1) (k : ℕ)
    (h : topologicalKrullDimAt (H.f.fiber (H.f x)) (H.f.asFiber x) < (k : WithBot ℕ∞)) :
    Subsingleton (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R)) := by
  let g := Spec.map (H.f.appLE c.V.1 c.U.1 c.over)
  have : IsOpenImmersion c.U.2.fromSpec := c.U.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion c.V.2.fromSpec := c.V.2.isOpenImmersion_fromSpec
  let q : Spec (.of c.base.R) := c.U.2.primeIdealOf ⟨x, hx⟩
  refine @wedge_zero_of_dimension c.A c.base.R _ _ c.base.alg _ q k ?_
  change topologicalKrullDimAt (g.fiber (g q)) (g.asFiber q) < (k : WithBot ℕ∞)
  rw [fiberDimensionAt_eq_of_open_square c.U.2.fromSpec H.f g c.V.2.fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 c.U.2 c.over).symm q,
    show c.U.2.fromSpec q = x from c.U.2.fromSpec_primeIdealOf ⟨x, hx⟩]
  exact h

private theorem forms_zero [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) (k : ℕ)
    (h : ∀ x : H.X, topologicalKrullDimAt (H.f.fiber (H.f x)) (H.f.asFiber x) < (k : WithBot ℕ∞)) :
    IsZero (K.complex.X k) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U ↦ ?_)
  induction U using Opposite.rec with
  | op U =>
    choose c hx hu hs using fun x : U ↦ standardChart (H := H) x U x.property
    have hsub (x : U) : Subsingleton ((K.complex.X k).obj.obj (op (c x).U.1)) := by
      have := hs x
      have := chart_wedge_zero (c x) x (hx x) k (h x)
      have : Subsingleton ((c x).forms M k) := inferInstanceAs (Subsingleton (
        (c x).sections M ⊗[(c x).base.R] (⋀[(c x).base.R]^k (KaehlerDifferential (c x).A (c x).base.R))))
      exact (K.sections (c x) k).injective.subsingleton
    ext s
    apply (K.complex.X k).eq_of_locally_eq' (fun x : U ↦ (c x).U.1) U (fun x ↦ homOfLE (hu x))
    · intro x hxU
      exact Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx _⟩
    · exact fun x ↦ (hsub x).elim _ _
end

/-- Paper: GB Corollary 6.2.4, p. 32. On a smooth scheme the coefficient
forms vanish in degrees greater than the dimension of every fibre. -/
theorem TwistedDeRham.isZero_of_fiber_dim [Smooth H.f] {M : H.X.Modules}
    {conn : ZariskiConnection M} (K : TwistedDeRham conn) {d k : ℕ}
    (hd : ∀ s : H.S.scheme, topologicalKrullDim (H.f.fiber s) ≤ d) (hk : d < k) :
    IsZero (K.complex.X k) :=
  forms_zero K k fun x ↦ (topologicalKrullDimAt_le_topologicalKrullDim _).trans_lt
    ((hd (H.f x)).trans_lt (by exact_mod_cast hk))

/-- A smooth proper morphism over an affine base has a uniform bound on
the degrees of its nonzero coefficient forms. -/
theorem TwistedDeRham.bounded [Smooth H.f] [IsProper H.f] [IsAffine H.S.scheme]
    {M : H.X.Modules} {conn : ZariskiConnection M} (K : TwistedDeRham conn) :
    ∃ b : ℕ, ∀ k, b ≤ k → IsZero (K.complex.X k) := by
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_fiber_le H.f
  exact ⟨d + 1, fun _ hk ↦ K.isZero_of_fiber_dim hd hk⟩

section

open Stacks.AlgebraicGeometry.AffineOpenTensorSections
open Stacks.AlgebraicGeometry.AffineOpenDeRham
attribute [local instance] Stacks.Algebraization.sectionsModuleΓ
  Stacks.Algebraization.sectionsModuleΓSheaf Stacks.Algebraization.sectionsModuleΓSheafVal
  Scheme.Hom.isQuasicoherent_relativeDifferentialForms

private theorem tensor_generator_ext {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul m w =>
    have hw : w ∈ Submodule.span B (Set.range e) := he ▸ Submodule.mem_top
    revert m
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact fun m ↦ h m i
    | zero => intro m; rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add w w' _ _ hw hw' =>
      intro m
      rw [TensorProduct.tmul_add, map_add, map_add, hw m, hw' m]
    | smul a w _ hw =>
      intro m
      rw [← TensorProduct.smul_tmul a m w]
      exact hw (a • m)

private theorem ordinaryForms_ext (c : Chart H) (M : H.X.Modules) (k : ℕ) {N : Type*}
    [AddCommGroup N] {f g : c.forms M k →+ N}
    (h : ∀ m t, f (c.monomial M m t) = g (c.monomial M m t)) : f = g :=
  tensor_generator_ext _ (Crystalline.span_range_ιMulti_eq_top
    (KaehlerDifferential.D c.A c.base.R) (KaehlerDifferential.span_range_derivation c.A c.base.R) k) h

/-- To compare maps from sections of the coefficient complex on a chart it
suffices to test them on coefficients times wedges of exact differentials. -/
theorem TwistedDeRham.section_ext {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) (c : Chart H) (k : ℕ) {G : AddCommGrpCat.{u}}
    {f g : (K.complex.X k).obj.obj (op c.U.1) ⟶ G}
    (h : ∀ m t, f ((K.sections c k).symm (c.monomial M m t)) =
      g ((K.sections c k).symm (c.monomial M m t))) : f = g := by
  have e : f.hom.comp (K.sections c k).symm.toAddMonoidHom =
      g.hom.comp (K.sections c k).symm.toAddMonoidHom :=
    ordinaryForms_ext c M k h
  ext s
  obtain ⟨x, rfl⟩ := (K.sections c k).symm.surjective s
  exact DFunLike.congr_fun e x

@[reducible] private def fullBaseChart [IsAffine H.S.scheme] (U : H.X.affineOpens) : Chart H :=
  ⟨⟨⊤, isAffineOpen_top H.S.scheme⟩, U, by rw [Opens.map_top]; exact le_top⟩

private theorem affineBasis (X : Scheme.{u}) :
    Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.1)) := by
  rw [Subtype.range_coe]
  exact X.isBasis_affineOpens

private def formModule (H : Situation.{u}) (M : H.X.Modules) (k : ℕ) : H.X.Modules :=
  tensorMod M (H.f.relativeDifferentialForms (k : ℤ))

private def affineWedgeEquiv {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} {W : S.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (e : U ≤ f ⁻¹ᵁ W) (k : ℕ) :
    (⋀[Γ(X, U)]^k (CommRingCat.KaehlerDifferential (f.appLE W U e))) ≃ₗ[Γ(X, U)]
      Γ(f.relativeDifferentialForms (k : ℤ), U) :=
  (formsSectionsIso f hU hW e k).symm.toLinearEquiv

private def wedgeEquiv (c : Chart H) (k : ℕ) :
    (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R)) ≃ₗ[c.base.R]
      c.sections (H.f.relativeDifferentialForms (k : ℤ)) :=
  affineWedgeEquiv H.f c.U.2 c.V.2 c.over k

private def coeffEquiv (c : Chart H) (M : H.X.Modules) [M.IsQuasicoherent] (k : ℕ) :
    c.forms M k ≃ₗ[c.base.R] c.sections (formModule H M k) := by
  let e : (c.sections M ⊗[c.base.R] c.sections (H.f.relativeDifferentialForms (k : ℤ))) ≃ₗ[c.base.R]
      c.sections (formModule H M k) :=
    gammaTensorEquiv c.U.2 M (H.f.relativeDifferentialForms (k : ℤ))
  exact (TensorProduct.congr (LinearEquiv.refl c.base.R (c.sections M)) (wedgeEquiv c k)).trans e

private theorem pure_restrict {X : Scheme.{u}} (F G : X.Modules) {W V : X.Opens} (h : W ≤ V)
    (s : F.val.obj (op V)) (t : G.val.obj (op V)) :
    (tensorMod F G).val.map (homOfLE h).op (gammaTmul F G V s t) =
      gammaTmul F G W (F.val.map (homOfLE h).op s) (G.val.map (homOfLE h).op t) :=
  (PresheafOfModules.naturality_apply
    (PresheafOfModules.tensorSheafUnit (ofScheme F) (ofScheme G)) (homOfLE h).op (s ⊗ₜ t)).symm

private theorem coeffEquiv_apply (c : Chart H) (M : H.X.Modules) [M.IsQuasicoherent]
    (k : ℕ) (m : c.sections M) (t : Fin k → c.base.R) :
    coeffEquiv c M k (c.monomial M m t) =
      gammaTmul M (H.f.relativeDifferentialForms (k : ℤ)) c.U.1 m
        (wedgeEquiv c k (exteriorPower.ιMulti c.base.R k
          (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i)))) := by
  let N := H.f.relativeDifferentialForms (k : ℤ)
  let e : (c.sections M ⊗[c.base.R] c.sections N) ≃ₗ[c.base.R] c.sections (formModule H M k) :=
    gammaTensorEquiv c.U.2 M N
  exact congrArg e (TensorProduct.congr_tmul (LinearEquiv.refl c.base.R (c.sections M))
    (wedgeEquiv c k) m _)

private def ringWedge {A B : CommRingCat.{u}} (p : A ⟶ B) (k : ℕ) (t : Fin k → B) :
    ⋀[B]^k (CommRingCat.KaehlerDifferential p) :=
  exteriorPower.ιMulti B k fun i ↦ CommRingCat.KaehlerDifferential.d (f := p) (t i)

private theorem ringWedge_eq {A B : CommRingCat.{u}} (p : A ⟶ B) (k : ℕ) (t : Fin k → B) :
    letI := p.hom.toAlgebra
    exteriorPower.ιMulti B k (fun i ↦ KaehlerDifferential.D A B (t i)) =
      (show ⋀[B]^k (KaehlerDifferential A B) from ringWedge p k t) := rfl

private theorem chartWedge_eq (c : Chart H) (k : ℕ) (t : Fin k → c.base.R) :
    exteriorPower.ιMulti c.base.R k (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i)) =
      (show ⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R) from
        ringWedge (H.f.appLE c.V.1 c.U.1 c.over) k t) :=
  ringWedge_eq (H.f.appLE c.V.1 c.U.1 c.over) k t

private theorem wedge_restrict {X S : Scheme.{u}} (f : X ⟶ S)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ V)
    {W : S.Opens} (hW : IsAffineOpen W) (e : V ≤ f ⁻¹ᵁ W) (e' : U ≤ f ⁻¹ᵁ W)
    (k : ℕ) (t : Fin k → Γ(X, V)) :
    @Eq Γ(f.relativeDifferentialForms (k : ℤ), U)
    ((f.relativeDifferentialForms (k : ℤ)).val.map (homOfLE h).op
      (affineWedgeEquiv f hV hW e k
        (ringWedge (f.appLE W V e) k t)))
      (affineWedgeEquiv f hU hW e' k
        (ringWedge (f.appLE W U e') k (fun i ↦ X.presheaf.map (homOfLE h).op (t i)))) := by
  unfold affineWedgeEquiv
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
  refine (formsSectionsIso_inv_restrict hV hU hW e e' h k _).trans ?_
  exact congrArg (formsSectionsIso f hU hW e' k).inv
    (formsMap_ιMulti_d _ _ _ (f.appLE_map e (homOfLE h).op) k t)

private theorem coeffEquiv_restrict [IsAffine H.S.scheme] (M : H.X.Modules) [M.IsQuasicoherent]
    (k : ℕ) {U V : H.X.affineOpens} (h : U.1 ≤ V.1)
    (m : Γ(M, V.1)) (t : Fin k → Γ(H.X, V.1)) :
    let a := fullBaseChart (H := H) U
    let b := fullBaseChart (H := H) V
    (formModule H M k).val.map (homOfLE h).op (coeffEquiv b M k (b.monomial M m t)) =
      coeffEquiv a M k (a.monomial M (M.val.map (homOfLE h).op m)
        (fun i ↦ H.X.presheaf.map (homOfLE h).op (t i))) := by
  intro a b
  let N := H.f.relativeDifferentialForms (k : ℤ)
  let w := exteriorPower.ιMulti b.base.R k (fun i ↦ KaehlerDifferential.D b.A b.base.R (t i))
  erw [coeffEquiv_apply b M k m t, coeffEquiv_apply a M k]
  refine (pure_restrict M N h m (wedgeEquiv b k w)).trans ?_
  apply congrArg (gammaTmul M N U.1 (M.val.map (homOfLE h).op m))
  dsimp only [w]
  erw [chartWedge_eq b k t, chartWedge_eq a k]
  unfold wedgeEquiv
  have hh := wedge_restrict H.f U.2 V.2 h (isAffineOpen_top _)
    (show V.1 ≤ H.f ⁻¹ᵁ ⊤ by rw [Opens.map_top]; exact le_top)
    (show U.1 ≤ H.f ⁻¹ᵁ ⊤ by rw [Opens.map_top]; exact le_top) k t
  dsimp only [a, b, fullBaseChart, Chart.base, Chart.A, N]
  with_reducible_and_instances exact hh

private theorem form_coherent [Smooth H.f] [IsLocallyNoetherian H.X] [IsAffine H.S.scheme]
    (M : H.X.Modules) [M.IsQuasicoherent]
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1))) (k : ℕ) :
    (formModule H M k).IsCoherent := by
  have : (formModule H M k).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj M _ inferInstance
      (H.f.isQuasicoherent_relativeDifferentialForms k)
  refine @Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType _ _ _ this ?_
  apply Stacks.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections
  intro U
  let c := fullBaseChart (H := H) U
  have : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  have : Module.Finite c.base.R (c.sections M) := hc U
  have : Module.Finite c.base.R (c.forms M k) := inferInstanceAs
    (Module.Finite c.base.R (c.sections M ⊗[c.base.R] (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R))))
  change Module.Finite c.base.R (c.sections (formModule H M k))
  exact Module.Finite.equiv (R := c.base.R) (coeffEquiv c M k)

variable [IsAffine H.S.scheme] {M : H.X.Modules} [M.IsQuasicoherent]
  {conn : ZariskiConnection M} (K : TwistedDeRham conn)

private def asGroup (N : H.X.Modules) :=
  (SheafOfModules.toSheaf H.X.ringCatSheaf).obj N

private theorem read_apply {A B : AddCommGrpCat.{u}} {C : Type u} [AddCommGroup C]
    (e : A ≃+ C) (f : C ≃+ B) (x : C) :
    ((e.trans f).toAddCommGrpIso).hom (e.symm x) = f x :=
  congrArg f (e.apply_symm_apply x)

variable (N : H.X.Modules) (k : ℕ)
  (φ : ∀ c : Chart H, c.forms M k ≃ₗ[c.base.R] c.sections N)

private def formRead (U : H.X.affineOpens) :
    (K.complex.X k).obj.obj (op U.1) ≅ (asGroup (H := H) N).obj.obj (op U.1) :=
  let c := fullBaseChart (H := H) U
  ((K.sections c k).trans (φ c).toAddEquiv).toAddCommGrpIso

private theorem test_forms (k : ℕ) (U : H.X.affineOpens) {G : AddCommGrpCat.{u}}
    {f g : (K.complex.X k).obj.obj (op U.1) ⟶ G}
    (h : let c := fullBaseChart (H := H) U
         ∀ m t, f ((K.sections c k).symm (c.monomial M m t)) =
           g ((K.sections c k).symm (c.monomial M m t))) : f = g :=
  K.section_ext (fullBaseChart U) k h

private theorem formRead_apply (U : H.X.affineOpens) :
    let c := fullBaseChart (H := H) U
    ∀ x, (formRead K N k φ U).hom ((K.sections c k).symm x) = φ c x := by
  intro c x
  exact read_apply (A := (K.complex.X k).obj.obj (op U.1))
    (B := (asGroup (H := H) N).obj.obj (op U.1))
    (K.sections c k) (φ c).toAddEquiv x

private def Restricts (N : H.X.Modules) (k : ℕ)
    (φ : ∀ c : Chart H, c.forms M k ≃ₗ[c.base.R] c.sections N) : Prop :=
  ∀ {U V : H.X.affineOpens} (h : U.1 ≤ V.1) (m : Γ(M, V.1)) (t : Fin k → Γ(H.X, V.1)),
    let a := fullBaseChart (H := H) U
    let b := fullBaseChart (H := H) V
    N.val.map (homOfLE h).op (φ b (b.monomial M m t)) =
      φ a (a.monomial M (M.val.map (homOfLE h).op m) (fun i ↦ H.X.presheaf.map (homOfLE h).op (t i)))

private theorem formRead_natural (hφ : Restricts (M := M) N k φ) {U V : H.X.affineOpens} (h : U.1 ≤ V.1) :
    (K.complex.X k).obj.map (homOfLE h).op ≫ (formRead K N k φ U).hom =
      (formRead K N k φ V).hom ≫ (asGroup (H := H) N).obj.map (homOfLE h).op := by
  apply test_forms K k V
  intro b m t
  let a := fullBaseChart (H := H) U
  have e := K.laws.restrict (a := a) (b := b) h le_rfl k m t
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have ea := (K.sections a k).symm_apply_eq.mpr e.symm
  erw [← ea, formRead_apply, formRead_apply]
  exact (hφ (U := U) (V := V) h m t).symm

private theorem formIso (hφ : Restricts (M := M) N k φ) :
    ∃ e : K.complex.X k ≅ asGroup (H := H) N,
      ∀ U : H.X.affineOpens, e.hom.hom.app (op U.1) = (formRead K N k φ U).hom := by
  let P := K.complex.X k
  let Q := asGroup (H := H) N
  let D := inducedFunctor (fun V : H.X.affineOpens ↦ V.1)
  let α : D.op ⋙ P.obj ⟶ D.op ⋙ Q.obj := {
    app U := (formRead K N k φ U.unop).hom
    naturality U V g := formRead_natural K N k φ hφ (U := V.unop) (V := U.unop)
      (leOfHom ((inducedFunctor (fun V : H.X.affineOpens ↦ V.1)).map g.unop)) }
  let f : P ⟶ Q := ⟨TopCat.Sheaf.restrictHomEquivHom P.obj Q (affineBasis H.X) α⟩
  have hf (U : H.X.affineOpens) : f.hom.app (op U.1) = (formRead K N k φ U).hom :=
    TopCat.Sheaf.extend_hom_app P.obj Q (affineBasis H.X) α U
  have : IsIso f := TopCat.Sheaf.isIso_iff_isIso_basis (affineBasis H.X) fun U ↦ by
    rw [hf]
    infer_instance
  exact ⟨asIso f, hf⟩
end
section
open Stacks.Cohomology.ModuleComparison

private def mulSection {X : Scheme.{u}} (N : X.Modules) (a : Γ(X, ⊤)) : N ⟶ N :=
  (AlgebraicGeometry.baseScalar Γ(X, ⊤) (Over.mk X.toSpecΓ) a).asHom.app N

private theorem mulSection_apply {X : Scheme.{u}} (N : X.Modules) (a : Γ(X, ⊤)) (U : X.Opens)
    (m : N.val.obj (op U)) :
    (mulSection N a).val.app (op U) m =
      (show X.ringCatSheaf.obj.obj (op U) from X.presheaf.map (homOfLE le_top).op a) • m := by
  change (show X.ringCatSheaf.obj.obj (op U) from X.presheaf.map (homOfLE le_top).op
    (((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop) a)) • m = _
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  rfl

private theorem mulSection_map {X : Scheme.{u}} (N : X.Modules) (a : Γ(X, ⊤)) (n : ℕ)
    (z : ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).obj N) :
    ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).map (mulSection N a) z = a • z := by
  have e := Stacks.Cohomology.AffineComparison.rightDerived_map_baseSmul_hom
    (Over.mk X.toSpecΓ) N n a z
  change _ = (((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop).hom a) • z at e
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id] at e
  exact e

variable {X S : Scheme.{u}} [EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{u} X.carrier)]

private def forgetCoeffs (X : Scheme.{u}) :=
  SheafOfModules.toSheaf X.ringCatSheaf

private def gammaIso (n : ℕ) :
    (Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat ≅
      forgetCoeffs X ⋙ (sectionsOn X ⊤).rightDerived n :=
  rightDerivedEvaluationForgetIso X.ringCatSheaf ⊤ n ≪≫ underlyingSectionsIso X.ringCatSheaf ⊤ n

private theorem term_cohomology (f : X ⟶ S) [IsProper f] [IsAffine S] [IsLocallyNoetherian S]
    (N : X.Modules) [N.IsCoherent] (P : TopCat.Sheaf AddCommGrpCat.{u} X.carrier)
    (e : P ≅ (forgetCoeffs X).obj N) (n : ℕ) :
    let Z := (sectionsOn X ⊤).rightDerived n
    (∃ _act : Module Γ(S, ⊤) (Z.obj P),
      (∀ r : Γ(S, ⊤), ∀ w : P ⟶ P,
        w ≫ e.hom = e.hom ≫ (forgetCoeffs X).map (mulSection N (f.appTop r)) →
        ∀ m : Z.obj P, Z.map w m = r • m) ∧ Module.Finite Γ(S, ⊤) (Z.obj P)) ∧
    (∀ d : ℕ, (∀ s : S, topologicalKrullDim (f.fiber s) ≤ d) → d < n → IsZero (Z.obj P)) := by
  intro Z
  let T := ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).obj N
  let B := (ModuleCat.restrictScalars f.appTop.hom).obj T
  let I := gammaIso (X := X) n
  let Q := Z.mapIso e ≪≫ (I.app N).symm
  constructor
  · let q : Z.obj P ≃+ B := Q.addCommGroupIsoToAddEquiv
    have : Module.Finite Γ(S, ⊤) B := ProperCoherenceWitness.moduleFinite_cohomology f N n
    let := q.module Γ(S, ⊤)
    refine ⟨q.module _, fun r w hw m ↦ ?_, Module.Finite.equiv (q.linearEquiv Γ(S, ⊤)).symm⟩
    apply q.injective
    let v := mulSection N (f.appTop r)
    have eq : Z.map w ≫ Q.hom = Q.hom ≫
        (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat).map (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).map v) := by
      dsimp only [Q, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
      rw [← Category.assoc, ← Z.map_comp, hw, Z.map_comp, Category.assoc, Category.assoc]
      exact congrArg (Z.map e.hom ≫ ·) (I.inv.naturality v)
    exact (ConcreteCategory.congr_hom eq m).trans ((mulSection_map N (f.appTop r) n (q m)).trans
      ((q.linearEquiv Γ(S, ⊤)).map_smul r m).symm)
  · intro d hd hn
    have hz := Stacks.AlgebraicGeometry.FibreDimension.isZero_rightDerived_moduleGlobalSections_of_affine_base
      f hd N hn
    exact ((forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat).map_isZero hz).of_iso Q

end

section

variable [IsAffine H.S.scheme] {M : H.X.Modules} {conn : ZariskiConnection M} (K : TwistedDeRham conn)

/-- Multiplication on the degree-k coefficient forms, tested on exact monomials. -/
@[expose] def TwistedDeRham.TermScalar (k : ℕ) (r : Γ(H.S.scheme, ⊤))
    (w : K.complex.X k ⟶ K.complex.X k) : Prop :=
  ∀ (c : Chart H) (m : c.sections M) (t : Fin k → c.base.R),
    let b := algebraMap c.A c.base.R (H.S.scheme.presheaf.map (homOfLE le_top).op r)
    w.hom.app (op c.U.1) ((K.sections c k).symm (c.monomial M m t)) =
      (K.sections c k).symm (c.monomial M (b • m) t)

/-- The action on chart monomials determines a morphism of the term sheaves. -/
theorem TwistedDeRham.termScalar_unique [M.IsQuasicoherent] {k : ℕ} {r : Γ(H.S.scheme, ⊤)}
    {w w' : K.complex.X k ⟶ K.complex.X k} (h : K.TermScalar k r w)
    (h' : K.TermScalar k r w') : w = w' := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (affineBasis H.X)
  intro U
  apply test_forms K k U
  intro c m t
  exact (h c m t).trans (h' c m t).symm

private theorem base_eq (c : Chart H) (r : Γ(H.S.scheme, ⊤)) :
    H.X.presheaf.map (homOfLE (le_top : c.U.1 ≤ ⊤)).op (H.f.appTop r) =
      algebraMap c.A c.base.R (H.S.scheme.presheaf.map (homOfLE le_top).op r) := by
  have e := H.f.appLE_map (show ⊤ ≤ H.f ⁻¹ᵁ ⊤ by rw [Opens.map_top]) (homOfLE (le_top : c.U.1 ≤ ⊤)).op
  have et : H.f.appLE ⊤ ⊤ (by rw [Opens.map_top]) = H.f.appTop := H.f.appLE_eq_app
  rw [et] at e
  exact (ConcreteCategory.congr_hom e r).trans
    (ConcreteCategory.congr_hom (H.f.map_appLE c.over (homOfLE le_top).op) r).symm

private theorem scalar_commutes [M.IsQuasicoherent] (N : H.X.Modules) (k : ℕ)
    (φ : ∀ c : Chart H, c.forms M k ≃ₗ[c.base.R] c.sections N)
    (e : K.complex.X k ≅ asGroup (H := H) N)
    (he : ∀ U : H.X.affineOpens, e.hom.hom.app (op U.1) = (formRead K N k φ U).hom)
    (r : Γ(H.S.scheme, ⊤)) (w : K.complex.X k ⟶ K.complex.X k)
    (hw : K.TermScalar k r w) :
    w ≫ e.hom = e.hom ≫ (forgetCoeffs H.X).map (mulSection N (H.f.appTop r)) := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (affineBasis H.X)
  intro U
  apply test_forms K k U
  intro c m t
  let b := algebraMap c.A c.base.R (H.S.scheme.presheaf.map (homOfLE le_top).op r)
  change e.hom.hom.app _ (w.hom.app _ _) =
    (mulSection N (H.f.appTop r)).val.app (op U.1) (e.hom.hom.app _ _)
  erw [hw c, he U, formRead_apply, formRead_apply, mulSection_apply]
  have hsmul : c.monomial M (b • m) t = b • c.monomial M m t := TensorProduct.smul_tmul' _ _ _
  refine (congrArg (φ c) hsmul).trans ((map_smul (φ c) b _).trans ?_)
  exact congrArg (fun a : c.base.R ↦ a • φ c (c.monomial M m t)) (base_eq c r).symm

/-- Paper: GB Corollary 6.2.4, p. 32. Cohomology of the individual sheaf of
coefficient forms, with its action of the base, is finite and vanishes above
the bound on the fibre dimensions (Stacks Tags 02O6 and 02V7). -/
theorem TwistedDeRham.term_cohomology [Smooth H.f] [IsProper H.f]
    [IsNoetherianRing Γ(H.S.scheme, ⊤)] [EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier)]
    (hM : M.IsQuasicoherent)
    (hc : ∀ U : H.X.affineOpens, Module.Finite Γ(H.X, U.1) (M.val.obj (op U.1))) (k n : ℕ) :
    let Z := (sectionsOn H.X ⊤).rightDerived n
    let P := K.complex.X k
    (∃ _act : Module Γ(H.S.scheme, ⊤) (Z.obj P),
      (∀ r w, K.TermScalar k r w → ∀ m : Z.obj P, Z.map w m = r • m) ∧
      Module.Finite Γ(H.S.scheme, ⊤) (Z.obj P)) ∧
    (∀ d : ℕ, (∀ s : H.S.scheme, topologicalKrullDim (H.f.fiber s) ≤ d) → d < n → IsZero (Z.obj P)) := by
  have : IsLocallyNoetherian H.S.scheme :=
    isLocallyNoetherian_of_affine_cover (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top H.S.scheme⟩)
      (by simp) (fun _ ↦ inferInstanceAs (IsNoetherianRing Γ(H.S.scheme, ⊤)))
  have : IsLocallyNoetherian H.X := LocallyOfFiniteType.isLocallyNoetherian H.f
  let N := formModule H M k
  have : N.IsCoherent := form_coherent M hc k
  let φ := fun c : Chart H ↦ coeffEquiv c M k
  have hr : Restricts (M := M) N k φ := fun {_ _} ↦ coeffEquiv_restrict M k
  obtain ⟨e, he⟩ := formIso K N k φ hr
  obtain ⟨⟨act, ha, hf⟩, hz⟩ := Masullo.GlobalCris.term_cohomology H.f N _ e n
  exact ⟨⟨act, fun r w hw ↦ ha r w (scalar_commutes K N k φ e he r w hw), hf⟩, hz⟩

end

end Masullo.GlobalCris
