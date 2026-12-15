module

public import Masullo.AppendixA.GlobalSite.ProjectionAndThickenings
import Masullo.AppendixA.GlobalSite.StructureSheaf_Imports

/-! Complete, Appendix A.

ADI v1, §5.7, p. 68 (TeX lines 4589–4650): Definition 5.7.5 (`def:i46-global-sections`, TeX
4589–4598), Lemma 5.7.6 (`lem:i46-independent-thickening`, TeX 4599–4617), Definition 5.7.7
(`def:i46-global-completed`, TeX 4618–4624) and Lemma 5.7.8 (`lem:i46-global-limit`, TeX
4627–4650): the structure sheaves `𝒪_{q;m,N}` and `𝒪_q` on `𝒯_X` and the derived limit.

Conventions are those of `Sec5j`: objects of `𝒯_X` are `SiteTriple f` with `V` affine étale over
`U₀` (Deviation recorded there), module-valued sheaves on the large sites are taken in
`ModuleCat.{1} SU`, and small coefficient modules are lifted by `liftSU`. The precision indices
`(m, N)` are positive (Definition 5.2.1, (5.2.2)–(5.2.3), p. 57) and the thickening exponent is
`s ≥ 1`. The paper fixes `X` smooth over `S`: the structure sheaves are characterized for every
`S`-scheme (`IsStructureSystem`) but only claimed to exist for smooth `X`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Helpers: lifting along nilpotent thickenings -/

section Sec5lLamHelpers

/-- Unique lifting for a formally étale algebra along a surjection with nilpotent kernel, in
ring-hom form. -/
private theorem sec5l_a_fe_lift {Q Cs Cs' C' : Type} [CommRing Q] [CommRing Cs] [CommRing Cs']
    [CommRing C'] [Algebra Q Cs] [Algebra.FormallyEtale Q Cs] [Algebra Q Cs']
    (π' : Cs' →+* C') (hπ' : Function.Surjective π') (hnil : IsNilpotent (RingHom.ker π'))
    (g : Cs →+* C') (hg : g.comp (algebraMap Q Cs) = π'.comp (algebraMap Q Cs')) :
    ∃! lam : Cs →+* Cs', lam.comp (algebraMap Q Cs) = algebraMap Q Cs' ∧ π'.comp lam = g := by
  let _ : Algebra Q C' := (π'.comp (algebraMap Q Cs')).toAlgebra
  let πA : Cs' →ₐ[Q] C' := { π' with commutes' := fun _ ↦ rfl }
  let gA : Cs →ₐ[Q] C' := { g with commutes' := fun r ↦ congr($hg r) }
  have hπA : Function.Surjective πA := hπ'
  have hnilA : IsNilpotent (RingHom.ker (πA : Cs' →+* C')) := hnil
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective gA πA hπA hnilA : Cs →+* Cs'), ⟨?_, ?_⟩, ?_⟩
  · ext r
    exact (Algebra.FormallySmooth.liftOfSurjective gA πA hπA hnilA).commutes r
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply gA πA hπA hnilA x
  · rintro lam ⟨h1, h2⟩
    let lamA : Cs →ₐ[Q] Cs' := { lam with commutes' := fun r ↦ congr($h1 r) }
    have hEq : lamA = Algebra.FormallySmooth.liftOfSurjective gA πA hπA hnilA := by
      refine Algebra.FormallyUnramified.ext' (πA : Cs' →+* C') hnilA _ _ fun x ↦ ?_
      have e1 : πA (Algebra.FormallySmooth.liftOfSurjective gA πA hπA hnilA x) = gA x :=
        Algebra.FormallySmooth.liftOfSurjective_apply gA πA hπA hnilA x
      have e2 : πA (lamA x) = gA x := congr($h2 x)
      exact e2.trans e1.symm
    ext x
    exact congr($hEq x)

/-- Lifts of maps between étale lifts across nilpotent thickenings exist and are unique. -/
private theorem sec5l_a_exists_lam {A A' C C' Cs Cs' : Type} [CommRing A] [CommRing A'] [CommRing C]
    [CommRing C'] [CommRing Cs] [CommRing Cs'] [Algebra A Cs] [Algebra A' Cs']
    (b : Ideal A) (b' : Ideal A') (s s' : ℕ) (ρ : A →+* A') (hρ : b ≤ b'.comap ρ) (hss : s' ≤ s)
    (hk : b ^ s ≤ RingHom.ker (algebraMap A Cs))
    (het : (Ideal.Quotient.lift _ (algebraMap A Cs) (fun _ ha ↦ hk ha)).Etale)
    (hk' : b' ^ s' ≤ RingHom.ker (algebraMap A' Cs'))
    (π : Cs →+* C) (π' : Cs' →+* C') (hπ' : Function.Surjective π')
    (hker' : RingHom.ker π' = b'.map (algebraMap A' Cs'))
    (κ : C →+* C')
    (hκ : (κ.comp π).comp (algebraMap A Cs) = (π'.comp (algebraMap A' Cs')).comp ρ) :
    ∃! lam : Cs →+* Cs', lam.comp (algebraMap A Cs) = (algebraMap A' Cs').comp ρ ∧
      π'.comp lam = κ.comp π := by
  have hk2 : ∀ a ∈ b ^ s, ((algebraMap A' Cs').comp ρ) a = 0 := by
    intro a ha
    have h1 : ρ a ∈ b' ^ s := by
      have h2 : (b ^ s).map ρ ≤ b' ^ s := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hρ) s
      exact h2 (Ideal.mem_map_of_mem ρ ha)
    exact hk' (Ideal.pow_le_pow_right hss h1)
  let algQ : Algebra (A ⧸ b ^ s) Cs :=
    (Ideal.Quotient.lift _ (algebraMap A Cs) (fun _ ha ↦ hk ha)).toAlgebra
  have : Algebra.Etale (A ⧸ b ^ s) Cs := het
  let algQ' : Algebra (A ⧸ b ^ s) Cs' :=
    (Ideal.Quotient.lift (b ^ s) ((algebraMap A' Cs').comp ρ) hk2).toAlgebra
  have hmk : ∀ a : A, algebraMap (A ⧸ b ^ s) Cs (Ideal.Quotient.mk _ a) = algebraMap A Cs a :=
    fun a ↦ Ideal.Quotient.lift_mk _ _ _
  have hmk' : ∀ a : A, algebraMap (A ⧸ b ^ s) Cs' (Ideal.Quotient.mk _ a) =
      algebraMap A' Cs' (ρ a) := fun a ↦ Ideal.Quotient.lift_mk _ _ _
  have hnil : IsNilpotent (RingHom.ker π') := by
    refine ⟨s', ?_⟩
    rw [hker', ← Ideal.map_pow, Ideal.zero_eq_bot, eq_bot_iff, Ideal.map_le_iff_le_comap]
    exact hk'
  have hg : (κ.comp π).comp (algebraMap (A ⧸ b ^ s) Cs) =
      π'.comp (algebraMap (A ⧸ b ^ s) Cs') := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    have := congr($hκ a)
    simp only [RingHom.comp_apply] at this ⊢
    rw [hmk, hmk']
    exact this
  have key : ∀ lam : Cs →+* Cs',
      (lam.comp (algebraMap A Cs) = (algebraMap A' Cs').comp ρ) ↔
        lam.comp (algebraMap (A ⧸ b ^ s) Cs) = algebraMap (A ⧸ b ^ s) Cs' := by
    intro lam
    constructor
    · intro h1
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
      have := congr($h1 a)
      simp only [RingHom.comp_apply] at this ⊢
      rw [hmk, hmk']
      exact this
    · intro h1
      ext a
      have := congr($h1 (Ideal.Quotient.mk _ a))
      simp only [RingHom.comp_apply] at this ⊢
      rw [hmk, hmk'] at this
      exact this
  obtain ⟨lam, ⟨h1, h2⟩, huniq⟩ := sec5l_a_fe_lift (Q := A ⧸ b ^ s) π' hπ' hnil (κ.comp π) hg
  exact ⟨lam, ⟨(key lam).2 h1, h2⟩, fun mu hmu ↦ huniq mu ⟨(key mu).1 hmu.1, hmu.2⟩⟩

end Sec5lLamHelpers

section Sec5lBHelpers

private theorem sec5l_b_ker_eq {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (T : SitePresentation A R) :
    RingHom.ker ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom) = bIdeal T := by
  have hmap : (hIdeal A).map T.ε.toRingHom = hIdeal R := by
    rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton]
    congr 2
    exact T.ε.commutes h
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← hmap,
    Ideal.comap_map_of_surjective T.ε.toRingHom T.onto, bIdeal]
  rfl

private theorem sec5l_b_package {A X M T : Type} [CommRing A] [Algebra S A] [AddCommGroup X]
    [Module S X] [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower S A M]
    [AddCommGroup T] [Module A T]
    (e : X ≃+ T) (he : ∀ (c : S) (x : X), e (c • x) = algebraMap S A c • e x) (g : T ≃ₗ[A] M) :
    Nonempty (X ≃ₗ[S] M) :=
  ⟨{ e.trans g.toAddEquiv with
     map_smul' := fun c x ↦ by
       change g (e (c • x)) = c • g (e x)
       rw [he, map_smul, algebraMap_smul] }⟩

private theorem sec5l_b_tensor {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) (hI : ∀ x ∈ I, ∀ y : M, x • y = 0) :
    Nonempty (((A ⧸ I) ⊗[A] M) ≃ₗ[A] M) := by
  have hbot : I • (⊤ : Submodule A M) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro x hx y _
    rw [Submodule.mem_bot]
    exact hI x hx y
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul M I).trans (Submodule.quotEquivOfEqBot _ hbot)⟩

end Sec5lBHelpers

/-! ### Helpers: étale lifts across nilpotent thickenings (SP Tag 039R) -/

section Sec5lDPushout

/-- A pushout of commutative rings along a surjection `j : Q → R₀`: the other leg
`ψ : Cs → C` is surjective with kernel `ker(j) · Cs`. -/
private theorem sec5l_d_pushout {Q R₀ Cs C : CommRingCat.{0}} {j : Q ⟶ R₀} {φ : Q ⟶ Cs}
    {g : R₀ ⟶ C} {ψ : Cs ⟶ C} (hp : IsPushout j φ g ψ) (hj : Function.Surjective j.hom) :
    Function.Surjective ψ.hom ∧ RingHom.ker ψ.hom = (RingHom.ker j.hom).map φ.hom := by
  have hw : g.hom.comp j.hom = ψ.hom.comp φ.hom := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hp.w]
  have hJle : (RingHom.ker j.hom).map φ.hom ≤ RingHom.ker ψ.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, ← hw, RingHom.comp_apply,
      (RingHom.mem_ker).1 hx, map_zero]
  have hle : RingHom.ker j.hom ≤
      RingHom.ker ((Ideal.Quotient.mk ((RingHom.ker j.hom).map φ.hom)).comp φ.hom) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hx
  let a : Cs ⟶ CommRingCat.of (Cs ⧸ (RingHom.ker j.hom).map φ.hom) :=
    CommRingCat.ofHom (Ideal.Quotient.mk _)
  let b0 : R₀ →+* Cs ⧸ (RingHom.ker j.hom).map φ.hom :=
    j.hom.liftOfRightInverse (Function.surjInv hj) (Function.rightInverse_surjInv hj) ⟨_, hle⟩
  have hb0 : b0.comp j.hom = (Ideal.Quotient.mk ((RingHom.ker j.hom).map φ.hom)).comp φ.hom :=
    RingHom.liftOfRightInverse_comp _ _ (Function.rightInverse_surjInv hj) ⟨_, hle⟩
  let b : R₀ ⟶ CommRingCat.of (Cs ⧸ (RingHom.ker j.hom).map φ.hom) := CommRingCat.ofHom b0
  have hab : j ≫ b = φ ≫ a := CommRingCat.hom_ext hb0
  let dd : C ⟶ CommRingCat.of (Cs ⧸ (RingHom.ker j.hom).map φ.hom) := hp.desc b a hab
  have hd1 : dd.hom.comp g.hom = b0 := by
    have := congrArg CommRingCat.Hom.hom (hp.inl_desc b a hab)
    exact this
  have hd2 : dd.hom.comp ψ.hom = Ideal.Quotient.mk ((RingHom.ker j.hom).map φ.hom) := by
    have := congrArg CommRingCat.Hom.hom (hp.inr_desc b a hab)
    exact this
  let c0 : (Cs ⧸ (RingHom.ker j.hom).map φ.hom) →+* C :=
    Ideal.Quotient.lift _ ψ.hom (fun x hx ↦ (RingHom.mem_ker).1 (hJle hx))
  have hc0 : c0.comp (Ideal.Quotient.mk ((RingHom.ker j.hom).map φ.hom)) = ψ.hom :=
    Ideal.Quotient.lift_comp_mk _ _ _
  have hbc : c0.comp b0 = g.hom := by
    ext y
    obtain ⟨x, rfl⟩ := hj y
    rw [RingHom.comp_apply, ← RingHom.comp_apply b0, hb0, RingHom.comp_apply,
      ← RingHom.comp_apply c0, hc0, ← RingHom.comp_apply, ← hw, RingHom.comp_apply]
  have hdc : dd ≫ CommRingCat.ofHom c0 = 𝟙 C := by
    apply hp.hom_ext
    · rw [Category.comp_id]
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc,
        hd1, hbc]
    · rw [Category.comp_id]
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc,
        hd2, hc0]
  have hdc' : ∀ y : C, c0 (dd.hom y) = y := fun y ↦ by
    have := congrArg (fun k : C ⟶ C ↦ k.hom y) hdc
    exact this
  refine ⟨fun y ↦ ?_, le_antisymm (fun x hx ↦ ?_) hJle⟩
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (dd.hom y)
    refine ⟨z, ?_⟩
    rw [← hdc' y, ← hz, ← RingHom.comp_apply c0, hc0]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hd2, RingHom.comp_apply, (RingHom.mem_ker).1 hx,
      map_zero]

end Sec5lDPushout

section Sec5lDLift

/-- Topological invariance of the étale site (Stacks 039R), ring form: an étale algebra over
`R₀ = Q/J` with `J` nilpotent lifts to an étale `Q`-algebra. -/
private theorem sec5l_d_lift {Q R₀ C : CommRingCat.{0}} (j : Q ⟶ R₀)
    (hj : Function.Surjective j.hom) (hnil : IsNilpotent (RingHom.ker j.hom)) (g : R₀ ⟶ C)
    (hg : Etale (Spec.map g)) :
    ∃ (Cs : CommRingCat.{0}) (φ : Q ⟶ Cs) (ψ : Cs ⟶ C), φ.hom.Etale ∧ IsPushout j φ g ψ := by
  have hci : IsClosedImmersion (Spec.map j) := IsClosedImmersion.spec_of_surjective j hj
  have hrange : Set.range (PrimeSpectrum.comap j.hom) = Set.univ := by
    rw [_root_.range_comap_of_surjective _ _ hj, PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    obtain ⟨n, hn⟩ := hnil
    rw [SetLike.mem_coe, mem_nilradical]
    refine ⟨n, ?_⟩
    have : x ^ n ∈ RingHom.ker j.hom ^ n := Ideal.pow_mem_pow hx n
    rw [hn] at this
    exact this
  have hsurj : Function.Surjective (Spec.map j).base := by
    intro x
    obtain ⟨y, hy⟩ := (Set.range_eq_univ.1 hrange) x
    exact ⟨y, hy⟩
  have := hg
  obtain ⟨V', q, hq, e, he⟩ :=
    Stacks.Etale.exists_etale_pullback_iso_of_isClosedImmersion_of_surjective (Spec.map j) hsurj
      (Spec C) (Spec.map g) hg
  have := hq
  have := Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective (Spec.map j) hsurj
  have : IsAffine (pullback q (Spec.map j)) := IsAffine.of_isIso e.hom
  have : IsAffine V' := Stacks.Etale.isAffine_of_isAffine_pullback (Spec.map j) q inferInstance
  let φ : Q ⟶ Γ(V', ⊤) := Spec.preimage (V'.isoSpec.inv ≫ q)
  let ψ : Γ(V', ⊤) ⟶ C := Spec.preimage (e.inv ≫ pullback.fst q (Spec.map j) ≫ V'.isoSpec.hom)
  have hφ : Spec.map φ = V'.isoSpec.inv ≫ q := Spec.map_preimage _
  have hψ : Spec.map ψ = e.inv ≫ pullback.fst q (Spec.map j) ≫ V'.isoSpec.hom :=
    Spec.map_preimage _
  have hpb : IsPullback (Spec.map ψ) (Spec.map g) (Spec.map φ) (Spec.map j) := by
    rw [hφ, hψ]
    refine (IsPullback.of_hasPullback q (Spec.map j)).of_iso e V'.isoSpec (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · rw [Iso.hom_inv_id_assoc]
    · rw [Iso.refl_hom, Category.comp_id, he]
    · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨Γ(V', ⊤), φ, ψ, ?_, ?_⟩
  · have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 inferInstance
  · have h2 : IsPullback ψ.op g.op φ.op j.op := IsPullback.of_map_of_faithful Scheme.Spec hpb
    exact h2.unop

end Sec5lDLift

section Sec5lDRing

/-- Ring form of the étale lift across `A/b^s → A/b ≅ R₀`. -/
private theorem sec5l_d_ring {A R₀ : Type} [CommRing A] [CommRing R₀] {C : CommRingCat.{0}}
    (b : Ideal A) (s : ℕ) (hs : 1 ≤ s) (f : A →+* R₀) (hf : Function.Surjective f)
    (hker : RingHom.ker f = b) (σ : R₀ →+* C)
    (hσ : Etale (Spec.map (CommRingCat.ofHom σ))) :
    ∃ (Cs : CommRingCat.{0}) (_ : Algebra A Cs) (π : Cs →+* C),
      ∃ hk : b ^ s ≤ RingHom.ker (algebraMap A Cs),
        (Ideal.Quotient.lift _ (algebraMap A Cs) (fun _ ha ↦ hk ha)).Etale ∧
        Function.Surjective π ∧ RingHom.ker π = b.map (algebraMap A Cs) ∧
        π.comp (algebraMap A Cs) = σ.comp f := by
  have hbs : ∀ a ∈ b ^ s, f a = 0 := fun a ha ↦ by
    have h1 : a ∈ b := Ideal.pow_le_self (Nat.one_le_iff_ne_zero.1 hs) ha
    rw [← hker] at h1
    exact (RingHom.mem_ker).1 h1
  let j0 : (A ⧸ b ^ s) →+* R₀ := Ideal.Quotient.lift (b ^ s) f hbs
  have hj0 : Function.Surjective j0 := Ideal.Quotient.lift_surjective_of_surjective _ hbs hf
  have hkj : RingHom.ker j0 = b.map (Ideal.Quotient.mk (b ^ s)) := by
    exact (Ideal.ker_quotient_lift f hbs).trans (by rw [hker])
  have hnil : IsNilpotent (RingHom.ker j0) := by
    refine ⟨s, ?_⟩
    rw [hkj, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  obtain ⟨Cs, φ, ψ, hφ, hp⟩ :=
    sec5l_d_lift (Q := CommRingCat.of (A ⧸ b ^ s)) (R₀ := CommRingCat.of R₀) (C := C)
      (CommRingCat.ofHom j0) hj0 hnil (CommRingCat.ofHom σ) hσ
  obtain ⟨hsurj, hkψ⟩ := sec5l_d_pushout hp hj0
  have hw : σ.comp j0 = ψ.hom.comp φ.hom := by
    have := congrArg CommRingCat.Hom.hom hp.w
    exact this
  let alg : Algebra A Cs := (φ.hom.comp (Ideal.Quotient.mk (b ^ s))).toAlgebra
  have halg : algebraMap A Cs = φ.hom.comp (Ideal.Quotient.mk (b ^ s)) := rfl
  have hk : b ^ s ≤ RingHom.ker (algebraMap A Cs) := fun a ha ↦ by
    rw [RingHom.mem_ker, halg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  refine ⟨Cs, alg, ψ.hom, hk, ?_, hsurj, ?_, ?_⟩
  · have : Ideal.Quotient.lift _ (algebraMap A Cs) (fun _ ha ↦ hk ha) = φ.hom :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ rfl)
    rw [this]
    exact hφ
  · rw [halg, ← Ideal.map_map, ← hkj]
    exact hkψ
  · rw [halg, ← RingHom.comp_assoc, ← hw, RingHom.comp_assoc]
    congr 1

end Sec5lDRing

/-! ### Definition 5.7.5: sections on the lifted neighbourhood -/

section Lifts

variable {A R : CommAlgCat.{0} S}

/-- Paper: Complete Definition A.5.7.5, p. 546. For `s ≥ 1`, `𝔟_T^s ⊆ 𝔟_T` lies in the kernel of
`A → R → R/hR`, so `A/𝔟_T^s → R/hR` is defined; on spectra it is the closed immersion
`U₀ = Spec(A/𝔟_T) ↪ Spec(A/𝔟_T^s)`. -/
theorem bIdeal_pow_le_ker (T : SitePresentation A R) {s : ℕ} (hs : 1 ≤ s) :
    bIdeal T ^ s ≤ RingHom.ker ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom) := by
  refine (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.1 hs)).trans ?_
  rw [bIdeal]
  refine sup_le ?_ ?_
  · rw [hIdeal, Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have : T.ε.toRingHom (algebraMap S A h) = algebraMap S R h := T.ε.commutes h
    rw [this]
    exact Ideal.subset_span rfl
  · intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, hx, map_zero]

/-- Paper: Complete Definition A.5.7.5, p. 546, `def:i46-global-sections`, ADI TeX lines 4589–4593. For `s ≥ 1`, an
étale lift `V_s(T) = Spec C_s` of the affine étale `V = Spec C → U₀` across the nilpotent thickening
`U₀ = Spec(A/𝔟_T) ↪ Spec(A/𝔟_T^s)`, with its identification on `U₀`: an `A`-algebra `C_s` killed by
`𝔟_T^s` and étale over `A/𝔟_T^s`, with a surjection `π : C_s → C` whose kernel is `𝔟_T C_s`,
compatible with `A → R → R/hR → C`. -/
@[expose] def IsEtaleLift (T : SitePresentation A R) (s : ℕ) (V : (fibreSpec R).AffineEtale)
    (Cs : Type) [CommRing Cs] [Algebra A Cs] (π : Cs →+* V.left.unop) : Prop :=
  1 ≤ s ∧ ∃ hk : bIdeal T ^ s ≤ RingHom.ker (algebraMap A Cs),
    (Ideal.Quotient.lift _ (algebraMap A Cs) (fun _ ha ↦ hk ha)).Etale ∧
    Function.Surjective π ∧ RingHom.ker π = (bIdeal T).map (algebraMap A Cs) ∧
    π.comp (algebraMap A Cs) =
      (strHom V).comp ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom)

/-- Paper: Complete Definition A.5.7.5, p. 546 ("the unique étale lift"), topological invariance of the étale
site [SP, Tag 04DY]. For `s ≥ 1` every affine étale `V → U₀` has an étale lift across
`Spec(A/𝔟_T^s)`. -/
theorem exists_etaleLift (T : SitePresentation A R) {s : ℕ} (hs : 1 ≤ s)
    (V : (fibreSpec R).AffineEtale) :
    ∃ (Cs : CommRingCat.{0}) (_ : Algebra A Cs) (π : Cs →+* V.left.unop), IsEtaleLift T s V Cs π := by
  have hmap : (hIdeal A).map T.ε.toRingHom = hIdeal R := by
    rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton]
    congr 2
    exact T.ε.commutes h
  have hker : RingHom.ker ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom) = bIdeal T := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← hmap,
      Ideal.comap_map_of_surjective T.ε.toRingHom T.onto, bIdeal]
    rfl
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom) :=
    Ideal.Quotient.mk_surjective.comp T.onto
  have hσ : Etale (Spec.map (CommRingCat.ofHom (strHom V))) := by
    have h1 : Spec.map (CommRingCat.ofHom (strHom V)) = V.hom := Spec.map_preimage _
    rw [h1]
    exact V.prop
  obtain ⟨Cs, alg, π, hk, het, hπ, hkπ, hcomp⟩ :=
    sec5l_d_ring (C := V.left.unop) (bIdeal T) s hs _ hsurj hker (strHom V) hσ
  exact ⟨Cs, alg, π, hs, hk, het, hπ, hkπ, hcomp⟩

/-- Paper: Complete Definition A.5.7.5, p. 546 ("the unique étale lift ... with its identification on `U₀`").
Two étale lifts are isomorphic by a unique `A`-algebra isomorphism compatible with the
identifications on `U₀`. -/
theorem etaleLift_unique (T : SitePresentation A R) (s : ℕ) (_hs : 1 ≤ s) (V : (fibreSpec R).AffineEtale)
    (Cs Cs' : Type) [CommRing Cs] [Algebra A Cs] [CommRing Cs'] [Algebra A Cs']
    (π : Cs →+* V.left.unop) (π' : Cs' →+* V.left.unop) (hl : IsEtaleLift T s V Cs π)
    (hl' : IsEtaleLift T s V Cs' π') :
    ∃! e : Cs ≃ₐ[A] Cs', π'.comp e.toRingHom = π := by
  obtain ⟨-, hk, het, hsurj, hker, hcomp⟩ := hl
  obtain ⟨-, hk', het', hsurj', hker', hcomp'⟩ := hl'
  have hid : bIdeal T ≤ (bIdeal T).comap (RingHom.id A) := by rw [Ideal.comap_id]
  have hκ : (((RingHom.id _).comp π).comp (algebraMap A Cs)) =
      (π'.comp (algebraMap A Cs')).comp (RingHom.id A) := by
    rw [RingHom.id_comp, RingHom.comp_id, hcomp, hcomp']
  have hκ' : (((RingHom.id _).comp π').comp (algebraMap A Cs')) =
      (π.comp (algebraMap A Cs)).comp (RingHom.id A) := by
    rw [RingHom.id_comp, RingHom.comp_id, hcomp, hcomp']
  have hκ1 : (((RingHom.id _).comp π).comp (algebraMap A Cs)) =
      (π.comp (algebraMap A Cs)).comp (RingHom.id A) := by
    rw [RingHom.id_comp, RingHom.comp_id]
  have hκ2 : (((RingHom.id _).comp π').comp (algebraMap A Cs')) =
      (π'.comp (algebraMap A Cs')).comp (RingHom.id A) := by
    rw [RingHom.id_comp, RingHom.comp_id]
  obtain ⟨lam, ⟨hl1, hl2⟩, hlu⟩ := sec5l_a_exists_lam (bIdeal T) (bIdeal T) s s (RingHom.id A) hid
    le_rfl hk het hk' π π' hsurj' hker' (RingHom.id _) hκ
  obtain ⟨mu, ⟨hm1, hm2⟩, -⟩ := sec5l_a_exists_lam (bIdeal T) (bIdeal T) s s (RingHom.id A) hid
    le_rfl hk' het' hk π' π hsurj hker (RingHom.id _) hκ'
  obtain ⟨i1, -, hu1⟩ := sec5l_a_exists_lam (bIdeal T) (bIdeal T) s s (RingHom.id A) hid
    le_rfl hk het hk π π hsurj hker (RingHom.id _) hκ1
  obtain ⟨i2, -, hu2⟩ := sec5l_a_exists_lam (bIdeal T) (bIdeal T) s s (RingHom.id A) hid
    le_rfl hk' het' hk' π' π' hsurj' hker' (RingHom.id _) hκ2
  rw [RingHom.comp_id] at hl1 hm1
  rw [RingHom.id_comp] at hl2 hm2
  have hml : mu.comp lam = RingHom.id Cs := by
    have a1 : mu.comp lam = i1 := hu1 _ ⟨by rw [RingHom.comp_assoc, hl1, hm1, RingHom.comp_id],
      by rw [← RingHom.comp_assoc, hm2, hl2, RingHom.id_comp]⟩
    have a2 : RingHom.id Cs = i1 := hu1 _ ⟨by rw [RingHom.id_comp, RingHom.comp_id],
      by rw [RingHom.comp_id, RingHom.id_comp]⟩
    rw [a1, a2]
  have hlm : lam.comp mu = RingHom.id Cs' := by
    have a1 : lam.comp mu = i2 := hu2 _ ⟨by rw [RingHom.comp_assoc, hm1, hl1, RingHom.comp_id],
      by rw [← RingHom.comp_assoc, hl2, hm2, RingHom.id_comp]⟩
    have a2 : RingHom.id Cs' = i2 := hu2 _ ⟨by rw [RingHom.id_comp, RingHom.comp_id],
      by rw [RingHom.comp_id, RingHom.id_comp]⟩
    rw [a1, a2]
  let lamA : Cs →ₐ[A] Cs' := { lam with commutes' := fun r ↦ congr($hl1 r) }
  let muA : Cs' →ₐ[A] Cs := { mu with commutes' := fun r ↦ congr($hm1 r) }
  let e : Cs ≃ₐ[A] Cs' := AlgEquiv.ofAlgHom lamA muA (AlgHom.ext fun x ↦ congr($hlm x))
    (AlgHom.ext fun x ↦ congr($hml x))
  refine ⟨e, RingHom.ext fun x ↦ congr($hl2 x), fun e' he' ↦ ?_⟩
  have h3 : (e'.toRingHom : Cs →+* Cs') = lam := by
    refine hlu _ ⟨RingHom.ext fun a ↦ ?_, ?_⟩
    · exact e'.commutes a
    · rw [he', RingHom.id_comp]
  exact AlgEquiv.ext fun x ↦ congr($h3 x)

/-- Paper: Complete Definition A.5.7.5, p. 546 (non-vacuity). For `V = U₀` (the identity of `Spec(R/hR)`) the
ring `A/𝔟_T^s` itself is an étale lift, for every presentation and every `s ≥ 1`. -/
theorem etaleLift_self (T : SitePresentation A R) {s : ℕ} (hs : 1 ≤ s) :
    let V := @Scheme.AffineEtale.mk _ (CommRingCat.of (R ⧸ hIdeal R)) (𝟙 (fibreSpec R))
      (inferInstance : Etale (𝟙 (fibreSpec R)))
    ∃ π : (A ⧸ bIdeal T ^ s) →+* V.left.unop, IsEtaleLift T s V (A ⧸ bIdeal T ^ s) π := by
  intro V
  have hstr : strHom V = RingHom.id _ := by
    change (Spec.preimage (𝟙 (Spec (CommRingCat.of (R ⧸ hIdeal R))))).hom = RingHom.id _
    rw [Spec.preimage_id]
    rfl
  have hk : bIdeal T ^ s ≤ RingHom.ker (algebraMap A (A ⧸ bIdeal T ^ s)) := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  refine ⟨Ideal.Quotient.lift (bIdeal T ^ s)
    ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom)
    (fun a ha ↦ RingHom.mem_ker.1 (bIdeal_pow_le_ker T hs ha)), hs, hk, ?_, ?_, ?_, ?_⟩
  · have hid : Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A (A ⧸ bIdeal T ^ s))
        (fun _ ha ↦ hk ha) = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      ext x
      rfl
    rw [hid]
    exact RingHom.Etale.of_bijective Function.bijective_id
  · apply Ideal.Quotient.lift_surjective_of_surjective
    exact Ideal.Quotient.mk_surjective.comp T.onto
  · refine (Ideal.ker_quotient_lift (I := bIdeal T ^ s)
      ((Ideal.Quotient.mk (hIdeal R)).comp T.ε.toRingHom) (bIdeal_pow_le_ker T hs)).trans ?_
    rw [sec5l_b_ker_eq, Ideal.Quotient.algebraMap_eq]
  · rw [hstr]
    ext x
    rfl

end Lifts

/-! ### Precisions -/

section Precision

/-- Paper: Complete (A.5.2.2)–(A.5.2.3), p. 531, and §5.7, p. 68. The precision indices `(m, N)`, two
*positive* integers, ordered componentwise; a type synonym of `ℕ+ × ℕ+` carrying only its preorder
category (so that the index category is unambiguous). -/
@[expose] def Precision : Type := ℕ+ × ℕ+

/-- Paper: Complete (A.5.2.3), p. 531. The componentwise order on precisions. -/
instance instPreorderPrecisionSec5j : Preorder Precision := inferInstanceAs (Preorder (ℕ+ × ℕ+))

/-- Paper: Complete (A.5.2.3), p. 531. The precision `(m, N)`. -/
@[expose] def Precision.mk (m N : ℕ+) : Precision := (m, N)

/-- Paper: Complete (A.5.2.3), p. 531. The height exponent `m ≥ 1` of a precision. -/
@[expose] def Precision.m (p : Precision) : ℕ := Prod.fst (α := ℕ+) (β := ℕ+) p

/-- Paper: Complete (A.5.2.3), p. 531. The divided-power bound `N ≥ 1` of a precision. -/
@[expose] def Precision.N (p : Precision) : ℕ := Prod.snd (α := ℕ+) (β := ℕ+) p

/-- Paper: Complete (A.5.2.3), p. 531. An arrow of precisions is a componentwise inequality. -/
theorem Precision.le_of_hom {p q : Precision} (u : p ⟶ q) : p.m ≤ q.m ∧ p.N ≤ q.N :=
  Prod.mk_le_mk.1 (leOfHom u)

/-- Paper: Complete Definition A.5.7.7, p. 546. The positive diagonal `n ↦ (n + 1, n + 1)` is monotone. -/
theorem Precision.diag_monotone :
    Monotone (fun n : ℕ ↦ Precision.mk ⟨n+1, Nat.succ_pos n⟩ ⟨n+1, Nat.succ_pos n⟩) :=
  fun _ _ hle ↦ Prod.mk_le_mk.2 ⟨Nat.succ_le_succ hle, Nat.succ_le_succ hle⟩

end Precision

/-! ### Helpers: lifts of arrows of `𝒯_X` to étale lifts -/

section Sec5lCHelpers

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

private theorem sec5l_c_strHom_comm {P' P : SiteTriple f} (g : P' ⟶ P) :
    g.k.unop.hom.comp (strHom P.V) = (strHom P'.V).comp (fibreHom g.φ) := by
  have hc := g.k_comm
  have h2 : Spec.map (Spec.preimage
        (P.V.hom : Spec P.V.left.unop ⟶ Spec (CommRingCat.of (P.R ⧸ hIdeal P.R))) ≫ g.k.unop) =
      Spec.map (CommRingCat.ofHom (fibreHom g.φ) ≫ Spec.preimage
        (P'.V.hom : Spec P'.V.left.unop ⟶ Spec (CommRingCat.of (P'.R ⧸ hIdeal P'.R)))) := by
    rw [Spec.map_comp, Spec.map_comp]
    exact Eq.trans (congrArg (Spec.map g.k.unop ≫ ·) (Spec.map_preimage _))
      (hc.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom (fibreHom g.φ)))
        (Spec.map_preimage _).symm))
  have h3 := Spec.map_injective h2
  exact congrArg CommRingCat.Hom.hom h3

private theorem sec5l_c_bIdeal_le {P' P : SiteTriple f} (g : P' ⟶ P) :
    bIdeal P.T ≤ (bIdeal P'.T).comap g.ρ.toRingHom := by
  rw [bIdeal]
  refine sup_le ?_ ?_
  · rw [hIdeal, Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have h1 : g.ρ.toRingHom (algebraMap S P.A h) = algebraMap S P'.A h := g.ρ.commutes h
    rw [h1]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  · intro x hx
    rw [Ideal.mem_comap]
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker] at hx ⊢
    have h1 : P'.T.ε (g.ρ x) = g.φ (P.T.ε x) := congrArg (fun F : P.A →ₐ[S] P'.R ↦ F x) g.adm.2.1
    have h2 : P.T.ε x = 0 := hx
    change P'.T.ε (g.ρ x) = 0
    rw [h1, h2, map_zero]

private theorem sec5l_c_exists_lam {P' P : SiteTriple f} (g : P' ⟶ P) (s s' : ℕ) (hle : s' ≤ s)
    (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
    (Cs' : Type) [CommRing Cs'] [Algebra P'.A Cs'] (π' : Cs' →+* P'.V.left.unop)
    (hl : IsEtaleLift P.T s P.V Cs π) (hl' : IsEtaleLift P'.T s' P'.V Cs' π') :
    ∃ lam : Cs →+* Cs', lam.comp (algebraMap P.A Cs) = (algebraMap P'.A Cs').comp g.ρ.toRingHom ∧
      π'.comp lam = g.k.unop.hom.comp π := by
  obtain ⟨-, hk, het, -, -, hc⟩ := hl
  obtain ⟨-, hk', -, hsurj', hker', hc'⟩ := hl'
  obtain ⟨lam, hlam, -⟩ := sec5l_a_exists_lam (bIdeal P.T) (bIdeal P'.T) s s' g.ρ.toRingHom
    (sec5l_c_bIdeal_le g) hle hk het hk' π π' hsurj' hker' g.k.unop.hom (by
      refine RingHom.ext fun a ↦ ?_
      have e1 : π (algebraMap P.A Cs a) =
          strHom P.V (Ideal.Quotient.mk (hIdeal P.R) (P.T.ε a)) := congrArg (fun F ↦ F a) hc
      have e2 : π' (algebraMap P'.A Cs' (g.ρ a)) =
          strHom P'.V (Ideal.Quotient.mk (hIdeal P'.R) (P'.T.ε (g.ρ a))) :=
        congrArg (fun F ↦ F (g.ρ a)) hc'
      change g.k.unop.hom (π (algebraMap P.A Cs a)) = π' (algebraMap P'.A Cs' (g.ρ a))
      rw [e1, e2]
      have h1 := congrArg (fun F ↦ F (Ideal.Quotient.mk (hIdeal P.R) (P.T.ε a)))
        (sec5l_c_strHom_comm g)
      have h2 : P'.T.ε (g.ρ a) = g.φ (P.T.ε a) :=
        congrArg (fun F : P.A →ₐ[S] P'.R ↦ F a) g.adm.2.1
      refine h1.trans ?_
      change strHom P'.V (Ideal.Quotient.mk _ (g.φ (P.T.ε a))) =
        strHom P'.V (Ideal.Quotient.mk _ (P'.T.ε (g.ρ a)))
      rw [h2])
  exact ⟨lam, hlam⟩

end Sec5lCHelpers

/-! ### Helpers: independence of the thickening and construction of the structure system -/

section Sec5l2LiftAlgebra

/-- For `X` smooth over `S`, the coordinate ring of every étale chart in `𝒯_X` is `S`-flat. -/
private theorem sec5l2_flat_of_smooth {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (hf : Smooth f) (P : SiteTriple f) : Module.Flat S P.R := by
  have : Etale P.chart := P.etale
  have : Smooth P.chart := inferInstance
  have : Smooth f := hf
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap S P.R))) := by
    rw [← P.over]
    infer_instance
  have hsm' : (algebraMap S P.R).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hsm
  have : Algebra.Smooth S P.R := RingHom.smooth_algebraMap.1 hsm'
  exact Algebra.Smooth.flat S P.R

/-- The explicit killing exponent `m (e (N - 1) + 1) ≥ 1` of Lemma 5.7.4. -/
private def sec5l2_killExp {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (p : Precision) (P : SiteTriple f) : ℕ :=
  p.m * (P.T.arity * (p.N - 1) + 1)

private theorem sec5l2_killExp_pos {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (p : Precision) (P : SiteTriple f) : 1 ≤ sec5l2_killExp p P :=
  Nat.mul_pos p.1.pos (Nat.succ_pos _)

private theorem sec5l2_killExp_kills {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (hf : Smooth f) (p : Precision) (P : SiteTriple f) :
    ∀ x ∈ bIdeal P.T ^ sec5l2_killExp p P, ∀ y : structureModule P.T p.m p.N, x • y = 0 :=
  nilpotentSupport P.T (sec5l2_flat_of_smooth hf P) p.m p.N p.1.pos p.2.pos

/-- Reducing an étale lift at level `s` modulo `𝔟_T^{s'}` (`1 ≤ s' ≤ s`) yields an étale lift at
level `s'`. -/
private theorem sec5l2_isEtaleLift_quot {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {s s' : ℕ} (hs' : 1 ≤ s') (hle : s' ≤ s)
    (Cs : Type) [CommRing Cs] [Algebra A Cs] (π : Cs →+* V.left.unop)
    (hl : IsEtaleLift T s V Cs π) :
    let I' : Ideal Cs := (bIdeal T ^ s').map (algebraMap A Cs)
    ∃ π' : (Cs ⧸ I') →+* V.left.unop,
      π'.comp (Ideal.Quotient.mk I') = π ∧ IsEtaleLift T s' V (Cs ⧸ I') π' := by
  intro I'
  obtain ⟨-, hk, het, hsurj, hker, hcomp⟩ := hl
  have hI'ker : ∀ c ∈ I', π c = 0 := by
    intro c hc
    have hle1 : I' ≤ (bIdeal T).map (algebraMap A Cs) :=
      Ideal.map_mono (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.1 hs'))
    rw [← hker] at hle1
    exact (RingHom.mem_ker).1 (hle1 hc)
  let π' : (Cs ⧸ I') →+* V.left.unop := Ideal.Quotient.lift I' π hI'ker
  have hπ'comp : π'.comp (Ideal.Quotient.mk I') = π := Ideal.Quotient.lift_comp_mk _ _ _
  have hk' : bIdeal T ^ s' ≤ RingHom.ker (algebraMap A (Cs ⧸ I')) := by
    intro a ha
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I' (algebraMap A Cs a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  refine ⟨π', hπ'comp, hs', hk', ?_, ?_, ?_, ?_⟩
  · -- Etaleness of `A/b^{s'} → Cs/I'` via base change from `A/b^s → Cs`
    let As := A ⧸ bIdeal T ^ s
    let As' := A ⧸ bIdeal T ^ s'
    let algAs : Algebra As Cs :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A Cs) (fun _ ha ↦ hk ha)).toAlgebra
    have : Algebra.Etale As Cs := het
    have hpow : bIdeal T ^ s ≤ bIdeal T ^ s' := Ideal.pow_le_pow_right hle
    let q : As →+* As' := Ideal.Quotient.factor hpow
    have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective hpow
    let J : Ideal As := (bIdeal T ^ s').map (Ideal.Quotient.mk (bIdeal T ^ s))
    have hkerq : RingHom.ker q = J :=
      (Ideal.ker_quotient_lift (Ideal.Quotient.mk (bIdeal T ^ s'))
        (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hpow ha))).trans (by rw [Ideal.mk_ker])
    have hJI' : J.map (algebraMap As Cs) = I' := by
      rw [Ideal.map_map]
      have : (algebraMap As Cs).comp (Ideal.Quotient.mk (bIdeal T ^ s)) = algebraMap A Cs :=
        Ideal.Quotient.lift_comp_mk _ _ _
      rw [this]
    let e1 : (As ⧸ J) ≃+* As' :=
      (Ideal.quotEquivOfEq hkerq.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
    let e2 : (Cs ⧸ I') ≃+* (As ⧸ J) ⊗[As] Cs :=
      (Ideal.quotEquivOfEq hJI'.symm).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot Cs J).toRingEquiv.trans
          (Algebra.TensorProduct.comm As Cs (As ⧸ J)).toRingEquiv)
    have hbc : (algebraMap (As ⧸ J) ((As ⧸ J) ⊗[As] Cs)).Etale :=
      RingHom.etale_algebraMap.2 (Algebra.Etale.baseChange (R := As) (A := Cs) (B := As ⧸ J))
    have hfac : Ideal.Quotient.lift (bIdeal T ^ s') (algebraMap A (Cs ⧸ I')) (fun _ ha ↦ hk' ha) =
        e2.symm.toRingHom.comp ((algebraMap (As ⧸ J) ((As ⧸ J) ⊗[As] Cs)).comp e1.symm.toRingHom) := by
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
      apply e2.injective
      change e2 (Ideal.Quotient.mk I' (algebraMap A Cs a)) =
        e2 (e2.symm (algebraMap (As ⧸ J) ((As ⧸ J) ⊗[As] Cs)
          (e1.symm (Ideal.Quotient.mk (bIdeal T ^ s') a))))
      rw [RingEquiv.apply_symm_apply]
      have he1 : e1 (Ideal.Quotient.mk J (Ideal.Quotient.mk (bIdeal T ^ s) a)) =
          Ideal.Quotient.mk (bIdeal T ^ s') a := by
        change RingHom.quotientKerEquivOfSurjective hq_surj
          (Ideal.quotEquivOfEq hkerq.symm (Ideal.Quotient.mk J (Ideal.Quotient.mk (bIdeal T ^ s) a))) = _
        rfl
      have he1s : e1.symm (Ideal.Quotient.mk (bIdeal T ^ s') a) =
          Ideal.Quotient.mk J (Ideal.Quotient.mk (bIdeal T ^ s) a) := by
        rw [← he1, RingEquiv.symm_apply_apply]
      rw [he1s]
      change e2 (Ideal.Quotient.mk I' (algebraMap A Cs a)) =
        (Ideal.Quotient.mk J (Ideal.Quotient.mk (bIdeal T ^ s) a)) ⊗ₜ[As] (1 : Cs)
      have ha_eq : algebraMap A Cs a = algebraMap As Cs (Ideal.Quotient.mk (bIdeal T ^ s) a) :=
        (Ideal.Quotient.lift_mk _ _ _).symm
      rw [ha_eq, Algebra.algebraMap_eq_smul_one]
      have hmk : e2 (Ideal.Quotient.mk I' (Ideal.Quotient.mk (bIdeal T ^ s) a • (1 : Cs))) =
          (1 : As ⧸ J) ⊗ₜ[As] (Ideal.Quotient.mk (bIdeal T ^ s) a • (1 : Cs)) := by
        change Algebra.TensorProduct.comm As Cs (As ⧸ J)
          (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Cs J
            (Ideal.Quotient.mk (J.map (algebraMap As Cs)) _)) = _
        rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
        rfl
      rw [hmk, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [hfac]
    exact RingHom.Etale.respectsIso.1 _ e2.symm (RingHom.Etale.respectsIso.2 _ e1.symm hbc)
  · exact Ideal.Quotient.lift_surjective_of_surjective I' hI'ker hsurj
  · exact (Ideal.ker_quotient_lift π hI'ker).trans (by rw [hker, Ideal.map_map]; rfl)
  · rw [← hcomp, ← hπ'comp, RingHom.comp_assoc]
    rfl

/-- Uniqueness of lifts for a single object `(T, V)` when `s' ≤ s`. -/
private theorem sec5l2_exists_lam_self {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {s s' : ℕ} (hle : s' ≤ s)
    (Cs : Type) [CommRing Cs] [Algebra A Cs] (π : Cs →+* V.left.unop)
    (Cs' : Type) [CommRing Cs'] [Algebra A Cs'] (π' : Cs' →+* V.left.unop)
    (hl : IsEtaleLift T s V Cs π) (hl' : IsEtaleLift T s' V Cs' π') :
    ∃! lam : Cs →+* Cs', lam.comp (algebraMap A Cs) = algebraMap A Cs' ∧ π'.comp lam = π := by
  obtain ⟨-, hk, het, -, -, hc⟩ := hl
  obtain ⟨-, hk', -, hsurj', hker', hc'⟩ := hl'
  have hid : bIdeal T ≤ (bIdeal T).comap (RingHom.id A) := by rw [Ideal.comap_id]
  have hκ : ((RingHom.id _).comp π).comp (algebraMap A Cs) =
      (π'.comp (algebraMap A Cs')).comp (RingHom.id A) := by
    rw [RingHom.id_comp, RingHom.comp_id, hc, hc']
  obtain ⟨lam, ⟨h1, h2⟩, hu⟩ := sec5l_a_exists_lam (bIdeal T) (bIdeal T) s s' (RingHom.id A) hid
    hle hk het hk' π π' hsurj' hker' (RingHom.id _) hκ
  rw [RingHom.comp_id] at h1
  rw [RingHom.id_comp] at h2
  refine ⟨lam, ⟨h1, h2⟩, fun mu ⟨hm1, hm2⟩ ↦ hu mu ⟨by rw [hm1, RingHom.comp_id],
    by rw [hm2, RingHom.id_comp]⟩⟩

/-- For `1 ≤ s' ≤ s`, the unique lift `lam : Cs →+* Cs'` of `id_V` is surjective with kernel
`𝔟_T^{s'} Cs`. -/
private theorem sec5l2_lam_surj_ker {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {s s' : ℕ} (hs' : 1 ≤ s') (hle : s' ≤ s)
    (Cs : Type) [CommRing Cs] [Algebra A Cs] (π : Cs →+* V.left.unop)
    (Cs' : Type) [CommRing Cs'] [Algebra A Cs'] (π' : Cs' →+* V.left.unop)
    (hl : IsEtaleLift T s V Cs π) (hl' : IsEtaleLift T s' V Cs' π')
    (lam : Cs →+* Cs') (h1 : lam.comp (algebraMap A Cs) = algebraMap A Cs')
    (h2 : π'.comp lam = π) :
    Function.Surjective lam ∧ RingHom.ker lam = (bIdeal T ^ s').map (algebraMap A Cs) := by
  set I' : Ideal Cs := (bIdeal T ^ s').map (algebraMap A Cs)
  obtain ⟨πq, hπq, hlq⟩ := sec5l2_isEtaleLift_quot T V hs' hle Cs π hl
  obtain ⟨e, he, -⟩ := etaleLift_unique T s' hs' V (Cs ⧸ I') Cs' πq π' hlq hl'
  obtain ⟨_, _, huniq⟩ := sec5l2_exists_lam_self T V hle Cs π Cs' π' hl hl'
  have hcomp_eq : lam = e.toRingHom.comp (Ideal.Quotient.mk I') := by
    have a1 := huniq lam ⟨h1, h2⟩
    have a2 := huniq (e.toRingHom.comp (Ideal.Quotient.mk I')) ⟨by
      ext a
      exact e.commutes a, by rw [← RingHom.comp_assoc, he, hπq]⟩
    exact a1.trans a2.symm
  rw [hcomp_eq]
  refine ⟨e.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  ext c
  change e (Ideal.Quotient.mk I' c) = 0 ↔ c ∈ I'
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- A surjective `A`-algebra map `Cs →ₐ[A] Cs'` with kernel `J · Cs` induces an isomorphism
`Cs ⊗[A] M ≃ₗ[A] Cs' ⊗[A] M` whenever `J` annihilates `M`. -/
private def sec5l2_tensor_equiv_of_lam {A Cs Cs' M : Type} [CommRing A] [CommRing Cs]
    [CommRing Cs'] [Algebra A Cs] [Algebra A Cs'] [AddCommGroup M] [Module A M]
    (J : Ideal A) (hM : ∀ x ∈ J, ∀ y : M, x • y = 0)
    (lam : Cs →ₐ[A] Cs') (hsurj : Function.Surjective lam)
    (hker : RingHom.ker lam.toRingHom = J.map (algebraMap A Cs)) :
    (Cs ⊗[A] M) ≃ₗ[A] (Cs' ⊗[A] M) := by
  let I : Ideal Cs := RingHom.ker lam.toRingHom
  let e : (Cs ⧸ I) ≃ₐ[A] Cs' := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hle : I.restrictScalars A ≤ LinearMap.ker (TensorProduct.mk A Cs M) := by
    let K : Ideal Cs :=
      { carrier := {c : Cs | ∀ y : M, c ⊗ₜ[A] y = 0}
        zero_mem' := fun y ↦ TensorProduct.zero_tmul (R := A) (M := Cs) (N := M) y
        add_mem' := fun {a b} ha hb y ↦ by rw [TensorProduct.add_tmul, ha y, hb y, add_zero]
        smul_mem' := fun r {c} hc y ↦ by
          have h1 : (r * c) ⊗ₜ[A] y = r • (c ⊗ₜ[A] y) := rfl
          rw [smul_eq_mul, h1, hc y, smul_zero] }
    have hJK : J.map (algebraMap A Cs) ≤ K := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha y
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, hM a ha y, TensorProduct.tmul_zero]
    intro c hc
    rw [LinearMap.mem_ker]
    ext y
    exact hJK (hker ▸ hc) y
  let bil : (Cs ⧸ I) →ₗ[A] M →ₗ[A] (Cs ⊗[A] M) :=
    Submodule.liftQ (I.restrictScalars A) (TensorProduct.mk A Cs M) hle
  let inv : (Cs' ⊗[A] M) →ₗ[A] (Cs ⊗[A] M) :=
    (TensorProduct.lift bil).comp (e.symm.toLinearMap.rTensor M)
  refine LinearEquiv.ofLinearMap (lam.toLinearMap.rTensor M) inv ?_ ?_
  · refine TensorProduct.ext' fun c' y ↦ ?_
    obtain ⟨c, rfl⟩ := hsurj c'
    have hec : e.symm (lam c) = Ideal.Quotient.mk I c := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change (lam.toLinearMap.rTensor M) (TensorProduct.lift bil (e.symm (lam c) ⊗ₜ[A] y)) =
      lam c ⊗ₜ[A] y
    rw [hec, TensorProduct.lift.tmul]
    rfl
  · refine TensorProduct.ext' fun c y ↦ ?_
    have hec : e.symm (lam c) = Ideal.Quotient.mk I c := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change TensorProduct.lift bil (e.symm (lam c) ⊗ₜ[A] y) = c ⊗ₜ[A] y
    rw [hec, TensorProduct.lift.tmul]
    rfl

private theorem sec5l2_tensor_equiv_of_lam_tmul {A Cs Cs' M : Type} [CommRing A] [CommRing Cs]
    [CommRing Cs'] [Algebra A Cs] [Algebra A Cs'] [AddCommGroup M] [Module A M]
    (J : Ideal A) (hM : ∀ x ∈ J, ∀ y : M, x • y = 0)
    (lam : Cs →ₐ[A] Cs') (hsurj : Function.Surjective lam)
    (hker : RingHom.ker lam.toRingHom = J.map (algebraMap A Cs)) (c : Cs) (y : M) :
    sec5l2_tensor_equiv_of_lam J hM lam hsurj hker (c ⊗ₜ[A] y) = lam c ⊗ₜ[A] y :=
  rfl

/-- Canonical `A`-linear isomorphism between `C₁ ⊗_A M` and `C₂ ⊗_A M` for any two étale lifts
`(s₁, C₁, π₁)` and `(s₂, C₂, π₂)` of `V` whose thickening ideals both kill `M`. -/
private def sec5l2_canEquiv {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {M : Type} [AddCommGroup M] [Module A M]
    (s₁ : ℕ) (C₁ : Type) [CommRing C₁] [Algebra A C₁] (π₁ : C₁ →+* V.left.unop)
    (hs₁ : 1 ≤ s₁) (hl₁ : IsEtaleLift T s₁ V C₁ π₁)
    (hM₁ : ∀ x ∈ bIdeal T ^ s₁, ∀ y : M, x • y = 0)
    (s₂ : ℕ) (C₂ : Type) [CommRing C₂] [Algebra A C₂] (π₂ : C₂ →+* V.left.unop)
    (hs₂ : 1 ≤ s₂) (hl₂ : IsEtaleLift T s₂ V C₂ π₂)
    (hM₂ : ∀ x ∈ bIdeal T ^ s₂, ∀ y : M, x • y = 0) :
    (C₁ ⊗[A] M) ≃ₗ[A] (C₂ ⊗[A] M) := by
  have hs3 : 1 ≤ max s₁ s₂ := le_max_of_le_left hs₁
  have hex := exists_etaleLift T hs3 V
  let C₃ : CommRingCat.{0} := hex.choose
  letI alg₃ : Algebra A C₃ := hex.choose_spec.choose
  let π₃ : C₃ →+* V.left.unop := hex.choose_spec.choose_spec.choose
  have hl₃ : IsEtaleLift T (max s₁ s₂) V C₃ π₃ := hex.choose_spec.choose_spec.choose_spec
  have hlam1 := sec5l2_exists_lam_self T V (le_max_left s₁ s₂) C₃ π₃ C₁ π₁ hl₃ hl₁
  let lam1 : C₃ →ₐ[A] C₁ :=
    { hlam1.choose with commutes' := fun a ↦ congrArg (fun F ↦ F a) hlam1.choose_spec.1.1 }
  have hsk1 := sec5l2_lam_surj_ker T V hs₁ (le_max_left s₁ s₂) C₃ π₃ C₁ π₁ hl₃ hl₁
    hlam1.choose hlam1.choose_spec.1.1 hlam1.choose_spec.1.2
  have hlam2 := sec5l2_exists_lam_self T V (le_max_right s₁ s₂) C₃ π₃ C₂ π₂ hl₃ hl₂
  let lam2 : C₃ →ₐ[A] C₂ :=
    { hlam2.choose with commutes' := fun a ↦ congrArg (fun F ↦ F a) hlam2.choose_spec.1.1 }
  have hsk2 := sec5l2_lam_surj_ker T V hs₂ (le_max_right s₁ s₂) C₃ π₃ C₂ π₂ hl₃ hl₂
    hlam2.choose hlam2.choose_spec.1.1 hlam2.choose_spec.1.2
  exact (sec5l2_tensor_equiv_of_lam (bIdeal T ^ s₁) hM₁ lam1 hsk1.1 hsk1.2).symm.trans
    (sec5l2_tensor_equiv_of_lam (bIdeal T ^ s₂) hM₂ lam2 hsk2.1 hsk2.2)

/-- Characterizing property of `sec5l2_canEquiv`: for any common refinement `(s', C', π')` with
`s₁ ≤ s'` and `s₂ ≤ s'` and lifts `μ₁ : C' → C₁`, `μ₂ : C' → C₂`, it carries `μ₁ c ⊗ₜ y` to
`μ₂ c ⊗ₜ y`. -/
private theorem sec5l2_canEquiv_spec {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {M : Type} [AddCommGroup M] [Module A M]
    (s₁ : ℕ) (C₁ : Type) [CommRing C₁] [Algebra A C₁] (π₁ : C₁ →+* V.left.unop)
    (hs₁ : 1 ≤ s₁) (hl₁ : IsEtaleLift T s₁ V C₁ π₁)
    (hM₁ : ∀ x ∈ bIdeal T ^ s₁, ∀ y : M, x • y = 0)
    (s₂ : ℕ) (C₂ : Type) [CommRing C₂] [Algebra A C₂] (π₂ : C₂ →+* V.left.unop)
    (hs₂ : 1 ≤ s₂) (hl₂ : IsEtaleLift T s₂ V C₂ π₂)
    (hM₂ : ∀ x ∈ bIdeal T ^ s₂, ∀ y : M, x • y = 0)
    (s' : ℕ) (hle1 : s₁ ≤ s') (hle2 : s₂ ≤ s')
    (C' : Type) [CommRing C'] [Algebra A C'] (π' : C' →+* V.left.unop)
    (hl' : IsEtaleLift T s' V C' π')
    (μ₁ : C' →+* C₁) (hμ1a : μ₁.comp (algebraMap A C') = algebraMap A C₁) (hμ1b : π₁.comp μ₁ = π')
    (μ₂ : C' →+* C₂) (hμ2a : μ₂.comp (algebraMap A C') = algebraMap A C₂) (hμ2b : π₂.comp μ₂ = π')
    (c : C') (y : M) :
    sec5l2_canEquiv T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₂ C₂ π₂ hs₂ hl₂ hM₂ (μ₁ c ⊗ₜ[A] y) =
      μ₂ c ⊗ₜ[A] y := by
  have hs3 : 1 ≤ max s₁ s₂ := le_max_of_le_left hs₁
  have hex := exists_etaleLift T hs3 V
  let C₃ : CommRingCat.{0} := hex.choose
  let alg₃ : Algebra A C₃ := hex.choose_spec.choose
  let π₃ : C₃ →+* V.left.unop := hex.choose_spec.choose_spec.choose
  have hl₃ : IsEtaleLift T (max s₁ s₂) V C₃ π₃ := hex.choose_spec.choose_spec.choose_spec
  have hlam1 := sec5l2_exists_lam_self T V (le_max_left s₁ s₂) C₃ π₃ C₁ π₁ hl₃ hl₁
  have hlam2 := sec5l2_exists_lam_self T V (le_max_right s₁ s₂) C₃ π₃ C₂ π₂ hl₃ hl₂
  obtain ⟨ν, ⟨hνa, hνb⟩, -⟩ :=
    sec5l2_exists_lam_self T V (max_le hle1 hle2) C' π' C₃ π₃ hl' hl₃
  have h1 : hlam1.choose.comp ν = μ₁ := by
    obtain ⟨_, _, hu⟩ := sec5l2_exists_lam_self T V hle1 C' π' C₁ π₁ hl' hl₁
    exact (hu _ ⟨by rw [RingHom.comp_assoc, hνa, hlam1.choose_spec.1.1],
      by rw [← RingHom.comp_assoc, hlam1.choose_spec.1.2, hνb]⟩).trans (hu μ₁ ⟨hμ1a, hμ1b⟩).symm
  have h2 : hlam2.choose.comp ν = μ₂ := by
    obtain ⟨_, _, hu⟩ := sec5l2_exists_lam_self T V hle2 C' π' C₂ π₂ hl' hl₂
    exact (hu _ ⟨by rw [RingHom.comp_assoc, hνa, hlam2.choose_spec.1.1],
      by rw [← RingHom.comp_assoc, hlam2.choose_spec.1.2, hνb]⟩).trans (hu μ₂ ⟨hμ2a, hμ2b⟩).symm
  have hc1 : μ₁ c = hlam1.choose (ν c) := (congrArg (fun F : C' →+* C₁ ↦ F c) h1).symm
  have hc2 : μ₂ c = hlam2.choose (ν c) := (congrArg (fun F : C' →+* C₂ ↦ F c) h2).symm
  rw [hc1, hc2]
  dsimp only [sec5l2_canEquiv, LinearEquiv.trans_apply]
  let lam1A : C₃ →ₐ[A] C₁ :=
    { hlam1.choose with commutes' := fun a ↦ congrArg (fun F ↦ F a) hlam1.choose_spec.1.1 }
  let lam2A : C₃ →ₐ[A] C₂ :=
    { hlam2.choose with commutes' := fun a ↦ congrArg (fun F ↦ F a) hlam2.choose_spec.1.1 }
  have hsk1 := sec5l2_lam_surj_ker T V hs₁ (le_max_left s₁ s₂) C₃ π₃ C₁ π₁ hl₃ hl₁
    hlam1.choose hlam1.choose_spec.1.1 hlam1.choose_spec.1.2
  have hsk2 := sec5l2_lam_surj_ker T V hs₂ (le_max_right s₁ s₂) C₃ π₃ C₂ π₂ hl₃ hl₂
    hlam2.choose hlam2.choose_spec.1.1 hlam2.choose_spec.1.2
  let eq1 := sec5l2_tensor_equiv_of_lam (M := M) (bIdeal T ^ s₁) hM₁ lam1A hsk1.1 hsk1.2
  let eq2 := sec5l2_tensor_equiv_of_lam (M := M) (bIdeal T ^ s₂) hM₂ lam2A hsk2.1 hsk2.2
  have e1 : eq1 (ν c ⊗ₜ[A] y) = hlam1.choose (ν c) ⊗ₜ[A] y := rfl
  change eq2 (eq1.symm (hlam1.choose (ν c) ⊗ₜ[A] y)) = hlam2.choose (ν c) ⊗ₜ[A] y
  rw [← e1, LinearEquiv.symm_apply_apply]
  rfl

private theorem sec5l2_canEquiv_of_le {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {M : Type} [AddCommGroup M] [Module A M]
    (s₁ : ℕ) (C₁ : Type) [CommRing C₁] [Algebra A C₁] (π₁ : C₁ →+* V.left.unop)
    (hs₁ : 1 ≤ s₁) (hl₁ : IsEtaleLift T s₁ V C₁ π₁)
    (hM₁ : ∀ x ∈ bIdeal T ^ s₁, ∀ y : M, x • y = 0)
    (s₂ : ℕ) (C₂ : Type) [CommRing C₂] [Algebra A C₂] (π₂ : C₂ →+* V.left.unop)
    (hs₂ : 1 ≤ s₂) (hl₂ : IsEtaleLift T s₂ V C₂ π₂)
    (hM₂ : ∀ x ∈ bIdeal T ^ s₂, ∀ y : M, x • y = 0)
    (hle : s₂ ≤ s₁) (lam : C₁ →+* C₂)
    (h1 : lam.comp (algebraMap A C₁) = algebraMap A C₂) (h2 : π₂.comp lam = π₁)
    (c : C₁) (y : M) :
    sec5l2_canEquiv T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₂ C₂ π₂ hs₂ hl₂ hM₂ (c ⊗ₜ[A] y) =
      lam c ⊗ₜ[A] y :=
  sec5l2_canEquiv_spec T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₂ C₂ π₂ hs₂ hl₂ hM₂ s₁ le_rfl hle C₁ π₁ hl₁
    (RingHom.id C₁) (RingHom.id_comp _) (RingHom.comp_id _) lam h1 h2 c y

private theorem sec5l2_canEquiv_self {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {M : Type} [AddCommGroup M] [Module A M]
    (s : ℕ) (C : Type) [CommRing C] [Algebra A C] (π : C →+* V.left.unop)
    (hs : 1 ≤ s) (hl : IsEtaleLift T s V C π)
    (hM : ∀ x ∈ bIdeal T ^ s, ∀ y : M, x • y = 0) (t : C ⊗[A] M) :
    sec5l2_canEquiv T V s C π hs hl hM s C π hs hl hM t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul c y =>
    exact sec5l2_canEquiv_of_le T V s C π hs hl hM s C π hs hl hM le_rfl
      (RingHom.id C) (RingHom.id_comp _) (RingHom.comp_id _) c y
  | add a b ha hb => rw [map_add, ha, hb]

private theorem sec5l2_canEquiv_trans {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    (V : (fibreSpec R).AffineEtale) {M : Type} [AddCommGroup M] [Module A M]
    (s₁ : ℕ) (C₁ : Type) [CommRing C₁] [Algebra A C₁] (π₁ : C₁ →+* V.left.unop)
    (hs₁ : 1 ≤ s₁) (hl₁ : IsEtaleLift T s₁ V C₁ π₁)
    (hM₁ : ∀ x ∈ bIdeal T ^ s₁, ∀ y : M, x • y = 0)
    (s₂ : ℕ) (C₂ : Type) [CommRing C₂] [Algebra A C₂] (π₂ : C₂ →+* V.left.unop)
    (hs₂ : 1 ≤ s₂) (hl₂ : IsEtaleLift T s₂ V C₂ π₂)
    (hM₂ : ∀ x ∈ bIdeal T ^ s₂, ∀ y : M, x • y = 0)
    (s₃ : ℕ) (C₃ : Type) [CommRing C₃] [Algebra A C₃] (π₃ : C₃ →+* V.left.unop)
    (hs₃ : 1 ≤ s₃) (hl₃ : IsEtaleLift T s₃ V C₃ π₃)
    (hM₃ : ∀ x ∈ bIdeal T ^ s₃, ∀ y : M, x • y = 0) (t : C₁ ⊗[A] M) :
    sec5l2_canEquiv T V s₂ C₂ π₂ hs₂ hl₂ hM₂ s₃ C₃ π₃ hs₃ hl₃ hM₃
        (sec5l2_canEquiv T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₂ C₂ π₂ hs₂ hl₂ hM₂ t) =
      sec5l2_canEquiv T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₃ C₃ π₃ hs₃ hl₃ hM₃ t := by
  let s4 := max (max s₁ s₂) s₃
  have hs4 : 1 ≤ s4 := le_max_of_le_left (le_max_of_le_left hs₁)
  obtain ⟨C₄, inst₄, π₄, hl₄⟩ := exists_etaleLift T hs4 V
  have h14 : s₁ ≤ s4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h24 : s₂ ≤ s4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h34 : s₃ ≤ s4 := le_max_right _ _
  obtain ⟨μ₁, ⟨hμ1a, hμ1b⟩, -⟩ := sec5l2_exists_lam_self T V h14 C₄ π₄ C₁ π₁ hl₄ hl₁
  obtain ⟨μ₂, ⟨hμ2a, hμ2b⟩, -⟩ := sec5l2_exists_lam_self T V h24 C₄ π₄ C₂ π₂ hl₄ hl₂
  obtain ⟨μ₃, ⟨hμ3a, hμ3b⟩, -⟩ := sec5l2_exists_lam_self T V h34 C₄ π₄ C₃ π₃ hl₄ hl₃
  have hsurj1 := (sec5l2_lam_surj_ker T V hs₁ h14 C₄ π₄ C₁ π₁ hl₄ hl₁ μ₁ hμ1a hμ1b).1
  induction t using TensorProduct.inductionOn with
  | tmul c₁ y =>
    obtain ⟨c₄, rfl⟩ := hsurj1 c₁
    rw [sec5l2_canEquiv_spec T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₂ C₂ π₂ hs₂ hl₂ hM₂ s4 h14 h24 C₄ π₄ hl₄
      μ₁ hμ1a hμ1b μ₂ hμ2a hμ2b c₄ y,
      sec5l2_canEquiv_spec T V s₂ C₂ π₂ hs₂ hl₂ hM₂ s₃ C₃ π₃ hs₃ hl₃ hM₃ s4 h24 h34 C₄ π₄ hl₄
      μ₂ hμ2a hμ2b μ₃ hμ3a hμ3b c₄ y,
      sec5l2_canEquiv_spec T V s₁ C₁ π₁ hs₁ hl₁ hM₁ s₃ C₃ π₃ hs₃ hl₃ hM₃ s4 h14 h34 C₄ π₄ hl₄
      μ₁ hμ1a hμ1b μ₃ hμ3a hμ3b c₄ y]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Balanced tensor map `Cs ⊗_A M → Cs' ⊗_{A'} M'` induced by a ring lift `lam : Cs →+* Cs'`
over `ρ : A →ₐ[S] A'` and a `ρ`-semilinear map `fM : M →ₛₗ[ρ] M'`. -/
private def sec5l2_tensorMap {A A' Cs Cs' M M' : Type} [CommRing A] [Algebra S A] [CommRing A']
    [Algebra S A'] [CommRing Cs] [Algebra A Cs] [CommRing Cs'] [Algebra A' Cs']
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    (ρ : A →ₐ[S] A') (lam : Cs →+* Cs')
    (hlam : lam.comp (algebraMap A Cs) = (algebraMap A' Cs').comp ρ.toRingHom)
    (fM : M →ₛₗ[ρ.toRingHom] M') :
    (Cs ⊗[A] M) →+ (Cs' ⊗[A'] M') := by
  letI modA : Module A (Cs' ⊗[A'] M') := Module.compHom (Cs' ⊗[A'] M') ρ.toRingHom
  let bil : Cs →ₗ[A] M →ₗ[A] (Cs' ⊗[A'] M') :=
    { toFun := fun c ↦
        { toFun := fun y ↦ lam c ⊗ₜ[A'] fM y
          map_add' := fun y₁ y₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun a y ↦ by
            change lam c ⊗ₜ[A'] fM (a • y) = ρ a • (lam c ⊗ₜ[A'] fM y)
            rw [map_smulₛₗ, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun c₁ c₂ ↦ by
        ext y
        change lam (c₁ + c₂) ⊗ₜ[A'] fM y = lam c₁ ⊗ₜ[A'] fM y + lam c₂ ⊗ₜ[A'] fM y
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun a c ↦ by
        ext y
        change lam (a • c) ⊗ₜ[A'] fM y = ρ.toRingHom a • (lam c ⊗ₜ[A'] fM y)
        have ha : lam (algebraMap A Cs a) = algebraMap A' Cs' (ρ a) := congrArg (fun F ↦ F a) hlam
        rw [Algebra.smul_def, map_mul, ha, ← Algebra.smul_def, TensorProduct.smul_tmul']
        rfl }
  exact (TensorProduct.lift bil).toAddMonoidHom

private theorem sec5l2_tensorMap_tmul {A A' Cs Cs' M M' : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] [CommRing Cs] [Algebra A Cs] [CommRing Cs'] [Algebra A' Cs']
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    (ρ : A →ₐ[S] A') (lam : Cs →+* Cs')
    (hlam : lam.comp (algebraMap A Cs) = (algebraMap A' Cs').comp ρ.toRingHom)
    (fM : M →ₛₗ[ρ.toRingHom] M') (c : Cs) (y : M) :
    sec5l2_tensorMap ρ lam hlam fM (c ⊗ₜ[A] y) = lam c ⊗ₜ[A'] fM y :=
  rfl

private theorem sec5l2_tensorMap_smulS {A A' Cs Cs' M M' : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] [CommRing Cs] [Algebra A Cs] [CommRing Cs'] [Algebra A' Cs']
    [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    (ρ : A →ₐ[S] A') (lam : Cs →+* Cs')
    (hlam : lam.comp (algebraMap A Cs) = (algebraMap A' Cs').comp ρ.toRingHom)
    (fM : M →ₛₗ[ρ.toRingHom] M') (s : S) (t : Cs ⊗[A] M) :
    sec5l2_tensorMap ρ lam hlam fM (algebraMap S A s • t) =
      algebraMap S A' s • sec5l2_tensorMap ρ lam hlam fM t := by
  induction t using TensorProduct.inductionOn with
  | tmul c y =>
    rw [TensorProduct.smul_tmul', sec5l2_tensorMap_tmul, sec5l2_tensorMap_tmul,
      TensorProduct.smul_tmul']
    have ha : lam (algebraMap A Cs (algebraMap S A s)) = algebraMap A' Cs' (algebraMap S A' s) := by
      have h1 := congrArg (fun F ↦ F (algebraMap S A s)) hlam
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ρ.commutes] at h1
      exact h1
    rw [Algebra.smul_def, map_mul, ha, ← Algebra.smul_def]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]

private theorem sec5l2_inducedMap_id {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (T : SitePresentation A R) (m N : ℕ) (y : structureModule T m N) :
    (isAdmissible_id T).inducedMap m N y = y := by
  obtain ⟨z, rfl⟩ := structureMk_surjective T m N y
  have h1 : (isAdmissible_id T).inducedMap m N (structureMk T m N z) =
      structureMk T m N ((isAdmissible_id T).dMap z) := rfl
  rw [h1]
  congr 1
  apply Subtype.ext
  have hid : locMap (AlgHom.id S A) = RingHom.id _ :=
    IsLocalization.ringHom_ext (scalarDenoms A)
      (RingHom.ext fun x ↦ locMap_algebraMap (AlgHom.id S A) x)
  exact congrArg (fun F : Localization (scalarDenoms A) →+* _ ↦ F z.1) hid

private theorem sec5l2_inducedMap_comp {A A' A'' R R' R'' : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] [CommRing A''] [Algebra S A''] [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] [CommRing R''] [Algebra S R'']
    {U : SitePresentation A R} {U' : SitePresentation A' R'} {U'' : SitePresentation A'' R''}
    {φ : R →ₐ[S] R'} {ψ : R' →ₐ[S] R''} {ρ : A →ₐ[S] A'} {σ : A' →ₐ[S] A''}
    (hρ : IsAdmissibleOver U U' φ ρ) (hσ : IsAdmissibleOver U' U'' ψ σ)
    (m N : ℕ) (y : structureModule U m N) :
    (hρ.comp hσ).inducedMap m N y = hσ.inducedMap m N (hρ.inducedMap m N y) := by
  obtain ⟨z, rfl⟩ := structureMk_surjective U m N y
  rw [IsAdmissibleOver.inducedMap_mk, IsAdmissibleOver.inducedMap_mk,
    IsAdmissibleOver.inducedMap_mk]
  congr 1
  apply Subtype.ext
  have hcomp : locMap (σ.comp ρ) = (locMap σ).comp (locMap ρ) :=
    IsLocalization.ringHom_ext (scalarDenoms A) (RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, locMap_algebraMap, AlgHom.comp_apply])
  exact congrArg (fun F : Localization (scalarDenoms A) →+* _ ↦ F z.1) hcomp

end Sec5l2LiftAlgebra

section Sec5l2System

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Chosen canonical étale lift at the killing exponent of Lemma 5.7.4. -/
private def sec5l2_C0 (mN : Precisionᵒᵖ) (P : SiteTriple f) : CommRingCat.{0} :=
  (exists_etaleLift P.T (sec5l2_killExp_pos mN.unop P) P.V).choose

@[instance_reducible]
private def sec5l2_alg0 (mN : Precisionᵒᵖ) (P : SiteTriple f) :
    Algebra P.A (sec5l2_C0 mN P) :=
  (exists_etaleLift P.T (sec5l2_killExp_pos mN.unop P) P.V).choose_spec.choose

private def sec5l2_pi0 (mN : Precisionᵒᵖ) (P : SiteTriple f) :
    sec5l2_C0 mN P →+* P.V.left.unop :=
  (exists_etaleLift P.T (sec5l2_killExp_pos mN.unop P) P.V).choose_spec.choose_spec.choose

private theorem sec5l2_hl0 (mN : Precisionᵒᵖ) (P : SiteTriple f) :
    letI := sec5l2_alg0 mN P
    IsEtaleLift P.T (sec5l2_killExp mN.unop P) P.V (sec5l2_C0 mN P) (sec5l2_pi0 mN P) :=
  (exists_etaleLift P.T (sec5l2_killExp_pos mN.unop P) P.V).choose_spec.choose_spec.choose_spec

/-- Carrier `S`-module for the constructed structure system at `(mN, P)`. -/
private def sec5l2_obj (mN : Precisionᵒᵖ) (P : SiteTriple f) : ModuleCat.{0} S :=
  letI := sec5l2_alg0 mN P
  (ModuleCat.restrictScalars (algebraMap S P.A)).obj
    (ModuleCat.of P.A (sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N))

/-- Canonical identification `e` between `sec5l2_obj mN P` and `Cs ⊗_A M_{T;m,N}`. -/
private def sec5l2_e (hf : Smooth f) (mN : Precisionᵒᵖ) (P : SiteTriple f) (s : ℕ)
    (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
    (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π)
    (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0) :
    sec5l2_obj mN P ≃+ Cs ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N :=
  letI := sec5l2_alg0 mN P
  (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
    (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
    s Cs π hs hl hM).toAddEquiv

private theorem sec5l2_e_smul (hf : Smooth f) (mN : Precisionᵒᵖ) (P : SiteTriple f) (s : ℕ)
    (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
    (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π)
    (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
    (c : S) (x : sec5l2_obj mN P) :
    sec5l2_e hf mN P s Cs π hs hl hM (c • x) =
      algebraMap S P.A c • sec5l2_e hf mN P s Cs π hs hl hM x := by
  let _ : Algebra P.A (sec5l2_C0 mN P) := sec5l2_alg0 mN P
  let x' : sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N := x
  exact map_smul (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P)
    (sec5l2_pi0 mN P) (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P)
    (sec5l2_killExp_kills hf mN.unop P) s Cs π hs hl hM) (algebraMap S P.A c) x'

/-- Restriction map `sec5l2_obj mN P ⟶ sec5l2_obj mN P'` along `g : P' ⟶ P`. -/
private def sec5l2_resMap (hf : Smooth f) (mN : Precisionᵒᵖ) {P' P : SiteTriple f} (g : P' ⟶ P) :
    sec5l2_obj mN P ⟶ sec5l2_obj mN P' := by
  letI := sec5l2_alg0 mN P
  letI := sec5l2_alg0 mN P'
  let sBig := max (sec5l2_killExp mN.unop P) (sec5l2_killExp mN.unop P')
  have hsBig : 1 ≤ sBig := le_max_of_le_left (sec5l2_killExp_pos mN.unop P)
  have hex := exists_etaleLift P.T hsBig P.V
  let Cbig : CommRingCat.{0} := hex.choose
  letI algBig : Algebra P.A Cbig := hex.choose_spec.choose
  let πBig : Cbig →+* P.V.left.unop := hex.choose_spec.choose_spec.choose
  have hlBig : IsEtaleLift P.T sBig P.V Cbig πBig := hex.choose_spec.choose_spec.choose_spec
  have hMBig : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P x
      (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
  have hlam := sec5l_c_exists_lam g sBig (sec5l2_killExp mN.unop P') (le_max_right _ _)
    Cbig πBig (sec5l2_C0 mN P') (sec5l2_pi0 mN P') hlBig (sec5l2_hl0 mN P')
  let eBig := sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
    (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
    sBig Cbig πBig hsBig hlBig hMBig
  let tm := sec5l2_tensorMap g.ρ hlam.choose hlam.choose_spec.1 (g.adm.inducedMap mN.unop.m mN.unop.N)
  refine ModuleCat.ofHom (X := sec5l2_obj mN P) (Y := sec5l2_obj mN P')
    { toFun := fun x ↦ tm (eBig x)
      map_add' := fun x y ↦ by
        let x' : sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N := x
        let y' : sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N := y
        change tm (eBig (x' + y')) = tm (eBig x') + tm (eBig y')
        rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        let x' : sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N := x
        change tm (eBig (algebraMap S P.A c • x')) = algebraMap S P'.A c • tm (eBig x')
        rw [map_smul, sec5l2_tensorMap_smulS] }

/-- Restriction compatibility for arbitrary étale lifts and exponents `s' ≤ s`. -/
private theorem sec5l2_resMap_spec (hf : Smooth f) (mN : Precisionᵒᵖ) {P' P : SiteTriple f}
    (g : P' ⟶ P) (s s' : ℕ) (_hle : s' ≤ s)
    (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
    (Cs' : Type) [CommRing Cs'] [Algebra P'.A Cs'] (π' : Cs' →+* P'.V.left.unop)
    (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π) (hs' : 1 ≤ s')
    (hl' : IsEtaleLift P'.T s' P'.V Cs' π')
    (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
    (hM' : ∀ x ∈ bIdeal P'.T ^ s', ∀ y : structureModule P'.T mN.unop.m mN.unop.N, x • y = 0)
    (lam : Cs →+* Cs')
    (hlam1 : lam.comp (algebraMap P.A Cs) = (algebraMap P'.A Cs').comp g.ρ.toRingHom)
    (hlam2 : π'.comp lam = g.k.unop.hom.comp π)
    (c : Cs) (y : structureModule P.T mN.unop.m mN.unop.N) :
    sec5l2_e hf mN P' s' Cs' π' hs' hl' hM'
        ((sec5l2_resMap hf mN g).hom ((sec5l2_e hf mN P s Cs π hs hl hM).symm (c ⊗ₜ[P.A] y))) =
      lam c ⊗ₜ[P'.A] g.adm.inducedMap mN.unop.m mN.unop.N y := by
  let _ : Algebra P.A (sec5l2_C0 mN P) := sec5l2_alg0 mN P
  let _ : Algebra P'.A (sec5l2_C0 mN P') := sec5l2_alg0 mN P'
  let sBig := max (sec5l2_killExp mN.unop P) (sec5l2_killExp mN.unop P')
  have hsBig : 1 ≤ sBig := le_max_of_le_left (sec5l2_killExp_pos mN.unop P)
  have hex := exists_etaleLift P.T hsBig P.V
  let Cbig : CommRingCat.{0} := hex.choose
  let algBig : Algebra P.A Cbig := hex.choose_spec.choose
  let πBig : Cbig →+* P.V.left.unop := hex.choose_spec.choose_spec.choose
  have hlBig : IsEtaleLift P.T sBig P.V Cbig πBig := hex.choose_spec.choose_spec.choose_spec
  have hMBig : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P x
      (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
  have hlam0 := sec5l_c_exists_lam g sBig (sec5l2_killExp mN.unop P') (le_max_right _ _)
    Cbig πBig (sec5l2_C0 mN P') (sec5l2_pi0 mN P') hlBig (sec5l2_hl0 mN P')
  -- Pick common upper lifts `Ctop` for `P` and `Ctop'` for `P'`
  let sTop' := max (sec5l2_killExp mN.unop P') s'
  let sTop := max (max s sBig) sTop'
  have hsTop' : 1 ≤ sTop' := le_max_of_le_left (sec5l2_killExp_pos mN.unop P')
  have hsTop : 1 ≤ sTop := le_max_of_le_left (le_max_of_le_left hs)
  obtain ⟨Ctop, instTop, πTop, hlTop⟩ := exists_etaleLift P.T hsTop P.V
  obtain ⟨Ctop', instTop', πTop', hlTop'⟩ := exists_etaleLift P'.T hsTop' P'.V
  have hs_le : s ≤ sTop := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsBig_le : sBig ≤ sTop := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsTop'_le : sTop' ≤ sTop := le_max_right _ _
  obtain ⟨μs, ⟨hμsa, hμsb⟩, -⟩ := sec5l2_exists_lam_self P.T P.V hs_le Ctop πTop Cs π hlTop hl
  obtain ⟨μBig, ⟨hμBa, hμBb⟩, -⟩ :=
    sec5l2_exists_lam_self P.T P.V hsBig_le Ctop πTop Cbig πBig hlTop hlBig
  obtain ⟨ν0, ⟨hν0a, hν0b⟩, -⟩ := sec5l2_exists_lam_self P'.T P'.V (le_max_left _ _)
    Ctop' πTop' (sec5l2_C0 mN P') (sec5l2_pi0 mN P') hlTop' (sec5l2_hl0 mN P')
  obtain ⟨ν', ⟨hν'a, hν'b⟩, -⟩ := sec5l2_exists_lam_self P'.T P'.V (le_max_right _ _)
    Ctop' πTop' Cs' π' hlTop' hl'
  obtain ⟨lamTop, hlamTop1, hlamTop2⟩ :=
    sec5l_c_exists_lam g sTop sTop' hsTop'_le Ctop πTop Ctop' πTop' hlTop hlTop'
  -- Surjectivity of `μs`
  have hsurj_μs := (sec5l2_lam_surj_ker P.T P.V hs hs_le Ctop πTop Cs π hlTop hl μs hμsa hμsb).1
  obtain ⟨ct, rfl⟩ := hsurj_μs c
  -- Uniqueness of maps `Ctop →+* C0'` and `Ctop →+* Cs'`
  have hcomm_aux : ∀ (s2 : ℕ) (C2 : Type) [CommRing C2] [Algebra P'.A C2] (π2 : C2 →+* P'.V.left.unop)
      (_ : IsEtaleLift P'.T s2 P'.V C2 π2) (hle2 : s2 ≤ sTop)
      (f1 f2 : Ctop →+* C2),
      f1.comp (algebraMap P.A Ctop) = (algebraMap P'.A C2).comp g.ρ.toRingHom →
      π2.comp f1 = g.k.unop.hom.comp πTop →
      f2.comp (algebraMap P.A Ctop) = (algebraMap P'.A C2).comp g.ρ.toRingHom →
      π2.comp f2 = g.k.unop.hom.comp πTop → f1 = f2 := by
    intro s2 C2 _ _ π2 hl2 hle2 f1 f2 hf1a hf1b hf2a hf2b
    obtain ⟨-, hk, het, -, -, hc⟩ := hlTop
    obtain ⟨-, hk2, -, hsurj2, hker2, hc2⟩ := hl2
    obtain ⟨_, _, hu⟩ := sec5l_a_exists_lam (bIdeal P.T) (bIdeal P'.T) sTop s2 g.ρ.toRingHom
      (sec5l_c_bIdeal_le g) hle2 hk het hk2 πTop π2 hsurj2 hker2 g.k.unop.hom (by
        rw [← hf1b, RingHom.comp_assoc, hf1a, ← RingHom.comp_assoc])
    exact (hu f1 ⟨hf1a, hf1b⟩).trans (hu f2 ⟨hf2a, hf2b⟩).symm
  have heq0 : hlam0.choose.comp μBig = ν0.comp lamTop := by
    refine hcomm_aux (sec5l2_killExp mN.unop P') (sec5l2_C0 mN P') (sec5l2_pi0 mN P')
      (sec5l2_hl0 mN P') (le_trans (le_max_left _ _) hsTop'_le) _ _ ?_ ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hμBa, hlam0.choose_spec.1]
    · rw [← RingHom.comp_assoc, hlam0.choose_spec.2, RingHom.comp_assoc, hμBb]
    · rw [RingHom.comp_assoc, hlamTop1, ← RingHom.comp_assoc, hν0a]
    · rw [← RingHom.comp_assoc, hν0b, hlamTop2]
  have heq' : lam.comp μs = ν'.comp lamTop := by
    refine hcomm_aux s' Cs' π' hl' (le_trans (le_max_right _ _) hsTop'_le) _ _ ?_ ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hμsa, hlam1]
    · rw [← RingHom.comp_assoc, hlam2, RingHom.comp_assoc, hμsb]
    · rw [RingHom.comp_assoc, hlamTop1, ← RingHom.comp_assoc, hν'a]
    · rw [← RingHom.comp_assoc, hν'b, hlamTop2]
  -- Now evaluate LHS!
  have step1 : sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
      (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
      sBig Cbig πBig hsBig hlBig hMBig
      ((sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
        (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
        s Cs π hs hl hM).symm (μs ct ⊗ₜ[P.A] y)) = μBig ct ⊗ₜ[P.A] y := by
    have h_inv : (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P)
        (sec5l2_pi0 mN P) (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P)
        (sec5l2_killExp_kills hf mN.unop P) s Cs π hs hl hM).symm (μs ct ⊗ₜ[P.A] y) =
      sec5l2_canEquiv P.T P.V s Cs π hs hl hM (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P)
        (sec5l2_pi0 mN P) (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P)
        (sec5l2_killExp_kills hf mN.unop P) (μs ct ⊗ₜ[P.A] y) := by
      apply (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
        (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
        s Cs π hs hl hM).injective
      rw [LinearEquiv.apply_symm_apply, sec5l2_canEquiv_trans, sec5l2_canEquiv_self]
    rw [h_inv, sec5l2_canEquiv_trans]
    exact sec5l2_canEquiv_spec P.T P.V s Cs π hs hl hM sBig Cbig πBig hsBig hlBig hMBig
      sTop hs_le hsBig_le Ctop πTop hlTop μs hμsa hμsb μBig hμBa hμBb ct y
  change sec5l2_canEquiv P'.T P'.V (sec5l2_killExp mN.unop P') (sec5l2_C0 mN P') (sec5l2_pi0 mN P')
      (sec5l2_killExp_pos mN.unop P') (sec5l2_hl0 mN P') (sec5l2_killExp_kills hf mN.unop P')
      s' Cs' π' hs' hl' hM'
      (sec5l2_tensorMap g.ρ hlam0.choose hlam0.choose_spec.1 (g.adm.inducedMap mN.unop.m mN.unop.N)
        (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
          (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
          sBig Cbig πBig hsBig hlBig hMBig
          ((sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
            (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
            s Cs π hs hl hM).symm (μs ct ⊗ₜ[P.A] y)))) = _
  rw [step1, sec5l2_tensorMap_tmul]
  have hct0 : hlam0.choose (μBig ct) = ν0 (lamTop ct) := congrArg (fun F : Ctop →+* _ ↦ F ct) heq0
  have hct' : lam (μs ct) = ν' (lamTop ct) := congrArg (fun F : Ctop →+* _ ↦ F ct) heq'
  rw [hct0, hct']
  exact sec5l2_canEquiv_spec P'.T P'.V (sec5l2_killExp mN.unop P') (sec5l2_C0 mN P')
    (sec5l2_pi0 mN P') (sec5l2_killExp_pos mN.unop P') (sec5l2_hl0 mN P')
    (sec5l2_killExp_kills hf mN.unop P') s' Cs' π' hs' hl' hM'
    sTop' (le_max_left _ _) (le_max_right _ _) Ctop' πTop' hlTop'
    ν0 hν0a hν0b ν' hν'a hν'b (lamTop ct) (g.adm.inducedMap mN.unop.m mN.unop.N y)

/-- Transition map `sec5l2_obj mN' P ⟶ sec5l2_obj mN P` along `u : mN' ⟶ mN`. -/
private def sec5l2_transMap (hf : Smooth f) {mN mN' : Precisionᵒᵖ} (u : mN' ⟶ mN)
    (P : SiteTriple f) : sec5l2_obj mN' P ⟶ sec5l2_obj mN P := by
  letI := sec5l2_alg0 mN P
  letI := sec5l2_alg0 mN' P
  let sBig := max (sec5l2_killExp mN'.unop P) (sec5l2_killExp mN.unop P)
  have hsBig : 1 ≤ sBig := le_max_of_le_left (sec5l2_killExp_pos mN'.unop P)
  have hex := exists_etaleLift P.T hsBig P.V
  let Cbig : CommRingCat.{0} := hex.choose
  letI algBig : Algebra P.A Cbig := hex.choose_spec.choose
  let πBig : Cbig →+* P.V.left.unop := hex.choose_spec.choose_spec.choose
  have hlBig : IsEtaleLift P.T sBig P.V Cbig πBig := hex.choose_spec.choose_spec.choose_spec
  have hM' : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN'.unop.m mN'.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN'.unop P x
      (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
  have hM : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P x
      (Ideal.pow_le_pow_right (le_max_right _ _) hx) y
  let tr : (Cbig ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N) →ₗ[P.A]
      (Cbig ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N) :=
    (transition P.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2).lTensor Cbig
  let φ : (sec5l2_C0 mN' P ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N) →ₗ[P.A]
      (sec5l2_C0 mN P ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N) :=
    (sec5l2_canEquiv P.T P.V sBig Cbig πBig hsBig hlBig hM
        (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
        (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)).toLinearMap.comp
      (tr.comp (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P)
        (sec5l2_pi0 mN' P) (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P)
        (sec5l2_killExp_kills hf mN'.unop P) sBig Cbig πBig hsBig hlBig hM').toLinearMap)
  refine ModuleCat.ofHom (X := sec5l2_obj mN' P) (Y := sec5l2_obj mN P)
    { toFun := fun x ↦ φ x
      map_add' := fun x y ↦ by
        let x' : sec5l2_C0 mN' P ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N := x
        let y' : sec5l2_C0 mN' P ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N := y
        exact map_add φ x' y'
      map_smul' := fun c x ↦ by
        let x' : sec5l2_C0 mN' P ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N := x
        exact map_smul φ (algebraMap S P.A c) x' }

/-- Precision transition compatibility for an arbitrary common étale lift `(s, Cs, π)`. -/
private theorem sec5l2_transMap_spec (hf : Smooth f) {mN mN' : Precisionᵒᵖ} (u : mN' ⟶ mN)
    (P : SiteTriple f) (s : ℕ) (Cs : Type) [CommRing Cs] [Algebra P.A Cs]
    (π : Cs →+* P.V.left.unop) (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π)
    (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
    (hM' : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN'.unop.m mN'.unop.N, x • y = 0)
    (c : Cs) (y : structureModule P.T mN'.unop.m mN'.unop.N) :
    sec5l2_e hf mN P s Cs π hs hl hM
        ((sec5l2_transMap hf u P).hom
          ((sec5l2_e hf mN' P s Cs π hs hl hM').symm (c ⊗ₜ[P.A] y))) =
      c ⊗ₜ[P.A] transition P.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2 y := by
  let _ : Algebra P.A (sec5l2_C0 mN P) := sec5l2_alg0 mN P
  let _ : Algebra P.A (sec5l2_C0 mN' P) := sec5l2_alg0 mN' P
  let sBig := max (sec5l2_killExp mN'.unop P) (sec5l2_killExp mN.unop P)
  have hsBig : 1 ≤ sBig := le_max_of_le_left (sec5l2_killExp_pos mN'.unop P)
  have hex := exists_etaleLift P.T hsBig P.V
  let Cbig : CommRingCat.{0} := hex.choose
  let algBig : Algebra P.A Cbig := hex.choose_spec.choose
  let πBig : Cbig →+* P.V.left.unop := hex.choose_spec.choose_spec.choose
  have hlBig : IsEtaleLift P.T sBig P.V Cbig πBig := hex.choose_spec.choose_spec.choose_spec
  have hMBig' : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN'.unop.m mN'.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN'.unop P x
      (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
  have hMBig : ∀ x ∈ bIdeal P.T ^ sBig,
      ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
    fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P x
      (Ideal.pow_le_pow_right (le_max_right _ _) hx) y
  let sTop := max s sBig
  have hsTop : 1 ≤ sTop := le_max_of_le_left hs
  obtain ⟨Ctop, instTop, πTop, hlTop⟩ := exists_etaleLift P.T hsTop P.V
  obtain ⟨μs, ⟨hμsa, hμsb⟩, -⟩ :=
    sec5l2_exists_lam_self P.T P.V (le_max_left s sBig) Ctop πTop Cs π hlTop hl
  obtain ⟨μBig, ⟨hμBa, hμBb⟩, -⟩ :=
    sec5l2_exists_lam_self P.T P.V (le_max_right s sBig) Ctop πTop Cbig πBig hlTop hlBig
  have hsurj_μs :=
    (sec5l2_lam_surj_ker P.T P.V hs (le_max_left s sBig) Ctop πTop Cs π hlTop hl μs hμsa hμsb).1
  obtain ⟨ct, rfl⟩ := hsurj_μs c
  have h_inv : (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P)
      (sec5l2_pi0 mN' P) (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P)
      (sec5l2_killExp_kills hf mN'.unop P) s Cs π hs hl hM').symm (μs ct ⊗ₜ[P.A] y) =
    sec5l2_canEquiv P.T P.V s Cs π hs hl hM' (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P)
      (sec5l2_pi0 mN' P) (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P)
      (sec5l2_killExp_kills hf mN'.unop P) (μs ct ⊗ₜ[P.A] y) := by
    apply (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P) (sec5l2_pi0 mN' P)
      (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P) (sec5l2_killExp_kills hf mN'.unop P)
      s Cs π hs hl hM').injective
    rw [LinearEquiv.apply_symm_apply, sec5l2_canEquiv_trans, sec5l2_canEquiv_self]
  change sec5l2_canEquiv P.T P.V (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
      (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
      s Cs π hs hl hM
      (sec5l2_canEquiv P.T P.V sBig Cbig πBig hsBig hlBig hMBig
        (sec5l2_killExp mN.unop P) (sec5l2_C0 mN P) (sec5l2_pi0 mN P)
        (sec5l2_killExp_pos mN.unop P) (sec5l2_hl0 mN P) (sec5l2_killExp_kills hf mN.unop P)
        (((transition P.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2).lTensor
          Cbig)
          (sec5l2_canEquiv P.T P.V (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P) (sec5l2_pi0 mN' P)
            (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P) (sec5l2_killExp_kills hf mN'.unop P)
            sBig Cbig πBig hsBig hlBig hMBig'
            ((sec5l2_canEquiv P.T P.V (sec5l2_killExp mN'.unop P) (sec5l2_C0 mN' P)
              (sec5l2_pi0 mN' P) (sec5l2_killExp_pos mN'.unop P) (sec5l2_hl0 mN' P)
              (sec5l2_killExp_kills hf mN'.unop P) s Cs π hs hl hM').symm (μs ct ⊗ₜ[P.A] y))))) = _
  rw [h_inv, sec5l2_canEquiv_trans, sec5l2_canEquiv_trans,
    sec5l2_canEquiv_spec P.T P.V s Cs π hs hl hM' sBig Cbig πBig hsBig hlBig hMBig'
      sTop (le_max_left _ _) (le_max_right _ _) Ctop πTop hlTop μs hμsa hμsb μBig hμBa hμBb ct y,
    LinearMap.lTensor_tmul]
  exact sec5l2_canEquiv_spec P.T P.V sBig Cbig πBig hsBig hlBig hMBig s Cs π hs hl hM
    sTop (le_max_right _ _) (le_max_left _ _) Ctop πTop hlTop μBig hμBa hμBb μs hμsa hμsb ct _

/-- The presheaf `𝒪_{q;m,N}` on `𝒯_X` at a fixed precision `mN`. -/
private def sec5l2_presheaf (hf : Smooth f) (mN : Precisionᵒᵖ) :
    (SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S where
  obj P := sec5l2_obj mN P.unop
  map g := sec5l2_resMap hf mN g.unop
  map_id P := by
    let _ : Algebra P.unop.A (sec5l2_C0 mN P.unop) := sec5l2_alg0 mN P.unop
    ext x
    let e := sec5l2_e hf mN P.unop (sec5l2_killExp mN.unop P.unop) (sec5l2_C0 mN P.unop)
      (sec5l2_pi0 mN P.unop) (sec5l2_killExp_pos mN.unop P.unop) (sec5l2_hl0 mN P.unop)
      (sec5l2_killExp_kills hf mN.unop P.unop)
    apply e.injective
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    change e ((sec5l2_resMap hf mN (𝟙 P.unop)).hom x) = e x
    rw [hx]
    generalize e x = t
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      have h1 := sec5l2_resMap_spec hf mN (𝟙 P.unop)
        (sec5l2_killExp mN.unop P.unop) (sec5l2_killExp mN.unop P.unop) le_rfl
        (sec5l2_C0 mN P.unop) (sec5l2_pi0 mN P.unop) (sec5l2_C0 mN P.unop) (sec5l2_pi0 mN P.unop)
        (sec5l2_killExp_pos mN.unop P.unop) (sec5l2_hl0 mN P.unop)
        (sec5l2_killExp_pos mN.unop P.unop) (sec5l2_hl0 mN P.unop)
        (sec5l2_killExp_kills hf mN.unop P.unop) (sec5l2_killExp_kills hf mN.unop P.unop)
        (RingHom.id _) (by rw [RingHom.id_comp]; rfl) (by rw [RingHom.comp_id]; rfl) c y
      rw [h1, RingHom.id_apply, sec5l2_inducedMap_id, AddEquiv.apply_symm_apply]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb]
  map_comp {P Q R} g₁ g₂ := by
    let sR := sec5l2_killExp mN.unop R.unop
    let sQ := max (sec5l2_killExp mN.unop Q.unop) sR
    let sP := max (sec5l2_killExp mN.unop P.unop) sQ
    have hsR : 1 ≤ sR := sec5l2_killExp_pos mN.unop R.unop
    have hsQ : 1 ≤ sQ := le_max_of_le_left (sec5l2_killExp_pos mN.unop Q.unop)
    have hsP : 1 ≤ sP := le_max_of_le_left (sec5l2_killExp_pos mN.unop P.unop)
    obtain ⟨CP, instP, πP, hlP⟩ := exists_etaleLift P.unop.T hsP P.unop.V
    obtain ⟨CQ, instQ, πQ, hlQ⟩ := exists_etaleLift Q.unop.T hsQ Q.unop.V
    obtain ⟨CR, instR, πR, hlR⟩ := exists_etaleLift R.unop.T hsR R.unop.V
    have hMP : ∀ x ∈ bIdeal P.unop.T ^ sP,
        ∀ y : structureModule P.unop.T mN.unop.m mN.unop.N, x • y = 0 :=
      fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P.unop x
        (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
    have hMQ : ∀ x ∈ bIdeal Q.unop.T ^ sQ,
        ∀ y : structureModule Q.unop.T mN.unop.m mN.unop.N, x • y = 0 :=
      fun x hx y ↦ sec5l2_killExp_kills hf mN.unop Q.unop x
        (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
    have hMR : ∀ x ∈ bIdeal R.unop.T ^ sR,
        ∀ y : structureModule R.unop.T mN.unop.m mN.unop.N, x • y = 0 :=
      sec5l2_killExp_kills hf mN.unop R.unop
    obtain ⟨lam1, hlam1a, hlam1b⟩ :=
      sec5l_c_exists_lam g₁.unop sP sQ (le_max_right _ _) CP πP CQ πQ hlP hlQ
    obtain ⟨lam2, hlam2a, hlam2b⟩ :=
      sec5l_c_exists_lam g₂.unop sQ sR (le_max_right _ _) CQ πQ CR πR hlQ hlR
    let eP := sec5l2_e hf mN P.unop sP CP πP hsP hlP hMP
    let eQ := sec5l2_e hf mN Q.unop sQ CQ πQ hsQ hlQ hMQ
    let eR := sec5l2_e hf mN R.unop sR CR πR hsR hlR hMR
    ext x
    apply eR.injective
    have hx : x = eP.symm (eP x) := (eP.symm_apply_apply x).symm
    change eR ((sec5l2_resMap hf mN (g₂.unop ≫ g₁.unop)).hom x) =
      eR ((sec5l2_resMap hf mN g₂.unop).hom ((sec5l2_resMap hf mN g₁.unop).hom x))
    rw [hx]
    generalize eP x = t
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      have hcomp1 : (lam2.comp lam1).comp (algebraMap P.unop.A CP) =
          (algebraMap R.unop.A CR).comp (g₂.unop ≫ g₁.unop).ρ.toRingHom := by
        rw [RingHom.comp_assoc, hlam1a, ← RingHom.comp_assoc, hlam2a, RingHom.comp_assoc]
        rfl
      have hcomp2 : πR.comp (lam2.comp lam1) = (g₂.unop ≫ g₁.unop).k.unop.hom.comp πP := by
        rw [← RingHom.comp_assoc, hlam2b, RingHom.comp_assoc, hlam1b, ← RingHom.comp_assoc]
        rfl
      have hL := sec5l2_resMap_spec hf mN (g₂.unop ≫ g₁.unop) sP sR
        (le_trans (le_max_right _ _) (le_max_right _ _))
        CP πP CR πR hsP hlP hsR hlR hMP hMR (lam2.comp lam1) hcomp1 hcomp2 c y
      have hR1 := sec5l2_resMap_spec hf mN g₁.unop sP sQ (le_max_right _ _)
        CP πP CQ πQ hsP hlP hsQ hlQ hMP hMQ lam1 hlam1a hlam1b c y
      have hR2 := sec5l2_resMap_spec hf mN g₂.unop sQ sR (le_max_right _ _)
        CQ πQ CR πR hsQ hlQ hsR hlR hMQ hMR lam2 hlam2a hlam2b
        (lam1 c) (g₁.unop.adm.inducedMap mN.unop.m mN.unop.N y)
      rw [hL, show (sec5l2_resMap hf mN g₁.unop).hom (eP.symm (c ⊗ₜ[P.unop.A] y)) =
          eQ.symm (lam1 c ⊗ₜ[Q.unop.A] g₁.unop.adm.inducedMap mN.unop.m mN.unop.N y) from by
        apply eQ.injective; rw [AddEquiv.apply_symm_apply]; exact hR1, hR2]
      change lam2 (lam1 c) ⊗ₜ[R.unop.A] (g₁.unop.adm.comp g₂.unop.adm).inducedMap _ _ y = _
      rw [sec5l2_inducedMap_comp]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]

/-- The system `𝒪_{q;m,N}` of presheaves on `𝒯_X`. -/
private def sec5l2_system (hf : Smooth f) :
    Precisionᵒᵖ ⥤ ((SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S) where
  obj mN := sec5l2_presheaf hf mN
  map {mN' mN} u :=
    { app := fun P ↦ sec5l2_transMap hf u P.unop
      naturality := fun {P Q} g ↦ by
        let sQ := max (sec5l2_killExp mN'.unop Q.unop) (sec5l2_killExp mN.unop Q.unop)
        let sP := max (max (sec5l2_killExp mN'.unop P.unop) (sec5l2_killExp mN.unop P.unop)) sQ
        have hsQ : 1 ≤ sQ := le_max_of_le_left (sec5l2_killExp_pos mN'.unop Q.unop)
        have hsP : 1 ≤ sP := le_max_of_le_left (le_max_of_le_left (sec5l2_killExp_pos mN'.unop P.unop))
        obtain ⟨CP, instP, πP, hlP⟩ := exists_etaleLift P.unop.T hsP P.unop.V
        obtain ⟨CQ, instQ, πQ, hlQ⟩ := exists_etaleLift Q.unop.T hsQ Q.unop.V
        have hMP' : ∀ x ∈ bIdeal P.unop.T ^ sP,
            ∀ y : structureModule P.unop.T mN'.unop.m mN'.unop.N, x • y = 0 :=
          fun x hx y ↦ sec5l2_killExp_kills hf mN'.unop P.unop x
            (Ideal.pow_le_pow_right (le_trans (le_max_left _ _) (le_max_left _ _)) hx) y
        have hMP : ∀ x ∈ bIdeal P.unop.T ^ sP,
            ∀ y : structureModule P.unop.T mN.unop.m mN.unop.N, x • y = 0 :=
          fun x hx y ↦ sec5l2_killExp_kills hf mN.unop P.unop x
            (Ideal.pow_le_pow_right (le_trans (le_max_right _ _) (le_max_left _ _)) hx) y
        have hMQ' : ∀ x ∈ bIdeal Q.unop.T ^ sQ,
            ∀ y : structureModule Q.unop.T mN'.unop.m mN'.unop.N, x • y = 0 :=
          fun x hx y ↦ sec5l2_killExp_kills hf mN'.unop Q.unop x
            (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
        have hMQ : ∀ x ∈ bIdeal Q.unop.T ^ sQ,
            ∀ y : structureModule Q.unop.T mN.unop.m mN.unop.N, x • y = 0 :=
          fun x hx y ↦ sec5l2_killExp_kills hf mN.unop Q.unop x
            (Ideal.pow_le_pow_right (le_max_right _ _) hx) y
        obtain ⟨lam, hlam1, hlam2⟩ :=
          sec5l_c_exists_lam g.unop sP sQ (le_max_right _ _) CP πP CQ πQ hlP hlQ
        let eP' := sec5l2_e hf mN' P.unop sP CP πP hsP hlP hMP'
        let eP := sec5l2_e hf mN P.unop sP CP πP hsP hlP hMP
        let eQ' := sec5l2_e hf mN' Q.unop sQ CQ πQ hsQ hlQ hMQ'
        let eQ := sec5l2_e hf mN Q.unop sQ CQ πQ hsQ hlQ hMQ
        ext x
        apply eQ.injective
        have hx : x = eP'.symm (eP' x) := (eP'.symm_apply_apply x).symm
        change eQ ((sec5l2_transMap hf u Q.unop).hom ((sec5l2_resMap hf mN' g.unop).hom x)) =
          eQ ((sec5l2_resMap hf mN g.unop).hom ((sec5l2_transMap hf u P.unop).hom x))
        rw [hx]
        generalize eP' x = t
        induction t using TensorProduct.inductionOn with
        | tmul c y =>
          have h1 := sec5l2_resMap_spec hf mN' g.unop sP sQ (le_max_right _ _)
            CP πP CQ πQ hsP hlP hsQ hlQ hMP' hMQ' lam hlam1 hlam2 c y
          have h2 := sec5l2_transMap_spec hf u Q.unop sQ CQ πQ hsQ hlQ hMQ hMQ'
            (lam c) (g.unop.adm.inducedMap mN'.unop.m mN'.unop.N y)
          have h3 := sec5l2_transMap_spec hf u P.unop sP CP πP hsP hlP hMP hMP' c y
          have h4 := sec5l2_resMap_spec hf mN g.unop sP sQ (le_max_right _ _)
            CP πP CQ πQ hsP hlP hsQ hlQ hMP hMQ lam hlam1 hlam2 c
            (transition P.unop.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2 y)
          rw [show (sec5l2_resMap hf mN' g.unop).hom (eP'.symm (c ⊗ₜ[P.unop.A] y)) =
              eQ'.symm (lam c ⊗ₜ[Q.unop.A] g.unop.adm.inducedMap mN'.unop.m mN'.unop.N y) from by
            apply eQ'.injective; rw [AddEquiv.apply_symm_apply]; exact h1, h2,
            show (sec5l2_transMap hf u P.unop).hom (eP'.symm (c ⊗ₜ[P.unop.A] y)) =
              eP.symm (c ⊗ₜ[P.unop.A] transition P.unop.T (Precision.le_of_hom u.unop).1
                (Precision.le_of_hom u.unop).2 y) from by
            apply eP.injective; rw [AddEquiv.apply_symm_apply]; exact h3, h4]
          rw [IsAdmissibleOver.inducedMap_transition]
        | add a b ha hb =>
          rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, ha, hb] }
  map_id mN := by
    ext P x
    let _ : Algebra P.unop.A (sec5l2_C0 mN P.unop) := sec5l2_alg0 mN P.unop
    let e := sec5l2_e hf mN P.unop (sec5l2_killExp mN.unop P.unop) (sec5l2_C0 mN P.unop)
      (sec5l2_pi0 mN P.unop) (sec5l2_killExp_pos mN.unop P.unop) (sec5l2_hl0 mN P.unop)
      (sec5l2_killExp_kills hf mN.unop P.unop)
    apply e.injective
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    change e ((sec5l2_transMap hf (𝟙 mN) P.unop).hom x) = e x
    rw [hx]
    generalize e x = t
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      have h1 := sec5l2_transMap_spec hf (𝟙 mN) P.unop (sec5l2_killExp mN.unop P.unop)
        (sec5l2_C0 mN P.unop) (sec5l2_pi0 mN P.unop)
        (sec5l2_killExp_pos mN.unop P.unop) (sec5l2_hl0 mN P.unop)
        (sec5l2_killExp_kills hf mN.unop P.unop) (sec5l2_killExp_kills hf mN.unop P.unop) c y
      rw [h1, AddEquiv.apply_symm_apply]
      obtain ⟨z, rfl⟩ := structureMk_surjective P.unop.T mN.unop.m mN.unop.N y
      rw [transition_mk]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb]
  map_comp {mN1 mN2 mN3} u v := by
    ext P x
    let s := max (max (sec5l2_killExp mN1.unop P.unop) (sec5l2_killExp mN2.unop P.unop))
      (sec5l2_killExp mN3.unop P.unop)
    have hs : 1 ≤ s := le_max_of_le_left (le_max_of_le_left (sec5l2_killExp_pos mN1.unop P.unop))
    obtain ⟨Cs, instS, πs, hls⟩ := exists_etaleLift P.unop.T hs P.unop.V
    have hM1 : ∀ x ∈ bIdeal P.unop.T ^ s,
        ∀ y : structureModule P.unop.T mN1.unop.m mN1.unop.N, x • y = 0 :=
      fun x hx y ↦ sec5l2_killExp_kills hf mN1.unop P.unop x
        (Ideal.pow_le_pow_right (le_trans (le_max_left _ _) (le_max_left _ _)) hx) y
    have hM2 : ∀ x ∈ bIdeal P.unop.T ^ s,
        ∀ y : structureModule P.unop.T mN2.unop.m mN2.unop.N, x • y = 0 :=
      fun x hx y ↦ sec5l2_killExp_kills hf mN2.unop P.unop x
        (Ideal.pow_le_pow_right (le_trans (le_max_right _ _) (le_max_left _ _)) hx) y
    have hM3 : ∀ x ∈ bIdeal P.unop.T ^ s,
        ∀ y : structureModule P.unop.T mN3.unop.m mN3.unop.N, x • y = 0 :=
      fun x hx y ↦ sec5l2_killExp_kills hf mN3.unop P.unop x
        (Ideal.pow_le_pow_right (le_max_right _ _) hx) y
    let e1 := sec5l2_e hf mN1 P.unop s Cs πs hs hls hM1
    let e2 := sec5l2_e hf mN2 P.unop s Cs πs hs hls hM2
    let e3 := sec5l2_e hf mN3 P.unop s Cs πs hs hls hM3
    apply e3.injective
    have hx : x = e1.symm (e1 x) := (e1.symm_apply_apply x).symm
    change e3 ((sec5l2_transMap hf (u ≫ v) P.unop).hom x) =
      e3 ((sec5l2_transMap hf v P.unop).hom ((sec5l2_transMap hf u P.unop).hom x))
    rw [hx]
    generalize e1 x = t
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      have h12 := sec5l2_transMap_spec hf u P.unop s Cs πs hs hls hM2 hM1 c y
      have h23 := sec5l2_transMap_spec hf v P.unop s Cs πs hs hls hM3 hM2 c
        (transition P.unop.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2 y)
      have h13 := sec5l2_transMap_spec hf (u ≫ v) P.unop s Cs πs hs hls hM3 hM1 c y
      rw [h13, show (sec5l2_transMap hf u P.unop).hom (e1.symm (c ⊗ₜ[P.unop.A] y)) =
          e2.symm (c ⊗ₜ[P.unop.A] transition P.unop.T (Precision.le_of_hom u.unop).1
            (Precision.le_of_hom u.unop).2 y) from by
        apply e2.injective; rw [AddEquiv.apply_symm_apply]; exact h12, h23]
      obtain ⟨z, rfl⟩ := structureMk_surjective P.unop.T mN1.unop.m mN1.unop.N y
      rw [transition_mk, transition_mk, transition_mk]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]

end Sec5l2System

/-! ### Helpers: faithfully flat descent and the sheaf condition for `𝒪_{q;m,N}` -/

section Sec5l2Sheaf

/-- Faithfully flat descent for sections of a module: for a faithfully flat `R`-algebra `B` and an
`R`-module `M`, the sequence `0 → M → B ⊗[R] M → (B ⊗[R] B) ⊗[R] M` is exact. -/
private theorem sec5l2_ff_exact {R B M : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.FaithfullyFlat R B] [AddCommGroup M] [Module R M] :
    Function.Injective (TensorProduct.mk R B M 1) ∧
      Function.Exact (TensorProduct.mk R B M 1)
        ((Algebra.TensorProduct.includeLeftSubRight R B).rTensor M) := by
  refine ⟨Module.FaithfullyFlat.tensorProduct_mk_injective M, ?_⟩
  refine Module.FaithfullyFlat.rTensor_reflects_exact R B _ _ ?_
  let f : (M ⊗[R] B) →ₗ[R] ((B ⊗[R] M) ⊗[R] B) := (TensorProduct.mk R B M 1).rTensor B
  let g : ((B ⊗[R] M) ⊗[R] B) →ₗ[R] (((B ⊗[R] B) ⊗[R] M) ⊗[R] B) :=
    ((Algebra.TensorProduct.includeLeftSubRight R B).rTensor M).rTensor B
  let r0 : B →ₗ[R] M →ₗ[R] B →ₗ[R] (M ⊗[R] B) :=
    { toFun := fun a ↦
        { toFun := fun m ↦
            { toFun := fun s ↦ m ⊗ₜ[R] (a * s)
              map_add' := fun s₁ s₂ ↦ by rw [mul_add, TensorProduct.tmul_add]
              map_smul' := fun c s ↦ by
                change m ⊗ₜ[R] (a * (c • s)) = c • (m ⊗ₜ[R] (a * s))
                rw [mul_smul_comm, TensorProduct.tmul_smul] }
          map_add' := fun m₁ m₂ ↦ by ext s; exact TensorProduct.add_tmul m₁ m₂ (a * s)
          map_smul' := fun c m ↦ by ext s; exact TensorProduct.smul_tmul' c m (a * s) }
      map_add' := fun a₁ a₂ ↦ by
        ext m s
        change m ⊗ₜ[R] ((a₁ + a₂) * s) = m ⊗ₜ[R] (a₁ * s) + m ⊗ₜ[R] (a₂ * s)
        rw [add_mul, TensorProduct.tmul_add]
      map_smul' := fun c a ↦ by
        ext m s
        change m ⊗ₜ[R] ((c • a) * s) = c • (m ⊗ₜ[R] (a * s))
        rw [smul_mul_assoc, TensorProduct.tmul_smul] }
  let r : ((B ⊗[R] M) ⊗[R] B) →ₗ[R] (M ⊗[R] B) := TensorProduct.lift (TensorProduct.lift r0)
  let h0 : B →ₗ[R] B →ₗ[R] M →ₗ[R] B →ₗ[R] ((B ⊗[R] M) ⊗[R] B) :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun m ↦
                { toFun := fun s ↦ (a ⊗ₜ[R] m) ⊗ₜ[R] (b * s)
                  map_add' := fun s₁ s₂ ↦ by rw [mul_add, TensorProduct.tmul_add]
                  map_smul' := fun c s ↦ by
                    change (a ⊗ₜ[R] m) ⊗ₜ[R] (b * (c • s)) = c • ((a ⊗ₜ[R] m) ⊗ₜ[R] (b * s))
                    rw [mul_smul_comm, TensorProduct.tmul_smul] }
              map_add' := fun m₁ m₂ ↦ by
                ext s
                change (a ⊗ₜ[R] (m₁ + m₂)) ⊗ₜ[R] (b * s) = _
                rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
                rfl
              map_smul' := fun c m ↦ by
                ext s
                change (a ⊗ₜ[R] (c • m)) ⊗ₜ[R] (b * s) = _
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
                rfl }
          map_add' := fun b₁ b₂ ↦ by
            ext m s
            change (a ⊗ₜ[R] m) ⊗ₜ[R] ((b₁ + b₂) * s) = _
            rw [add_mul, TensorProduct.tmul_add]
            rfl
          map_smul' := fun c b ↦ by
            ext m s
            change (a ⊗ₜ[R] m) ⊗ₜ[R] ((c • b) * s) = _
            rw [smul_mul_assoc, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun a₁ a₂ ↦ by
        ext b m s
        change ((a₁ + a₂) ⊗ₜ[R] m) ⊗ₜ[R] (b * s) = _
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
        rfl
      map_smul' := fun c a ↦ by
        ext b m s
        change ((c • a) ⊗ₜ[R] m) ⊗ₜ[R] (b * s) = c • ((a ⊗ₜ[R] m) ⊗ₜ[R] (b * s))
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
  let h : (((B ⊗[R] B) ⊗[R] M) ⊗[R] B) →ₗ[R] ((B ⊗[R] M) ⊗[R] B) :=
    TensorProduct.lift (TensorProduct.lift (TensorProduct.lift h0))
  have hh : ∀ x : (B ⊗[R] M) ⊗[R] B, h (g x) + f (r x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul u s =>
      induction u using TensorProduct.inductionOn with
      | tmul a m =>
        have hg : g ((a ⊗ₜ[R] m) ⊗ₜ[R] s) =
            ((a ⊗ₜ[R] (1 : B)) ⊗ₜ[R] m) ⊗ₜ[R] s - (((1 : B) ⊗ₜ[R] a) ⊗ₜ[R] m) ⊗ₜ[R] s := by
          change (((a ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] a)) ⊗ₜ[R] m) ⊗ₜ[R] s = _
          rw [TensorProduct.sub_tmul, TensorProduct.sub_tmul]
        have hr : r ((a ⊗ₜ[R] m) ⊗ₜ[R] s) = m ⊗ₜ[R] (a * s) := rfl
        rw [hg, hr, map_sub]
        change (a ⊗ₜ[R] m) ⊗ₜ[R] (1 * s) - ((1 : B) ⊗ₜ[R] m) ⊗ₜ[R] (a * s) +
          ((1 : B) ⊗ₜ[R] m) ⊗ₜ[R] (a * s) = (a ⊗ₜ[R] m) ⊗ₜ[R] s
        rw [one_mul, sub_add_cancel]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, add_add_add_comm, hu₁, hu₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx₁, hx₂]
  have hgf : ∀ y : M ⊗[R] B, g (f y) = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul m s =>
      change (((1 : B) ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] (1 : B)) ⊗ₜ[R] m) ⊗ₜ[R] s = 0
      rw [sub_self, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, add_zero]
  intro x
  constructor
  · intro hx
    refine ⟨r x, ?_⟩
    have h1 := hh x
    rw [hx, map_zero, zero_add] at h1
    exact h1
  · rintro ⟨y, rfl⟩
    exact hgf y

/-- A tensor product `D₁ ⊗_C D₂` of étale lifts is an étale lift of the fibre product
`W₁ ×_V W₂` over `U₀`. -/
private theorem sec5l2_etaleLift_tensor {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    {s : ℕ} (hs : 1 ≤ s) {V W₁ W₂ : (fibreSpec R).AffineEtale}
    (u₁ : W₁ ⟶ V) (u₂ : W₂ ⟶ V)
    (C : Type) [CommRing C] [Algebra A C] (π : C →+* V.left.unop)
    (D₁ : Type) [CommRing D₁] [Algebra A D₁] (π₁ : D₁ →+* W₁.left.unop)
    (D₂ : Type) [CommRing D₂] [Algebra A D₂] (π₂ : D₂ →+* W₂.left.unop)
    (hl : IsEtaleLift T s V C π) (hl₁ : IsEtaleLift T s W₁ D₁ π₁)
    (hl₂ : IsEtaleLift T s W₂ D₂ π₂)
    (lam₁ : C →+* D₁) (hlam1a : lam₁.comp (algebraMap A C) = algebraMap A D₁)
    (hlam1b : π₁.comp lam₁ = u₁.left.unop.hom.comp π)
    (lam₂ : C →+* D₂) (hlam2a : lam₂.comp (algebraMap A C) = algebraMap A D₂)
    (hlam2b : π₂.comp lam₂ = u₂.left.unop.hom.comp π) :
    letI : Algebra C D₁ := lam₁.toAlgebra
    letI : Algebra C D₂ := lam₂.toAlgebra
    letI : Algebra V.left.unop W₁.left.unop := u₁.left.unop.hom.toAlgebra
    letI : Algebra V.left.unop W₂.left.unop := u₂.left.unop.hom.toAlgebra
    ∃ (W₁₂ : (fibreSpec R).AffineEtale) (p₁ : W₁₂ ⟶ W₁) (p₂ : W₁₂ ⟶ W₂)
      (eW : W₁₂.left.unop ≃+* (W₁.left.unop ⊗[V.left.unop] W₂.left.unop))
      (π₁₂ : (D₁ ⊗[C] D₂) →+* W₁₂.left.unop),
      p₁ ≫ u₁ = p₂ ≫ u₂ ∧
      eW.toRingHom.comp p₁.left.unop.hom = Algebra.TensorProduct.includeLeftRingHom ∧
      eW.toRingHom.comp p₂.left.unop.hom = Algebra.TensorProduct.includeRight.toRingHom ∧
      IsEtaleLift T s W₁₂ (D₁ ⊗[C] D₂) π₁₂ ∧
      π₁₂.comp Algebra.TensorProduct.includeLeftRingHom = p₁.left.unop.hom.comp π₁ ∧
      π₁₂.comp Algebra.TensorProduct.includeRight.toRingHom = p₂.left.unop.hom.comp π₂ := by
  let algCD₁ : Algebra C D₁ := lam₁.toAlgebra
  let algCD₂ : Algebra C D₂ := lam₂.toAlgebra
  let alg01 : Algebra V.left.unop W₁.left.unop := u₁.left.unop.hom.toAlgebra
  let alg02 : Algebra V.left.unop W₂.left.unop := u₂.left.unop.hom.toAlgebra
  have htens_smul : ∀ (c : C), lam₁ c ⊗ₜ[C] (1 : D₂) = (1 : D₁) ⊗ₜ[C] lam₂ c := fun c ↦ by
    rw [← mul_one (lam₁ c), ← mul_one (lam₂ c)]
    change (c • (1 : D₁)) ⊗ₜ[C] (1 : D₂) = (1 : D₁) ⊗ₜ[C] (c • (1 : D₂))
    rw [TensorProduct.smul_tmul]
  have htens_smul0 : ∀ (c : V.left.unop),
      u₁.left.unop.hom c ⊗ₜ[V.left.unop] (1 : W₂.left.unop) =
        (1 : W₁.left.unop) ⊗ₜ[V.left.unop] u₂.left.unop.hom c := fun c ↦ by
    rw [← mul_one (u₁.left.unop.hom c), ← mul_one (u₂.left.unop.hom c)]
    change (c • (1 : W₁.left.unop)) ⊗ₜ[V.left.unop] (1 : W₂.left.unop) =
      (1 : W₁.left.unop) ⊗ₜ[V.left.unop] (c • (1 : W₂.left.unop))
    rw [TensorProduct.smul_tmul]
  -- Construct `W₁₂ = Spec (W₁ ⊗_V W₂)` as an object of `(fibreSpec R).AffineEtale`
  have hu2_et_sch : Etale (Spec.map u₂.left.unop) := by
    have : Etale (Spec.map u₂.left.unop ≫ V.hom) := by
      have hw : Spec.map u₂.left.unop ≫ V.hom = W₂.hom := u₂.w
      rw [hw]; exact W₂.prop
    have : Etale V.hom := V.prop
    exact Etale.of_comp (Spec.map u₂.left.unop) V.hom
  have hu2_et : u₂.left.unop.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hu2_et_sch
  have : Algebra.Etale V.left.unop W₂.left.unop := hu2_et
  have hbc0 : Algebra.Etale W₁.left.unop (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    Algebra.Etale.baseChange V.left.unop W₂.left.unop W₁.left.unop
  let incL0 : W₁.left.unop →+* (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    Algebra.TensorProduct.includeLeftRingHom
  let incR0 : W₂.left.unop →+* (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    Algebra.TensorProduct.includeRight.toRingHom
  have hincL_et : Etale (Spec.map (CommRingCat.ofHom incL0)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 hbc0)
  have : Etale W₁.hom := W₁.prop
  have hW12_et : Etale (Spec.map (CommRingCat.ofHom incL0) ≫ W₁.hom) := inferInstance
  let W₁₂ : (fibreSpec R).AffineEtale :=
    @Scheme.AffineEtale.mk _ (CommRingCat.of (W₁.left.unop ⊗[V.left.unop] W₂.left.unop))
      (Spec.map (CommRingCat.ofHom incL0) ≫ W₁.hom) hW12_et
  let p₁ : W₁₂ ⟶ W₁ :=
    MorphismProperty.CostructuredArrow.homMk (Quiver.Hom.op (CommRingCat.ofHom incL0)) trivial rfl
  have hp2_w : Spec.map (CommRingCat.ofHom incR0) ≫ W₂.hom = W₁₂.hom := by
    have hw1 : Spec.map u₁.left.unop ≫ V.hom = W₁.hom := u₁.w
    have hw2 : Spec.map u₂.left.unop ≫ V.hom = W₂.hom := u₂.w
    rw [← hw2, ← Category.assoc, ← Spec.map_comp]
    have hring : incR0.comp u₂.left.unop.hom = incL0.comp u₁.left.unop.hom :=
      RingHom.ext fun c ↦ (htens_smul0 c).symm
    have hhom : u₂.left.unop ≫ CommRingCat.ofHom incR0 = u₁.left.unop ≫ CommRingCat.ofHom incL0 :=
      CommRingCat.hom_ext hring
    rw [hhom, Spec.map_comp, Category.assoc, hw1]
    rfl
  let p₂ : W₁₂ ⟶ W₂ :=
    MorphismProperty.CostructuredArrow.homMk (Quiver.Hom.op (CommRingCat.ofHom incR0)) trivial hp2_w
  have hp_eq : p₁ ≫ u₁ = p₂ ≫ u₂ := by
    apply MorphismProperty.Comma.Hom.ext
    · apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      exact RingHom.ext fun c ↦ htens_smul0 c
    · exact Subsingleton.elim _ _
  -- Construct `π₁₂ : D₁ ⊗[C] D₂ →+* W₁ ⊗_V W₂`
  let algC_W12 : Algebra C (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    ((incL0.comp u₁.left.unop.hom).comp π).toAlgebra
  let π₁A : D₁ →ₐ[C] (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    { incL0.comp π₁ with
      commutes' := fun c ↦ by
        change (π₁ (lam₁ c)) ⊗ₜ[V.left.unop] (1 : W₂.left.unop) =
          (u₁.left.unop.hom (π c)) ⊗ₜ[V.left.unop] (1 : W₂.left.unop)
        have := congrArg (fun F ↦ F c) hlam1b
        rw [RingHom.comp_apply, RingHom.comp_apply] at this
        rw [this] }
  let π₂A : D₂ →ₐ[C] (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    { incR0.comp π₂ with
      commutes' := fun c ↦ by
        change (1 : W₁.left.unop) ⊗ₜ[V.left.unop] (π₂ (lam₂ c)) =
          (u₁.left.unop.hom (π c)) ⊗ₜ[V.left.unop] (1 : W₂.left.unop)
        have := congrArg (fun F ↦ F c) hlam2b
        rw [RingHom.comp_apply, RingHom.comp_apply] at this
        rw [this]
        exact (htens_smul0 (π c)).symm }
  let π₁₂A : (D₁ ⊗[C] D₂) →ₐ[C] (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
    Algebra.TensorProduct.lift π₁A π₂A (fun _ _ ↦ Commute.all _ _)
  let π₁₂ : (D₁ ⊗[C] D₂) →+* W₁₂.left.unop := π₁₂A.toRingHom
  have hπ₁₂_tmul : ∀ (d₁ : D₁) (d₂ : D₂), π₁₂ (d₁ ⊗ₜ[C] d₂) = π₁ d₁ ⊗ₜ[V.left.unop] π₂ d₂ :=
    fun d₁ d₂ ↦ by
      change (π₁ d₁ ⊗ₜ[V.left.unop] (1 : W₂.left.unop)) *
        ((1 : W₁.left.unop) ⊗ₜ[V.left.unop] π₂ d₂) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨-, hk, het, hsurj, hker, hc⟩ := hl
  obtain ⟨-, hk₁, het₁, hsurj₁, hker₁, hc₁⟩ := hl₁
  obtain ⟨-, hk₂, het₂, hsurj₂, hker₂, hc₂⟩ := hl₂
  have hk₁₂ : bIdeal T ^ s ≤ RingHom.ker (algebraMap A (D₁ ⊗[C] D₂)) := by
    intro a ha
    rw [RingHom.mem_ker]
    change (algebraMap A D₁ a) ⊗ₜ[C] (1 : D₂) = 0
    rw [(RingHom.mem_ker).1 (hk₁ ha), TensorProduct.zero_tmul]
  -- Etaleness of `A/b^s → D₁ ⊗[C] D₂`
  have het₁₂ : (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A (D₁ ⊗[C] D₂))
      (fun _ ha ↦ hk₁₂ ha)).Etale := by
    let As := A ⧸ bIdeal T ^ s
    let algAsC : Algebra As C :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A C) (fun _ ha ↦ hk ha)).toAlgebra
    let algAsD₁ : Algebra As D₁ :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A D₁) (fun _ ha ↦ hk₁ ha)).toAlgebra
    let algAsD₂ : Algebra As D₂ :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A D₂) (fun _ ha ↦ hk₂ ha)).toAlgebra
    have : Algebra.Etale As C := het
    have : Algebra.Etale As D₁ := het₁
    have : Algebra.Etale As D₂ := het₂
    have : IsScalarTower As C D₂ := IsScalarTower.of_algebraMap_eq' (by
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
      exact (congrArg (fun F ↦ F a) hlam2a).symm)
    have : Algebra.Etale C D₂ := Algebra.Etale.of_restrictScalars As C D₂
    have : Algebra.Etale D₁ (D₁ ⊗[C] D₂) := Algebra.Etale.baseChange C D₂ D₁
    have hcomp : Algebra.Etale As (D₁ ⊗[C] D₂) := Algebra.Etale.comp As D₁ (D₁ ⊗[C] D₂)
    have heq_map : Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A (D₁ ⊗[C] D₂))
        (fun _ ha ↦ hk₁₂ ha) = algebraMap As (D₁ ⊗[C] D₂) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
    rw [heq_map]
    exact RingHom.etale_algebraMap.2 hcomp
  -- Surjectivity and kernel of `π₁₂` via explicit inverse `W₁ ⊗_V W₂ → (D₁ ⊗_C D₂) / b·(D₁ ⊗_C D₂)`
  have hsurj_ker : Function.Surjective π₁₂ ∧
      RingHom.ker π₁₂ = (bIdeal T).map (algebraMap A (D₁ ⊗[C] D₂)) := by
    let I₁₂ : Ideal (D₁ ⊗[C] D₂) := (bIdeal T).map (algebraMap A (D₁ ⊗[C] D₂))
    have hI₁₂_le : I₁₂ ≤ RingHom.ker π₁₂ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h0 : π₁ (algebraMap A D₁ a) = 0 :=
        (RingHom.mem_ker).1 (hker₁ ▸ Ideal.mem_map_of_mem _ ha)
      change π₁₂ (algebraMap A D₁ a ⊗ₜ[C] (1 : D₂)) = 0
      rw [hπ₁₂_tmul, h0, TensorProduct.zero_tmul]
      rfl
    have hle1 : RingHom.ker π₁ ≤
        RingHom.ker ((Ideal.Quotient.mk I₁₂).comp Algebra.TensorProduct.includeLeftRingHom) := by
      rw [hker₁, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
    have hle2 : RingHom.ker π₂ ≤
        RingHom.ker ((Ideal.Quotient.mk I₁₂).comp Algebra.TensorProduct.includeRight.toRingHom) := by
      rw [hker₂, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have heq : (1 : D₁) ⊗ₜ[C] algebraMap A D₂ a = algebraMap A D₁ a ⊗ₜ[C] (1 : D₂) := by
        have h1 : algebraMap A D₁ a = lam₁ (algebraMap A C a) :=
          (congrArg (fun F ↦ F a) hlam1a).symm
        have h2 : algebraMap A D₂ a = lam₂ (algebraMap A C a) :=
          (congrArg (fun F ↦ F a) hlam2a).symm
        rw [h1, h2]
        exact (htens_smul (algebraMap A C a)).symm
      change (1 : D₁) ⊗ₜ[C] algebraMap A D₂ a ∈ I₁₂
      rw [heq]
      exact Ideal.mem_map_of_mem _ ha
    let φ₁ : W₁.left.unop →+* ((D₁ ⊗[C] D₂) ⧸ I₁₂) :=
      π₁.liftOfRightInverse (Function.surjInv hsurj₁) (Function.rightInverse_surjInv hsurj₁)
        ⟨_, hle1⟩
    have hφ₁ : φ₁.comp π₁ = (Ideal.Quotient.mk I₁₂).comp Algebra.TensorProduct.includeLeftRingHom :=
      RingHom.liftOfRightInverse_comp _ _ (Function.rightInverse_surjInv hsurj₁) ⟨_, hle1⟩
    let φ₂ : W₂.left.unop →+* ((D₁ ⊗[C] D₂) ⧸ I₁₂) :=
      π₂.liftOfRightInverse (Function.surjInv hsurj₂) (Function.rightInverse_surjInv hsurj₂)
        ⟨_, hle2⟩
    have hφ₂ : φ₂.comp π₂ =
        (Ideal.Quotient.mk I₁₂).comp Algebra.TensorProduct.includeRight.toRingHom :=
      RingHom.liftOfRightInverse_comp _ _ (Function.rightInverse_surjInv hsurj₂) ⟨_, hle2⟩
    have hcompat : φ₁.comp u₁.left.unop.hom = φ₂.comp u₂.left.unop.hom := by
      ext c₀
      obtain ⟨c, rfl⟩ := hsurj c₀
      have e1 : u₁.left.unop.hom (π c) = π₁ (lam₁ c) := (congrArg (fun F ↦ F c) hlam1b).symm
      have e2 : u₂.left.unop.hom (π c) = π₂ (lam₂ c) := (congrArg (fun F ↦ F c) hlam2b).symm
      simp only [RingHom.comp_apply]
      rw [e1, e2, ← RingHom.comp_apply φ₁, hφ₁, ← RingHom.comp_apply φ₂, hφ₂]
      simp only [RingHom.comp_apply]
      congr 1
      exact htens_smul c
    let algQ : Algebra V.left.unop ((D₁ ⊗[C] D₂) ⧸ I₁₂) := (φ₁.comp u₁.left.unop.hom).toAlgebra
    let φ₁A : W₁.left.unop →ₐ[V.left.unop] ((D₁ ⊗[C] D₂) ⧸ I₁₂) :=
      { φ₁ with commutes' := fun _ ↦ rfl }
    let φ₂A : W₂.left.unop →ₐ[V.left.unop] ((D₁ ⊗[C] D₂) ⧸ I₁₂) :=
      { φ₂ with commutes' := fun c₀ ↦ (congrArg (fun F ↦ F c₀) hcompat).symm }
    let φ : (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) →+* ((D₁ ⊗[C] D₂) ⧸ I₁₂) :=
      (Algebra.TensorProduct.lift φ₁A φ₂A (fun _ _ ↦ Commute.all _ _)).toRingHom
    let ψ : ((D₁ ⊗[C] D₂) ⧸ I₁₂) →+* (W₁.left.unop ⊗[V.left.unop] W₂.left.unop) :=
      Ideal.Quotient.lift I₁₂ π₁₂ (fun _ hx ↦ (RingHom.mem_ker).1 (hI₁₂_le hx))
    have hφ_tmul : ∀ w₁ w₂, φ (w₁ ⊗ₜ[V.left.unop] w₂) = φ₁ w₁ * φ₂ w₂ := fun _ _ ↦ rfl
    have hφπ : φ.comp π₁₂ = Ideal.Quotient.mk I₁₂ := by
      refine RingHom.ext fun t ↦ ?_
      induction t using TensorProduct.inductionOn with
      | tmul d₁ d₂ =>
        have h1 : φ₁ (π₁ d₁) = Ideal.Quotient.mk I₁₂ (d₁ ⊗ₜ[C] (1 : D₂)) :=
          congrArg (fun F ↦ F d₁) hφ₁
        have h2 : φ₂ (π₂ d₂) = Ideal.Quotient.mk I₁₂ ((1 : D₁) ⊗ₜ[C] d₂) :=
          congrArg (fun F ↦ F d₂) hφ₂
        change φ (π₁₂ (d₁ ⊗ₜ[C] d₂)) = Ideal.Quotient.mk I₁₂ (d₁ ⊗ₜ[C] d₂)
        rw [hπ₁₂_tmul, hφ_tmul, h1, h2, ← map_mul]
        congr 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        rw [ha, hb]
    have hψφ : ∀ z : W₁.left.unop ⊗[V.left.unop] W₂.left.unop, ψ (φ z) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        obtain ⟨d₁, rfl⟩ := hsurj₁ w₁
        obtain ⟨d₂, rfl⟩ := hsurj₂ w₂
        rw [← hπ₁₂_tmul d₁ d₂]
        have hcomp_app : φ (π₁₂ (d₁ ⊗ₜ[C] d₂)) = Ideal.Quotient.mk I₁₂ (d₁ ⊗ₜ[C] d₂) :=
          congrArg (fun F ↦ F (d₁ ⊗ₜ[C] d₂)) hφπ
        rw [hcomp_app]
        exact Ideal.Quotient.lift_mk I₁₂ π₁₂ _
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    refine ⟨fun z ↦ ?_, le_antisymm (fun x hx ↦ ?_) hI₁₂_le⟩
    · obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (φ z)
      refine ⟨w, ?_⟩
      have := hψφ z
      rw [← hw] at this
      exact this
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : Ideal.Quotient.mk I₁₂ x = φ (π₁₂ x) := (congrArg (fun F ↦ F x) hφπ).symm
      rw [h1, (RingHom.mem_ker).1 hx]
      exact map_zero φ
  -- Compatibility with `strHom W₁₂`
  have hstr12 : strHom W₁₂ = incL0.comp (strHom W₁) := by
    have h1 : Spec.map (CommRingCat.ofHom (strHom W₁₂)) =
        Spec.map (CommRingCat.ofHom (incL0.comp (strHom W₁))) := by
      have eL : Spec.map (CommRingCat.ofHom (strHom W₁₂)) = W₁₂.hom := Spec.map_preimage _
      have eR : Spec.map (CommRingCat.ofHom (strHom W₁)) = W₁.hom := Spec.map_preimage _
      have hcomp_ring : CommRingCat.ofHom (incL0.comp (strHom W₁)) =
          CommRingCat.ofHom (strHom W₁) ≫ CommRingCat.ofHom incL0 := rfl
      rw [eL, hcomp_ring, Spec.map_comp, eR]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  refine ⟨W₁₂, p₁, p₂, RingEquiv.refl _, π₁₂, hp_eq,
    RingHom.ext fun _ ↦ rfl, RingHom.ext fun _ ↦ rfl,
    ⟨hs, hk₁₂, het₁₂, hsurj_ker.1, hsurj_ker.2, ?_⟩, ?_, ?_⟩
  · ext a
    simp only [RingHom.comp_apply]
    change π₁₂ (algebraMap A D₁ a ⊗ₜ[C] (1 : D₂)) =
      strHom W₁₂ (Ideal.Quotient.mk (hIdeal R) (T.ε a))
    rw [hπ₁₂_tmul, map_one, hstr12]
    have ha1 := congrArg (fun F ↦ F a) hc₁
    simp only [RingHom.comp_apply] at ha1
    exact congrArg incL0 ha1
  · ext d₁
    simp only [RingHom.comp_apply]
    change π₁₂ (d₁ ⊗ₜ[C] (1 : D₂)) = π₁ d₁ ⊗ₜ[V.left.unop] (1 : W₂.left.unop)
    rw [hπ₁₂_tmul, map_one]
  · ext d₂
    simp only [RingHom.comp_apply]
    change π₁₂ ((1 : D₁) ⊗ₜ[C] d₂) = (1 : W₁.left.unop) ⊗ₜ[V.left.unop] π₂ d₂
    rw [hπ₁₂_tmul, map_one]

/-- Pointwise covering criterion for the small affine étale site, and extraction of a finite
subcover from compactness of `Spec V`. -/
private theorem sec5l2_finite_subcover {U : Scheme.{0}} (V : U.AffineEtale) (Sv : Sieve V)
    (hSv : Sv ∈ Scheme.AffineEtale.topology U V) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : ι → U.AffineEtale)
      (u : ∀ i, W i ⟶ V), (∀ i, Sv (u i)) ∧
      ∀ p : PrimeSpectrum V.left.unop,
        ∃ (i : ι) (q : PrimeSpectrum (W i).left.unop),
          PrimeSpectrum.comap (u i).left.unop.hom q = p := by
  have h0 : Sv.functorPushforward (Scheme.AffineEtale.Spec U) ∈
      U.smallEtaleTopology ((Scheme.AffineEtale.Spec U).obj V) :=
    (Functor.functorPushforward_mem_iff (J := Scheme.AffineEtale.topology U)
      (K := U.smallEtaleTopology) (G := Scheme.AffineEtale.Spec U)).2 hSv
  have hpt : ∀ p : PrimeSpectrum V.left.unop, ∃ (W : U.AffineEtale) (u : W ⟶ V)
      (q : PrimeSpectrum W.left.unop), Sv u ∧ PrimeSpectrum.comap u.left.unop.hom q = p := by
    let R := Sv.functorPushforward (Scheme.AffineEtale.Spec U)
    have hR : Sieve.ofArrows
        (fun i : Σ Y : U.Etale, {g : Y ⟶ (Scheme.AffineEtale.Spec U).obj V // R g} ↦ i.1)
        (fun i ↦ i.2.1) = R := by
      ext Y g
      rw [Sieve.mem_ofArrows_iff]
      constructor
      · rintro ⟨i, a, rfl⟩; exact R.downward_closed i.2.2 a
      · intro hg; exact ⟨⟨Y, g, hg⟩, 𝟙 _, (Category.id_comp _).symm⟩
    have huniv : ⋃ i : Σ Y : U.Etale, {g : Y ⟶ (Scheme.AffineEtale.Spec U).obj V // R g},
        Set.range i.2.1.left = Set.univ := by
      rw [← Scheme.ofArrows_mem_smallEtaleTopology_iff, hR]
      exact h0
    intro p
    have hp : p ∈ ⋃ i : Σ Y : U.Etale, {g : Y ⟶ (Scheme.AffineEtale.Spec U).obj V // R g},
        Set.range i.2.1.left := by
      rw [huniv]; trivial
    obtain ⟨⟨Y, g, ⟨W, u, k, hu, rfl⟩⟩, y, hy⟩ := Set.mem_iUnion.1 hp
    exact ⟨W, u, k.left y, hu, hy⟩
  choose W0 u0 q0 hu0 hq0 using hpt
  have hopen : ∀ p : PrimeSpectrum V.left.unop,
      IsOpen (Set.range (PrimeSpectrum.comap (u0 p).left.unop.hom)) := by
    intro p
    have : Etale (Spec.map (u0 p).left.unop ≫ V.hom) := by
      have hw : Spec.map (u0 p).left.unop ≫ V.hom = (W0 p).hom := (u0 p).w
      rw [hw]; exact (W0 p).prop
    have : Etale V.hom := V.prop
    have : Etale (Spec.map (u0 p).left.unop) := Etale.of_comp (Spec.map (u0 p).left.unop) V.hom
    exact (Spec.map (u0 p).left.unop).isOpenMap.isOpen_range
  have hcov_univ : (Set.univ : Set (PrimeSpectrum V.left.unop)) ⊆
      ⋃ p, Set.range (PrimeSpectrum.comap (u0 p).left.unop.hom) :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, q0 p, hq0 p⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ Set.range (PrimeSpectrum.comap (u0 p).left.unop.hom)) hopen hcov_univ
  classical
  refine ⟨{p // p ∈ t}, inferInstance, inferInstance, fun i ↦ W0 i.1, fun i ↦ u0 i.1,
    fun i ↦ hu0 i.1, fun p ↦ ?_⟩
  have hp := ht (Set.mem_univ p)
  simp only [Set.mem_iUnion, Set.mem_range] at hp
  obtain ⟨p0, hp0, q, hq⟩ := hp
  exact ⟨⟨p0, hp0⟩, q, hq⟩

/-- Finite étale cover gluing and separation for `C ⊗_A M` via faithfully flat descent. -/
private theorem sec5l2_finite_cover_exact {A R : CommAlgCat.{0} S} (T : SitePresentation A R)
    {s : ℕ} (hs : 1 ≤ s) {M : Type} [AddCommGroup M] [Module A M]
    (V : (fibreSpec R).AffineEtale)
    (C : Type) [CommRing C] [Algebra A C] (π : C →+* V.left.unop)
    (hl : IsEtaleLift T s V C π)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (W : ι → (fibreSpec R).AffineEtale) (u : ∀ i, W i ⟶ V)
    (hcov : ∀ p : PrimeSpectrum V.left.unop,
      ∃ (i : ι) (q : PrimeSpectrum (W i).left.unop),
        PrimeSpectrum.comap (u i).left.unop.hom q = p)
    (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, Algebra A (D i)]
    (πD : ∀ i, D i →+* (W i).left.unop) (hlD : ∀ i, IsEtaleLift T s (W i) (D i) (πD i))
    (lam : ∀ i, C →+* D i) (hlam1 : ∀ i, (lam i).comp (algebraMap A C) = algebraMap A (D i))
    (hlam2 : ∀ i, (πD i).comp (lam i) = (u i).left.unop.hom.comp π) :
    letI : ∀ i, Algebra C (D i) := fun i ↦ (lam i).toAlgebra
    (∀ t₁ t₂ : C ⊗[A] M,
      (∀ i, sec5l2_tensorMap (AlgHom.id S A) (lam i) (hlam1 i) LinearMap.id t₁ =
            sec5l2_tensorMap (AlgHom.id S A) (lam i) (hlam1 i) LinearMap.id t₂) → t₁ = t₂) ∧
    (∀ y : ∀ i, D i ⊗[A] M,
      (∀ i j,
        sec5l2_tensorMap (AlgHom.id S A)
            (Algebra.TensorProduct.includeLeftRingHom : D i →+* (D i ⊗[C] D j)) rfl LinearMap.id
            (y i) =
          sec5l2_tensorMap (AlgHom.id S A)
            (Algebra.TensorProduct.includeRight.toRingHom : D j →+* (D i ⊗[C] D j))
            (by
              ext a
              have h1 : algebraMap A (D i) a = lam i (algebraMap A C a) :=
                (congrArg (fun F ↦ F a) (hlam1 i)).symm
              have h2 : algebraMap A (D j) a = lam j (algebraMap A C a) :=
                (congrArg (fun F ↦ F a) (hlam1 j)).symm
              change (1 : D i) ⊗ₜ[C] algebraMap A (D j) a = algebraMap A (D i) a ⊗ₜ[C] (1 : D j)
              rw [h1, h2, ← mul_one (lam i (algebraMap A C a)), ← mul_one (lam j (algebraMap A C a))]
              change (1 : D i) ⊗ₜ[C] (algebraMap A C a • (1 : D j)) =
                (algebraMap A C a • (1 : D i)) ⊗ₜ[C] (1 : D j)
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
            LinearMap.id (y j)) →
      ∃ t : C ⊗[A] M, ∀ i,
        sec5l2_tensorMap (AlgHom.id S A) (lam i) (hlam1 i) LinearMap.id t = y i) := by
  let algCD : ∀ i, Algebra C (D i) := fun i ↦ (lam i).toAlgebra
  have hst : ∀ i, IsScalarTower A C (D i) := fun i ↦
    IsScalarTower.of_algebraMap_eq' (hlam1 i).symm
  let P : Type := ∀ i : ι, D i
  -- `P = ∀ i, D i` is flat over `C`
  have hflat_i : ∀ i, Module.Flat C (D i) := by
    intro i
    obtain ⟨-, hk, het, -, -, -⟩ := hl
    obtain ⟨-, hki, heti, -, -, -⟩ := hlD i
    let As := A ⧸ bIdeal T ^ s
    let algAsC : Algebra As C :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A C) (fun _ ha ↦ hk ha)).toAlgebra
    let algAsDi : Algebra As (D i) :=
      (Ideal.Quotient.lift (bIdeal T ^ s) (algebraMap A (D i)) (fun _ ha ↦ hki ha)).toAlgebra
    have : Algebra.Etale As C := het
    have : Algebra.Etale As (D i) := heti
    have : IsScalarTower As C (D i) := IsScalarTower.of_algebraMap_eq' (by
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
      exact (congrArg (fun F ↦ F a) (hlam1 i)).symm)
    have : Algebra.Etale C (D i) := Algebra.Etale.of_restrictScalars As C (D i)
    exact Algebra.Smooth.flat C (D i)
  have hflatP : Module.Flat C P := by
    have : Module.Flat C (DirectSum ι D) := Module.Flat.directSum
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype C ι D).symm
  -- `Spec P → Spec C` is surjective, so `P` is faithfully flat over `C`
  have hsurjP : Function.Surjective (PrimeSpectrum.comap (algebraMap C P)) := by
    obtain ⟨-, hk, -, hsurjπ, hkerπ, -⟩ := hl
    have hrangeπ : Set.range (PrimeSpectrum.comap π) = Set.univ := by
      rw [_root_.range_comap_of_surjective _ _ hsurjπ, PrimeSpectrum.zeroLocus_eq_univ_iff]
      intro x hx
      rw [SetLike.mem_coe, mem_nilradical]
      refine ⟨s, ?_⟩
      have hx' : x ^ s ∈ (RingHom.ker π) ^ s := Ideal.pow_mem_pow hx s
      rw [hkerπ, ← Ideal.map_pow] at hx'
      have hbot : (bIdeal T ^ s).map (algebraMap A C) = ⊥ := by
        rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
        exact hk
      rw [hbot] at hx'
      exact hx'
    intro 𝔭
    obtain ⟨𝔭₀, h𝔭₀⟩ := (Set.range_eq_univ.1 hrangeπ) 𝔭
    obtain ⟨i, 𝔮₀, h𝔮₀⟩ := hcov 𝔭₀
    refine ⟨PrimeSpectrum.comap ((πD i).comp (Pi.evalRingHom D i)) 𝔮₀, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    have hcomp : ((πD i).comp (Pi.evalRingHom D i)).comp (algebraMap C P) =
        (u i).left.unop.hom.comp π := by
      rw [RingHom.comp_assoc]
      exact hlam2 i
    rw [hcomp, PrimeSpectrum.comap_comp_apply, h𝔮₀, h𝔭₀]
  have hffP : Module.FaithfullyFlat C P := Module.FaithfullyFlat.of_comap_surjective hsurjP
  -- Base change identifications for `M' := C ⊗[A] M`
  let M' := C ⊗[A] M
  let cancel_i : ∀ i, (D i ⊗[C] M') ≃ₗ[C] (D i ⊗[A] M) := fun i ↦
    TensorProduct.AlgebraTensorModule.cancelBaseChange A C C (D i) M
  let piD : (P ⊗[C] M') ≃ₗ[C] (∀ i : ι, D i ⊗[C] M') := TensorProduct.piLeft C M' D
  have hcancel_mk : ∀ (i : ι) (t : M'),
      cancel_i i (piD (TensorProduct.mk C P M' 1 t) i) =
        sec5l2_tensorMap (AlgHom.id S A) (lam i) (hlam1 i) LinearMap.id t := by
    intro i t
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      have h1 : piD ((1 : P) ⊗ₜ[C] (c ⊗ₜ[A] y)) i = (1 : D i) ⊗ₜ[C] (c ⊗ₜ[A] y) := rfl
      rw [TensorProduct.mk_apply, h1, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      change (lam i c * 1) ⊗ₜ[A] y = lam i c ⊗ₜ[A] y
      rw [mul_one]
    | add a b ha hb =>
      rw [map_add, map_add, Pi.add_apply, map_add, map_add, ha, hb]
  obtain ⟨hinj, hexact⟩ := sec5l2_ff_exact (R := C) (B := P) (M := M')
  refine ⟨fun t₁ t₂ ht ↦ ?_, fun y hy ↦ ?_⟩
  · apply hinj
    apply piD.injective
    ext i
    apply (cancel_i i).injective
    rw [hcancel_mk i t₁, hcancel_mk i t₂]
    exact ht i
  · let yP : P ⊗[C] M' := piD.symm (fun i ↦ (cancel_i i).symm (y i))
    -- Show `(includeLeftSubRight C P).rTensor M' yP = 0` by checking all `(i, j)`-components
    let piDD : ((P ⊗[C] P) ⊗[C] M') ≃ₗ[C] (∀ i j : ι, (D i ⊗[C] D j) ⊗[C] M') :=
      ((TensorProduct.piLeft C P D).rTensor M').trans
        ((TensorProduct.piLeft C M' (fun i ↦ D i ⊗[C] P)).trans
          (LinearEquiv.piCongrRight fun i ↦
            ((TensorProduct.piRight C C (D i) D).rTensor M').trans
              (TensorProduct.piLeft C M' (fun j ↦ D i ⊗[C] D j))))
    have hpiDD_tmul : ∀ (f g : P) (m : M') (i j : ι),
        piDD ((f ⊗ₜ[C] g) ⊗ₜ[C] m) i j = (f i ⊗ₜ[C] g j) ⊗ₜ[C] m := by
      intro f g m i j
      rfl
    have hzero : ((Algebra.TensorProduct.includeLeftSubRight C P).rTensor M') yP = 0 := by
      apply piDD.injective
      ext i j
      rw [map_zero]
      let cancel_ij : ((D i ⊗[C] D j) ⊗[C] M') ≃ₗ[C] ((D i ⊗[C] D j) ⊗[A] M) :=
        TensorProduct.AlgebraTensorModule.cancelBaseChange A C C (D i ⊗[C] D j) M
      apply cancel_ij.injective
      rw [Pi.zero_apply, Pi.zero_apply, map_zero]
      -- Formula for `cancel_ij (piDD (((includeLeftSubRight C P).rTensor M') z) i j)`
      have hcomp_ij : ∀ z : P ⊗[C] M',
          cancel_ij (piDD (((Algebra.TensorProduct.includeLeftSubRight C P).rTensor M') z) i j) =
            sec5l2_tensorMap (AlgHom.id S A)
              (Algebra.TensorProduct.includeLeftRingHom : D i →+* (D i ⊗[C] D j)) rfl LinearMap.id
              (cancel_i i (piD z i)) -
            sec5l2_tensorMap (AlgHom.id S A)
              (Algebra.TensorProduct.includeRight.toRingHom : D j →+* (D i ⊗[C] D j))
              (by
                ext a
                have h1 : algebraMap A (D i) a = lam i (algebraMap A C a) :=
                  (congrArg (fun F ↦ F a) (hlam1 i)).symm
                have h2 : algebraMap A (D j) a = lam j (algebraMap A C a) :=
                  (congrArg (fun F ↦ F a) (hlam1 j)).symm
                change (1 : D i) ⊗ₜ[C] algebraMap A (D j) a = algebraMap A (D i) a ⊗ₜ[C] (1 : D j)
                rw [h1, h2, ← mul_one (lam i (algebraMap A C a)), ← mul_one (lam j (algebraMap A C a))]
                change (1 : D i) ⊗ₜ[C] (algebraMap A C a • (1 : D j)) =
                  (algebraMap A C a • (1 : D i)) ⊗ₜ[C] (1 : D j)
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
              LinearMap.id (cancel_i j (piD z j)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul d m =>
          induction m using TensorProduct.inductionOn with
          | tmul c y0 =>
            have hL : ((Algebra.TensorProduct.includeLeftSubRight C P).rTensor M')
                (d ⊗ₜ[C] (c ⊗ₜ[A] y0)) =
                (d ⊗ₜ[C] (1 : P)) ⊗ₜ[C] (c ⊗ₜ[A] y0) - ((1 : P) ⊗ₜ[C] d) ⊗ₜ[C] (c ⊗ₜ[A] y0) := by
              change (d ⊗ₜ[C] (1 : P) - (1 : P) ⊗ₜ[C] d) ⊗ₜ[C] (c ⊗ₜ[A] y0) = _
              rw [TensorProduct.sub_tmul]
            rw [hL, map_sub, Pi.sub_apply, Pi.sub_apply, hpiDD_tmul, hpiDD_tmul, map_sub]
            change cancel_ij ((d i ⊗ₜ[C] (1 : D j)) ⊗ₜ[C] (c ⊗ₜ[A] y0)) -
                cancel_ij (((1 : D i) ⊗ₜ[C] d j) ⊗ₜ[C] (c ⊗ₜ[A] y0)) = _
            rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
            have hpi_i : piD (d ⊗ₜ[C] (c ⊗ₜ[A] y0)) i = d i ⊗ₜ[C] (c ⊗ₜ[A] y0) := rfl
            have hpi_j : piD (d ⊗ₜ[C] (c ⊗ₜ[A] y0)) j = d j ⊗ₜ[C] (c ⊗ₜ[A] y0) := rfl
            rw [hpi_i, hpi_j, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
            change (c • (d i ⊗ₜ[C] (1 : D j))) ⊗ₜ[A] y0 - (c • ((1 : D i) ⊗ₜ[C] d j)) ⊗ₜ[A] y0 =
              ((c • d i) ⊗ₜ[C] (1 : D j)) ⊗ₜ[A] y0 - ((1 : D i) ⊗ₜ[C] (c • d j)) ⊗ₜ[A] y0
            rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
          | add m₁ m₂ hm₁ hm₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
              map_add, Pi.add_apply, Pi.add_apply, map_add, map_add, map_add, map_add,
              hm₁, hm₂, add_sub_add_comm]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, map_add, Pi.add_apply,
            Pi.add_apply, map_add, map_add, map_add, map_add, hz₁, hz₂, add_sub_add_comm]
      rw [hcomp_ij yP]
      have hy_i : cancel_i i (piD yP i) = y i := by
        dsimp only [yP]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have hy_j : cancel_i j (piD yP j) = y j := by
        dsimp only [yP]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hy_i, hy_j, hy i j, sub_self]
    obtain ⟨t, ht⟩ := (hexact yP).1 hzero
    refine ⟨t, fun i ↦ ?_⟩
    rw [← hcancel_mk i t, ht]
    dsimp only [yP]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Fibre arrow with explicit `{ P with V := _ }` endpoints to keep `P.A, P.T` transparent. -/
private def sec5l2_fibreHom {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (P : SiteTriple f)
    {V₁ V₂ : (fibreSpec P.R).AffineEtale} (u : V₁ ⟶ V₂) :
    ({ P with V := V₁ } : SiteTriple f) ⟶ { P with V := V₂ } :=
  (fibreIncl P).map u

/-- For every object `P` of `𝒯_X` and precision `mN`, restricting `𝒪_{q;m,N}` to the fibre
`(fibreSpec P.R).AffineEtale` yields a sheaf for the affine étale topology. -/
private theorem sec5l2_fibre_sheaf {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (hf : Smooth f) (mN : Precisionᵒᵖ) (P : SiteTriple f) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec P.R))
      ((fibreIncl P).op ⋙ (sec5l2_presheaf hf mN ⋙ liftSU) ⋙ forget (ModuleCat.{1} SU)) := by
  let G := (fibreIncl P).op ⋙ (sec5l2_presheaf hf mN ⋙ liftSU) ⋙ forget (ModuleCat.{1} SU)
  let s := sec5l2_killExp mN.unop P
  have hs : 1 ≤ s := sec5l2_killExp_pos mN.unop P
  have hM : ∀ x ∈ bIdeal P.T ^ s,
      ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
    sec5l2_killExp_kills hf mN.unop P
  -- Helper: evaluate `G.map u.op` under `sec5l2_e` at level `s`
  have hmap_e : ∀ {V₁ V₂ : (fibreSpec P.R).AffineEtale} (u : V₁ ⟶ V₂)
      (C₂ : Type) [CommRing C₂] [Algebra P.A C₂] (π₂ : C₂ →+* V₂.left.unop)
      (hl₂ : IsEtaleLift P.T s V₂ C₂ π₂)
      (C₁ : Type) [CommRing C₁] [Algebra P.A C₁] (π₁ : C₁ →+* V₁.left.unop)
      (hl₁ : IsEtaleLift P.T s V₁ C₁ π₁)
      (lam : C₂ →+* C₁) (hl1 : lam.comp (algebraMap P.A C₂) = algebraMap P.A C₁)
      (hl2 : π₁.comp lam = u.left.unop.hom.comp π₂)
      (t : G.obj (op V₂)),
      sec5l2_e hf mN { P with V := V₁ } s C₁ π₁ hs hl₁ hM (G.map u.op t).down =
        sec5l2_tensorMap (AlgHom.id S P.A) lam hl1 LinearMap.id
          (sec5l2_e hf mN { P with V := V₂ } s C₂ π₂ hs hl₂ hM t.down) := by
    intro V₁ V₂ u C₂ _ _ π₂ hl₂ C₁ _ _ π₁ hl₁ lam hl1 hl2 t
    let e₂ := sec5l2_e hf mN { P with V := V₂ } s C₂ π₂ hs hl₂ hM
    let e₁ := sec5l2_e hf mN { P with V := V₁ } s C₁ π₁ hs hl₁ hM
    let td : sec5l2_obj mN { P with V := V₂ } := t.down
    have ht : td = e₂.symm (e₂ td) := (e₂.symm_apply_apply td).symm
    change e₁ ((sec5l2_resMap hf mN (sec5l2_fibreHom P u)).hom td) =
      sec5l2_tensorMap (AlgHom.id S P.A) lam hl1 LinearMap.id (e₂ td)
    rw [ht]
    generalize e₂ td = w
    induction w using TensorProduct.inductionOn with
    | tmul c y =>
      have h1 := sec5l2_resMap_spec hf mN (sec5l2_fibreHom P u) s s le_rfl
        C₂ π₂ C₁ π₁ hs hl₂ hs hl₁ hM hM lam hl1 hl2 c y
      rw [h1, AddEquiv.apply_symm_apply]
      change lam c ⊗ₜ[P.A] (isAdmissible_id P.T).inducedMap mN.unop.m mN.unop.N y = lam c ⊗ₜ[P.A] y
      rw [sec5l2_inducedMap_id]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  -- Helper: injectivity on a finite cover
  have hcover_inj : ∀ (V : (fibreSpec P.R).AffineEtale) (ι : Type) [Fintype ι] [DecidableEq ι]
      (W : ι → (fibreSpec P.R).AffineEtale) (u : ∀ i, W i ⟶ V)
      (_ : ∀ p : PrimeSpectrum V.left.unop,
        ∃ (i : ι) (q : PrimeSpectrum (W i).left.unop),
          PrimeSpectrum.comap (u i).left.unop.hom q = p)
      (t₁ t₂ : G.obj (op V)),
      (∀ i, G.map (u i).op t₁ = G.map (u i).op t₂) → t₁ = t₂ := by
    intro V ι _ _ W u hcov t₁ t₂ ht
    obtain ⟨C, instC, πC, hlC⟩ := exists_etaleLift P.T hs V
    have hD : ∀ i, ∃ (Di : CommRingCat.{0}) (_ : Algebra P.A Di) (πi : Di →+* (W i).left.unop),
        IsEtaleLift P.T s (W i) Di πi := fun i ↦ exists_etaleLift P.T hs (W i)
    choose D instD πD hlD using hD
    have hlam : ∀ i, ∃ lam : C →+* D i,
        lam.comp (algebraMap P.A C) = algebraMap P.A (D i) ∧
        (πD i).comp lam = (u i).left.unop.hom.comp πC := fun i ↦
      sec5l_c_exists_lam (sec5l2_fibreHom P (u i)) s s le_rfl C πC (D i) (πD i) hlC (hlD i)
    choose lam hlam1 hlam2 using hlam
    have hinj := (sec5l2_finite_cover_exact P.T hs (M := structureModule P.T mN.unop.m mN.unop.N)
      V C πC hlC ι W u hcov (fun i ↦ D i) πD hlD lam hlam1 hlam2).1
    apply ULift.ext
    apply (sec5l2_e hf mN { P with V := V } s C πC hs hlC hM).injective
    apply hinj
    intro i
    rw [← hmap_e (u i) C πC hlC (D i) (πD i) (hlD i) (lam i) (hlam1 i) (hlam2 i) t₁,
      ← hmap_e (u i) C πC hlC (D i) (πD i) (hlD i) (lam i) (hlam1 i) (hlam2 i) t₂, ht i]
  intro V Sv hSv x hx
  obtain ⟨ι, _, _, W, u, hu, hcov⟩ := sec5l2_finite_subcover V Sv hSv
  obtain ⟨C, instC, πC, hlC⟩ := exists_etaleLift P.T hs V
  have hD : ∀ i, ∃ (Di : CommRingCat.{0}) (_ : Algebra P.A Di) (πi : Di →+* (W i).left.unop),
      IsEtaleLift P.T s (W i) Di πi := fun i ↦ exists_etaleLift P.T hs (W i)
  choose D instD πD hlD using hD
  have hlam : ∀ i, ∃ lam : C →+* D i,
      lam.comp (algebraMap P.A C) = algebraMap P.A (D i) ∧
      (πD i).comp lam = (u i).left.unop.hom.comp πC := fun i ↦
    sec5l_c_exists_lam (sec5l2_fibreHom P (u i)) s s le_rfl C πC (D i) (πD i) hlC (hlD i)
  choose lam hlam1 hlam2 using hlam
  let y : ∀ i, D i ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N := fun i ↦
    sec5l2_e hf mN { P with V := W i } s (D i) (πD i) hs (hlD i) hM (x (u i) (hu i)).down
  have hcompat : ∀ i j,
      letI : Algebra C (D i) := (lam i).toAlgebra
      letI : Algebra C (D j) := (lam j).toAlgebra
      sec5l2_tensorMap (AlgHom.id S P.A)
          (Algebra.TensorProduct.includeLeftRingHom : D i →+* (D i ⊗[C] D j)) rfl LinearMap.id
          (y i) =
        sec5l2_tensorMap (AlgHom.id S P.A)
          (Algebra.TensorProduct.includeRight.toRingHom : D j →+* (D i ⊗[C] D j))
          (by
            ext a
            have h1 : algebraMap P.A (D i) a = lam i (algebraMap P.A C a) :=
              (congrArg (fun F ↦ F a) (hlam1 i)).symm
            have h2 : algebraMap P.A (D j) a = lam j (algebraMap P.A C a) :=
              (congrArg (fun F ↦ F a) (hlam1 j)).symm
            change (1 : D i) ⊗ₜ[C] algebraMap P.A (D j) a = algebraMap P.A (D i) a ⊗ₜ[C] (1 : D j)
            rw [h1, h2, ← mul_one (lam i (algebraMap P.A C a)), ← mul_one (lam j (algebraMap P.A C a))]
            change (1 : D i) ⊗ₜ[C] (algebraMap P.A C a • (1 : D j)) =
              (algebraMap P.A C a • (1 : D i)) ⊗ₜ[C] (1 : D j)
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
          LinearMap.id (y j) := by
    intro i j
    let algCDi : Algebra C (D i) := (lam i).toAlgebra
    let algCDj : Algebra C (D j) := (lam j).toAlgebra
    obtain ⟨Wij, p₁, p₂, _, πij, hp_eq, _, _, hlij, hπ1, hπ2⟩ :=
      sec5l2_etaleLift_tensor P.T hs (u i) (u j) C πC (D i) (πD i) (D j) (πD j)
        hlC (hlD i) (hlD j) (lam i) (hlam1 i) (hlam2 i) (lam j) (hlam1 j) (hlam2 j)
    have h1 := hmap_e p₁ (D i) (πD i) (hlD i) (D i ⊗[C] D j) πij hlij
      Algebra.TensorProduct.includeLeftRingHom rfl hπ1 (x (u i) (hu i))
    have h2 := hmap_e p₂ (D j) (πD j) (hlD j) (D i ⊗[C] D j) πij hlij
      Algebra.TensorProduct.includeRight.toRingHom
      (by
        ext a
        have ha1 : algebraMap P.A (D i) a = lam i (algebraMap P.A C a) :=
          (congrArg (fun F ↦ F a) (hlam1 i)).symm
        have ha2 : algebraMap P.A (D j) a = lam j (algebraMap P.A C a) :=
          (congrArg (fun F ↦ F a) (hlam1 j)).symm
        change (1 : D i) ⊗ₜ[C] algebraMap P.A (D j) a = algebraMap P.A (D i) a ⊗ₜ[C] (1 : D j)
        rw [ha1, ha2, ← mul_one (lam i (algebraMap P.A C a)), ← mul_one (lam j (algebraMap P.A C a))]
        change (1 : D i) ⊗ₜ[C] (algebraMap P.A C a • (1 : D j)) =
          (algebraMap P.A C a • (1 : D i)) ⊗ₜ[C] (1 : D j)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
      hπ2 (x (u j) (hu j))
    rw [← h1, ← h2]
    congr 2
    exact hx p₁ p₂ (hu i) (hu j) hp_eq
  obtain ⟨t₀, ht₀⟩ := (sec5l2_finite_cover_exact P.T hs
    (M := structureModule P.T mN.unop.m mN.unop.N)
    V C πC hlC ι W u hcov (fun i ↦ D i) πD hlD lam hlam1 hlam2).2 y hcompat
  let t : G.obj (op V) := ULift.up ((sec5l2_e hf mN { P with V := V } s C πC hs hlC hM).symm t₀)
  have ht_sub : ∀ i : ι, G.map (u i).op t = x (u i) (hu i) := by
    intro i
    apply ULift.ext
    apply (sec5l2_e hf mN { P with V := W i } s (D i) (πD i) hs (hlD i) hM).injective
    rw [hmap_e (u i) C πC hlC (D i) (πD i) (hlD i) (lam i) (hlam1 i) (hlam2 i) t]
    change sec5l2_tensorMap (AlgHom.id S P.A) (lam i) (hlam1 i) LinearMap.id
      ((sec5l2_e hf mN { P with V := V } s C πC hs hlC hM)
        ((sec5l2_e hf mN { P with V := V } s C πC hs hlC hM).symm t₀)) = y i
    rw [AddEquiv.apply_symm_apply]
    exact ht₀ i
  refine ⟨t, fun W' v hv ↦ ?_, fun t' ht' ↦ hcover_inj V ι W u hcov t' t
    (fun i ↦ (ht' (u i) (hu i)).trans (ht_sub i).symm)⟩
  -- Pull back the finite cover `{u i}` along `v : W' ⟶ V` to verify `G.map v.op t = x v hv`
  obtain ⟨C', instC', πC', hlC'⟩ := exists_etaleLift P.T hs W'
  obtain ⟨lamv, hlamv1, hlamv2⟩ :=
    sec5l_c_exists_lam (sec5l2_fibreHom P v) s s le_rfl C πC C' πC' hlC hlC'
  have hpb : ∀ i : ι, ∃ (W'i : (fibreSpec P.R).AffineEtale) (q₁ : W'i ⟶ W') (q₂ : W'i ⟶ W i),
      q₁ ≫ v = q₂ ≫ u i ∧
      ∀ (p' : PrimeSpectrum W'.left.unop) (q : PrimeSpectrum (W i).left.unop),
        PrimeSpectrum.comap v.left.unop.hom p' = PrimeSpectrum.comap (u i).left.unop.hom q →
        ∃ r : PrimeSpectrum W'i.left.unop, PrimeSpectrum.comap q₁.left.unop.hom r = p' := by
    intro i
    let alg0v : Algebra V.left.unop W'.left.unop := v.left.unop.hom.toAlgebra
    let alg0i : Algebra V.left.unop (W i).left.unop := (u i).left.unop.hom.toAlgebra
    obtain ⟨W'i, q₁, q₂, eW, _, hq_eq, he1, _, _, _, _⟩ :=
      sec5l2_etaleLift_tensor P.T hs v (u i) C πC C' πC' (D i) (πD i)
        hlC hlC' (hlD i) lamv hlamv1 hlamv2 (lam i) (hlam1 i) (hlam2 i)
    refine ⟨W'i, q₁, q₂, hq_eq, fun p' q hpq ↦ ?_⟩
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := Spec.map (CommRingCat.ofHom (algebraMap V.left.unop W'.left.unop)))
      (g := Spec.map (CommRingCat.ofHom (algebraMap V.left.unop (W i).left.unop))) p' q hpq
    let eIso := pullbackSpecIso V.left.unop W'.left.unop (W i).left.unop
    let r0 : PrimeSpectrum (W'.left.unop ⊗[V.left.unop] (W i).left.unop) := eIso.hom.base z
    refine ⟨PrimeSpectrum.comap eW.toRingHom r0, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, he1]
    have hfac := congrArg (fun m ↦ m.base z)
      (pullbackSpecIso_hom_fst V.left.unop W'.left.unop (W i).left.unop)
    exact hfac.trans hz1
  choose W'i q₁ q₂ hq_eq hq_cov using hpb
  apply hcover_inj W' ι W'i q₁ (fun p' ↦ by
    obtain ⟨i, q, hq⟩ := hcov (PrimeSpectrum.comap v.left.unop.hom p')
    obtain ⟨r, hr⟩ := hq_cov i p' q hq.symm
    exact ⟨i, r, hr⟩)
  intro i
  have h1 : G.map (q₁ i).op (G.map v.op t) = G.map (q₁ i ≫ v).op t := by
    change (G.map v.op ≫ G.map (q₁ i).op) t = G.map (v.op ≫ (q₁ i).op) t
    rw [← G.map_comp]
  have h2 : G.map (q₂ i).op (G.map (u i).op t) = G.map (q₂ i ≫ u i).op t := by
    change (G.map (u i).op ≫ G.map (q₂ i).op) t = G.map ((u i).op ≫ (q₂ i).op) t
    rw [← G.map_comp]
  rw [h1, hq_eq i, ← h2, ht_sub i]
  exact (hx (q₁ i) (q₂ i) hv (hu i) (hq_eq i)).symm

/-- Every `𝒪_{q;m,N}` (lifted to `ModuleCat.{1} SU`) is a sheaf on `(𝒯_X, siteTopology f)`. -/
private theorem sec5l2_isSheaf {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (hf : Smooth f) (mN : Precisionᵒᵖ) :
    Presheaf.IsSheaf (siteTopology f) ((sec5l2_system hf).obj mN ⋙ liftSU) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (siteTopology f) _ (forget (ModuleCat.{1} SU)),
    isSheaf_iff_isSheaf_of_type]
  let G := ((sec5l2_system hf).obj mN ⋙ liftSU) ⋙ forget (ModuleCat.{1} SU)
  have hA : ∀ Q : SiteTriple f, Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec Q.R))
      ((fibreIncl Q).op ⋙ G) := fun Q ↦ sec5l2_fibre_sheaf hf mN Q
  intro Q R hR
  obtain ⟨Sv, hSv, hle⟩ := (siteTopology_mem_iff hf Q R).1 hR
  refine Presieve.isSheafFor_subsieve_aux _
    (show (show Sieve Q from Sv.functorPushforward (fibreIncl Q)).arrows ≤ R.arrows from hle) ?_ ?_
  · intro x hx
    let xv : Presieve.FamilyOfElements ((fibreIncl Q).op ⋙ G) Sv.arrows :=
      fun W u hu ↦ x ((fibreIncl Q).map u) (Sieve.image_mem_functorPushforward _ _ hu)
    have hxv : xv.Compatible := by
      intro W₁ W₂ Z g₁ g₂ u₁ u₂ h₁ h₂ e
      exact hx ((fibreIncl Q).map g₁) ((fibreIncl Q).map g₂) _ _
        (((fibreIncl Q).map_comp g₁ u₁).symm.trans
          ((congrArg (fun q ↦ (fibreIncl Q).map q) e).trans ((fibreIncl Q).map_comp g₂ u₂)))
    obtain ⟨t, ht, huniq⟩ := hA Q _ hSv xv hxv
    refine ⟨t, ?_, ?_⟩
    · intro Y g hg
      obtain ⟨W, u, k, hu, rfl⟩ := hg
      have h1 := (Presieve.compatible_iff_sieveCompatible x).1 hx ((fibreIncl Q).map u) k
        (Sieve.image_mem_functorPushforward _ _ hu)
      refine Eq.trans ?_ h1.symm
      refine Eq.trans ?_ (congrArg (fun y ↦ G.map k.op y) (ht u hu))
      exact (congrArg (fun m ↦ (ConcreteCategory.hom m) t)
        (G.map_comp ((fibreIncl Q).map u).op k.op)).trans (CategoryTheory.comp_apply _ _ _)
    · intro t' ht'
      exact huniq t' fun W u hu ↦ ht' ((fibreIncl Q).map u) _
  · intro Q' a _ x s₁ s₂ h₁ h₂
    have hmem : Sv.functorPushforward (fibreIncl Q) ∈ siteTopology f Q :=
      (siteTopology_mem_iff hf Q _).2 ⟨Sv, hSv, le_rfl⟩
    have hpb : (Sv.functorPushforward (fibreIncl Q)).pullback a ∈ siteTopology f Q' :=
      GrothendieckTopology.pullback_stable _ a hmem
    obtain ⟨Sv', hSv', hle'⟩ := (siteTopology_mem_iff hf Q' _).1 hpb
    exact (hA Q' _ hSv').isSeparatedFor
      (fun W u hu ↦ x ((fibreIncl Q').map u) (hle' _ (Sieve.image_mem_functorPushforward _ _ hu)))
      s₁ s₂
      (fun W u hu ↦ h₁ ((fibreIncl Q').map u) (hle' _ (Sieve.image_mem_functorPushforward _ _ hu)))
      (fun W u hu ↦ h₂ ((fibreIncl Q').map u) (hle' _ (Sieve.image_mem_functorPushforward _ _ hu)))

end Sec5l2Sheaf

/-! ### Lemma 5.7.6: the structure sheaves at finite precision -/

section StructureSheaves

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.7.5 and Lemma A.5.7.6, p. 546, display (A.5.7.5), ADI TeX lines 4589–4617. The
characterization of the structure sheaves `𝒪_{q;m,N}` on `𝒯_X`, as a system over the precisions
`(m, N)` (with `(m, N) ≤ (m', N')` componentwise) of presheaves of `S`-modules:
* every `𝒪_{q;m,N}` is a sheaf on `𝒯_X` (after lifting to the universe of `𝒯_X`);
* a killing exponent exists: for every precision and object there is `s ≥ 1` with
  `𝔟_T^s M_{T;m,N} = 0` (Definition 5.7.5 chooses such an `s`);
* value (5.7.5): for every `(U, T, V)`, every `s ≥ 1` with `𝔟_T^s M_{T;m,N} = 0` and every étale
  lift `C_s` of `V = Spec C` across `Spec(A/𝔟_T^s)`, an identification
  `𝒪_{q;m,N}(U, T, V) ≅ C_s ⊗_A M_{T;m,N} = Γ(V_s(T), M̃_{T;m,N}|_{V_s(T)})`, `S`-linear (for any
such
  `s`: independence of the thickening);
* restriction along an arrow `(U', T', V') → (U, T, V)` is `λ ⊗ ρ_{m,N}` on pure tensors, for every
  pair of thickening exponents `s' ≤ s` and every lift `λ : C_s → C'_{s'}` of `C → C'` over `A → A'`
  (`ρ_{m,N}` the map of Lemma 5.2.3). Applied to the identity arrow this ties the identifications
  for different `s` together (independence of the thickening: changing `s` is the canonical map
  `C_s ⊗ M → C_{s'} ⊗ M`, so the identifications cannot be twisted by `s`-dependent signs);
* the transition maps of the system are `1 ⊗ (M_{T;m',N'} → M_{T;m,N})` on pure tensors. -/
@[expose] def IsStructureSystem (O : Precisionᵒᵖ ⥤ ((SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S)) : Prop :=
  (∀ mN, Presheaf.IsSheaf (siteTopology f) (O.obj mN ⋙ liftSU)) ∧
  (∀ (p : Precision) (P : SiteTriple f), ∃ s : ℕ, 1 ≤ s ∧
    ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T p.m p.N, x • y = 0) ∧
  ∃ e : ∀ (mN : Precisionᵒᵖ) (P : SiteTriple f) (s : ℕ) (Cs : Type) [CommRing Cs] [Algebra P.A Cs]
      (π : Cs →+* P.V.left.unop), 1 ≤ s → IsEtaleLift P.T s P.V Cs π →
      (∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0) →
      ((O.obj mN).obj (op P) ≃+ Cs ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N),
    (∀ (mN : Precisionᵒᵖ) (P : SiteTriple f) (s : ℕ) (Cs : Type) [CommRing Cs] [Algebra P.A Cs]
      (π : Cs →+* P.V.left.unop) hs hl hM (c : S) (x : (O.obj mN).obj (op P)),
      e mN P s Cs π hs hl hM (c • x) = algebraMap S P.A c • e mN P s Cs π hs hl hM x) ∧
    (∀ (mN : Precisionᵒᵖ) {P' P : SiteTriple f} (g : P' ⟶ P) (s s' : ℕ) (_hle : s' ≤ s)
      (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
      (Cs' : Type) [CommRing Cs'] [Algebra P'.A Cs'] (π' : Cs' →+* P'.V.left.unop)
      (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π) (hs' : 1 ≤ s')
      (hl' : IsEtaleLift P'.T s' P'.V Cs' π') hM hM' (lam : Cs →+* Cs'),
      lam.comp (algebraMap P.A Cs) = (algebraMap P'.A Cs').comp g.ρ.toRingHom →
      π'.comp lam = g.k.unop.hom.comp π →
      ∀ (c : Cs) (y : structureModule P.T mN.unop.m mN.unop.N),
        e mN P' s' Cs' π' hs' hl' hM' (((O.obj mN).map g.op).hom
            ((e mN P s Cs π hs hl hM).symm (c ⊗ₜ y))) =
          lam c ⊗ₜ g.adm.inducedMap mN.unop.m mN.unop.N y) ∧
    (∀ {mN mN' : Precisionᵒᵖ} (u : mN' ⟶ mN) (P : SiteTriple f) (s : ℕ)
      (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
      (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π) hM hM'
      (c : Cs) (y : structureModule P.T mN'.unop.m mN'.unop.N),
        e mN P s Cs π hs hl hM (((O.map u).app (op P)).hom
            ((e mN' P s Cs π hs hl hM').symm (c ⊗ₜ y))) =
          c ⊗ₜ transition P.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2 y)

/-- Paper: Complete Lemma A.5.7.6, p. 546, `lem:i46-independent-thickening`, ADI TeX lines 4599–4617. For `X`
smooth over `S`, formula (5.7.5) is independent of every sufficiently large `s` and defines sheaves
on the presentation site: a system of structure sheaves with the characterizing properties of
`IsStructureSystem` exists. (Smoothness gives the flatness of the charts used for the killing
exponent, Lemma 5.7.4.) -/
theorem exists_structureSystem (_hf : Smooth f) : ∃ O, IsStructureSystem f O := by
  exact ⟨sec5l2_system _hf, sec5l2_isSheaf _hf,
    fun p P ↦ ⟨sec5l2_killExp p P, sec5l2_killExp_pos p P, sec5l2_killExp_kills _hf p P⟩,
    sec5l2_e _hf, sec5l2_e_smul _hf, sec5l2_resMap_spec _hf, sec5l2_transMap_spec _hf⟩

/-- Paper: Complete Lemma A.5.7.6, p. 546. Any two systems with the characterizing properties are isomorphic.
(Uniqueness relative to the identifications is not asserted, since the identifications `e` of
`IsStructureSystem` are existentially quantified.) -/
theorem structureSystem_unique (_hf : Smooth f)
    (O O' : Precisionᵒᵖ ⥤ ((SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S))
    (hO : IsStructureSystem f O) (hO' : IsStructureSystem f O') : Nonempty (O ≅ O') := by
  obtain ⟨-, hkill, e, hS, hres, htr⟩ := hO
  obtain ⟨-, -, e', hS', hres', htr'⟩ := hO'
  -- restriction along an arrow, with exponents `s' ≤ s`
  have key : ∀ (mN : Precisionᵒᵖ) {P' P : SiteTriple f} (g : P' ⟶ P) (s s' : ℕ) (_ : s' ≤ s)
      (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
      (Cs' : Type) [CommRing Cs'] [Algebra P'.A Cs'] (π' : Cs' →+* P'.V.left.unop)
      (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π) (hs' : 1 ≤ s')
      (hl' : IsEtaleLift P'.T s' P'.V Cs' π')
      (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
      (hM' : ∀ x ∈ bIdeal P'.T ^ s', ∀ y : structureModule P'.T mN.unop.m mN.unop.N, x • y = 0)
      (x : (O.obj mN).obj (op P)),
      (e' mN P' s' Cs' π' hs' hl' hM').symm
          (e mN P' s' Cs' π' hs' hl' hM' (((O.obj mN).map g.op).hom x)) =
        ((O'.obj mN).map g.op).hom
          ((e' mN P s Cs π hs hl hM).symm (e mN P s Cs π hs hl hM x)) := by
    intro mN P' P g s s' hle Cs _ _ π Cs' _ _ π' hs hl hs' hl' hM hM' x
    obtain ⟨lam, hlam1, hlam2⟩ := sec5l_c_exists_lam g s s' hle Cs π Cs' π' hl hl'
    have aux : ∀ t : Cs ⊗[P.A] structureModule P.T mN.unop.m mN.unop.N,
        e mN P' s' Cs' π' hs' hl' hM'
            (((O.obj mN).map g.op).hom ((e mN P s Cs π hs hl hM).symm t)) =
          e' mN P' s' Cs' π' hs' hl' hM'
            (((O'.obj mN).map g.op).hom ((e' mN P s Cs π hs hl hM).symm t)) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul c y =>
        rw [hres mN g s s' hle Cs π Cs' π' hs hl hs' hl' hM hM' lam hlam1 hlam2 c y,
          hres' mN g s s' hle Cs π Cs' π' hs hl hs' hl' hM hM' lam hlam1 hlam2 c y]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h1 := aux (e mN P s Cs π hs hl hM x)
    rw [AddEquiv.symm_apply_apply] at h1
    rw [h1, AddEquiv.symm_apply_apply]
  -- transition in the precision, with one exponent for both modules
  have keyT : ∀ {mN mN' : Precisionᵒᵖ} (u : mN' ⟶ mN) (P : SiteTriple f) (s : ℕ)
      (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
      (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π)
      (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
      (hM' : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN'.unop.m mN'.unop.N, x • y = 0)
      (x : (O.obj mN').obj (op P)),
      (e' mN P s Cs π hs hl hM).symm
          (e mN P s Cs π hs hl hM (((O.map u).app (op P)).hom x)) =
        ((O'.map u).app (op P)).hom
          ((e' mN' P s Cs π hs hl hM').symm (e mN' P s Cs π hs hl hM' x)) := by
    intro mN mN' u P s Cs _ _ π hs hl hM hM' x
    have aux : ∀ t : Cs ⊗[P.A] structureModule P.T mN'.unop.m mN'.unop.N,
        e mN P s Cs π hs hl hM
            (((O.map u).app (op P)).hom ((e mN' P s Cs π hs hl hM').symm t)) =
          e' mN P s Cs π hs hl hM
            (((O'.map u).app (op P)).hom ((e' mN' P s Cs π hs hl hM').symm t)) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul c y =>
        rw [htr u P s Cs π hs hl hM hM' c y, htr' u P s Cs π hs hl hM hM' c y]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h1 := aux (e mN' P s Cs π hs hl hM' x)
    rw [AddEquiv.symm_apply_apply] at h1
    rw [h1, AddEquiv.symm_apply_apply]
  -- independence of the thickening data (comparable exponents)
  have indep : ∀ (mN : Precisionᵒᵖ) (P : SiteTriple f) (s s' : ℕ) (_ : s' ≤ s)
      (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
      (Cs' : Type) [CommRing Cs'] [Algebra P.A Cs'] (π' : Cs' →+* P.V.left.unop)
      (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π) (hs' : 1 ≤ s')
      (hl' : IsEtaleLift P.T s' P.V Cs' π')
      (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
      (hM' : ∀ x ∈ bIdeal P.T ^ s', ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
      (x : (O.obj mN).obj (op P)),
      (e' mN P s' Cs' π' hs' hl' hM').symm (e mN P s' Cs' π' hs' hl' hM' x) =
        (e' mN P s Cs π hs hl hM).symm (e mN P s Cs π hs hl hM x) := by
    intro mN P s s' hle Cs _ _ π Cs' _ _ π' hs hl hs' hl' hM hM' x
    have h1 := key mN (𝟙 P) s s' hle Cs π Cs' π' hs hl hs' hl' hM hM' x
    rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h1
    exact h1
  -- the comparison at each object, characterized through every choice of data
  have hΘ : ∀ (mN : Precisionᵒᵖ) (P : SiteTriple f),
      ∃ θ : (O.obj mN).obj (op P) ≃ₗ[S] (O'.obj mN).obj (op P),
        ∀ (s : ℕ) (Cs : Type) [CommRing Cs] [Algebra P.A Cs] (π : Cs →+* P.V.left.unop)
          (hs : 1 ≤ s) (hl : IsEtaleLift P.T s P.V Cs π)
          (hM : ∀ x ∈ bIdeal P.T ^ s, ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0)
          (x : (O.obj mN).obj (op P)),
          θ x = (e' mN P s Cs π hs hl hM).symm (e mN P s Cs π hs hl hM x) := by
    intro mN P
    obtain ⟨s0, hs0, hM0⟩ := hkill mN.unop P
    obtain ⟨C0, inst0, π0, hl0⟩ := exists_etaleLift P.T hs0 P.V
    refine ⟨AddEquiv.toLinearEquiv ((e mN P s0 C0 π0 hs0 hl0 hM0).trans
      (e' mN P s0 C0 π0 hs0 hl0 hM0).symm) ?_, ?_⟩
    · intro c x
      apply (e' mN P s0 C0 π0 hs0 hl0 hM0).injective
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, hS',
        AddEquiv.apply_symm_apply, hS]
    · intro s Cs _ _ π hs hl hM x
      have hs3 : 1 ≤ max s0 s := le_max_of_le_left hs0
      obtain ⟨C3, inst3, π3, hl3⟩ := exists_etaleLift P.T hs3 P.V
      have hM3 : ∀ x ∈ bIdeal P.T ^ (max s0 s),
          ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
        fun x hx y ↦ hM0 x (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
      have h1 := indep mN P (max s0 s) s0 (le_max_left _ _) C3 π3 C0 π0 hs3 hl3 hs0 hl0 hM3 hM0 x
      have h2 := indep mN P (max s0 s) s (le_max_right _ _) C3 π3 Cs π hs3 hl3 hs hl hM3 hM x
      exact h1.trans h2.symm
  choose Θ hΘ using hΘ
  have natP : ∀ (mN : Precisionᵒᵖ) {P' P : SiteTriple f} (g : P' ⟶ P)
      (x : (O.obj mN).obj (op P)),
      Θ mN P' (((O.obj mN).map g.op).hom x) = ((O'.obj mN).map g.op).hom (Θ mN P x) := by
    intro mN P' P g x
    obtain ⟨s', hs', hM'⟩ := hkill mN.unop P'
    obtain ⟨C', inst', π', hl'⟩ := exists_etaleLift P'.T hs' P'.V
    obtain ⟨s0, hs0, hM0⟩ := hkill mN.unop P
    have hs3 : 1 ≤ max s0 s' := le_max_of_le_left hs0
    obtain ⟨C, inst, π, hl⟩ := exists_etaleLift P.T hs3 P.V
    have hM : ∀ x ∈ bIdeal P.T ^ (max s0 s'),
        ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
      fun x hx y ↦ hM0 x (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
    refine (hΘ mN P' s' C' π' hs' hl' hM' _).trans ?_
    refine Eq.trans ?_ (congrArg _ (hΘ mN P (max s0 s') C π hs3 hl hM x).symm)
    exact key mN g (max s0 s') s' (le_max_right _ _) C π C' π' hs3 hl hs' hl' hM hM' x
  have natM : ∀ {mN mN' : Precisionᵒᵖ} (u : mN' ⟶ mN) (P : SiteTriple f)
      (x : (O.obj mN').obj (op P)),
      Θ mN P (((O.map u).app (op P)).hom x) = ((O'.map u).app (op P)).hom (Θ mN' P x) := by
    intro mN mN' u P x
    obtain ⟨s1, hs1, hM1⟩ := hkill mN.unop P
    obtain ⟨s2, hs2, hM2⟩ := hkill mN'.unop P
    have hs3 : 1 ≤ max s1 s2 := le_max_of_le_left hs1
    obtain ⟨C, inst, π, hl⟩ := exists_etaleLift P.T hs3 P.V
    have hM : ∀ x ∈ bIdeal P.T ^ (max s1 s2),
        ∀ y : structureModule P.T mN.unop.m mN.unop.N, x • y = 0 :=
      fun x hx y ↦ hM1 x (Ideal.pow_le_pow_right (le_max_left _ _) hx) y
    have hM' : ∀ x ∈ bIdeal P.T ^ (max s1 s2),
        ∀ y : structureModule P.T mN'.unop.m mN'.unop.N, x • y = 0 :=
      fun x hx y ↦ hM2 x (Ideal.pow_le_pow_right (le_max_right _ _) hx) y
    refine (hΘ mN P (max s1 s2) C π hs3 hl hM _).trans ?_
    refine Eq.trans ?_ (congrArg _ (hΘ mN' P (max s1 s2) C π hs3 hl hM' x).symm)
    exact keyT u P (max s1 s2) C π hs3 hl hM hM' x
  refine ⟨NatIso.ofComponents
    (fun mN ↦ NatIso.ofComponents (fun P ↦ (Θ mN P.unop).toModuleIso) ?_) ?_⟩
  · intro P Q g
    ext x
    exact natP mN g.unop x
  · intro mN mN' u
    ext P x
    exact natM u P.unop x

/-- Paper: Complete Definition A.5.7.5 and Lemma A.5.7.6, p. 546. The structure sheaves `𝒪_{q;m,N}` on `𝒯_X`: a
chosen system with the properties of `IsStructureSystem` when one exists (for smooth `X`, by
`exists_structureSystem`), and the zero system otherwise. Paper facts about it are only claimed
under `Smooth f` (`structureSystem_spec`). -/
def structureSystem : Precisionᵒᵖ ⥤ ((SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S) :=
  haveI := Classical.propDecidable (∃ O, IsStructureSystem f O)
  if h : ∃ O, IsStructureSystem f O then h.choose
  else (Functor.const _).obj ((Functor.const _).obj (ModuleCat.of S PUnit))

/-- Paper: Complete Lemma A.5.7.6, p. 546. For `X` smooth over `S` the structure sheaves have the properties of
`IsStructureSystem`. -/
theorem structureSystem_spec (hf : Smooth f) : IsStructureSystem f (structureSystem f) := by
  have h := exists_structureSystem f hf
  unfold structureSystem
  split_ifs
  exact Exists.choose_spec _

/-- Paper: Complete Lemma A.5.7.6, p. 546 ("defines a sheaf on the presentation site"), helper. Each
`𝒪_{q;m,N}`, lifted to the universe of `𝒯_X`, is a sheaf on `𝒯_X` (for smooth `X` by
`structureSystem_spec`; otherwise the chosen system is zero). -/
theorem structureSystem_isSheaf (mN : Precisionᵒᵖ) :
    Presheaf.IsSheaf (siteTopology f) ((structureSystem f).obj mN ⋙ liftSU) := by
  by_cases hex : ∃ O, IsStructureSystem f O
  · have h1 : structureSystem f = hex.choose := by
      unfold structureSystem
      rw [dite_eq_left hex]
    rw [h1]
    exact hex.choose_spec.1 mN
  · have h1 : structureSystem f =
        (Functor.const _).obj ((Functor.const _).obj (ModuleCat.of S PUnit)) := by
      unfold structureSystem
      rw [dite_eq_right hex]
    rw [h1]
    have hT : IsTerminal (liftSU.obj (ModuleCat.of S PUnit)) := by
      haveI : Subsingleton (liftSU.obj (ModuleCat.of S PUnit)) :=
        inferInstanceAs (Subsingleton (ULift.{1} PUnit))
      exact (ModuleCat.isZero_of_subsingleton _).isTerminal
    exact Presheaf.isSheaf_of_isTerminal _ hT

/-- Paper: Complete Lemma A.5.7.6, p. 546, last assertion ("for `V = U₀` it recovers `M_{T;m,N}`"). For `X`
smooth over `S` and positive precision `(m, N)`, at the object `(U, T, U₀)` the value of
`𝒪_{q;m,N}` is `M_{T;m,N}`, `S`-linearly. -/
theorem structureSystem_self (_hf : Smooth f) (P : SiteTriple f) (m N : ℕ+) :
    let V₀ := @Scheme.AffineEtale.mk _ (CommRingCat.of (P.R ⧸ hIdeal P.R)) (𝟙 (fibreSpec P.R))
      (inferInstance : Etale (𝟙 (fibreSpec P.R)))
    Nonempty (((structureSystem f).obj (op (Precision.mk m N))).obj (op { P with V := V₀ }) ≃ₗ[S]
      structureModule P.T m N) := by
  intro V₀
  obtain ⟨-, hkill, e, hlin, -, -⟩ := structureSystem_spec f _hf
  obtain ⟨s, hs, hM⟩ := hkill (Precision.mk m N) { P with V := V₀ }
  obtain ⟨π, hπ⟩ := etaleLift_self P.T hs
  obtain ⟨g⟩ := sec5l_b_tensor (M := structureModule P.T m N) (bIdeal P.T ^ s) hM
  exact sec5l_b_package
    (e (op (Precision.mk m N)) { P with V := V₀ } s (P.A ⧸ bIdeal P.T ^ s) π hs hπ hM)
    (hlin (op (Precision.mk m N)) { P with V := V₀ } s (P.A ⧸ bIdeal P.T ^ s) π hs hπ hM) g

end StructureSheaves

/-! ### Definition 5.7.7: the structure sheaf of topological modules -/

section Completed

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.7.7, p. 546. The cofinal positive diagonal `n ↦ (n + 1, n + 1)` of the two
precisions. -/
@[expose] def diagPrecision : ℕ ⥤ Precision :=
  Monotone.functor (f := fun n ↦ Precision.mk ⟨n+1, Nat.succ_pos n⟩ ⟨n+1, Nat.succ_pos n⟩)
    Precision.diag_monotone

/-- Paper: Complete Definition A.5.7.7, p. 546. The inverse system `n ↦ 𝒪_{q;n+1,n+1}` of structure sheaves
along the cofinal diagonal. -/
@[expose] def diagTower : ℕᵒᵖ ⥤ ((SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S) :=
  (diagPrecision).op ⋙ structureSystem f

/-- Paper: Complete Definition A.5.7.7, p. 546, `def:i46-global-completed`, display (A.5.7.6), TeX lines
4618–4624. The structure
sheaf `𝒪_q = lim_{m,N} 𝒪_{q;m,N}` (limit taken objectwise along the cofinal diagonal).

Deviation: the limit is taken along the diagonal `(n + 1, n + 1)`, cofinal in the two precisions,
as in Definition 5.3.3 (`completedStructure`). -/
@[expose] def completedSheaf : (SiteTriple f)ᵒᵖ ⥤ ModuleCat.{0} S :=
  limit (diagTower f)

/-- Paper: Complete Definition A.5.7.7, p. 546 ("give its limit the inverse limit topology"). The inverse limit
topology on `𝒪_q(U, T, V)`: the coarsest topology making every projection to the discrete module
`𝒪_{q;n+1,n+1}(U, T, V)` continuous. -/
@[instance_reducible] def completedSheafTopology (P : SiteTriple f) :
    TopologicalSpace ((completedSheaf f).obj (op P)) :=
  ⨅ n : ℕ, TopologicalSpace.induced (((limit.π (diagTower f) (op n)).app (op P)).hom) ⊥

/-- Paper: Complete Definition A.5.7.7, p. 546. The inverse limit topology is the infimum of the topologies
induced from the discrete levels (characterizing lemma for downstream modules). -/
theorem completedSheafTopology_eq_iInf (P : SiteTriple f) :
    completedSheafTopology f P =
      ⨅ n : ℕ, TopologicalSpace.induced (((limit.π (diagTower f) (op n)).app (op P)).hom) ⊥ := by
  rfl

/-- Paper: Complete Definition A.5.7.7, p. 546. The limit of the structure sheaves is a sheaf on `𝒯_X` (a limit
of sheaves; see `smooth_system` for the paper statement over smooth `X`). -/
theorem completedSheaf_isSheaf : Presheaf.IsSheaf (siteTopology f) (completedSheaf f ⋙ liftSU) := by
  have h1 : PreservesLimitsOfSize.{0, 1} liftSU := liftSU_preservesLimits
  have h2 : PreservesLimitsOfSize.{0, 0} liftSU := preservesSmallestLimits_of_preservesLimits liftSU
  have h3 : PreservesLimitsOfShape ℕᵒᵖ liftSU := h2.preservesLimitsOfShape
  let W := (Functor.whiskeringRight (SiteTriple f)ᵒᵖ (ModuleCat.{0} S) (ModuleCat.{1} SU)).obj liftSU
  have hc : IsLimit (W.mapCone (limit.cone (diagTower f))) :=
    isLimitOfPreserves W (limit.isLimit (diagTower f))
  exact ObjectProperty.prop_of_isLimit (P := Presheaf.IsSheaf (siteTopology f)) hc
    (fun n ↦ structureSystem_isSheaf f _)

end Completed

/-! ### Lemma 5.7.8: the derived limit on the presentation site -/

section DerivedLimit

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Lemma A.5.7.8, p. 546. Each structure sheaf on the diagonal, lifted to the universe of
`𝒯_X`, is a sheaf. -/
theorem diagTower_isSheaf (n : ℕᵒᵖ) :
    Presheaf.IsSheaf (siteTopology f) ((diagTower f).obj n ⋙ liftSU) :=
  structureSystem_isSheaf f _

/-- Paper: Complete Lemma A.5.7.8, p. 546. The tower `n ↦ 𝒪_{q;n+1,n+1}` of abelian sheaves (of `SU`-modules)
on `𝒯_X`. -/
@[expose] def diagTowerSheaf : ℕᵒᵖ ⥤ Sheaf (siteTopology f) (ModuleCat.{1} SU) where
  obj n := ⟨(diagTower f).obj n ⋙ liftSU, diagTower_isSheaf f n⟩
  map u := ObjectProperty.homMk (Functor.whiskerRight ((diagTower f).map u) liftSU)
  map_id n := by
    apply Sheaf.hom_ext
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp u v := by
    apply Sheaf.hom_ext
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- Paper: Complete Lemma A.5.7.8, p. 546. `𝒪_q` as an abelian sheaf (of `SU`-modules) on `𝒯_X`. -/
@[expose] def completedSheafLifted : Sheaf (siteTopology f) (ModuleCat.{1} SU) :=
  ⟨completedSheaf f ⋙ liftSU, completedSheaf_isSheaf f⟩

/-- Paper: Complete Lemma A.5.7.8, p. 546. The limit cone `𝒪_q → 𝒪_{q;n+1,n+1}` of abelian sheaves. -/
@[expose] def completedCone :
    (Functor.const ℕᵒᵖ).obj (completedSheafLifted f) ⟶ diagTowerSheaf f where
  app n := ObjectProperty.homMk (Functor.whiskerRight (limit.π (diagTower f) n) liftSU)
  naturality n n' u := by
    apply Sheaf.hom_ext
    change Functor.whiskerRight (limit.π (diagTower f) n') liftSU =
      Functor.whiskerRight (limit.π (diagTower f) n) liftSU ≫
        Functor.whiskerRight ((diagTower f).map u) liftSU
    rw [← Functor.whiskerRight_comp, limit.w]

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone) in
/-- Paper: Complete Lemma A.5.7.8, p. 546, `lem:i46-global-limit`, first assertion, ADI TeX lines 4627–4630. For
`X` smooth over `S`, the ordinary limit in (5.7.6) is the derived inverse limit in abelian sheaves:
placed in degree zero,
the limit cone `𝒪_q → (𝒪_{q;n+1,n+1})_n` is a homotopy limit cone in the complexes of sheaves on
`𝒯_X` with the quasi-isomorphisms. -/
theorem completedCone_isHomotopyLimit (_hf : Smooth f) :
    let Z := HomologicalComplex.single (Sheaf (siteTopology f) (ModuleCat.{1} SU))
      (ComplexShape.up ℤ) 0
    IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((Functor.constComp ℕᵒᵖ (completedSheafLifted f) Z).inv ≫
        Functor.whiskerRight (completedCone f) Z) := by
  sorry

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone) in
/-- Paper: Complete Lemma A.5.7.8, p. 546, display (ADI 5.7.7), ADI TeX lines 4630–4635. For `X` smooth over `S`,
derived direct image commutes
with the derived limit: `Rπ_{X,*}𝒪_q ≃ R lim_{m,N} Rπ_{X,*}𝒪_{q;m,N}`. Derived direct images are
computed on K-injective representatives: there are K-injective resolutions `𝒪_{q;n+1,n+1} → Iₙ`
(natural in `n`) and `𝒪_q → I_∞` and a compatible cone `I_∞ → (Iₙ)ₙ`, such that applying
`π_{X,*}` termwise yields a homotopy limit cone on `(X₀)_ét`. -/
theorem derivedLimit_projDirect (_hf : Smooth f) :
    let Z := HomologicalComplex.single (Sheaf (siteTopology f) (ModuleCat.{1} SU))
      (ComplexShape.up ℤ) 0
    letI := projDirect_additive (f := f)
    let Pd := (projDirect f).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ (I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (siteTopology f) (ModuleCat.{1} SU)) ℤ)
      (r : diagTowerSheaf f ⋙ Z ⟶ I)
      (Iinf : CochainComplex (Sheaf (siteTopology f) (ModuleCat.{1} SU)) ℤ)
      (rinf : Z.obj (completedSheafLifted f) ⟶ Iinf) (c : (Functor.const ℕᵒᵖ).obj Iinf ⟶ I),
      (∀ n, QuasiIso (r.app n) ∧ (I.obj n).IsKInjective) ∧ QuasiIso rinf ∧ Iinf.IsKInjective ∧
      (∀ n, rinf ≫ c.app n = Z.map ((completedCone f).app n) ≫ r.app n) ∧
      IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        ((Functor.constComp ℕᵒᵖ Iinf Pd).inv ≫ Functor.whiskerRight c Pd) := by
  sorry

end DerivedLimit

/-! ### Smooth schemes: summary and joint witness -/

section SmoothSummary

/-- Paper: Complete Lemma A.5.7.6 and Definition A.5.7.7, p. 546, for `X` smooth over `S` (the standing
hypothesis of §5.7, TeX 4509–4512). The structure sheaves `𝒪_{q;m,N}` have the characterizing
properties of `IsStructureSystem`, and their limit `𝒪_q` is a sheaf on `𝒯_X`. -/
theorem smooth_system {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (_hf : Smooth f) :
    IsStructureSystem f (structureSystem f) ∧
      Presheaf.IsSheaf (siteTopology f) (completedSheaf f ⋙ liftSU) := by
  exact ⟨structureSystem_spec f _hf, completedSheaf_isSheaf f⟩

/-- Paper: Complete Proposition A.5.6.2 and §A.5.7, p. 544 (joint non-vacuity). For the affine line
`X = Spec S[x]` (smooth over `S`) with the identity chart, a presentation `T` of `S[x]` with empty
chosen list and identity augmentation (so `R = A` is `S`-flat), and `V = U₀`: the structure module
at precision `(1, 1)` is nonzero; `A/𝔟_T²` is an étale lift of `V` with `s = 2`; the object
`P = (X, T, U₀)` of `𝒯_X` has an endomorphism; the structure system has the properties of
`IsStructureSystem`; a model of `𝒦_X` has nonzero sections on the projection of `P`; the value of
`𝒪_{q;1,1}` at `P` is nonzero; and the inverse limit topology on `𝒪_q(P)` is not discrete. -/
theorem line_joint :
    let R := CommAlgCat.of S P[1]
    let f := Spec.map (CommRingCat.ofHom (algebraMap S R))
    let V := @Scheme.AffineEtale.mk _ (CommRingCat.of (R ⧸ hIdeal R)) (𝟙 (fibreSpec R))
      (inferInstance : Etale (𝟙 (fibreSpec R)))
    ∃ (T : SitePresentation R R) (M : GlobalModel f),
      Smooth f ∧ Module.Flat S R ∧ T.arity = 0 ∧ T.ε = AlgHom.id S R ∧
      Nontrivial (structureModule T 1 1) ∧
      ∃ (h₁ : 𝟙 (Spec (CommRingCat.of R)) ≫ f = f)
        (π : (R ⧸ bIdeal T ^ 2) →+* V.left.unop),
        IsEtaleLift T 2 V (R ⧸ bIdeal T ^ 2) π ∧
        let P : SiteTriple f := ⟨R, 𝟙 _, inferInstance, h₁, R, T, V⟩
        let O := structureSystem f
        IsStructureSystem f O ∧ Nonempty (P ⟶ P) ∧
          ¬ IsZero (EtaleSite.sections M.I P.projObj) ∧
          Nontrivial ((O.obj (op (Precision.mk 1 1))).obj (op P)) ∧
          letI := completedSheafTopology f P
          ¬ DiscreteTopology ((completedSheaf f).obj (op P)) := by
  sorry

end SmoothSummary

end Masullo.ADI.Globalization
