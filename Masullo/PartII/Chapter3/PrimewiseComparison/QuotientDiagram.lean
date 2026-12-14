module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! §II.3.7.1. Module reduction represented as nested commutative ring quotients.

For a commutative ring `B`, an ideal `K : Ideal B`, and `p : ℕ`, this file packages the
covariant endofunctor `crystallineReduction K p` on `CommAlgCat.{u} B` sending `T` to
`(T ⧸ K.map (algebraMap B T)) ⧸ Ideal.span {(p : T ⧸ K.map (algebraMap B T))}` with its
canonical `B`-algebra structure, together with natural isomorphisms identifying its
underlying `B`-module functor with `scalarReduction (p : B)` when `K = ⊥` and with
`scalarReduction h ⋙ scalarReduction (p : B)` when `K = Ideal.span {h}`, as well as
transport of quasi-isomorphisms on alternating coface complexes. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory AlgebraicTopology
open scoped Pointwise

universe u

section

variable {B : Type u} [CommRing B]

local notation "forgetAlg" =>
  forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)

/-- Induced `B`-algebra homomorphism on the inner quotient modulo the extended ideal `K`. -/
@[expose] def crystallineReductionInnerMap (K : Ideal B) {S T : CommAlgCat.{u} B} (f : S ⟶ T) :
    (S ⧸ K.map (algebraMap B S)) →ₐ[B] (T ⧸ K.map (algebraMap B T)) :=
  Ideal.Quotient.liftₐ (K.map (algebraMap B S))
    ((Ideal.Quotient.mkₐ B (K.map (algebraMap B T))).comp f.hom)
    (fun a ha => by
      have hcomp : f.hom.toRingHom.comp (algebraMap B S) = algebraMap B T := f.hom.comp_algebraMap
      have hmap : (K.map (algebraMap B S)).map f.hom.toRingHom = K.map (algebraMap B T) := by
        rw [Ideal.map_map, hcomp]
      have hmem : f.hom a ∈ K.map (algebraMap B T) := by
        rw [← hmap]
        exact Ideal.mem_map_of_mem f.hom.toRingHom ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

/-- Action of `crystallineReductionInnerMap` on representatives. -/
theorem crystallineReductionInnerMap_mk (K : Ideal B) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (x : S) :
    crystallineReductionInnerMap K f (Ideal.Quotient.mk (K.map (algebraMap B S)) x) =
      Ideal.Quotient.mk (K.map (algebraMap B T)) (f.hom x) :=
  rfl

/-- Induced `B`-algebra homomorphism on the double quotient first modulo `K` and then modulo `p`. -/
@[expose] def crystallineReductionMap (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B} (f : S ⟶ T) :
    ((S ⧸ K.map (algebraMap B S)) ⧸ Ideal.span {(p : S ⧸ K.map (algebraMap B S))}) →ₐ[B]
      ((T ⧸ K.map (algebraMap B T)) ⧸ Ideal.span {(p : T ⧸ K.map (algebraMap B T))}) :=
  Ideal.Quotient.liftₐ (Ideal.span {(p : S ⧸ K.map (algebraMap B S))})
    ((Ideal.Quotient.mkₐ B (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})).comp
      (crystallineReductionInnerMap K f))
    (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      change Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (crystallineReductionInnerMap K f ((p : S ⧸ K.map (algebraMap B S)) * c)) = 0
      rw [map_mul, map_natCast, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul])

/-- Action of `crystallineReductionMap` on intermediate quotient representatives. -/
theorem crystallineReductionMap_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (y : S ⧸ K.map (algebraMap B S)) :
    crystallineReductionMap K p f
      (Ideal.Quotient.mk (Ideal.span {(p : S ⧸ K.map (algebraMap B S))}) y) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (crystallineReductionInnerMap K f y) :=
  rfl

/-- Action of `crystallineReductionMap` on top-level representatives. -/
theorem crystallineReductionMap_mk_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (x : S) :
    crystallineReductionMap K p f
      (Ideal.Quotient.mk (Ideal.span {(p : S ⧸ K.map (algebraMap B S))})
        (Ideal.Quotient.mk (K.map (algebraMap B S)) x)) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) (f.hom x)) :=
  rfl

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Covariant reduction of commutative `B`-algebras first
modulo the extended ideal `K` and then modulo `p`, keeping the canonical `B`-algebra
structure. -/
@[expose] def crystallineReduction (K : Ideal B) (p : ℕ) :
    CommAlgCat.{u} B ⥤ CommAlgCat.{u} B where
  obj T :=
    CommAlgCat.of B
      ((T ⧸ K.map (algebraMap B T)) ⧸ Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
  map f := CommAlgCat.ofHom (crystallineReductionMap K p f)
  map_id T := by
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    ext x
    rfl
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    ext x
    rfl

/-- The object part of `crystallineReduction K p`. -/
theorem crystallineReduction_obj (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) :
    (crystallineReduction K p).obj T =
      CommAlgCat.of B
        ((T ⧸ K.map (algebraMap B T)) ⧸ Ideal.span {(p : T ⧸ K.map (algebraMap B T))}) :=
  rfl

/-- The canonical double quotient surjection from `T` to `(crystallineReduction K p).obj T`. -/
@[expose] def crystallineReductionMk (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) :
    T ⟶ (crystallineReduction K p).obj T :=
  CommAlgCat.ofHom <|
    (Ideal.Quotient.mkₐ B (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})).comp
      (Ideal.Quotient.mkₐ B (K.map (algebraMap B T)))

/-- Evaluation of the double quotient surjection on a representative. -/
theorem crystallineReductionMk_apply (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) (x : T) :
    (crystallineReductionMk K p T).hom x =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) x) :=
  rfl

/-- The double quotient map is surjective. -/
theorem crystallineReductionMk_surjective (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) :
    Function.Surjective (crystallineReductionMk K p T).hom :=
  (Ideal.Quotient.mkₐ_surjective B _).comp (Ideal.Quotient.mkₐ_surjective B _)

/-- Every element of `(crystallineReduction K p).obj T` is represented by an element of `T`. -/
theorem crystallineReduction_exists_rep (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B)
    (y : (crystallineReduction K p).obj T) :
    ∃ x : T, (crystallineReductionMk K p T).hom x = y :=
  crystallineReductionMk_surjective K p T y

/-- The kernel of the double quotient surjection is the sum of the extended ideal `K` and `(p)`. -/
theorem crystallineReductionMk_ker (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) :
    RingHom.ker (crystallineReductionMk K p T).hom.toRingHom =
      K.map (algebraMap B T) ⊔ Ideal.span {(p : T)} := by
  ext x
  change Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
      (Ideal.Quotient.mk (K.map (algebraMap B T)) x) = 0 ↔
    x ∈ K.map (algebraMap B T) ⊔ Ideal.span {(p : T)}
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : x - (p : T) * z ∈ K.map (algebraMap B T) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_natCast, hy, sub_self]
    have hx : x = (x - (p : T) * z) + (p : T) * z := by ring
    rw [hx]
    exact Submodule.add_mem_sup hsub (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨z, rfl⟩ := hv
    refine ⟨Ideal.Quotient.mk (K.map (algebraMap B T)) z, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_mul, map_natCast]

/-- Characterization of elements killed by the double quotient surjection. -/
theorem crystallineReductionMk_eq_zero_iff (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) (x : T) :
    (crystallineReductionMk K p T).hom x = 0 ↔
      x ∈ K.map (algebraMap B T) ⊔ Ideal.span {(p : T)} := by
  rw [← crystallineReductionMk_ker K p T]
  rfl

/-- Naturality of the double quotient surjection. -/
theorem crystallineReductionMk_naturality (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) :
    f ≫ crystallineReductionMk K p T =
      crystallineReductionMk K p S ≫ (crystallineReduction K p).map f := by
  apply CommAlgCat.hom_ext
  ext x
  rfl

/-- The double quotient surjection as a natural transformation from the identity functor. -/
@[expose] def crystallineReductionProj (K : Ideal B) (p : ℕ) :
    𝟭 (CommAlgCat.{u} B) ⟶ crystallineReduction K p where
  app := crystallineReductionMk K p
  naturality _ _ f := crystallineReductionMk_naturality K p f

/-- The scalar map `B →+* (crystallineReduction K p).obj T` on representatives. -/
theorem crystallineReduction_algebraMap (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B) (b : B) :
    algebraMap B ((crystallineReduction K p).obj T) b =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) (algebraMap B T b)) :=
  rfl

/-- The scalar map factors through the double quotient surjection. -/
theorem crystallineReduction_algebraMap_eq_mk (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B)
    (b : B) :
    algebraMap B ((crystallineReduction K p).obj T) b =
      (crystallineReductionMk K p T).hom (algebraMap B T b) :=
  rfl

/-- Scalar action of `B` on the image of the double quotient surjection. -/
theorem crystallineReduction_smul_mk (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B)
    (b : B) (x : T) :
    b • (crystallineReductionMk K p T).hom x = (crystallineReductionMk K p T).hom (b • x) :=
  (map_smul (crystallineReductionMk K p T).hom b x).symm

/-- Scalar action of `B` on nested quotient representatives. -/
theorem crystallineReduction_smul_mk_mk (K : Ideal B) (p : ℕ) (T : CommAlgCat.{u} B)
    (b : B) (x : T) :
    b • (Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
          (Ideal.Quotient.mk (K.map (algebraMap B T)) x) :
        (crystallineReduction K p).obj T) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) (b • x)) :=
  crystallineReduction_smul_mk K p T b x

/-- Action of `(crystallineReduction K p).map f` on intermediate quotient representatives. -/
theorem crystallineReduction_map_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (y : S ⧸ K.map (algebraMap B S)) :
    ((crystallineReduction K p).map f).hom
      (Ideal.Quotient.mk (Ideal.span {(p : S ⧸ K.map (algebraMap B S))}) y) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (crystallineReductionInnerMap K f y) :=
  rfl

/-- Action of `(crystallineReduction K p).map f` on nested quotient representatives. -/
theorem crystallineReduction_map_mk_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (x : S) :
    ((crystallineReduction K p).map f).hom
      (Ideal.Quotient.mk (Ideal.span {(p : S ⧸ K.map (algebraMap B S))})
        (Ideal.Quotient.mk (K.map (algebraMap B S)) x)) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) (f.hom x)) :=
  rfl

/-- Action of `(crystallineReduction K p).map f` through the double quotient surjection. -/
theorem crystallineReduction_map_apply_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (x : S) :
    ((crystallineReduction K p).map f).hom ((crystallineReductionMk K p S).hom x) =
      (crystallineReductionMk K p T).hom (f.hom x) :=
  rfl

/-- Action of `(crystallineReduction K p ⋙ forgetAlg).map f` on nested representatives. -/
theorem crystallineReduction_forgetAlg_map_mk_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (f : S ⟶ T) (x : S) :
    ((crystallineReduction K p ⋙ forgetAlg).map f).hom
      (Ideal.Quotient.mk (Ideal.span {(p : S ⧸ K.map (algebraMap B S))})
        (Ideal.Quotient.mk (K.map (algebraMap B S)) x)) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) (f.hom x)) :=
  rfl

/-- Two `B`-algebra morphisms out of `(crystallineReduction K p).obj S` coincide if they agree
on all representatives from `S`. -/
theorem crystallineReduction_hom_ext (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    {g₁ g₂ : (crystallineReduction K p).obj S ⟶ T}
    (h : ∀ x : S, g₁.hom ((crystallineReductionMk K p S).hom x) =
      g₂.hom ((crystallineReductionMk K p S).hom x)) :
    g₁ = g₂ := by
  apply CommAlgCat.hom_ext
  ext y
  obtain ⟨x, rfl⟩ := crystallineReduction_exists_rep K p S y
  exact h x

/-- Two `B`-module morphisms out of `(crystallineReduction K p ⋙ forgetAlg).obj S` coincide if
they agree on all representatives from `S`. -/
theorem crystallineReduction_module_hom_ext (K : Ideal B) (p : ℕ) {S : CommAlgCat.{u} B}
    {M : ModuleCat.{u} B} {g₁ g₂ : (crystallineReduction K p ⋙ forgetAlg).obj S ⟶ M}
    (h : ∀ x : S, g₁.hom ((crystallineReductionMk K p S).hom x) =
      g₂.hom ((crystallineReductionMk K p S).hom x)) :
    g₁ = g₂ := by
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨x, rfl⟩ := crystallineReduction_exists_rep K p S y
  exact h x

/-- Universal lift of a `B`-algebra morphism killing the extended ideal `K` and `p` to
`(crystallineReduction K p).obj S`. -/
@[expose] def crystallineReductionLift (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (g : S ⟶ T) (hK : K.map (algebraMap B S) ≤ RingHom.ker g.hom.toRingHom)
    (hp : g.hom (p : S) = 0) :
    (crystallineReduction K p).obj S ⟶ T :=
  CommAlgCat.ofHom <|
    Ideal.Quotient.liftₐ (Ideal.span {(p : S ⧸ K.map (algebraMap B S))})
      (Ideal.Quotient.liftₐ (K.map (algebraMap B S)) g.hom (fun _ ha => hK ha))
      (fun a ha => by
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        rw [map_mul, map_natCast]
        have hp' : (p : T) = 0 := by rw [← map_natCast g.hom, hp]
        rw [hp', zero_mul])

/-- Action of `crystallineReductionLift` on representatives. -/
theorem crystallineReductionLift_apply_mk (K : Ideal B) (p : ℕ) {S T : CommAlgCat.{u} B}
    (g : S ⟶ T) (hK : K.map (algebraMap B S) ≤ RingHom.ker g.hom.toRingHom)
    (hp : g.hom (p : S) = 0) (x : S) :
    (crystallineReductionLift K p g hK hp).hom ((crystallineReductionMk K p S).hom x) =
      g.hom x :=
  rfl

section

private theorem smul_top_eq_span_restrictScalars {R : Type u} [CommRing R] [Algebra B R]
    (r : B) :
    r • (⊤ : Submodule B R) = (Ideal.span {algebraMap B R r}).restrictScalars B := by
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Ideal.map_span,
    Set.image_singleton]

end

/-- Componentwise `B`-linear equivalence identifying `(crystallineReduction K p).obj T`
with `QuotSMulTop (p : B) T` when `K = ⊥`. -/
@[expose] def crystallineReductionBotLinearEquiv (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) :
    ((crystallineReduction K p).obj T) ≃ₗ[B] QuotSMulTop (p : B) T :=
  let I := K.map (algebraMap B T)
  let P : Ideal (T ⧸ I) := Ideal.span {(p : T ⧸ I)}
  let eOuter : ((T ⧸ I) ⧸ P) ≃ₗ[B] QuotSMulTop (p : B) (T ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv B P).symm.trans
      (Submodule.quotEquivOfEq (P.restrictScalars B) ((p : B) • (⊤ : Submodule B (T ⧸ I)))
        (by
          rw [smul_top_eq_span_restrictScalars, map_natCast]))
  let eInner : (T ⧸ I) ≃ₗ[B] T :=
    (Submodule.Quotient.restrictScalarsEquiv B I).symm.trans
      (Submodule.quotEquivOfEqBot (I.restrictScalars B) (by
        change (K.map (algebraMap B T)).restrictScalars B = ⊥
        rw [hK, Ideal.map_bot]
        rfl))
  eOuter.trans (QuotSMulTop.congr (p : B) eInner)

/-- Forward action of `crystallineReductionBotLinearEquiv` on representatives. -/
theorem crystallineReductionBotLinearEquiv_apply_mk (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) (x : T) :
    crystallineReductionBotLinearEquiv K p hK T ((crystallineReductionMk K p T).hom x) =
      Submodule.Quotient.mk x :=
  rfl

/-- Inverse action of `crystallineReductionBotLinearEquiv` on representatives. -/
theorem crystallineReductionBotLinearEquiv_symm_apply_mk (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) (x : T) :
    (crystallineReductionBotLinearEquiv K p hK T).symm (Submodule.Quotient.mk x) =
      (crystallineReductionMk K p T).hom x :=
  rfl

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Natural isomorphism identifying the underlying `B`-module
of `crystallineReduction K p` with `scalarReduction (p : B)` when `K = ⊥`. -/
@[expose] def crystallineReductionBotIso (K : Ideal B) (p : ℕ) (hK : K = ⊥) :
    crystallineReduction K p ⋙ forgetAlg ≅ forgetAlg ⋙ scalarReduction (p : B) :=
  NatIso.ofComponents
    (fun T => (crystallineReductionBotLinearEquiv K p hK T).toModuleIso)
    (fun {S T} f => by
      apply crystallineReduction_module_hom_ext K p
      intro x
      rfl)

/-- Forward action of `crystallineReductionBotIso` on representatives. -/
theorem crystallineReductionBotIso_hom_apply_mk (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionBotIso K p hK).hom.app T).hom ((crystallineReductionMk K p T).hom x) =
      Submodule.Quotient.mk x :=
  rfl

/-- Forward action of `crystallineReductionBotIso` on nested quotient representatives. -/
theorem crystallineReductionBotIso_hom_apply_mk_mk (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionBotIso K p hK).hom.app T).hom
      (Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) x)) =
      Submodule.Quotient.mk x :=
  rfl

/-- Inverse action of `crystallineReductionBotIso` on representatives. -/
theorem crystallineReductionBotIso_inv_apply_mk (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionBotIso K p hK).inv.app T).hom (Submodule.Quotient.mk x) =
      (crystallineReductionMk K p T).hom x :=
  rfl

/-- Componentwise `B`-linear equivalence identifying `(crystallineReduction K p).obj T`
with `QuotSMulTop (p : B) (QuotSMulTop h T)` when `K = Ideal.span {h}`. -/
@[expose] def crystallineReductionSpanLinearEquiv (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) :
    ((crystallineReduction K p).obj T) ≃ₗ[B] QuotSMulTop (p : B) (QuotSMulTop h T) :=
  let I := K.map (algebraMap B T)
  let P : Ideal (T ⧸ I) := Ideal.span {(p : T ⧸ I)}
  let eOuter : ((T ⧸ I) ⧸ P) ≃ₗ[B] QuotSMulTop (p : B) (T ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv B P).symm.trans
      (Submodule.quotEquivOfEq (P.restrictScalars B) ((p : B) • (⊤ : Submodule B (T ⧸ I)))
        (by
          rw [smul_top_eq_span_restrictScalars, map_natCast]))
  let eInner : (T ⧸ I) ≃ₗ[B] QuotSMulTop h T :=
    (Submodule.Quotient.restrictScalarsEquiv B I).symm.trans
      (Submodule.quotEquivOfEq (I.restrictScalars B) (h • (⊤ : Submodule B T))
        (by
          rw [smul_top_eq_span_restrictScalars]
          change (K.map (algebraMap B T)).restrictScalars B = _
          rw [hK, Ideal.map_span, Set.image_singleton]))
  eOuter.trans (QuotSMulTop.congr (p : B) eInner)

/-- Forward action of `crystallineReductionSpanLinearEquiv` on representatives. -/
theorem crystallineReductionSpanLinearEquiv_apply_mk (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) (x : T) :
    crystallineReductionSpanLinearEquiv K h p hK T ((crystallineReductionMk K p T).hom x) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x) :=
  rfl

/-- Inverse action of `crystallineReductionSpanLinearEquiv` on representatives. -/
theorem crystallineReductionSpanLinearEquiv_symm_apply_mk (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) (x : T) :
    (crystallineReductionSpanLinearEquiv K h p hK T).symm
      (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      (crystallineReductionMk K p T).hom x :=
  rfl

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Natural isomorphism identifying the underlying `B`-module
of `crystallineReduction K p` with the iterated scalar reduction first modulo `h` and then
modulo `p` when `K = Ideal.span {h}`. -/
@[expose] def crystallineReductionSpanIso (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) :
    crystallineReduction K p ⋙ forgetAlg ≅
      (forgetAlg ⋙ scalarReduction h) ⋙ scalarReduction (p : B) :=
  NatIso.ofComponents
    (fun T => (crystallineReductionSpanLinearEquiv K h p hK T).toModuleIso)
    (fun {S T} f => by
      apply crystallineReduction_module_hom_ext K p
      intro x
      rfl)

/-- Forward action of `crystallineReductionSpanIso` on representatives. -/
theorem crystallineReductionSpanIso_hom_apply_mk (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionSpanIso K h p hK).hom.app T).hom
      ((crystallineReductionMk K p T).hom x) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x) :=
  rfl

/-- Forward action of `crystallineReductionSpanIso` on nested quotient representatives. -/
theorem crystallineReductionSpanIso_hom_apply_mk_mk (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionSpanIso K h p hK).hom.app T).hom
      (Ideal.Quotient.mk (Ideal.span {(p : T ⧸ K.map (algebraMap B T))})
        (Ideal.Quotient.mk (K.map (algebraMap B T)) x)) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x) :=
  rfl

/-- Inverse action of `crystallineReductionSpanIso` on representatives. -/
theorem crystallineReductionSpanIso_inv_apply_mk (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) (T : CommAlgCat.{u} B) (x : T) :
    ((crystallineReductionSpanIso K h p hK).inv.app T).hom
      (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      (crystallineReductionMk K p T).hom x :=
  rfl

/-- Arrow isomorphism on cosimplicial `B`-modules induced by a natural isomorphism of functors
`CommAlgCat.{u} B ⥤ ModuleCat.{u} B`. -/
@[expose] def cosimplicialArrowIsoOfNatIso
    {G₁ G₂ : CommAlgCat.{u} B ⥤ ModuleCat.{u} B} (e : G₁ ≅ G₂)
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    Arrow.mk (Functor.whiskerRight α G₁) ≅ Arrow.mk (Functor.whiskerRight α G₂) :=
  Arrow.isoMk (Functor.isoWhiskerLeft F e) (Functor.isoWhiskerLeft D e) (by
    apply NatTrans.ext
    funext n
    exact (e.hom.naturality (α.app n)).symm)

/-- Transport of quasi-isomorphism on the alternating coface complex along a natural isomorphism
of functors `CommAlgCat.{u} B ⥤ ModuleCat.{u} B`. -/
theorem quasiIso_coface_iff_of_natIso
    {G₁ G₂ : CommAlgCat.{u} B ⥤ ModuleCat.{u} B} (e : G₁ ≅ G₂)
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight α G₁)) ↔
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight α G₂)) := by
  let L := alternatingCofaceMapComplex (ModuleCat.{u} B)
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (L.mapIso (Functor.isoWhiskerLeft F e)) (L.mapIso (Functor.isoWhiskerLeft D e)) (by
      change L.map (Functor.whiskerLeft F e.hom) ≫ L.map (Functor.whiskerRight α G₂) =
        L.map (Functor.whiskerRight α G₁) ≫ L.map (Functor.whiskerLeft D e.hom)
      rw [← L.map_comp, ← L.map_comp]
      congr 1
      apply NatTrans.ext
      funext n
      exact (e.hom.naturality (α.app n)).symm))

/-- Arrow isomorphism in `CosimplicialObject (ModuleCat B)` identifying the whiskered
crystalline reduction of `α` with the whiskered `scalarReduction (p : B)` when `K = ⊥`. -/
@[expose] def crystallineReductionBotArrowIso (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    Arrow.mk (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg) ≅
      Arrow.mk (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction (p : B))) :=
  cosimplicialArrowIsoOfNatIso (crystallineReductionBotIso K p hK) α

/-- Arrow isomorphism in `CosimplicialObject (ModuleCat B)` identifying the whiskered
crystalline reduction of `α` with the iterated whiskered `scalarReduction` when
`K = Ideal.span {h}`. -/
@[expose] def crystallineReductionSpanArrowIso (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    Arrow.mk (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg) ≅
      Arrow.mk (Functor.whiskerRight
        (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction h))
        (scalarReduction (p : B))) :=
  cosimplicialArrowIsoOfNatIso (crystallineReductionSpanIso K h p hK) α

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. When `K = ⊥`, quasi-isomorphism on the alternating coface
complex after `crystallineReduction K p` and `forgetAlg` is equivalent to quasi-isomorphism
after `forgetAlg` and `scalarReduction (p : B)`. -/
theorem quasiIso_coface_crystallineReduction_bot_iff (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg)) ↔
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction (p : B)))) :=
  quasiIso_coface_iff_of_natIso (crystallineReductionBotIso K p hK) α

/-- Direct implication of `quasiIso_coface_crystallineReduction_bot_iff`. -/
theorem quasiIso_coface_scalarReduction_of_crystallineReduction (K : Ideal B) (p : ℕ) (hK : K = ⊥)
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D)
    (hred : QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg))) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction (p : B)))) :=
  (quasiIso_coface_crystallineReduction_bot_iff K p hK α).mp hred

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. When `K = Ideal.span {h}`, quasi-isomorphism on the
alternating coface complex after `crystallineReduction K p` and `forgetAlg` is equivalent to
quasi-isomorphism after `forgetAlg`, `scalarReduction h`, and `scalarReduction (p : B)`. -/
theorem quasiIso_coface_crystallineReduction_span_iff (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg)) ↔
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight
        (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction h))
        (scalarReduction (p : B)))) :=
  quasiIso_coface_iff_of_natIso (crystallineReductionSpanIso K h p hK) α

/-- Direct implication of `quasiIso_coface_crystallineReduction_span_iff`. -/
theorem quasiIso_coface_double_scalarReduction_of_crystallineReduction (K : Ideal B) (h : B) (p : ℕ)
    (hK : K = Ideal.span {h}) {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D)
    (hred : QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg))) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight
        (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction h))
        (scalarReduction (p : B)))) :=
  (quasiIso_coface_crystallineReduction_span_iff K h p hK α).mp hred

end

end Masullo.ADIV.PrimeComparison
