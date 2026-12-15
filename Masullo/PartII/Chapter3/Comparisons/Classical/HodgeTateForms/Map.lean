module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Separated
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The Bockstein on the marked structure map, with the oriented and
conormal-valued normalizations. The source of the twisted map uses the
completed exterior power and the target is the derived Cartier fibre. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Density

variable {S M P : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup P] [Module S P] (s : S)

/-- Approximation by algebraic elements with an error in the actual
power of the principal ideal times the completion. -/
theorem approximate (x : AdicCompletion (Ideal.span {s}) M) (n : ℕ) :
    ∃ a : M, ∃ z, x - AdicCompletion.of (Ideal.span {s}) M a = s ^ n • z := by
  let J := Ideal.span {s}
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval J M n x)
  have hx : x - AdicCompletion.of J M a ∈
      (J ^ n • ⊤ : Submodule S (AdicCompletion J M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ha, sub_self]
  simp only [J, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hx
  obtain ⟨z, hz⟩ := hx
  exact ⟨a, z, hz.symm⟩

private theorem completion_ext [IsHausdorff (Ideal.span {s}) P]
    (f g : AdicCompletion (Ideal.span {s}) M →ₗ[S] P)
    (h : ∀ x, f (AdicCompletion.of _ M x) = g (AdicCompletion.of _ M x)) :
    f = g := by
  apply LinearMap.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {s})).mpr
  intro n
  obtain ⟨a,z,hz⟩ := approximate s x n
  rw [SModEq.sub_mem, ← sub_sub_sub_cancel_right (f x) (g x) (g (AdicCompletion.of _ M a)),
    ← h a, ← map_sub, h a, ← map_sub, hz, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

section Algebraic

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra k S]
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential k R)

/-- Two additive maps with the same scalar action agree if they agree
on all t dx. This includes semilinear tests on the closed fibre. -/
theorem algebraic_ext {T : Type u} [AddCommGroup T] (act : S → T → T)
    (f g : S ⊗[k] Ω →+ T)
    (hf : ∀ c w, f (c • w) = act c (f w)) (hg : ∀ c w, g (c • w) = act c (g w))
    (h : ∀ t x : R, f (1 ⊗ₜ[k]
      (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x))) =
      g (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x)))) :
    ∀ z, f z = g z := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c w =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', hf, hg]
    apply congrArg (act c ·)
    let j := exteriorPower.oneEquiv R (KaehlerDifferential k R)
    obtain ⟨v, rfl⟩ := j.symm.surjective w
    have hv : v ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    suffices ∀ t : R, f (1 ⊗ₜ[k] (t • j.symm v)) = g (1 ⊗ₜ[k] (t • j.symm v)) by
      simpa only [one_smul] using this 1
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x,rfl⟩ := ha
      have he : j.symm (KaehlerDifferential.D k R x) =
          exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x) :=
        by apply j.symm_apply_eq.mpr; symm; exact exteriorPower.oneEquiv_ιMulti _
      intro t
      rw [he, h]
    | zero => simp only [map_zero, smul_zero, TensorProduct.tmul_zero, implies_true]
    | add a b _ _ ha hb =>
      intro t
      rw [map_add, smul_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
    | smul a b _ hb =>
      intro t
      rw [map_smul, smul_smul, hb]

end Algebraic

/-- The elements t dx determine maps on the completed base change. -/
theorem forms_ext {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra k S]
    [IsHausdorff (Ideal.span {s}) P]
    (f g : AdicCompletion (Ideal.span {s}) (S ⊗[k] (⋀[R]^1 (KaehlerDifferential k R))) →ₗ[S] P)
    (h : ∀ t x : R, f (AdicCompletion.of _ _ (1 ⊗ₜ[k]
      (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x)))) =
      g (AdicCompletion.of _ _ (1 ⊗ₜ[k]
        (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x))))) :
    f = g := by
  apply completion_ext s f g
  exact algebraic_ext (fun c z => c • z) (f.comp (AdicCompletion.of _ _)).toAddMonoidHom
    (g.comp (AdicCompletion.of _ _)).toAddMonoidHom
    (f.comp (AdicCompletion.of _ _)).map_smul (g.comp (AdicCompletion.of _ _)).map_smul h

end Density

section Functions

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)

variable (N p) in
/-- The completed equation fixes the orientation of the Cartier ideal. -/
theorem equation :
    J = Ideal.span {dₚ} := by
  rw [← N.generates p, Ideal.map_span, Set.image_singleton]

/-- The structure map represented by the given markings. -/
def structureMap : Y →ₗ[C] (K).homology 0 :=
  (markedStructure_existsUnique D).exists.choose

theorem structureMap_apply (y : Y) :
    (K).homologyι 0 (structureMap D y) = (K).pOpcycles 0 ((m 0) y) :=
  (markedStructure_existsUnique D).exists.choose_spec y

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. The structure map used here is the
degree-zero comparison on the actual diagonal. -/
theorem structureMap_bijective (hD : D.IsAdamsDiagonal) : Function.Bijective (structureMap D) :=
  (markedStructure_bijective_iff D _ (structureMap_apply D)).mpr (adams_mark_equalizer D hD)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The oriented Bockstein of a function,
computed by applying the fibre Bockstein to the marked structure map. -/
def beta : Y →ₗ[C] (K).homology 1 :=
  (fibreBockstein J D.algebras dₚ (equation N p) (markedGenerator_regular D) 0).comp
    (structureMap D)

theorem beta_eq (y : Y) :
    beta D y = fibreBockstein J D.algebras dₚ (equation N p) (markedGenerator_regular D) 0
      (structureMap D y) := by
  unfold beta
  rfl

/-- Evaluation on *any* solution to the divided difference equation. -/
theorem beta_apply (y : Y) (w : U 0) (b : U 1)
    (hw : (red 0) w = (m 0) y)
    (hb : diagonalDifferential D.algebras 0 w = algebraMap B (U 1) dₚ * b) :
    (K).homologyι 1 (beta D y) = (K).pOpcycles 1 ((red 1) b) := by
  rw [← Algebra.smul_def] at hb
  exact (fibreBockstein_apply J D.algebras _ (equation N p) (markedGenerator_regular D) 0
    (structureMap D y) w b (by rw [structureMap_apply, fibreProjection_apply, hw]) hb).trans
    (fibreProjection_apply _ _ _ _)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Multiplication by y in H¹ is the
action by its marking in degree one. -/
theorem beta_leibniz (y z : Y) :
    beta D (y*z) = markedAction D 1 y (beta D z) + markedAction D 1 z (beta D y) := by
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  obtain ⟨δ, hδ⟩ := markedBockstein_derivation D
  have he (x : Y) : beta D x = δ x := by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m 0) x)
    obtain ⟨b, hb, hb'⟩ := (hδ x w hw).exists
    exact (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
      ((beta_apply D x w b hw hb).trans hb'.symm)
  rw [he, he, he]
  exact δ.leibniz y z

private theorem action_tower :
    letI := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
    IsScalarTower C Y ((K).homology 1) := by
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change markedAction D 1 (algebraMap C Y c) x = c • x
  rw [(markedAction D 1).commutes]
  rfl

/-- The Kähler factorization on the entire ring of the completed
Adams pullback, with its marked module action. -/
def kaehler :
    let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
    KaehlerDifferential C Y →ₗ[Y] (K).homology 1 :=
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  have := action_tower D
  (Derivation.mk' (beta D) (beta_leibniz D)).liftKaehlerDifferential

theorem kaehler_D (y : Y) :
    let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
    kaehler D (KaehlerDifferential.D C Y y) = beta D y := by
  let := Module.compHom ((K).homology 1) (markedAction D 1).toRingHom
  have := action_tower D
  unfold kaehler
  exact Derivation.liftKaehlerDifferential_comp_D
    (Derivation.mk' (beta D) (beta_leibniz D)) y

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Extension to the completed, base-changed
one-forms. The construction works for all marked diagrams. -/
def oriented :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    W →ₗ[C] (K).homology 1 :=
  (markedContinuousOneForms D).choose

/-- Prescription on algebraic symbols, using the actual fibre Bockstein. -/
theorem oriented_apply (t x : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    oriented D (AdicCompletion.of I _ (1 ⊗ₜ[A₀]
      (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x)))) =
      markedAction D 1 (r t) (beta D (r x)) := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m 0) (r x))
  obtain ⟨b, hb, he⟩ := (markedContinuousOneForms D).choose_spec x w hw
  apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
  exact (he t).trans (markedAction_apply D 1 (r t) _ _ (beta_apply D _ w b hw hb)).symm

/-- The Bockstein prescription uniquely determines the map on the
completed module for the Adams diagonal. -/
theorem oriented_unique (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ f : W →ₗ[C] (K).homology 1, (∀ t x : R, f (AdicCompletion.of I _ (1 ⊗ₜ[A₀]
      (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x)))) =
        markedAction D 1 (r t) (beta D (r x))) → f = oriented D := by
  let := (completedResidue G p).toAlgebra
  intro f hf
  have := homology_separated D hD
  exact forms_ext _ f _ (fun t x => (hf t x).trans (oriented_apply D t x).symm)

end Functions

section Conormal

private theorem basis_bijective {S : Type u} [CommRing S] (P : Ideal S) (d : P)
    (hp : P = Ideal.span {d.val}) (hd : IsLeftRegular d.val) :
    Function.Bijective (LinearMap.toSpanSingleton (S ⧸ P) P.Cotangent (P.toCotangent d)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hz : P.toCotangent (a • d) = 0 := (map_smul _ _ _).trans hx
    have h : a * d.val ∈ P ^ 2 := (P.toCotangent_eq_zero _).mp hz
    have h := Ideal.pow_right_mono hp.le 2 h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at h
    obtain ⟨b, hb⟩ := h
    rw [mul_comm a, mul_assoc] at hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp.symm ▸ Ideal.mem_span_singleton.mpr ⟨b, hd hb⟩)
  intro y
  obtain ⟨x, rfl⟩ := P.toCotangent_surjective y
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hp.le x.property)
  have hx : x = a • d := Subtype.ext (ha.trans (mul_comm _ _))
  exact ⟨Ideal.Quotient.mk P a, by rw [hx, map_smul]; rfl⟩

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)
local notation "L" => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(1 : ℤ))

variable (N p)

/-- The normalized equation as a member of the extended ideal. -/
@[expose] def generator : J :=
  ⟨dₚ, (equation N p).symm ▸ Ideal.mem_span_singleton_self _⟩

/-- The conormal basis is the class of dₚ, with no additional scalar. -/
def conormal : C ≃ₗ[C] Ideal.Cotangent J := by
  let := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  have hd : IsLeftRegular dₚ := (N.denom_regular p 0).isSMulRegular.of_flat (S := B)
  exact LinearEquiv.ofBijective _ (basis_bijective J (generator N p) (equation N p) hd)

theorem conormal_one :
    conormal N p 1 = (J).toCotangent (generator N p) := by
  change (1 : C) • (J).toCotangent (generator N p) = _
  rw [one_smul]

/-- Contraction of the negative first tensor power with the class of dₚ. -/
def contract : L ≃ₗ[C] C :=
  let e : L ≃ₗ[C] Module.Dual C (Ideal.Cotangent J) :=
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  e ≪≫ₗ (conormal N p).dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf _ _ _

theorem contract_apply (l : L) :
    contract N p l =
      (PiTensorProduct.subsingletonEquiv (R := C) (s := fun _ => Module.Dual C (Ideal.Cotangent J))
        (0 : Fin 1) l) ((J).toCotangent (generator N p)) := by
  rw [← conormal_one]
  rfl

variable {N p}

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Before contraction, the Bockstein has
values in first cohomology tensored with the conormal. -/
def conormalBeta : Y →ₗ[C] ((K).homology 1 ⊗[C] Ideal.Cotangent J) :=
  (TensorProduct.mk C _ _).flip (conormal N p 1) |>.comp (beta D)

theorem conormalBeta_apply (x : Y) :
    conormalBeta D x = beta D x ⊗ₜ[C] (J).toCotangent (generator N p) := by
  rw [← conormal_one]
  rfl

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Comparison morphism with precisely
the completed, twisted source and derived target of the affine statement.
Bijectivity is a separate assertion. -/
def comparison :
    let E := affineComplex D.algebras
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (W ⊗[C] L) →ₗ[C] ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (1 : ℤ)).obj
      ((scalarExtension π).obj E) : ModuleCat.{u} C) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  let e := TensorProduct.congr (LinearEquiv.refl C W) (contract N p) ≪≫ₗ TensorProduct.rid C W
  let f : (K).homology 1 →ₗ[C] ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (1 : ℤ)).obj
      ((scalarExtension π).obj (affineComplex D.algebras)) : ModuleCat.{u} C) :=
    (diagonalFibreHomologyIso D 1).inv.hom
  f.comp
    ((oriented D).comp e.toLinearMap)

/-- The value in quotient cohomology after the derived identification. -/
theorem comparison_tmul :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W) (l : L), (diagonalFibreHomologyIso D 1).hom (comparison D (x ⊗ₜ[C] l)) =
      contract N p l • oriented D x := by
  let := (completedResidue G p).toAlgebra
  intro x l
  let e := (diagonalFibreHomologyIso D 1).toLinearEquiv
  change e (e.symm (oriented D (contract N p l • x))) = _
  exact (e.apply_symm_apply _).trans ((oriented D).map_smul _ _)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. In the dual basis, t dx goes to
the marked product of t with the Bockstein of x. -/
theorem comparison_symbol (t x : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (diagonalFibreHomologyIso D 1).hom (comparison D
      (AdicCompletion.of I _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x))) ⊗ₜ[C]
        (contract N p).symm 1)) = markedAction D 1 (r t) (beta D (r x)) := by
  let := (completedResidue G p).toAlgebra
  rw [comparison_tmul, LinearEquiv.apply_symm_apply, one_smul, oriented_apply]

/-- Restoring the twist and the derived identification preserves
injectivity and surjectivity separately. -/
theorem comparison_iff :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (Function.Injective (comparison D) ↔ Function.Injective (oriented D)) ∧
    (Function.Surjective (comparison D) ↔ Function.Surjective (oriented D)) := by
  let := (completedResidue G p).toAlgebra
  let e := TensorProduct.congr (LinearEquiv.refl C W) (contract N p) ≪≫ₗ TensorProduct.rid C W
  let f := (diagonalFibreHomologyIso D 1).symm.toLinearEquiv
  have he (x : W ⊗[C] L) : comparison D x = f (oriented D (e x)) := rfl
  constructor
  · constructor
    · intro hi x y h
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      exact congrArg e (hi ((he u).trans ((congrArg f h).trans (he v).symm)))
    · intro hi x y h
      exact e.injective (hi (f.injective ((he x).symm.trans (h.trans (he y)))))
  · constructor
    · intro hs y
      obtain ⟨x, hx⟩ := hs (f y)
      exact ⟨e x, f.injective ((he x).symm.trans hx)⟩
    · intro hs y
      obtain ⟨z,rfl⟩ := f.surjective y
      obtain ⟨x,rfl⟩ := hs z
      obtain ⟨u,rfl⟩ := e.surjective x
      exact ⟨u, he u⟩

end Conormal

end Masullo.ADIV.PrimeComparison.HodgeTateForms
