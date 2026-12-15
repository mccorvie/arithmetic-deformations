module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Injection
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Reduction of surjectivity to a
spanning calculation on the closed fibre of the actual diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Lifting

private theorem lift_span {S U H Q Z : Type u} [CommRing S]
    [AddCommGroup U] [Module S U] [AddCommGroup H] [Module S H]
    [AddCommGroup Q] [Module S Q] [AddCommGroup Z] [Module S Z]
    (a : S) (f : U →ₗ[S] H) (i : H →ₗ[S] Q) (d : Q →ₗ[S] Z)
    [IsHausdorff (Ideal.span {a}) (Q ⧸ LinearMap.range (i.comp f))]
    (hi : Function.Injective i) (hd : Function.Exact i d)
    (hr : a = 0 ∨ IsSMulRegular Z a)
    (hs : ∀ c, ∃ x v, i c = i (f x) + a • v) : Function.Surjective f := by
  let q := (LinearMap.range (i.comp f)).mkQ
  have hk (c : H) : d (i c) = 0 := (hd _).mpr ⟨_,rfl⟩
  have step (c : H) : ∃ b, q (i c) = a • q (i b) := by
    obtain ⟨x,v,hv⟩ := hs c
    have hq : q (i (f x)) = 0 := (LinearMap.exact_map_mkQ_range (i.comp f) _).mpr ⟨x,rfl⟩
    rw [hv, map_add, hq, zero_add, map_smul]
    rcases hr with rfl | hr
    · exact ⟨0, by rw [zero_smul, zero_smul]⟩
    have hv' : d v = 0 := by
      apply hr
      change a • d v = a • (0 : Z)
      rw [smul_zero, ← map_smul, eq_sub_iff_add_eq'.mpr hv.symm, map_sub, hk, hk, sub_zero]
    obtain ⟨b,rfl⟩ := (hd v).mp hv'
    exact ⟨b,rfl⟩
  have van (c : H) : q (i c) = 0 := by
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})).mpr
    intro n
    have lift : ∀ b, ∃ w, q (i b) = a ^ n • q (i w) := by
      induction n with
      | zero => exact fun b => ⟨b, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        intro b
        obtain ⟨y,hy⟩ := step b
        obtain ⟨w,hw⟩ := ih y
        exact ⟨w, by rw [hy, hw, pow_succ', mul_smul]⟩
    obtain ⟨w,hw⟩ := lift c
    rw [SModEq.zero, hw]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial
  intro c
  obtain ⟨x,hx⟩ := (LinearMap.exact_map_mkQ_range (i.comp f) _).mp (van c)
  exact ⟨x,hi hx⟩

end Lifting

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "r" => pullbackCoordinate G R p
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation "M" => ModuleCat.carrier (opcycles (K) 1)
local notation "i₁" => ModuleCat.Hom.hom (homologyι (K) 1)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)

local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "π₁" => ModuleCat.Hom.hom (pOpcycles (K) 1)
local notation "dₚ" => algebraMap A B (N.d p)

/-- Span in one-cochains modulo boundaries of the actual divided
differences, multiplied by marked functions from the chart. -/
@[expose] def symbols : Submodule C M :=
  Submodule.span C {z | ∃ (t x : R) (w : U 0) (b : U 1),
    red 0 w = (m 0) (r x) ∧
    diagonalDifferential D.algebras 0 w = algebraMap B (U 1) dₚ * b ∧
    π₁ ((m 1) (r t) * red 1 b) = z}

/-- Precisely the span of the divided differences is obtained from
algebraic one-forms, before completion. -/
theorem symbols_eq :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    symbols D = LinearMap.range ((i₁).comp ((oriented D).comp (AdicCompletion.of I _))) := by
  let := (completedResidue G p).toAlgebra
  let f := (i₁).comp ((oriented D).comp (AdicCompletion.of I _))
  let u (t x : R) : C ⊗[A₀] Ω := 1 ⊗ₜ[A₀]
    (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R x))
  have val (t x : R) (w : U 0) (b : U 1) (hw : red 0 w = (m 0) (r x))
      (hb : diagonalDifferential D.algebras 0 w = algebraMap B (U 1) dₚ * b) :
      f (u t x) = π₁ ((m 1) (r t) * red 1 b) := by
    change i₁ (oriented D (AdicCompletion.of I _ (u t x))) = _
    rw [oriented_apply]
    exact markedAction_apply D 1 _ _ _ (beta_apply D _ w b hw hb)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨t,x,w,b,hw,hb,rfl⟩
    exact ⟨u t x, val t x w b hw hb⟩
  let g := (symbols D).mkQ.comp f
  rintro _ ⟨z,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change g z = (0 : C ⊗[A₀] Ω →+ (M ⧸ symbols D)) z
  apply algebraic_ext (fun c t => c • t) g.toAddMonoidHom _ g.map_smul
  · exact fun c w => (smul_zero c).symm
  intro t x
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective ((m 0) (r x))
  obtain ⟨_,hf⟩ := markedBockstein_exists D
  obtain ⟨b,hb,_⟩ := (hf _ _ hw).exists
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span ⟨t,x,w,b,hw,hb,(val t x w b hw hb).symm⟩

/-- A condition on ordinary ring elements alone. Every one-cocycle
modulo J, after further reduction by h, is a sum of divided differences
with coefficients, up to a boundary. Only liftable cocycles are tested. -/
@[expose] def SpansModulo (h : A) : Prop :=
  ∀ w : U 1, red 2 (diagonalDifferential D.algebras 1 w) = 0 →
    ∃ z ∈ symbols D, ∃ v : U 1, π₁ (red 1 w) = z + j h • π₁ (red 1 v)

private theorem lift_class (z : M) : ∃ w : U 1, π₁ (red 1 w) = z := by
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles 1)).mp inferInstance z
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective («I» := (J).map (algebraMap B (U 1))) v
  exact ⟨w,congrArg (π₁) hw⟩

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Exact criterion for surjectivity
on the completed module. The criterion involves only the first three
terms of the marked diagram and one reduction by h. -/
theorem oriented_surjective_iff (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : h = 0 ∨ IsLeftRegular h) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Surjective (oriented D) ↔ SpansModulo D h := by
  let := (completedResidue G p).toAlgebra
  constructor
  · intro hs w hw
    obtain ⟨c,hc⟩ := (mem_fibreHomology_iff J D.algebras 1 w).mpr hw
    obtain ⟨x,rfl⟩ := hs c
    obtain ⟨u,v,hv⟩ := approximate (p.val : C) x 1
    obtain ⟨s,hs⟩ := (parameter_dvd (N := N) (p := p) h hI).1
    rw [pow_one] at hv
    have hv := hv.trans ((congrArg (· • v) hs).trans (mul_smul _ _ _))
    obtain ⟨t,ht⟩ := lift_class D (i₁ (oriented D (s • v)))
    rw [symbols_eq]
    refine ⟨_,⟨u,rfl⟩,t,?_⟩
    change π₁ (red 1 w) = i₁ (oriented D (AdicCompletion.of I _ u)) + j h • π₁ (red 1 t)
    rw [ht, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hv, add_sub_cancel]
    exact hc.symm
  intro hs
  have := obstruction_complete D hD
  have := parameter_complete (N := N) (p := p) h hI
    (M ⧸ LinearMap.range ((i₁).comp (oriented D)))
  apply lift_span (j h) (oriented D) (i₁) ((K).fromOpcycles 1 2).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · let t := ShortComplex.mk _ _ ((K).homologyι_comp_fromOpcycles 1 2)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (t.exact_of_f_is_kernel ((K).homologyIsKernel 1 2 (ComplexShape.next_eq' _ rfl)))
  · rcases hh with rfl | hh
    · exact Or.inl (map_zero _)
    right
    let Z := (U 2) ⧸ Ideal.map (algebraMap B (U 2)) J
    change IsSMulRegular Z (j h)
    exact (isSMulRegular_algebraMap_iff Z).mp
      (HodgeTateZero.diagonal_quotient_parameter D hD ⦋2⦌ h hh hI)
  intro c
  obtain ⟨w,hw⟩ := lift_class D (i₁ c)
  obtain ⟨z,hz,v,hv⟩ := hs w ((mem_fibreHomology_iff J D.algebras 1 w).mp ⟨c,hw.symm⟩)
  rw [symbols_eq] at hz
  obtain ⟨u,rfl⟩ := hz
  exact ⟨AdicCompletion.of I _ u, _, hw.symm.trans hv⟩

end Masullo.ADIV.PrimeComparison.HodgeTateForms
