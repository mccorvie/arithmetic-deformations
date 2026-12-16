module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateComparison
import Masullo.PartII.Chapter3.PrimewiseComparison.Imports
import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow

/-!
# Uniqueness of substitution on completed Adams diagonals

The extensionality arguments for fractions and their completions are
adapted from the private arguments of PrimewiseComparison, §II.3.7.1.
Here the input is flatness of the uncompleted target envelope. Passing
to joint completion preserves it by flatness of completion of a flat
module over a Noetherian ring.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory TauCeti PrimeComparison
open scoped nonZeroDivisors

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I
local notation "baseIdeal" p => Ideal.span {((p : ℕ) : A)} ⊔ G.I
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (N : Normalization G) (X : Chart G R)
local notation "P" => fun a : ℕ => MvPolynomial (Fin (a+1) × X.generators) A
local notation "K" => fun a => RingHom.ker (X.augmentation a)
local notation "E" => fun a => N.envelope (X.toric a) (K a)
local notation "coeff" => fun a : ℕ => RingHom.comp (algebraMap (P a) (E a)) (algebraMap A (P a))

private theorem fraction_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} {F : Subalgebra B (Localization S)} {f g : F →+* D}
    (h : f.comp (algebraMap B F) = g.comp (algebraMap B F))
    (hu : ∀ s : S, IsLeftRegular (g (algebraMap B F s.val))) : f = g := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj S (x : Localization S)
  have hx : x * algebraMap B F s.val = algebraMap B F b := Subtype.ext hb
  apply (hu s)
  show g (algebraMap B F s.val) * f x = g (algebraMap B F s.val) * g x
  calc
    _ = f (algebraMap B F s.val) * f x :=
      congrArg (· * f x) (RingHom.congr_fun h s.val).symm
    _ = f (algebraMap B F b) := by rw [mul_comm, ← map_mul, hx]
    _ = g (algebraMap B F b) := RingHom.congr_fun h b
    _ = _ := by rw [mul_comm, ← map_mul, hx]

private theorem normalization_ideal_flat (N : Normalization G) : Module.Flat A G.I := by
  rcases N.principal with h | ⟨h, hh, he⟩
  · rw [h]
    infer_instance
  · let f := LinearMap.toSpanSingleton A A h
    have hf : Function.Injective f := fun a b hab => (isLeftRegular_iff_isRegular.mp hh).right hab
    let e := LinearEquiv.ofInjective f hf ≪≫ₗ
      LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton h).trans he.symm)
    exact Module.Flat.of_linearEquiv e.symm

private theorem denoms_regular : N.denoms ≤ nonZeroDivisors A := by
  have : IsAdicComplete G.I A := N.complete
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : Module.Flat A G.I := normalization_ideal_flat N
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply isLeftRegular_iff_isRegular.mp
    apply (TauCeti.IsDerivedComplete.of_isAdicComplete (I := G.I) (M := A)).isLeftRegular_of_quotient
      G.locallyPrincipal.fg
    change IsLeftRegular (Ideal.Quotient.mk G.I (z : A))
    rw [map_intCast, isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (nonZeroDivisors.ne_zero hz)).mp
      (by simpa only [zsmul_eq_mul] using hy)
  · rintro _ ⟨⟨p, j⟩, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp (N.denom_regular p j))

private theorem fraction_adic_ext {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} (F : Subalgebra B (Localization S)) (I : Ideal B) (hI : I.FG)
    (J : Ideal D) [IsHausdorff J D] (b : B →+* D) (hc : I.map b ≤ J)
    (hu : ∀ s : S, IsLeftRegular (b s.val)) :
    let I' := I.map (algebraMap B F)
    ∀ f g : AdicCompletion I' F →+* D,
      f.comp (algebraMap B _) = b → g.comp (algebraMap B _) = b → f = g := by
  intro I' f g hf hg
  let i := algebraMap F (AdicCompletion I' F)
  have hb : i.comp (algebraMap B F) = algebraMap B (AdicCompletion I' F) := rfl
  have cont (k : AdicCompletion I' F →+* D) (hk : k.comp (algebraMap B _) = b) :
      I'.map i ≤ J.comap k := by
    rw [← Ideal.map_le_iff_le_comap]
    simpa only [I', Ideal.map_map, ← RingHom.comp_assoc i, hb, hk] using hc
  apply AdicCompletion.ringHom_ext (hI.map _) (cont f hf) (cont g hg)
  apply fraction_hom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, hb, hf, hg]
  · intro s
    exact (RingHom.congr_fun hg s.val).symm ▸ hu s

private theorem chart_envelope_ext {D : Type u} [CommRing D] (a : ℕ) (c : A →+* D)
    [IsHausdorff (G.I.map c) D] {f g : E a →+* D}
    (hg : g.comp (coeff a) = c)
    (hfg : f.comp (algebraMap (P a) (E a)) = g.comp (algebraMap (P a) (E a)))
    (hreg : ∀ d ∈ N.denoms, IsLeftRegular (c d)) : f = g := by
  let b := g.comp (algebraMap (P a) (E a))
  apply fraction_adic_ext (N.fractions (X.toric a) (K a)) (G.I.map (algebraMap A (P a)))
    (G.locallyPrincipal.fg.map _) (G.I.map c) b _ _ f g hfg rfl
  · rw [Ideal.map_map, RingHom.comp_assoc]
    exact (congrArg G.I.map hg).le
  · rintro ⟨_, d, hd, rfl⟩
    exact (RingHom.congr_fun hg d).symm ▸ hreg d hd

private theorem flat_map_completion {S : Type u} [CommRing S] [IsNoetherianRing A]
    (c : A →+* S) (hc : c.Flat) (I : Ideal A) :
    ((algebraMap S (AdicCompletion (I.map c) S)).comp c).Flat := by
  let := c.toAlgebra
  have : Module.Flat A S := hc
  have := adicCompletion_flat_of_flat I S
  let e := adicCompletionLinearEquivMap I S
  let D := AdicCompletion (I.map c) S
  let f := (algebraMap S D).comp c
  have he (x : A) (y : AdicCompletion I S) : e (x • y) = f x * e y := by
    rw [map_smul, RingHom.comp_apply, ← Algebra.smul_def]
    exact (IsScalarTower.algebraMap_smul S x (e y)).symm
  let := f.toAlgebra
  let a : AdicCompletion I S ≃ₗ[A] D := { e.toAddEquiv with map_smul' := he }
  exact Module.Flat.of_linearEquiv a.symm

variable {N X} {p : Nat.Primes}
local notation "Bₚ" => CompletedBase G p
local notation "HE" => fun a : ℕ => Ideal.map (algebraMap (P a) (E a))
  (Ideal.map (algebraMap A (P a)) (baseIdeal p))
local notation "Ep" => fun a : ℕ => AdicCompletion (HE a) (E a)
private theorem chart_joint_fg (a : ℕ) : (HE a).FG :=
  Ideal.FG.map (Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _) _

private theorem chart_joint_map (a : ℕ) {T : Type*} [CommRing T] (f : E a →+* T) :
    (HE a).map f = (baseIdeal p).map (f.comp (coeff a)) := by
  simp only [Ideal.map_map]

private def diagramBase (D : MarkedDiagram N X p) (a : SimplexCategory) : A →+* D.algebras.obj a :=
  (algebraMap Bₚ _).comp (algebraMap A Bₚ)
local notation "dIdeal" D:arg a:arg => Ideal.map (diagramBase D a) (baseIdeal p)

private theorem diagonal_complete_flat (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (ha : (coeff a.len).Flat) :
    IsAdicComplete (dIdeal D a) (D.algebras.obj a) ∧ (diagramBase D a).Flat := by
  let C := Ep a.len
  let T := D.algebras.obj a
  let f := (algebraMap (E a.len) C).comp (coeff a.len)
  let g := diagramBase D a
  let := f.toAlgebra
  let := g.toAlgebra
  let e := hD.choose a
  have eg : e.toRingHom.comp f = g := RingHom.ext (hD.choose_spec.1 a)
  let eA : C ≃ₐ[A] T := AlgEquiv.ofCommutes e (RingHom.congr_fun eg)
  have hI : (HE a.len).map (algebraMap (E a.len) C) = (baseIdeal p).map f := by
    simp only [Ideal.map_map, f]
  have hfg : (HE a.len).FG := chart_joint_fg (N := N) (X := X) (p := p) a.len
  have : IsAdicComplete ((baseIdeal p).map f) C :=
    hI ▸ (IsAdicComplete.map_algebraMap_iff _ C).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete (baseIdeal p) C := (IsAdicComplete.map_algebraMap_iff (S := C) (baseIdeal p) C).mp inferInstance
  have : IsAdicComplete (baseIdeal p) T := IsAdicComplete.of_linearEquiv (I := baseIdeal p) eA.toLinearEquiv
  refine ⟨(IsAdicComplete.map_algebraMap_iff (S := T) (baseIdeal p) T).mpr inferInstance, ?_⟩
  change g.Flat
  rw [← eg]
  have : IsNoetherianRing A := N.noetherian
  have hh : (baseIdeal p).map (coeff a.len) = HE a.len := (Ideal.map_map _ _).symm
  have hf := flat_map_completion (coeff a.len) ha (baseIdeal p)
  rw [hh] at hf
  exact hf.comp (RingHom.Flat.of_bijective e.bijective)

private theorem diagonal_ext (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) {T : Type u} [CommRing T] (J : Ideal T) [IsHausdorff J T]
    {f g : D.algebras.obj a →+* T} (c : A →+* T)
    (hbase : g.comp (diagramBase D a) = c) (hc : (baseIdeal p).map c ≤ J)
    (hreg : ∀ d ∈ N.denoms, IsLeftRegular (c d))
    (hpoly : f.comp (D.polynomialMap hD a) = g.comp (D.polynomialMap hD a)) : f = g := by
  let e := hD.choose a
  let i := algebraMap (E a.len) (Ep a.len)
  let j := e.toRingHom.comp i
  have hb : j.comp (coeff a.len) = diagramBase D a := RingHom.ext (hD.choose_spec.1 a)
  have hgc : (g.comp j).comp (coeff a.len) = c := (RingHom.comp_assoc _ _ _).trans
    ((congrArg g.comp hb).trans hbase)
  have : IsHausdorff (G.I.map c) T := IsHausdorff.of_le ((Ideal.map_mono le_sup_right).trans hc)
  have hE : f.comp j = g.comp j := chart_envelope_ext N X a.len c hgc hpoly hreg
  have hfg : (HE a.len).FG := chart_joint_fg (N := N) (X := X) (p := p) a.len
  have c' : (HE a.len).map (g.comp j) ≤ J := (chart_joint_map (p := p) a.len (g.comp j)).trans_le
    ((congrArg (baseIdeal p).map hgc).trans_le hc)
  have cg : ((HE a.len).map i).map (g.comp e.toRingHom) ≤ J :=
    (Ideal.map_map _ _).trans_le c'
  have cf : ((HE a.len).map i).map (f.comp e.toRingHom) ≤ J :=
    (Ideal.map_map _ _).trans_le (show (HE a.len).map (f.comp j) ≤ J from hE.symm ▸ c')
  have H := AdicCompletion.ringHom_ext hfg (Ideal.map_le_iff_le_comap.mp cf)
    (Ideal.map_le_iff_le_comap.mp cg) hE
  exact RingHom.ext fun x => (congrArg f (e.apply_symm_apply x)).symm.trans
    ((RingHom.congr_fun H (e.symm x)).trans (congrArg g (e.apply_symm_apply x)))

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {X' : Chart G R'}

/-- Substitutions of completed Adams diagonals agree if they agree on
the unraised coordinates. Flatness is needed only before completion. -/
public theorem adams_ext (D : MarkedDiagram N X p) (D' : MarkedDiagram N X' p)
    (hD : D.IsAdamsDiagonal) (hD' : D'.IsAdamsDiagonal) (a b : SimplexCategory)
    (hflat : ((algebraMap (MvPolynomial (Fin (b.len+1) × X'.generators) A)
      (N.envelope (X'.toric b.len) (RingHom.ker (X'.augmentation b.len)))).comp
        (algebraMap A (MvPolynomial (Fin (b.len+1) × X'.generators) A))).Flat)
    {f g : D.algebras.obj a ⟶ D'.algebras.obj b}
    (hx : ∀ i, f.hom (D.polynomialMap hD a (MvPolynomial.X i)) =
      g.hom (D.polynomialMap hD a (MvPolynomial.X i))) : f = g := by
  let T := D'.algebras.obj b
  let c := diagramBase D' b
  let J := (baseIdeal p).map c
  let := c.toAlgebra
  have : Module.Flat A T := (diagonal_complete_flat D' hD' b hflat).2
  have : IsAdicComplete J T := (diagonal_complete_flat D' hD' b hflat).1
  have he : f.hom.toRingHom = g.hom.toRingHom := by
    apply diagonal_ext D hD a J c (RingHom.ext fun x => g.hom.commutes _) le_rfl
    · intro d hd
      exact ((isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat (S := T)).isLeftRegular
    · apply MvPolynomial.ringHom_ext _ hx
      intro x
      exact (congrArg f.hom (hD.choose_spec.1 a x)).trans ((f.hom.commutes _).trans
        (((congrArg g.hom (hD.choose_spec.1 a x)).trans (g.hom.commutes _)).symm))
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun he))


variable (N X) in
/-- The polynomial coordinates also determine any map from the uncompleted
site envelope to a completed diagonal, before forming the derived limit. -/
public theorem envelope_to_adams_ext (a : ℕ)
    (D' : MarkedDiagram N X' p) (hD' : D'.IsAdamsDiagonal) (b : SimplexCategory)
    (hflat : ((algebraMap (MvPolynomial (Fin (b.len+1) × X'.generators) A)
      (N.envelope (X'.toric b.len) (RingHom.ker (X'.augmentation b.len)))).comp
        (algebraMap A (MvPolynomial (Fin (b.len+1) × X'.generators) A))).Flat)
    {f g : E a →+* D'.algebras.obj b}
    (hg : g.comp (coeff a) = (algebraMap Bₚ _).comp (algebraMap A Bₚ))
    (he : f.comp (algebraMap (P a) (E a)) = g.comp (algebraMap (P a) (E a))) : f = g := by
  let T := D'.algebras.obj b
  let c := diagramBase D' b
  let := c.toAlgebra
  have : Module.Flat A T := (diagonal_complete_flat D' hD' b hflat).2
  have : IsAdicComplete ((baseIdeal p).map c) T := (diagonal_complete_flat D' hD' b hflat).1
  have : IsHausdorff (G.I.map c) T := IsHausdorff.of_le (Ideal.map_mono (show G.I ≤ baseIdeal p from le_sup_right))
  apply chart_envelope_ext N X a c hg he
  intro d hd
  exact ((isRegular_iff_mem_nonZeroDivisors.mpr
    (denoms_regular N hd)).isSMulRegular.of_flat (S := T)).isLeftRegular

end Masullo.ADIV.Interpolation.HodgeTateSpectral
