module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre
import Masullo.GeneralBases.PDPoly
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import StacksFrontier.RingTheory.DividedPowers.Polynomial.SetIndexedReindex
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-!
# Integer flatness of the divided power truncations

Complete, Lemma II.1.3.3.1, pp. 145–146, lines 12155–12164.
This isolates the coordinate argument private to ADIV v1, `Sec3a`. On a polynomial
model one tests saturation on the coefficients of divided monomials. Flat base
change and localization then give saturation on the chart, including when the
equations only admit regular generators locally. No Adams envelope is needed here.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline
open scoped TensorProduct AlgebraicGeometry

universe u

section Truncation

open DividedPowers
open scoped Pointwise

private theorem hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{u}}
    (f g : DPMorphism Q.object.dividedPowers T.dividedPowers)
    (h : f.toRingHom.comp Q.algebraMap.toRingHom = g.toRingHom.comp Q.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext Q T f g _ h
  apply DPMorphism.ext
  funext x
  change f.toRingHom (Q.structureMap.toRingHom x) = g.toRingHom (Q.structureMap.toRingHom x)
  rw [← Q.algebraMap_comp]
  exact RingHom.congr_fun h (i x)

private theorem flat_saturated {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ (k : ℕ), k ≠ 0 → ∀ x : B, k • x ∈ J → x ∈ J) :
    Module.Flat ℤ (B ⧸ J) := by
  have : HasUniqueDiv (B ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun k hk => by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k hk x
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) k x).trans hz)))
  infer_instance

private theorem saturated_of_flat {B : Type*} [CommRing B] (J : Ideal B)
    (hf : Module.Flat ℤ (B ⧸ J)) (k : ℕ) (hk : k ≠ 0) (x : B) (hx : k • x ∈ J) : x ∈ J := by
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ) (M := B ⧸ J))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (nsmul_eq_zero_iff_right hk).mp
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

private theorem polynomial_saturated {K : Type*} [CommRing K] [IsAddTorsionFree K] (d n k : ℕ)
    (hk : k ≠ 0) (b : PDPoly K d) (hb : k • b ∈ (PDPoly.gamma K d).pdFiltration n) :
    b ∈ (PDPoly.gamma K d).pdFiltration n := by
  have coeff (y : PDPoly K d) : y ∈ (PDPoly.gamma K d).pdFiltration n ↔
      ∀ a : Fin d →₀ ℕ, a.degree < n → (PDPoly.basis K d).repr y a = 0 := by
    have e := congrArg (fun W : Submodule K (PDPoly K d) => y ∈ W)
      (PDPoly.pdFiltration_eq_span K d n)
    refine (Iff.of_eq e).trans ((PDPoly.basis K d).mem_span_image.trans
      (Finsupp.support_subset_iff.trans ?_))
    simp only [Set.mem_ofPred_eq, not_le]
  apply (coeff b).mpr
  intro a ha
  apply (nsmul_eq_zero_iff_right hk).mp
  simpa only [map_nsmul, Finsupp.smul_apply] using (coeff _).mp hb a ha

private theorem eq_filtration_of_ideal {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {I J : Ideal B} (h : I = J) (γ : DividedPowers I) (δ : DividedPowers J) :
    γ.pdFiltration = δ.pdFiltration := by
  subst J
  congr 1
  apply γ.ext δ
  intro n x hx
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero n) (AddCommute.all _ _)
  simp only [nsmul_eq_mul, factorial_mul_dpow_eq_pow _ hx]

-- Reindex the polynomial model by Fin d so the divided monomial basis applies.
private theorem model_flat {K : DividedPowerRing.{u}} [IsAddTorsionFree K] (hK : K.ideal = ⊥) (d n : ℕ) :
    let Q := polynomialModelEnvelopeX (A := K) (ULift.{u} (Fin d))
    Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let e := setIndexedDividedPowerPolynomialReindexEquiv K (Equiv.ulift : W ≃ Fin d)
  let γ := setIndexedDividedPowerPolynomialDividedPowers K W
  let δ := setIndexedDividedPowerPolynomialDividedPowers K (Fin d)
  have he := (setIndexedDividedPowerPolynomialReindexEquiv_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hi := (setIndexedDividedPowerPolynomialReindexEquiv_symm_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hJ : dividedPowerPolynomialIdeal K.ideal (Fin d) = PDPoly.augIdeal K d := by
    rw [dividedPowerPolynomialIdeal, hK, Ideal.map_bot, ← Ideal.zero_eq_bot, zero_add]
    refine (positiveIdeal_eq_span_variableMonomials K (Fin d)).trans ?_
    refine Eq.trans ?_ (PDPoly.augIdeal_eq_span K d).symm
    apply congrArg (Ideal.span (α := PDPoly K d))
    ext x
    simp only [Set.mem_ofPred_eq, Nat.pos_iff_ne_zero, PDPoly.dpow_X]
    rfl
  have : IsAddTorsionFree (PDPoly K d) := (PDPoly.basis K d).isAddTorsionFree
  have heq := eq_filtration_of_ideal (B := PDPoly K d) hJ δ (PDPoly.gamma K d)
  apply flat_saturated (γ.pdFiltration n)
  intro k hk x hx
  have hx' : k • e x ∈ δ.pdFiltration n := (map_nsmul e k x) ▸
    Ideal.map_le_iff_le_comap.mp he hx
  have hm : e x ∈ δ.pdFiltration n := by
    have hm (y : PDPoly K d) := congrArg (fun t : ℕ → Ideal (PDPoly K d) => y ∈ t n) heq
    exact (hm _).mpr (polynomial_saturated d n k hk _ ((hm _).mp hx'))
  exact (e.symm_apply_apply x) ▸ Ideal.map_le_iff_le_comap.mp hi hm

-- Over the zero base PD ideal the image of the equations generates the PD ideal.
private theorem ideal_minimal {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) {H : Ideal Q.object}
    (hH : IsSubDPIdeal Q.object.dividedPowers H) (hJ : J.map Q.algebraMap.toRingHom ≤ H) :
    Q.object.ideal ≤ H := by
  classical
  let T := DividedPowerRing.of Q.object H (hH.dividedPowers Q.object.dividedPowers)
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := Q.structureMap.toRingHom) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) Q.algebraMap.toRingHom hJ
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ Q.algebraMap_comp⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = Q.algebraMap.toRingHom := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))
  let incl : DPMorphism T.dividedPowers Q.object.dividedPowers := .mk' (hH.isDPMorphism _)
  have he : incl.comp v.val = DPMorphism.id _ := hom_ext_pd Q _ _ hv
  intro x hx
  have hx' := v.val.ideal_comp (Ideal.mem_map_of_mem v.val.toRingHom hx)
  have h : v.val.toRingHom x = x := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x
  exact h ▸ hx'

private theorem base_change_filtration {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {i : K →+* B} {i' : K →+* B'} {J : Ideal B} {J' : Ideal B'}
    {hle : K.ideal.map i ≤ J} {hle' : K.ideal.map i' ≤ J'}
    (Q : DividedPowerEnvelope K i J hle) (Q' : DividedPowerEnvelope K i' J' hle')
    (hc : i' = (algebraMap B B').comp i) (hj : J' = J.map (algebraMap B B')) (n : ℕ) :
    (Q.object.dividedPowers.pdFiltration n).map (envelopeAlgebraMapHom Q Q' hc hj.ge).toRingHom =
      Q'.object.dividedPowers.pdFiltration n := by
  let g := envelopeAlgebraMapHom Q Q' hc hj.ge
  apply g.isDPMorphism.map_pdFiltration_eq
  apply le_antisymm g.ideal_comp
  apply ideal_minimal hK Q' (isSubDPIdeal_map g.isDPMorphism)
  have he : Q'.algebraMap.toRingHom.comp (algebraMap B B') = g.toRingHom.comp Q.algebraMap.toRingHom :=
    (RingHom.ext (envelopeAlgebraMapHom_algebraMap Q Q' hc hj.ge)).symm
  refine (congrArg (Ideal.map Q'.algebraMap.toRingHom) hj).le.trans ?_
  rw [Ideal.map_map, he, ← Ideal.map_map]
  exact Ideal.map_mono Q.algebraMap.ideal_comp

-- The flat coordinate map induces a flat map on envelopes, then on truncations.
private theorem local_quotient_flat {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {d : ℕ} (t : ULift.{u} (Fin d) → B)
    (ht : (MvPolynomial.aeval t : MvPolynomial _ K →ₐ[K] B).toRingHom.Flat)
    {J : Ideal B} (hj : J = K.ideal.map (algebraMap K B) ⊔ Ideal.span (Set.range t))
    {hle : K.ideal.map (algebraMap K B) ≤ J} (Q : DividedPowerEnvelope K (algebraMap K B) J hle)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let B₁ := MvPolynomial W K
  let : Algebra B₁ B := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower K B₁ B := IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval t).commutes a).symm
  have : Module.Flat B₁ B := ht
  let Q₁ := polynomialModelEnvelopeX (A := K) W
  have hi := IsScalarTower.algebraMap_eq K B₁ B
  have hJJ := map_polynomialModelIdeal_aeval t hj
  let g := envelopeAlgebraMapHom Q₁ Q hi hJJ.ge
  let : Algebra B₁ Q₁.object := Q₁.algebraMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := exists_envelope_tensor_equiv_of_flat Q₁ Q hi hJJ
  have hcomp : e.toRingHom.comp (algebraMap Q₁.object (Q₁.object ⊗[B₁] B)) = g.toRingHom := by
    ext x
    change e (x ⊗ₜ[B₁] 1) = g.toRingHom x
    rw [he, map_one, mul_one]
  have hg : g.toRingHom.Flat := hcomp ▸ (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat Q₁.object (Q₁.object ⊗[B₁] B))).comp (RingHom.Flat.of_bijective e.bijective)
  let I := Q₁.object.dividedPowers.pdFiltration n
  have heq := base_change_filtration hK Q₁ Q hi hJJ n
  rw [← heq]
  let j := Ideal.quotientMap (I.map g.toRingHom) g.toRingHom Ideal.le_comap_map
  have h : (algebraMap ℤ (Q₁.object ⧸ I)).Flat := RingHom.flat_algebraMap_iff.mpr (model_flat hK d n)
  apply RingHom.flat_algebraMap_iff.mp
  exact (Subsingleton.elim (j.comp (algebraMap ℤ _)) (algebraMap ℤ _)) ▸
    h.comp (RingHom.flat_quotientMap g.toRingHom hg I)

/-- The ordinary PD filtration quotients are flat over the integers on a flat-coordinate cover. -/
private theorem quotient_flat_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {J : Ideal B} {hle : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hle) (hc : HasLocalFlatCoordinates (A := K) J)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let I := Q.object.dividedPowers.pdFiltration n
  apply flat_saturated I
  intro k hk x hx
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hle b)
    let g := envelopeMapOfAlgebra le_rfl Q Q'
    let : Algebra Q.object Q'.object := g.toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl Q Q'
    obtain ⟨hf, hr⟩ := exists_ulift_coordinates t ht
    have hflat := local_quotient_flat hK (t ∘ ULift.down) hf (by rwa [hr]) Q' n
    have hmap : I.map (algebraMap Q.object Q'.object) = Q'.object.dividedPowers.pdFiltration n :=
      base_change_filtration hK Q Q' (IsScalarTower.algebraMap_eq K B B') rfl n
    have hx' : algebraMap Q.object Q'.object x ∈ I.map (algebraMap Q.object Q'.object) := by
      rw [hmap]
      apply saturated_of_flat _ hflat k hk
      rw [← map_nsmul, ← hmap]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨_, ⟨j, rfl⟩, hh⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (Q.algebraMap.toRingHom b)) Q'.object I x).mp hx'
    exact ⟨j, hh⟩
  · exact ⟨n, I.mul_mem_right x (Q.object.dividedPowers.pow_le_pdFiltration n
      (Ideal.pow_mem_pow (Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)) n))⟩

end Truncation

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (C : DiagonalChart f) (a : ℕ)

local notation "A₀" => A ⧸ G.I
local notation "ι" => Fin (a + 1) × {v // v ∈ C.V}
local notation "P₀" => MvPolynomial ι A₀

section

private theorem polynomial_local_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

private theorem chart_local_coordinates [Smooth f] :
    HasLocalFlatCoordinates (A := botDPRing A₀) (B := MvPolynomial ι (botDPRing A₀))
      (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U) (fun i : ι => i.2.val))) := by
  let R := Γ(X, C.U)
  let := (openScalars f C.U).toAlgebra
  let ev : P₀ →ₐ[A₀] R := MvPolynomial.aeval fun i : ι => i.2.val
  have hs : (openScalars f C.U).Smooth :=
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  have hsur : Function.Surjective ev := by
    intro y
    obtain ⟨z, hz⟩ := C.generates y
    refine ⟨MvPolynomial.rename (fun v : C.V => (0, v)) z, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz
  exact polynomial_local_coordinates (K := botDPRing A₀) rfl (openScalars f C.U) hs _ hsur

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. In the proof on p. 146, the quotient of the
ordinary PD envelope by divided order `r` is integer-torsion-free. Here this is
expressed as flatness over ℤ on the smooth polynomial charts of ADIV. -/
theorem pdTruncation_flat (N : Normalization G) [Smooth f] (r : ℕ) :
    Module.Flat ℤ ((C.pdEnvelope a).object ⧸
      (C.pdEnvelope a).object.dividedPowers.pdFiltration r) := by
  have : IsAddTorsionFree (botDPRing A₀) := N.torsionFree
  exact quotient_flat_coordinates (K := botDPRing A₀) rfl (C.pdEnvelope a)
    (chart_local_coordinates C a) r

end Masullo.ADIV.DiagonalChart
