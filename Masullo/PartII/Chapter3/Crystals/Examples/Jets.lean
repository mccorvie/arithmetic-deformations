module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part II, Chapter 3.

ADIV Example 4.1.3. Evaluation of finite chart rings on nilpotent lists. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open scoped nonZeroDivisors
open DiagonalChart
section

private theorem completion_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {J : Ideal B} (hJ : J.FG) (n : ℕ) {f g : AdicCompletion J B →+* D}
    (hf : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker f)
    (hg : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker g)
    (h : f.comp (algebraMap B _) = g.comp (algebraMap B _)) : f = g := by
  ext x
  let q := AdicCompletion.evalₐ J n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (q x)
  have he : x - algebraMap B (AdicCompletion J B) b ∈ RingHom.ker q.toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hb.symm.trans (AdicCompletion.evalₐ_of J n b).symm)
  have hker : RingHom.ker q.toRingHom = (J ^ n).map (algebraMap B (AdicCompletion J B)) :=
    AdicCompletion.ker_evalₐ_eq_map_powTC hJ n
  rw [hker] at he
  have hfx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hf he)
  have hgx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hg he)
  exact hfx.trans ((RingHom.congr_fun h b).trans hgx.symm)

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

private theorem regular_int {D : Type*} [CommRing D] [IsAddTorsionFree D]
    {m : ℤ} (hm : m ≠ 0) : IsLeftRegular (m : D) := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx => ?_
  rw [← zsmul_eq_mul] at hx
  have h : m.natAbs • x = 0 := by
    rcases Int.natAbs_eq m with hp | hn
    · rwa [hp, natCast_zsmul] at hx
    · rwa [hn, neg_zsmul, neg_eq_zero, natCast_zsmul] at hx
  exact (nsmul_eq_zero_iff_right (Int.natAbs_ne_zero.mpr hm)).mp h

private theorem regular_denoms {A D : Type*} [CommRing A] [CommRing D] [IsAddTorsionFree D]
    {G : GlobalPrism A} (N : Normalization G) {β : A →+* D} (hβ : G.I ^ 2 ≤ RingHom.ker β) :
    N.denoms ≤ (nonZeroDivisors D).comap β.toMonoidHom := by
  rw [Normalization.denoms]
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨k, hk, rfl⟩
    show β (k : A) ∈ nonZeroDivisors D
    rw [map_intCast, mem_nonZeroDivisors_iff_left]
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp
      (regular_int (mem_nonZeroDivisors_iff_ne_zero.mp hk))
  · rintro _ ⟨⟨p, j⟩, rfl⟩
    have he : N.denom p j - (p.val : A) ∈ G.I := by
      rw [Normalization.denom]
      induction j with
      | zero => exact Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
      | succ j ih =>
        rw [Function.iterate_succ_apply', ← map_natCast (G.phi p), ← map_sub]
        exact Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) ih
    have hz := RingHom.mem_ker.mp (hβ (Ideal.pow_mem_pow he 2))
    rw [map_pow, map_sub, map_natCast] at hz
    have h : IsLeftRegular (p.val : D) := by
      simpa only [Int.cast_natCast] using
        (regular_int (D := D) (Int.ofNat_ne_zero.mpr p.property.ne_zero))
    show β (N.denom p j) ∈ nonZeroDivisors D
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    apply (h.pow 2).mul_left_eq_zero_iff.mp
    linear_combination x * hz + (2 * (p.val : D) - β (N.denom p j)) * hx

private theorem unique_extension {P D : Type*} [CommRing P] [CommRing D]
    {S : Submonoid P} (F : Subalgebra P (Localization S)) (I : Ideal P) (hI : I.FG)
    (t : P →+* D) (ht : I ^ 2 ≤ RingHom.ker t)
    (hu : ∀ s : S, IsLeftRegular (t s.val)) :
    let J := I.map (algebraMap P F)
    ∀ f g : AdicCompletion J F →+* D,
      f.comp (algebraMap P _) = t → g.comp (algebraMap P _) = t → f = g := by
  intro J f g hf hg
  let i : F →+* AdicCompletion J F := algebraMap F _
  have hi : i.comp (algebraMap P F) = algebraMap P (AdicCompletion J F) :=
    (IsScalarTower.algebraMap_eq P F (AdicCompletion J F)).symm
  rw [← hi, ← RingHom.comp_assoc] at hf hg
  apply completion_hom_ext (hI.map _) 2
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker,
      ← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hf]
    exact ht
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker,
      ← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
    exact ht
  · exact fraction_hom_ext (hf.trans hg.symm) fun s =>
      (RingHom.congr_fun hg s.val).symm ▸ hu s

end

variable {B : CrystalSpace.{0}} (C : DiagonalChart B.toBase)
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization

/-- Full affine chart at base precision two and diagonal precision four. -/
@[expose] public def site (a : SimplexCategory) : PrismaticOpen B.normalization B.toBase :=
  ⟨((C,a),(2,4)),⊤⟩

/-- Sections at this precision. -/
@[expose, reducible] public def R (a : SimplexCategory) := (O).obj (op (site C a))

/-- Reindexing of a list. -/
@[expose] public def arr {a b : SimplexCategory} (θ : a ⟶ b) :
    op (site C a) ⟶ op (site C b) :=
  Quiver.Hom.op (show site C b ⟶ site C a from ⟨((𝟙 C,θ),𝟙 _),le_top⟩)

/-- The induced substitution on sections. -/
@[expose] public def face {a b : SimplexCategory} (θ : a ⟶ b) : R C a →+* R C b :=
  ((O).map (arr C θ)).hom

/-- The sections of the affine chart identify with the coefficient ring. -/
@[expose] public def coeff (a : SimplexCategory) :
    R C a ≃+* C.coefficient a.len B.normalization 2 4 :=
  (Scheme.ΓSpecIso (CommRingCat.of (C.coefficient a.len B.normalization 2 4))).commRingCatIsoToRingEquiv

/-- Polynomial representatives as sections. -/
@[expose] public def poly (a : SimplexCategory) :
    MvPolynomial (Fin (a.len+1) × C.V) B.ring →+* R C a :=
  (coeff C a).symm.toRingHom.comp
    ((Ideal.Quotient.mk _).comp (C.polynomialMap a.len B.normalization))

variable {C} {a b : SimplexCategory} {H : Type} [CommRing H]

/-- Prescribed values of a section map on the polynomial presentation. -/
@[expose] public def Values (α : R C a →+* H) (β : B.ring →+* H)
    (v : Fin (a.len+1) → C.V → H) : Prop :=
  α.comp (poly C a) = MvPolynomial.eval₂Hom β (fun i => v i.1 i.2)

variable {α : R C a →+* H} {β : B.ring →+* H} {v : Fin (a.len+1) → C.V → H}

public theorem Values.post {D : Type} [CommRing D] (h : Values α β v) (σ : H →+* D) :
    Values (σ.comp α) (σ.comp β) (fun i j => σ (v i j)) := by
  unfold Values at *
  rw [RingHom.comp_assoc, h]
  apply MvPolynomial.ringHom_ext
  · intro z; simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
  · intro z; simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']

public theorem Values.unique [IsAddTorsionFree H] {γ : R C a →+* H}
    (h : Values α β v) (k : Values γ β v) (hβ : B.prism.I ^ 2 ≤ RingHom.ker β) :
    α = γ := by
  let P := MvPolynomial (Fin (a.len+1) × C.V) B.ring
  let t : P →+* H := MvPolynomial.eval₂Hom β (fun i => v i.1 i.2)
  have ht : t.comp (algebraMap B.ring P) = β := RingHom.ext fun z =>
    MvPolynomial.eval₂Hom_C _ _ z
  have eq : α.comp (coeff C a).symm.toRingHom = γ.comp (coeff C a).symm.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    refine unique_extension (B.normalization.fractions (C.polynomialLambda a.len B.normalization)
      (C.kernel a.len)) (B.prism.I.map (algebraMap B.ring P))
      (B.prism.locallyPrincipal.fg.map _) t ?_ ?_ _ _ h k
    · rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ht]
      exact hβ
    · intro s
      obtain ⟨d, hd, he⟩ := s.property
      rw [← he]
      change IsLeftRegular (t.comp (algebraMap B.ring P) d)
      rw [ht, isLeftRegular_iff_right_eq_zero_of_mul]
      exact mem_nonZeroDivisors_iff_left.mp (regular_denoms B.normalization hβ hd)
  exact RingHom.ext fun z => by
    obtain ⟨w, rfl⟩ := (coeff C a).symm.surjective z
    exact RingHom.congr_fun eq w


public theorem coeff_poly (z : MvPolynomial (Fin (a.len+1) × C.V) B.ring) :
    coeff C a (poly C a z) = Ideal.Quotient.mk _ (C.polynomialMap a.len B.normalization z) :=
  (coeff C a).apply_symm_apply _

public theorem Values.face {γ : R C b →+* H} {w : Fin (b.len+1) → C.V → H}
    (h : Values γ β w) (θ : a ⟶ b) :
    Values (γ.comp (Torus.face C θ)) β (fun i => w (θ.toOrderHom i)) := by
  let f := coefficientMap B.normalization C.refines_refl θ (le_refl 2) (le_refl 4)
  have hf : (coeff C b).toRingHom.comp (Torus.face C θ) = f.comp (coeff C a).toRingHom :=
    (AffineCharts.spec_square (CommRingCat.ofHom f) f (RingHom.id _)).mpr rfl
  have he : (Torus.face C θ).comp (poly C a) =
      (poly C b).comp (substitution C.refines_refl θ).toRingHom := by
    apply RingHom.ext
    intro z
    apply (coeff C b).injective
    refine (RingHom.congr_fun hf (poly C a z)).trans ?_
    change f (coeff C a (poly C a z)) = coeff C b (poly C b _)
    rw [coeff_poly, coeff_poly]
    exact congrArg (Ideal.Quotient.mk (C.precisionIdeal b.len B.normalization 2 4)) (RingHom.congr_fun
      (envelopeMap_exists B.normalization C.refines_refl θ).exists.choose_spec z)
  unfold Values at *
  rw [RingHom.comp_assoc, he, ← RingHom.comp_assoc, h]
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, substitution, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
  · rintro ⟨i,v⟩
    have hv : (⟨(B.scheme.presheaf.map (homOfLE C.refines_refl.subset).op) v.val,
        C.refines_refl.members _ v.property⟩ : C.V) = v := by
      apply Subtype.ext
      exact congrArg (fun k => k v.val) (B.scheme.presheaf.map_id (op C.U))
    simp only [RingHom.comp_apply, substitution, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', hv]

public theorem values_exists [Algebra ℚ H] (hβ : B.prism.I ^ 2 ≤ RingHom.ker β)
    (hv : C.kernel a.len ^ 4 ≤ RingHom.ker
      (MvPolynomial.eval₂Hom β (fun i : Fin (a.len+1) × C.V => v i.1 i.2))) :
    ∃ α : R C a →+* H, Values α β v := by
  let t := MvPolynomial.eval₂Hom β (fun i : Fin (a.len+1) × C.V => v i.1 i.2)
  let w := Ideal.Quotient.lift _ t hv
  let l := (Algebra.TensorProduct.lift (algebraMap ℚ H).toIntAlgHom w.toIntAlgHom
    (fun _ _ => Commute.all ..)).toRingHom
  let g := l.comp (C.rationalJet a.len B.normalization 4)
  have he : g.comp (C.polynomialMap a.len B.normalization) = t := by
    apply RingHom.ext
    intro x
    refine (congrArg l (RingHom.congr_fun
      (C.jet_exists a.len B.normalization 4).exists.choose_spec x)).trans ?_
    exact (Algebra.TensorProduct.lift_tmul (algebraMap ℚ H).toIntAlgHom w.toIntAlgHom
      (fun _ _ => Commute.all ..) 1 (Ideal.Quotient.mk _ x)).trans
      (by rw [map_one, one_mul]; rfl)
  have hk : C.precisionIdeal a.len B.normalization 2 4 ≤ RingHom.ker g := by
    refine sup_le ?_ (le_trans Ideal.mul_le_right ?_)
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
      have hb : g.comp (algebraMap B.ring _) = β := RingHom.ext fun z =>
        (RingHom.congr_fun he (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ z)
      rw [hb]
      exact hβ
    · intro x hx
      exact RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp hx)).trans (map_zero _))
  refine ⟨(Ideal.Quotient.lift _ g hk).comp (coeff C a).toRingHom, ?_⟩
  apply RingHom.ext
  intro x
  change Ideal.Quotient.lift _ g hk (coeff C a (poly C a x)) = _
  rw [coeff_poly]
  exact RingHom.congr_fun he x

end Masullo.ADIV.Torus
