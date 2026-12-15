module

public import Masullo.PartII.Chapter3.Completed.ChartSubstitutions
import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion_Imports

/-! Complete, Part II, Chapter 1.

ADIV v1, §3.2. Uniform cofinality and the fibre of a completed chart. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Derived extension of scalars along A → A/I. -/
@[expose] def derivedReduction (G : GlobalPrism A) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)).functor

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. For an ordinary scalar-extension map in degree
zero, precompose with the comparison from derived tensor product. -/
@[expose] def liftReduction {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ T) :
    (derivedReduction G).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (DerivedCategory.singleFunctor _ 0).obj T :=
  let q := Ideal.Quotient.mk G.I
  let F := ModuleCat.extendScalars.{u,u,u} q
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  τ.app ((CochainComplex.singleFunctor _ 0).obj M) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app M) ≫
    (DerivedCategory.singleFunctor _ 0).map k

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The finite exceptional primes in (II.1.2.1.6)
and their multiplicities give an integer independent of the presentation. -/
@[expose] def cofinalConstant (h : G.IsICrystalline) (r : ℕ+) : ℕ :=
  (r.val - 1).factorial * ∏ p ∈ (h r.val r.property).toFinset, p.val ^ (r.val - 1)

section EnvelopeHelpers

private theorem envelope_exists {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u}) (b : B →+* T)
    (hb : L.map b ≤ T.ideal)
    (ha : R₀.dividedPowers.IsDPMorphism T.dividedPowers (b.comp g)) :
    ∃ k : E.object →+* T, k.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism T.dividedPowers k := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom g hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem envelope_hom_ext {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

private theorem isDPMorphism_bot {R₀ : Type u} [CommRing R₀] (T : DividedPowerRing.{u})
    (h : (botDPRing R₀) →+* T) :
    (botDPRing R₀).dividedPowers.IsDPMorphism T.dividedPowers h := by
  refine ⟨?_, ?_⟩
  · exact (Ideal.map_bot (f := h)).le.trans bot_le
  · intro n x hx
    have hx0 : x = 0 := Ideal.mem_bot.mp hx
    subst hx0
    by_cases hn : n = 0
    · subst hn
      rw [(botDPRing R₀).dividedPowers.dpow_zero (Ideal.zero_mem _), map_one,
        map_zero, T.dividedPowers.dpow_zero (Ideal.zero_mem _)]
    · rw [(botDPRing R₀).dividedPowers.dpow_eval_zero hn, map_zero,
        T.dividedPowers.dpow_eval_zero hn]

private theorem dp_hom_eq_of_comp_eq_of_isAddTorsionFree
    {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B]
    {g : (botDPRing R₀) →+* B} {L : Ideal B} {hL : (botDPRing R₀).ideal.map g ≤ L}
    (E : DividedPowerEnvelope (botDPRing R₀) g L hL)
    {T : Type u} [CommRing T] [IsAddTorsionFree T]
    {f₁ f₂ : E.object →+* T}
    (h : f₁.comp E.algebraMap.toRingHom = f₂.comp E.algebraMap.toRingHom) : f₁ = f₂ := by
  let S : Subring E.object := RingHom.eqLocus f₁ f₂
  let I_S : Ideal S := E.object.ideal.comap S.subtype
  have hdp_mem : ∀ (n : ℕ) (x : S), E.object.dividedPowers.dpow n x.val ∈ S := by
    intro n x
    by_cases hx : x.val ∈ E.object.ideal
    · change f₁ (E.object.dividedPowers.dpow n x.val) = f₂ (E.object.dividedPowers.dpow n x.val)
      have hmul : n.factorial • f₁ (E.object.dividedPowers.dpow n x.val) =
          n.factorial • f₂ (E.object.dividedPowers.dpow n x.val) := by
        rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul,
          E.object.dividedPowers.factorial_mul_dpow_eq_pow hx, map_pow, map_pow]
        exact congrArg (· ^ n) x.property
      apply sub_eq_zero.mp
      apply (nsmul_eq_zero_iff_right (Nat.factorial_ne_zero n)).mp
      rw [smul_sub, sub_eq_zero]
      exact hmul
    · rw [E.object.dividedPowers.dpow_null hx]
      exact S.zero_mem
  let δ : DividedPowers I_S :=
    { dpow := fun n x => ⟨E.object.dividedPowers.dpow n x.val, hdp_mem n x⟩
      dpow_null := fun {n x} hx => Subtype.ext (E.object.dividedPowers.dpow_null hx)
      dpow_zero := fun {x} hx => Subtype.ext (E.object.dividedPowers.dpow_zero hx)
      dpow_one := fun {x} hx => Subtype.ext (E.object.dividedPowers.dpow_one hx)
      dpow_mem := fun {n x} hn hx => E.object.dividedPowers.dpow_mem hn hx
      dpow_add := fun {n x y} hx hy => Subtype.ext (by
        change E.object.dividedPowers.dpow n (x.val + y.val) =
          S.subtype (∑ k ∈ Finset.antidiagonal n,
            (⟨E.object.dividedPowers.dpow k.1 x.val, hdp_mem k.1 x⟩ *
             ⟨E.object.dividedPowers.dpow k.2 y.val, hdp_mem k.2 y⟩ : S))
        rw [map_sum]
        exact E.object.dividedPowers.dpow_add hx hy)
      dpow_mul := fun {n a x} hx => Subtype.ext (E.object.dividedPowers.dpow_mul hx)
      mul_dpow := fun {m n x} hx => Subtype.ext (by
        have h := E.object.dividedPowers.mul_dpow (m := m) (n := n) (x := x.val) hx
        exact h)
      dpow_comp := fun {m n x} hn hx => Subtype.ext (by
        have h := E.object.dividedPowers.dpow_comp (m := m) (n := n) (x := x.val) hn hx
        exact h) }
  let S_dp : DividedPowerRing.{u} := .of S I_S δ
  have hsub_dp : S_dp.dividedPowers.IsDPMorphism E.object.dividedPowers S.subtype :=
    ⟨Ideal.map_comap_le, fun {_} _ _ => rfl⟩
  let bS : B →+* S_dp :=
    E.algebraMap.toRingHom.codRestrict S (fun x => RingHom.congr_fun h x)
  have hbS : L.map bS ≤ S_dp.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
  obtain ⟨s, hs_comp, hs_dp⟩ := envelope_exists E S_dp bS hbS (isDPMorphism_bot S_dp _)
  have hcomp_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers (S.subtype.comp s) :=
    ⟨by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono hs_dp.1).trans hsub_dp.1,
     fun {n} x hx => by
        exact (hsub_dp.2 (s x) (hs_dp.1 (Ideal.mem_map_of_mem s hx))).trans
          (congrArg S.subtype (hs_dp.2 x hx))⟩
  have hid_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers (RingHom.id E.object) :=
    ⟨by rw [Ideal.map_id], fun {_} _ _ => rfl⟩
  have hid : S.subtype.comp s = RingHom.id E.object := by
    apply envelope_hom_ext E E.object hcomp_dp hid_dp
    rw [RingHom.comp_assoc, hs_comp, RingHom.id_comp]
    ext x
    rfl
  ext y
  have hy : y = (s y).val := (RingHom.congr_fun hid y).symm
  rw [hy]
  exact (s y).property

private theorem cofinalConstant_pos (h : G.IsICrystalline) (r : ℕ+) :
    0 < cofinalConstant h r :=
  Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun p _ => pow_pos p.property.pos _)

end EnvelopeHelpers

namespace DiagonalChart
section JetHelpers

private theorem eval_eq_comp_map (C : DiagonalChart f) (a : ℕ) :
    C.evaluation a =
      (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val)).comp
        (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [evaluation, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
  · intro i
    simp only [evaluation, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']

private theorem map_kernel_eq_pdKernel (C : DiagonalChart f) (a : ℕ) :
    (C.kernel a).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) =
      RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val)) := by
  have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (a + 1) × {v // v ∈ C.V})
      (Ideal.Quotient.mk G.I)) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  rw [kernel, eval_eq_comp_map, ← RingHom.comap_ker, Ideal.map_comap_of_surjective _ hsurj]

private def jetToPDJet (C : DiagonalChart f) (a : ℕ) (r : ℕ+) :
    TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A ⧸ (C.kernel a) ^ r.val) →+*
    TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
      (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val) :=
  let π : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A →+*
      MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) :=
    MvPolynomial.map (Ideal.Quotient.mk G.I)
  have hle : (C.kernel a) ^ r.val ≤
      ((RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val).comap π := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, map_kernel_eq_pdKernel]
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMap _ π hle).toIntAlgHom).toRingHom

private theorem jetToPDJet_polynomialJet (C : DiagonalChart f) (a : ℕ) (r : ℕ+)
    (p : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A) :
    jetToPDJet C a r (C.polynomialJet a r p) =
      Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) := by
  rfl

private theorem pdJet_exists (C : DiagonalChart f) (a : ℕ) (r : ℕ+) :
    let K₀ := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
      (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))
    let T := TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸ K₀ ^ r.val)
    ∃ φ : (C.pdEnvelope a).object →+* T,
      φ.comp (C.pdEnvelope a).algebraMap.toRingHom =
        Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (K₀ ^ r.val)) ∧
      ∀ v ∈ (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val, φ v = 0 := by
  intro K₀ T
  let b : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (K₀ ^ r.val))
  let I_T : Ideal T := K₀.map b
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  let δ : DividedPowers I_T := by
    classical exact DividedPowers.RatAlgebra.dividedPowers I_T
  let T_dp : DividedPowerRing.{u} := .of T I_T δ
  obtain ⟨φ, hφ_comp, hφ_dp⟩ := envelope_exists (C.pdEnvelope a) T_dp b le_rfl
    (isDPMorphism_bot T_dp _)
  refine ⟨φ, hφ_comp, ?_⟩
  intro v hv
  have hmem : φ v ∈ δ.pdFiltration r.val :=
    hφ_dp.map_pdFiltration_le r.val (Ideal.mem_map_of_mem φ hv)
  have hpow : δ.pdFiltration r.val = I_T ^ r.val := DividedPowers.pdFiltration_eq_pow δ r.val
  rw [hpow] at hmem
  have hbot : I_T ^ r.val = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (K₀ ^ r.val) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  rw [hbot, Ideal.mem_bot] at hmem
  exact hmem

private theorem jetToPDJet_comp_rationalJet (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
    [Smooth f] (r : ℕ+)
    (φ : (C.pdEnvelope a).object →+*
      TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
        (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
          (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val))
    (hφ : φ.comp (C.pdEnvelope a).algebraMap.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (Ideal.Quotient.mk ((RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
          (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val))) :
    (jetToPDJet C a r).comp (C.rationalJet a N r) = φ.comp (C.reduction a N) := by
  let lhs : C.envelope a N →+* _ := (jetToPDJet C a r).comp (C.rationalJet a N r)
  have hlhs_ker : G.I.map (algebraMap A (C.envelope a N)) ≤ RingHom.ker lhs := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hpoly : algebraMap A (C.envelope a N) x = C.polynomialMap a N (MvPolynomial.C x) := rfl
    have hjet := RingHom.congr_fun (C.jet_exists a N r).exists.choose_spec (MvPolynomial.C x)
    change C.rationalJet a N r (C.polynomialMap a N (MvPolynomial.C x)) =
      C.polynomialJet a r (MvPolynomial.C x) at hjet
    change jetToPDJet C a r (C.rationalJet a N r (algebraMap A (C.envelope a N) x)) = 0
    rw [hpoly, hjet, jetToPDJet_polynomialJet, MvPolynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, map_zero, map_zero]
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  let lhsD : (C.pdEnvelope a).object →+* _ :=
    (Ideal.Quotient.lift (G.I.map (algebraMap A (C.envelope a N))) lhs
      (fun x hx => RingHom.mem_ker.mp (hlhs_ker hx))).comp e.symm.toRingHom
  have hlhsD_comp : lhsD.comp (C.reduction a N) = lhs := by
    ext z
    change Ideal.Quotient.lift (G.I.map (algebraMap A (C.envelope a N))) lhs
      (fun x hx => RingHom.mem_ker.mp (hlhs_ker hx)) (e.symm (C.reduction a N z)) = lhs z
    rw [← he, RingHom.comp_apply]
    exact (congrArg (Ideal.Quotient.lift _ lhs _) (e.symm_apply_apply _)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  have hcomp_eq : lhsD.comp (C.pdEnvelope a).algebraMap.toRingHom =
      φ.comp (C.pdEnvelope a).algebraMap.toRingHom := by
    have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (a + 1) × {v // v ∈ C.V})
        (Ideal.Quotient.mk G.I)) :=
      MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    apply RingHom.ext
    intro p₀
    obtain ⟨p, hp⟩ := hsurj p₀
    rw [← hp]
    have hred := RingHom.congr_fun (C.reduction_exists a N).exists.choose_spec p
    have hjet := RingHom.congr_fun (C.jet_exists a N r).exists.choose_spec p
    have hl := RingHom.congr_fun hlhsD_comp (C.polynomialMap a N p)
    calc lhsD ((C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p))
        = lhsD (C.reduction a N (C.polynomialMap a N p)) := congrArg lhsD hred.symm
      _ = lhs (C.polynomialMap a N p) := hl
      _ = jetToPDJet C a r (C.polynomialJet a r p) := congrArg (jetToPDJet C a r) hjet
      _ = Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
            (Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) :=
          jetToPDJet_polynomialJet C a r p
      _ = φ ((C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) :=
          (RingHom.congr_fun hφ _).symm
  let _ : Algebra ℚ (TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
      (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val)) :=
    Algebra.TensorProduct.leftAlgebra
  have hdiv : HasUniqueDiv (TensorProduct ℤ ℚ
      (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
        (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
          (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val)) :=
    hasUniqueDiv_iff_isSMulRegular.mpr fun n hn x y hxy => by
      have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hmul : (n : ℚ) • x = (n : ℚ) • y := by
        simpa only [Nat.cast_smul_eq_nsmul] using hxy
      have := congrArg ((n : ℚ)⁻¹ • ·) hmul
      simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using this
  have htf : IsAddTorsionFree (TensorProduct ℤ ℚ
      (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
        (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
          (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val)) :=
    inferInstance
  have hD_eq : lhsD = φ :=
    dp_hom_eq_of_comp_eq_of_isAddTorsionFree (C.pdEnvelope a) hcomp_eq
  exact hlhsD_comp.symm.trans (congrArg (·.comp (C.reduction a N)) hD_eq)

private theorem reduction_algebraMap (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
    [Smooth f] (r : A) :
    C.reduction a N (algebraMap A (C.envelope a N) r) =
      (C.pdEnvelope a).structureMap.toRingHom (Ideal.Quotient.mk G.I r) := by
  have hcomp := (C.reduction_exists a N).exists.choose_spec
  have hr := RingHom.congr_fun hcomp (MvPolynomial.C r)
  change C.reduction a N (C.polynomialMap a N (MvPolynomial.C r)) =
    (C.pdEnvelope a).algebraMap.toRingHom
      (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C r)) at hr
  have halg : algebraMap A (C.envelope a N) r = C.polynomialMap a N (MvPolynomial.C r) := rfl
  rw [halg, hr, MvPolynomial.map_C]
  exact RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp (Ideal.Quotient.mk G.I r)

private theorem exists_factorial_lift (N : Normalization G) (n : ℕ) :
    ∃ b ∈ factorialIdeal G n, Ideal.Quotient.mk G.I b = (n.factorial : A ⧸ G.I) := by
  have hmem : (n.factorial : A ⧸ G.I) ∈ (factorialIdeal G n).map (Ideal.Quotient.mk G.I) := by
    rw [factorialIdeal_specialFibre N n]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem

end JetHelpers

section SmoothFlatHelpers

private theorem isAddTorsionFree_of_flat {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsAddTorsionFree R] [Module.Flat R S] : IsAddTorsionFree S := by
  have hdiv : HasUniqueDiv S := hasUniqueDiv_iff_isSMulRegular.mpr fun n hn => by
    have hl : IsLeftRegular (n : R) := fun x y hxy => by
      apply sub_eq_zero.mp
      apply (nsmul_eq_zero_iff_right hn).mp
      rw [smul_sub, nsmul_eq_mul, nsmul_eq_mul, sub_eq_zero]
      exact hxy
    have hreg : IsRegular (n : R) :=
      ⟨hl, fun x y hxy => hl (by
        dsimp only at hxy ⊢
        rw [mul_comm (n : R) x, mul_comm (n : R) y]
        exact hxy)⟩
    have hsmul := Module.Flat.isSMulRegular_of_isRegular (M := S) hreg
    intro x y hxy
    apply hsmul
    change (n : R) • x = (n : R) • y
    rw [Algebra.smul_def, map_natCast, Algebra.smul_def, map_natCast,
      ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact hxy
  infer_instance

private theorem isLocalization_away_quotient {B : Type u} [CommRing B] (J : Ideal B) (g : B) :
    letI : Algebra (B ⧸ J) (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
      (Ideal.quotientMap _ (algebraMap B (Localization.Away g)) Ideal.le_comap_map).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk J g)
      (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) := by
  let φ : (B ⧸ J) →+* (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
    Ideal.quotientMap _ (algebraMap B (Localization.Away g)) Ideal.le_comap_map
  let _ : Algebra (B ⧸ J) (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
    φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    have hg : IsUnit (algebraMap B (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
    have hpow : IsUnit (algebraMap B (Localization.Away g) (g ^ k)) := by
      rw [map_pow]
      exact hg.pow k
    have hmap : φ (Ideal.Quotient.mk J g ^ k) =
        Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) (g ^ k)) := by
      rw [← map_pow, Ideal.quotientMap_mk]
    change IsUnit (φ (Ideal.Quotient.mk J g ^ k))
    rw [hmap]
    exact hpow.map _
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, ⟨s, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
    refine ⟨⟨Ideal.Quotient.mk J b, ⟨Ideal.Quotient.mk J g ^ k, k, rfl⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ z * φ (Ideal.Quotient.mk J g ^ k) = φ (Ideal.Quotient.mk J b)
    rw [← map_pow, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_mul, hz]
  · intro x₁ x₂ h
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    change Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) b₁) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) b₂) at h
    have hsub : algebraMap B (Localization.Away g) (b₁ - b₂) ∈
        J.map (algebraMap B (Localization.Away g)) := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp h
    obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, hjs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) (Localization.Away g)).mp hsub
    have hjs' : algebraMap B (Localization.Away g) ((b₁ - b₂) * s) =
        algebraMap B (Localization.Away g) j := by
      rw [map_mul]
      exact hjs
    obtain ⟨⟨t, ht⟩, hts⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g)
      (S := Localization.Away g) hjs'
    obtain ⟨k₁, rfl⟩ := hs
    obtain ⟨k₂, rfl⟩ := ht
    refine ⟨⟨Ideal.Quotient.mk J g ^ (k₂ + k₁), k₂ + k₁, rfl⟩, ?_⟩
    change Ideal.Quotient.mk J g ^ (k₂ + k₁) * Ideal.Quotient.mk J b₁ =
      Ideal.Quotient.mk J g ^ (k₂ + k₁) * Ideal.Quotient.mk J b₂
    rw [← map_pow, ← map_mul, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [← mul_sub, pow_add, mul_assoc]
    have hmem : g ^ k₂ * j ∈ J := J.mul_mem_left _ hj
    have hts' : g ^ k₂ * ((b₁ - b₂) * g ^ k₁) = g ^ k₂ * j := hts
    rw [mul_comm (b₁ - b₂) (g ^ k₁), ← mul_assoc] at hts'
    rw [← mul_assoc, hts']
    exact hmem

private theorem openScalars_smooth [Smooth f] (C : DiagonalChart f) :
    (openScalars f C.U).Smooth := by
  have hle : C.U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h1 : RingHom.Smooth (f.appLE ⊤ C.U hle).hom :=
    HasRingHomProperty.appLE @Smooth f ‹Smooth f› ⟨⊤, isAffineOpen_top _⟩ ⟨C.U, C.affine⟩ hle
  have hcomp : openScalars f C.U =
      (f.appLE ⊤ C.U hle).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom := by
    rw [openScalars, ← CommRingCat.hom_comp]
    congr 1
  rw [hcomp]
  exact RingHom.Smooth.propertyIsLocal.respectsIso.2 _
    ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).symm.commRingCatIsoToRingEquiv) h1

private theorem chart_hasLocalFlatCoordinates [Smooth f] (C : DiagonalChart f) (a : ℕ) :
    let R₀ : DividedPowerRing.{u} := botDPRing (A ⧸ G.I)
    let K₀ : Ideal (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) R₀) :=
      RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))
    Crystalline.HasLocalFlatCoordinates (A := R₀) K₀ := by
  intro R₀ K₀
  let _ : Algebra R₀ Γ(X, C.U) := (openScalars f C.U).toAlgebra
  let eBot : (R₀ ⧸ R₀.ideal) ≃+* R₀ := RingEquiv.quotientBot (A ⧸ G.I)
  let _ : Algebra (R₀ ⧸ R₀.ideal) Γ(X, C.U) :=
    ((openScalars f C.U).comp eBot.toRingHom).toAlgebra
  have _ : IsScalarTower R₀ (R₀ ⧸ R₀.ideal) Γ(X, C.U) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change openScalars f C.U r = openScalars f C.U (eBot (Ideal.Quotient.mk ⊥ r))
      rfl
  have _ : Algebra.Smooth (R₀ ⧸ R₀.ideal) Γ(X, C.U) := by
    have hhom : ((openScalars f C.U).comp eBot.toRingHom).Smooth :=
      RingHom.Smooth.propertyIsLocal.respectsIso.2 _ eBot (openScalars_smooth C)
    exact hhom.toAlgebra
  have _ : Algebra.Smooth R₀ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) R₀) :=
    inferInstance
  let π : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) R₀ →ₐ[R₀] Γ(X, C.U) :=
    MvPolynomial.aeval (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val)
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨p, hp⟩ := C.generates y
    refine ⟨MvPolynomial.rename (fun v : {v // v ∈ C.V} => ((0 : Fin (a + 1)), v)) p, ?_⟩
    have hcomp : π.toRingHom.comp
        (MvPolynomial.rename (R := R₀) (fun v : {v // v ∈ C.V} => ((0 : Fin (a + 1)), v))).toRingHom =
        MvPolynomial.eval₂Hom (openScalars f C.U) (Subtype.val : C.V → Γ(X, C.U)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, π, MvPolynomial.aeval_C]
        let r' : A ⧸ G.I := r
        exact (MvPolynomial.eval₂Hom_C (openScalars f C.U) Subtype.val r').symm
      · intro v
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, π, MvPolynomial.aeval_X]
        change v.val = MvPolynomial.eval₂Hom (openScalars f C.U) Subtype.val (MvPolynomial.X v)
        rw [MvPolynomial.eval₂Hom_X']
    exact (RingHom.congr_fun hcomp p).trans hp
  have hker : RingHom.ker π.toRingHom = K₀ := rfl
  rw [← hker]
  exact Crystalline.hasLocalFlatCoordinates_ker_of_smooth (A := R₀) π hπ_surj

private theorem ratTensor_flat_of_flat {R₀ B' : Type u} [CommRing R₀] [CommRing B']
    (φ : R₀ →+* B') (hφ : φ.Flat) :
    ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := B')).toRingHom.comp φ).Flat := by
  have hinc : (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := B')).toRingHom.Flat := by
    have h1 : (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := B') (B := ℚ)).toRingHom.Flat := by
      let _ : Algebra B' (TensorProduct ℤ B' ℚ) := Algebra.TensorProduct.leftAlgebra
      have _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
      change (algebraMap B' (TensorProduct ℤ B' ℚ)).Flat
      rw [RingHom.flat_algebraMap_iff]
      infer_instance
    have h2 : (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := B')).toRingHom =
        (Algebra.TensorProduct.comm ℤ B' ℚ).toRingHom.comp
          (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := B') (B := ℚ)).toRingHom := by
      ext b
      rfl
    rw [h2]
    exact RingHom.Flat.comp h1 (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm ℤ B' ℚ).bijective)
  exact RingHom.Flat.comp hφ hinc

private theorem ratTensor_envelope_equiv {R₀ : Type u} [CommRing R₀]
    {B' : Type u} [CommRing B'] [Algebra (botDPRing R₀) B']
    {J' : Ideal B'} (hJ'top : J' = ⊤)
    {hJ' : (botDPRing R₀).ideal.map (algebraMap (botDPRing R₀) B') ≤ J'}
    (D' : DividedPowerEnvelope (botDPRing R₀) (algebraMap (botDPRing R₀) B') J' hJ') :
    ∃ e : D'.object ≃+* TensorProduct ℤ ℚ B',
      e.toRingHom.comp D'.structureMap.toRingHom =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := B')).toRingHom.comp
          (algebraMap (botDPRing R₀) B') := by
  let T := TensorProduct ℤ ℚ B'
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  let δT : DividedPowers (⊤ : Ideal T) := by
    classical exact DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal T)
  let T_dp : DividedPowerRing.{u} := .of T ⊤ δT
  have hbT : J'.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := B')).toRingHom ≤
      T_dp.ideal := le_top
  obtain ⟨φ, hφ_comp, hφ_dp⟩ := envelope_exists D' T_dp
    Algebra.TensorProduct.includeRight.toRingHom hbT (isDPMorphism_bot T_dp _)
  have hone : (1 : D'.object) ∈ D'.object.ideal := by
    have h1 : (1 : B') ∈ J' := hJ'top.symm ▸ Submodule.mem_top
    simpa only [map_one] using D'.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ h1)
  have hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : D'.object) := by
    intro n hn
    have hfac : (n.factorial : D'.object) * D'.object.dividedPowers.dpow n 1 = 1 := by
      simpa only [one_pow] using D'.object.dividedPowers.factorial_mul_dpow_eq_pow (n := n) hone
    have hfac_unit : IsUnit (n.factorial : D'.object) :=
      IsUnit.of_mul_eq_one _ hfac
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl
    have hmul : (n : D'.object) * (k : D'.object) = (n.factorial : D'.object) := by
      rw [← Nat.cast_mul, ← hk]
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hfac_unit)
  have hint_unit : ∀ z : nonZeroDivisors ℤ, IsUnit (Int.castRingHom D'.object z.val) := by
    rintro ⟨z, hz⟩
    have hne : z ≠ 0 := nonZeroDivisors.ne_zero hz
    have hnat : IsUnit (z.natAbs : D'.object) := hnat_unit z.natAbs (Int.natAbs_ne_zero.mpr hne)
    change IsUnit (z : D'.object)
    rcases Int.natAbs_eq z with h | h
    · have hz' : (z : D'.object) = (z.natAbs : D'.object) := by
        conv_lhs => rw [h]
        rw [Int.cast_natCast]
      rw [hz']
      exact hnat
    · have hz' : (z : D'.object) = -(z.natAbs : D'.object) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hz']
      exact hnat.neg
  let qHom : ℚ →+* D'.object :=
    IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom D'.object) hint_unit
  let ψ : T →+* D'.object :=
    (Algebra.TensorProduct.lift qHom.toIntAlgHom D'.algebraMap.toRingHom.toIntAlgHom
      (fun _ _ => Commute.all _ _)).toRingHom
  have hψ_inc : ψ.comp Algebra.TensorProduct.includeRight.toRingHom = D'.algebraMap.toRingHom := by
    ext b
    change qHom 1 * D'.algebraMap.toRingHom b = D'.algebraMap.toRingHom b
    rw [map_one, one_mul]
  have hψ_dp : T_dp.dividedPowers.IsDPMorphism D'.object.dividedPowers ψ := by
    refine ⟨?_, ?_⟩
    · intro x _
      exact (Ideal.eq_top_of_isUnit_mem D'.object.ideal hone isUnit_one).symm ▸ Submodule.mem_top
    · intro n x _
      have hxD : ψ x ∈ D'.object.ideal :=
        (Ideal.eq_top_of_isUnit_mem D'.object.ideal hone isUnit_one).symm ▸ Submodule.mem_top
      have hfac := hnat_unit n.factorial (Nat.factorial_ne_zero n)
      apply hfac.mul_left_cancel
      rw [D'.object.dividedPowers.factorial_mul_dpow_eq_pow hxD, ← map_natCast ψ, ← map_mul,
        T_dp.dividedPowers.factorial_mul_dpow_eq_pow (Submodule.mem_top : x ∈ T_dp.ideal), map_pow]
  have hψφ : ψ.comp φ = RingHom.id D'.object := by
    have hcomp_dp : D'.object.dividedPowers.IsDPMorphism D'.object.dividedPowers (ψ.comp φ) :=
      ⟨by rw [← Ideal.map_map]; exact (Ideal.map_mono hφ_dp.1).trans hψ_dp.1,
       fun {n} x hx => (hψ_dp.2 (φ x) (hφ_dp.1 (Ideal.mem_map_of_mem φ hx))).trans
         (congrArg ψ (hφ_dp.2 x hx))⟩
    have hid_dp : D'.object.dividedPowers.IsDPMorphism D'.object.dividedPowers (RingHom.id D'.object) :=
      ⟨by rw [Ideal.map_id], fun {_} _ _ => rfl⟩
    apply envelope_hom_ext D' D'.object hcomp_dp hid_dp
    rw [RingHom.comp_assoc, hφ_comp, hψ_inc, RingHom.id_comp]
  have hφψ : φ.comp ψ = RingHom.id T := by
    have hq_eq : (φ.comp qHom) =
        (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := ℚ) (B := B')).toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
      exact RingHom.ext_int _ _
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q b =>
      change φ (qHom q * D'.algebraMap.toRingHom b) = q ⊗ₜ[ℤ] b
      rw [map_mul, show φ (qHom q) = q ⊗ₜ[ℤ] (1 : B') from RingHom.congr_fun hq_eq q,
        show φ (D'.algebraMap.toRingHom b) = (1 : ℚ) ⊗ₜ[ℤ] b from RingHom.congr_fun hφ_comp b,
        Algebra.TensorProduct.tmul_mul_tmul (R := ℤ), mul_one, one_mul]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  refine ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, ?_⟩
  change φ.comp D'.structureMap.toRingHom = _
  rw [← D'.algebraMap_comp, ← RingHom.comp_assoc]
  exact congrArg (·.comp (algebraMap (botDPRing R₀) B')) hφ_comp

private theorem bot_envelope_flat_of_hasLocalFlatCoordinates
    {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B]
    [Algebra (botDPRing R₀) B] [Module.Flat (botDPRing R₀) B]
    {J : Ideal B} {hJ : (botDPRing R₀).ideal.map (algebraMap (botDPRing R₀) B) ≤ J}
    (hloc : Crystalline.HasLocalFlatCoordinates (A := botDPRing R₀) J)
    (D : DividedPowerEnvelope (botDPRing R₀) (algebraMap (botDPRing R₀) B) J hJ) :
    D.structureMap.toRingHom.Flat := by
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso
    D.structureMap.toRingHom
    (D.algebraMap.toRingHom ''
      (Crystalline.flatCoordinateElements (A := botDPRing R₀) J ∪ (J : Set B)))
    (by
      rw [← Ideal.map_span, Crystalline.span_flatCoordinateElements_union_eq_top hloc,
        Ideal.map_top]) ?_
  rintro ⟨_, g, hg, rfl⟩
  let D' := dividedPowerEnvelope (botDPRing R₀) (algebraMap (botDPRing R₀) (Localization.Away g))
    (J.map (algebraMap B (Localization.Away g)))
    (Crystalline.map_algebraMap_localization_le hJ g)
  let _ : Algebra D.object D'.object :=
    (Crystalline.envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
  refine ⟨D'.object, inferInstance, inferInstance,
    Crystalline.isLocalization_away_envelopeMapOfAlgebra g rfl D D', ?_⟩
  have hstruct : (algebraMap D.object D'.object).comp D.structureMap.toRingHom =
      D'.structureMap.toRingHom := by
    ext z
    exact Crystalline.envelopeAlgebraMapHom_structureMap D D' _ le_rfl z
  rw [hstruct]
  rcases hg with ⟨c, t, ht, htJ⟩ | hgJ
  · obtain ⟨ht', hrange⟩ := Crystalline.exists_ulift_coordinates (A := botDPRing R₀) t ht
    exact Crystalline.flat_structureMap_of_coordinates (A := botDPRing R₀)
      (t ∘ ULift.down) ht' (by rwa [hrange]) D'
  · have htop : J.map (algebraMap B (Localization.Away g)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hgJ)
        (IsLocalization.Away.algebraMap_isUnit g)
    obtain ⟨e, he⟩ := ratTensor_envelope_equiv (R₀ := R₀) htop D'
    have hB'_flat : (algebraMap (botDPRing R₀) (Localization.Away g)).Flat := by
      have hB : (algebraMap (botDPRing R₀) B).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
      have hloc_g : (algebraMap B (Localization.Away g)).Flat := by
        rw [RingHom.flat_algebraMap_iff]
        exact IsLocalization.flat (Localization.Away g) (Submonoid.powers g)
      rw [IsScalarTower.algebraMap_eq (botDPRing R₀) B (Localization.Away g)]
      exact RingHom.Flat.comp hB hloc_g
    have hrat := ratTensor_flat_of_flat (algebraMap (botDPRing R₀) (Localization.Away g)) hB'_flat
    rw [← he] at hrat
    have he_inv : D'.structureMap.toRingHom =
        e.symm.toRingHom.comp (e.toRingHom.comp D'.structureMap.toRingHom) := by
      ext x
      exact (e.symm_apply_apply _).symm
    rw [he_inv]
    exact RingHom.Flat.comp hrat (RingHom.Flat.of_bijective e.symm.bijective)

private theorem pdEnvelope_isAddTorsionFree [Smooth f] (C : DiagonalChart f) (a : ℕ)
    (N : Normalization G) : IsAddTorsionFree (C.pdEnvelope a).object := by
  have hflat : (C.pdEnvelope a).structureMap.toRingHom.Flat :=
    bot_envelope_flat_of_hasLocalFlatCoordinates (R₀ := A ⧸ G.I)
      (B := MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (botDPRing (A ⧸ G.I)))
      (chart_hasLocalFlatCoordinates C a) (C.pdEnvelope a)
  let _ : Algebra (A ⧸ G.I) (C.pdEnvelope a).object :=
    (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  have _ : Module.Flat (A ⧸ G.I) (C.pdEnvelope a).object :=
    RingHom.flat_algebraMap_iff.mp hflat
  have _ : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  exact isAddTorsionFree_of_flat (R := A ⧸ G.I) (S := (C.pdEnvelope a).object)

private theorem mvPolynomial_quotient_pow_free (R₀ : Type u) [CommRing R₀] (c r : ℕ) :
    Module.Free R₀ (MvPolynomial (Fin c) R₀ ⧸
      (Ideal.span (Set.range (MvPolynomial.X : Fin c → MvPolynomial (Fin c) R₀))) ^ r) := by
  let P := MvPolynomial (Fin c) R₀
  let I : Ideal P := Ideal.span (Set.range MvPolynomial.X)
  let deg : (Fin c →₀ ℕ) → ℕ := fun d => d.sum fun _ k => k
  let D := {d : Fin c →₀ ℕ // deg d < r}
  have hcoeff_add : ∀ (p q : P) (d : Fin c →₀ ℕ), (p + q).coeff d = p.coeff d + q.coeff d :=
    fun p q d => by rw [AddMonoidAlgebra.coeff_add]; rfl
  have hcoeff_zero : ∀ d : Fin c →₀ ℕ, (0 : P).coeff d = 0 :=
    fun d => by rw [AddMonoidAlgebra.coeff_zero]; rfl
  have hmem_iff : ∀ p : P, p ∈ I ^ r ↔ ∀ d : Fin c →₀ ℕ, deg d < r → p.coeff d = 0 := by
    intro p
    constructor
    · intro hp
      have hsub : ∀ k, I ^ k ≤
          { carrier := {q : P | ∀ d, deg d < k → q.coeff d = 0}
            add_mem' := fun ha hb d hd => by rw [hcoeff_add, ha d hd, hb d hd, add_zero]
            zero_mem' := fun d _ => hcoeff_zero d
            smul_mem' := fun q₁ q₂ hq₂ d hd => by
              classical
              rw [smul_eq_mul, MvPolynomial.coeff_mul]
              apply Finset.sum_eq_zero
              rintro ⟨d₁, d₂⟩ h12
              rw [Finset.mem_antidiagonal] at h12
              have hdeg2 : deg d₂ < k := by
                have hadd : deg d₁ + deg d₂ = deg d := by
                  simp only [deg, ← h12]
                  exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
                omega
              rw [hq₂ d₂ hdeg2, mul_zero] } := by
        intro k
        induction k with
        | zero =>
          intro q _ d hd
          omega
        | succ k ih =>
          rw [pow_succ']
          refine Ideal.mul_le.mpr ?_
          intro a ha b hb d hd
          have ha' : a ∈ I := ha
          refine Submodule.span_induction (p := fun a _ =>
              ∀ d, deg d < k + 1 → (a * b).coeff d = 0) ?_ ?_ ?_ ?_ ha' d hd
          · rintro _ ⟨i, rfl⟩ d hd
            classical
            by_cases hi : 1 ≤ d i
            · have hsum : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
                ext j
                by_cases hj : j = i
                · subst hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                  omega
                · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
                    Nat.sub_zero, zero_add]
              rw [← hsum, MvPolynomial.coeff_X_mul]
              apply ih hb
              have hdeg : deg (d - Finsupp.single i 1) + 1 = deg d := by
                calc deg (d - Finsupp.single i 1) + 1
                    = deg (Finsupp.single i 1) + deg (d - Finsupp.single i 1) := by
                        simp only [deg, Finsupp.sum_single_index]; omega
                  _ = deg (Finsupp.single i 1 + (d - Finsupp.single i 1)) := by
                        simp only [deg]
                        exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
                  _ = deg d := by rw [hsum]
              omega
            · rw [MvPolynomial.coeff_mul]
              apply Finset.sum_eq_zero
              rintro ⟨d₁, d₂⟩ h12
              rw [Finset.mem_antidiagonal] at h12
              have hne : d₁ ≠ Finsupp.single i 1 := by
                intro heq
                have hi1 : d₁ i = 1 := by rw [heq, Finsupp.single_eq_same]
                have hdi : d i = d₁ i + d₂ i := by rw [← h12, Finsupp.add_apply]
                omega
              simp only [MvPolynomial.coeff_X, hne.symm, ↓reduceIte, zero_mul]
          · intro d _; rw [zero_mul, hcoeff_zero]
          · intro a₁ a₂ _ _ h1 h2 d hd
            rw [add_mul, hcoeff_add, h1 d hd, h2 d hd, add_zero]
          · intro q a₁ _ h1 d hd
            classical
            rw [smul_eq_mul, mul_assoc, MvPolynomial.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨d₁, d₂⟩ h12
            rw [Finset.mem_antidiagonal] at h12
            have hdeg2 : deg d₂ < k + 1 := by
              have hadd : deg d₁ + deg d₂ = deg d := by
                simp only [deg, ← h12]
                exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
              omega
            rw [h1 d₂ hdeg2, mul_zero]
      exact hsub r hp
    · intro hp
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro d hd
      have hge : r ≤ deg d := by
        by_contra hlt
        exact (MvPolynomial.mem_support_iff.mp hd) (hp d (Nat.lt_of_not_ge hlt))
      rw [MvPolynomial.monomial_eq]
      apply Ideal.mul_mem_left
      have hprod : (∏ i ∈ d.support, (MvPolynomial.X i : P) ^ d i) ∈ I ^ deg d := by
        have h1 : (∏ i ∈ d.support, (MvPolynomial.X i : P) ^ d i) ∈
            ∏ i ∈ d.support, I ^ d i :=
          Ideal.prod_mem_prod fun i _ =>
            Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
        rwa [Finset.prod_pow_eq_pow_sum] at h1
      exact Ideal.pow_le_pow_right hge hprod
  let π : P →ₗ[R₀] (D →₀ R₀) :=
    { toFun := fun p => Finsupp.subtypeDomain (fun d => deg d < r)
        (Finsupp.filter (fun d => deg d < r) p.coeff)
      map_add' := fun p₁ p₂ => by
        ext ⟨d, hd⟩
        change (if deg d < r then (p₁ + p₂).coeff d else 0) =
          (if deg d < r then p₁.coeff d else 0) + (if deg d < r then p₂.coeff d else 0)
        simp only [hd, ↓reduceIte, hcoeff_add]
      map_smul' := fun s p => by
        ext ⟨d, hd⟩
        change (if deg d < r then (s • p).coeff d else 0) =
          s * (if deg d < r then p.coeff d else 0)
        simp only [hd, ↓reduceIte]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul] }
  have hπ_apply : ∀ (p : P) (d : D), π p d = p.coeff d.val := fun p d => by
    change (if deg d.val < r then p.coeff d.val else 0) = p.coeff d.val
    simp only [d.property, ↓reduceIte]
  have hker : LinearMap.ker π = (I ^ r).restrictScalars R₀ := by
    ext p
    rw [LinearMap.mem_ker]
    change π p = 0 ↔ p ∈ I ^ r
    rw [hmem_iff]
    constructor
    · intro hp d hd
      have h0 := DFunLike.congr_fun hp ⟨d, hd⟩
      rwa [hπ_apply] at h0
    · intro hp
      ext ⟨d, hd⟩
      rw [hπ_apply]
      exact hp d hd
  have hsurj : Function.Surjective π := by
    intro f
    refine ⟨∑ d ∈ f.support, MvPolynomial.monomial d.val (f d), ?_⟩
    ext d'
    rw [hπ_apply]
    classical
    have hsum_coeff : ∀ (s : Finset D),
        (∑ d ∈ s, MvPolynomial.monomial d.val (f d)).coeff d'.val =
        ∑ d ∈ s, (MvPolynomial.monomial d.val (f d)).coeff d'.val := by
      intro s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, hcoeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add, ih]
    rw [hsum_coeff]
    simp only [MvPolynomial.coeff_monomial, Subtype.val_inj]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  let e : (P ⧸ (I ^ r).restrictScalars R₀) ≃ₗ[R₀] (D →₀ R₀) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective π hsurj)
  exact Module.Free.of_equiv e.symm

private theorem quotient_pow_isAddTorsionFree [Smooth f] (C : DiagonalChart f) (a : ℕ)
    (N : Normalization G) (r : ℕ+) :
    let K₀ := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
      (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))
    IsAddTorsionFree (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸ K₀ ^ r.val) := by
  intro K₀
  let R₀ : DividedPowerRing.{u} := botDPRing (A ⧸ G.I)
  let P₀ := MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) R₀
  let K₀' : Ideal P₀ := K₀
  let Q := P₀ ⧸ K₀' ^ r.val
  have hloc : Crystalline.HasLocalFlatCoordinates (A := R₀) K₀' :=
    chart_hasLocalFlatCoordinates C a
  have hflat : (algebraMap R₀ Q).Flat := by
    refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
      RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso
      (algebraMap R₀ Q)
      ((Ideal.Quotient.mk (K₀' ^ r.val)) ''
        (Crystalline.flatCoordinateElements (A := R₀) K₀' ∪ (K₀' : Set P₀)))
      (by
        rw [← Ideal.map_span, Crystalline.span_flatCoordinateElements_union_eq_top hloc,
          Ideal.map_top]) ?_
    rintro ⟨_, g, hg, rfl⟩
    rcases hg with ⟨c, t, ht, htJ⟩ | hgJ
    · let B' := Localization.Away g
      let Q' := B' ⧸ (K₀' ^ r.val).map (algebraMap P₀ B')
      let φ : Q →+* Q' := Ideal.quotientMap _ (algebraMap P₀ B') Ideal.le_comap_map
      let _ : Algebra Q Q' := φ.toAlgebra
      refine ⟨Q', inferInstance, inferInstance, isLocalization_away_quotient (K₀' ^ r.val) g, ?_⟩
      let R := MvPolynomial (Fin c) R₀
      let I_R : Ideal R := (Ideal.span (Set.range (MvPolynomial.X : Fin c → R))) ^ r.val
      let _ : Algebra R B' := (MvPolynomial.aeval t).toRingHom.toAlgebra
      have _ : IsScalarTower R₀ R B' := IsScalarTower.of_algebraMap_eq fun _ => by
        change algebraMap R₀ B' _ = MvPolynomial.aeval t (MvPolynomial.C _)
        rw [MvPolynomial.aeval_C]
      have hmapI : I_R.map (algebraMap R B') = (K₀' ^ r.val).map (algebraMap P₀ B') := by
        rw [Ideal.map_pow, Ideal.map_pow]
        congr 1
        rw [htJ, show R₀.ideal = ⊥ from rfl, Ideal.map_bot, bot_sup_eq,
          Ideal.map_span, ← Set.range_comp]
        congr 1
        ext y
        simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, (MvPolynomial.aeval_X t i).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, MvPolynomial.aeval_X t i⟩
      let e1 : Q' ≃ₐ[B'] (B' ⧸ I_R.map (algebraMap R B')) :=
        Ideal.quotientEquivAlgOfEq B' hmapI.symm
      let e2 : (B' ⧸ I_R.map (algebraMap R B')) ≃ₐ[B'] TensorProduct R B' (R ⧸ I_R) :=
        Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' I_R
      let e : Q' ≃+* TensorProduct R B' (R ⧸ I_R) := (e1.trans e2).toRingEquiv
      have hflat1 : (algebraMap R₀ (R ⧸ I_R)).Flat := by
        rw [RingHom.flat_algebraMap_iff]
        have _ := mvPolynomial_quotient_pow_free R₀ c r.val
        exact Module.Flat.of_free
      have hflat2 : (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom.Flat := by
        have _ : Module.Flat R B' := RingHom.flat_algebraMap_iff.mp ht
        have h1 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R ⧸ I_R) (B := B')).toRingHom.Flat := by
          let _ : Algebra (R ⧸ I_R) (TensorProduct R (R ⧸ I_R) B') :=
            Algebra.TensorProduct.leftAlgebra
          change (algebraMap (R ⧸ I_R) (TensorProduct R (R ⧸ I_R) B')).Flat
          rw [RingHom.flat_algebraMap_iff]
          infer_instance
        have h2 : (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom =
            (Algebra.TensorProduct.comm R (R ⧸ I_R) B').toRingHom.comp
              (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R ⧸ I_R) (B := B')).toRingHom :=
          RingHom.ext fun _ => rfl
        rw [h2]
        exact RingHom.Flat.comp h1
          (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R (R ⧸ I_R) B').bijective)
      have hcomp : e.toRingHom.comp ((algebraMap Q Q').comp (algebraMap R₀ Q)) =
          (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom.comp
            (algebraMap R₀ (R ⧸ I_R)) := by
        ext x
        change (e2 (e1 (Ideal.Quotient.mk _ (algebraMap R₀ B' x)))) =
          (1 : B') ⊗ₜ[R] algebraMap R₀ (R ⧸ I_R) x
        have h1 : e1 (Ideal.Quotient.mk _ (algebraMap R₀ B' x)) =
            Ideal.Quotient.mk _ (algebraMap R B' (algebraMap R₀ R x)) := by
          rw [← IsScalarTower.algebraMap_apply R₀ R B']
          rfl
        rw [h1]
        change Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' I_R
          (Ideal.Quotient.mk _ (algebraMap R B' (algebraMap R₀ R x))) = _
        rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
        have hsm : algebraMap R B' (algebraMap R₀ R x) = (algebraMap R₀ R x) • (1 : B') := by
          rw [Algebra.smul_def, mul_one]
        rw [hsm, TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          ← IsScalarTower.algebraMap_apply R₀ R (R ⧸ I_R)]
      have hflat_tot := RingHom.Flat.comp hflat1 hflat2
      rw [← hcomp] at hflat_tot
      have he_inv : (algebraMap Q Q').comp (algebraMap R₀ Q) =
          e.symm.toRingHom.comp (e.toRingHom.comp ((algebraMap Q Q').comp (algebraMap R₀ Q))) := by
        ext x
        exact (e.symm_apply_apply _).symm
      rw [he_inv]
      exact RingHom.Flat.comp hflat_tot (RingHom.Flat.of_bijective e.symm.bijective)
    · refine ⟨Localization.Away (Ideal.Quotient.mk (K₀' ^ r.val) g), inferInstance, inferInstance,
        inferInstance, ?_⟩
      have hnil : (Ideal.Quotient.mk (K₀' ^ r.val) g) ^ r.val = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hgJ r.val)
      have _ : Subsingleton (Localization.Away (Ideal.Quotient.mk (K₀' ^ r.val) g)) :=
        IsLocalization.subsingleton
          (M := Submonoid.powers (Ideal.Quotient.mk (K₀' ^ r.val) g)) ⟨r.val, hnil⟩
      rw [← IsScalarTower.algebraMap_eq R₀ Q (Localization.Away (Ideal.Quotient.mk (K₀' ^ r.val) g)),
        RingHom.flat_algebraMap_iff]
      exact Module.Flat.of_free
  have _ : Module.Flat R₀ Q := RingHom.flat_algebraMap_iff.mp hflat
  have _ : IsAddTorsionFree R₀ := N.torsionFree
  exact isAddTorsionFree_of_flat (R := R₀) (S := Q)

private theorem rational_includeRight_injective (K : Type u) [CommRing K] [IsAddTorsionFree K] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := K)) := by
  let _ : Algebra K (TensorProduct ℤ ℚ K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have _ : IsLocalization M (TensorProduct ℤ ℚ K) := IsLocalization.tensorRight _ _
  refine IsLocalization.injective (TensorProduct ℤ ℚ K) (M := M) ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (ne_of_gt hn)).mp (by
    simpa only [zsmul_eq_mul, eq_intCast, mul_comm, mul_zero] using hx)

end SmoothFlatHelpers

section ColonHelpers

private theorem ideal_smul_top_eq {R : Type u} [CommRing R] (I : Ideal R) :
    I • (⊤ : Submodule R R) = I := by
  refine le_antisymm (Submodule.smul_le.2 fun r hr _ _ => I.mul_mem_right _ hr) fun x hx => ?_
  simpa only [smul_eq_mul, mul_one] using
    Submodule.smul_mem_smul hx (Submodule.mem_top (R := R) (x := (1 : R)))

private theorem isWeaklyRegular_mvPoly_X (R : Type u) [CommRing R] (c : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin c) R)
      (List.ofFn (MvPolynomial.X : Fin c → MvPolynomial (Fin c) R)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  have hic : i < c := by simpa only [List.length_ofFn] using hi
  rw [ideal_smul_top_eq]
  have hofList : Ideal.ofList
      ((List.ofFn (MvPolynomial.X : Fin c → MvPolynomial (Fin c) R)).take i) =
      Ideal.span (MvPolynomial.X '' {j : Fin c | j.val < i}) := by
    rw [Ideal.ofList]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.length_ofFn,
      List.getElem_ofFn]
    constructor
    · rintro ⟨k, hk, hEq⟩
      have hk1 : k < i := (lt_min_iff.mp hk).1
      have hk2 : k < c := (lt_min_iff.mp hk).2
      exact ⟨⟨k, hk2⟩, hk1, hEq⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.val, lt_min hj j.isLt, rfl⟩
  rw [hofList, isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, List.getElem_ofFn,
    smul_eq_mul] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  rw [MvPolynomial.mem_ideal_span_X_image] at hx ⊢
  intro m hm
  have hm' : Finsupp.single (⟨i, hic⟩ : Fin c) 1 + m ∈
      (MvPolynomial.X (R := R) (⟨i, hic⟩ : Fin c) * p).support := by
    rw [MvPolynomial.support_X_mul]
    exact Finset.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨j, hj, hjne⟩ := hx _ hm'
  refine ⟨j, hj, ?_⟩
  have hij : (⟨i, hic⟩ : Fin c) ≠ j := fun h => Nat.ne_of_lt hj (congrArg Fin.val h).symm
  simpa only [Finsupp.add_apply, Finsupp.single_apply, hij, ↓reduceIte, zero_add] using hjne

private theorem isWeaklyRegular_flat_baseChange {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {c : ℕ} (g : Fin c → R)
    (hg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn g)) :
    RingTheory.Sequence.IsWeaklyRegular S (List.ofFn (fun i => algebraMap R S (g i))) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff] at hg ⊢
  intro i hi
  have hic : i < c := by simpa only [List.length_ofFn] using hi
  let I : Ideal R := Ideal.ofList ((List.ofFn g).take i)
  have hof : Ideal.ofList ((List.ofFn (fun j => algebraMap R S (g j))).take i) =
      I.map (algebraMap R S) := by
    change Ideal.span _ = Ideal.map (algebraMap R S) (Ideal.span _)
    rw [Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.length_ofFn,
      List.getElem_ofFn]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨g ⟨k, (lt_min_iff.mp hk).2⟩, ⟨k, hk, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
  rw [ideal_smul_top_eq, hof, List.getElem_ofFn]
  have hregR : IsSMulRegular (R ⧸ I) (g ⟨i, hic⟩) := by
    have hgi := hg i (by simpa only [List.length_ofFn] using hic)
    rw [List.getElem_ofFn] at hgi
    change IsSMulRegular (R ⧸ I • (⊤ : Submodule R R)) (g ⟨i, hic⟩) at hgi
    rwa [ideal_smul_top_eq] at hgi
  have hinjR : Function.Injective (LinearMap.lsmul R (R ⧸ I) (g ⟨i, hic⟩)) := hregR
  have hinjS := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (LinearMap.lsmul R (R ⧸ I) (g ⟨i, hic⟩)) hinjR
  let e : (S ⧸ I.map (algebraMap R S)) ≃ₗ[S] TensorProduct R S (R ⧸ I) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv
  have he_smul : ∀ x : S ⧸ I.map (algebraMap R S),
      e (algebraMap R S (g ⟨i, hic⟩) • x) =
        ((LinearMap.lsmul R (R ⧸ I) (g ⟨i, hic⟩)).lTensor S) (e x) := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
        (Ideal.Quotient.mk _ (algebraMap R S (g ⟨i, hic⟩) * s)) =
      ((LinearMap.lsmul R (R ⧸ I) (g ⟨i, hic⟩)).lTensor S)
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I (Ideal.Quotient.mk _ s))
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, LinearMap.lTensor_tmul,
      LinearMap.lsmul_apply, ← Algebra.smul_def, TensorProduct.smul_tmul]
  intro x y hxy
  dsimp only at hxy
  apply e.injective
  apply hinjS
  rw [← he_smul x, ← he_smul y, hxy]

private theorem isQuasiRegular_singleton_of_isLeftRegular {R : Type u} [CommRing R]
    {h : R} (hh : IsLeftRegular h) :
    RingTheory.Sequence.IsQuasiRegular R (List.ofFn ![h]) := by
  have hwr : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn ![h]) := by
    rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro i hi
    have hi0 : i = 0 := by simpa only [List.length_ofFn, Nat.lt_one_iff] using hi
    subst hi0
    rw [List.take_zero, Ideal.ofList, ideal_smul_top_eq]
    have hbot : Ideal.span {r : R | r ∈ ([] : List R)} = ⊥ := by
      simp only [List.not_mem_nil, Set.ofPred_false, Ideal.span_empty]
    rw [hbot, List.getElem_ofFn]
    let e : (R ⧸ (⊥ : Ideal R)) ≃ₗ[R] R := Submodule.quotEquivOfEqBot ⊥ rfl
    intro x y hxy
    apply e.injective
    apply hh
    change h * e x = h * e y
    rw [← smul_eq_mul, ← smul_eq_mul, ← e.map_smul, ← e.map_smul]
    exact congrArg e hxy
  exact Koszul.isQuasiRegular_of_isH1RegularOn
    ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 hwr).isH1RegularOn)

private theorem colon_first_of_isQuasiRegular {R : Type u} [CommRing R] {c : ℕ}
    (F : Fin (1 + c) → R) (hF : RingTheory.Sequence.IsQuasiRegular R (List.ofFn F))
    (r : ℕ) (y : R) (hy : F 0 * y ∈ (Ideal.span (Set.range F)) ^ (r + 1)) :
    y ∈ (Ideal.span (Set.range F)) ^ r := by
  classical
  have hinj : Function.Injective (quasiRegularCanonicalMap (M := R) F) := by
    have hcongr : ∀ {m m' : ℕ} (hm : m' = m) (g : Fin m → R) (g' : Fin m' → R),
        (∀ i, g' i = g (Fin.cast hm i)) →
        Function.Bijective (quasiRegularCanonicalMap (M := R) g') →
        Function.Bijective (quasiRegularCanonicalMap (M := R) g) := by
      intro m m' hm g g' hgg hbij
      subst hm
      rwa [show g' = g from funext hgg] at hbij
    exact (hcongr (List.length_ofFn (f := F)) F _ (fun i => List.get_ofFn F i) hF).1
  have hJid : Jid F = Ideal.span (Set.range F) := rfl
  rw [← hJid] at hy ⊢
  induction r with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    have hyk : y ∈ Jid F ^ k :=
      ih (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)) hy)
    let S : Finset (Fin (1 + c) →₀ ℕ) :=
      (Finset.Nat.antidiagonalTuple (1 + c) k).map Finsupp.equivFunOnFinite.symm.toEmbedding
    have hmemS : ∀ e, e ∈ S ↔ qrMdeg e = k := by
      intro e
      simp only [S, Finset.mem_map, Finset.Nat.mem_antidiagonalTuple, qrMdeg]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro he
        exact ⟨e, he, by ext i; rfl⟩
    have hpow : Jid F ^ k =
        Ideal.span (Set.range fun e : {e // e ∈ S} => fpow F e.val) := by
      rw [Jid_pow_eq_span]
      congr 1
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, hmemS]
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    rw [hpow] at hyk
    obtain ⟨a₀, ha₀⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hyk
    let a : (Fin (1 + c) →₀ ℕ) → R := fun e => if he : e ∈ S then a₀ ⟨e, he⟩ else 0
    have hy_sum : y = ∑ e ∈ S, fpow F e * a e := by
      rw [← ha₀, Finset.sum_subtype S (fun _ => Iff.rfl)]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [a, dite_eq_left e.property, smul_eq_mul]
      rw [mul_comm]
    let d : (Fin (1 + c) →₀ ℕ) → (Fin (1 + c) →₀ ℕ) := fun e => e + Finsupp.single 0 1
    have hd_deg : ∀ e ∈ S, qrMdeg (d e) = k + 1 := by
      intro e he
      simp only [d, qrMdeg, Finsupp.add_apply, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin (1 + c), (Finsupp.single (0 : Fin (1 + c)) 1 : Fin (1 + c) →₀ ℕ) i) = 1 := by
        simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ i : Fin (1 + c), e i = k := (hmemS e).mp he
      rw [h1, h2]
    have hd_fpow : ∀ e, fpow F (d e) = F 0 * fpow F e := by
      intro e
      simp only [d, fpow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      rw [Finset.prod_eq_single (0 : Fin (1 + c))]
      · simp only [Finsupp.single_eq_same, pow_one]
      · intro i _ hi
        simp only [Finsupp.single_eq_of_ne hi, pow_zero]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hrel : (∑ e ∈ S, fpow F (d e) • a e) ∈
        JpowM R F ((k + 1) + 1) := by
      have hsum_eq : (∑ e ∈ S, fpow F (d e) • a e) = F 0 * y := by
        rw [hy_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul, hd_fpow e, mul_assoc]
      rw [hsum_eq, JpowM, ideal_smul_top_eq]
      exact hy
    have ha_mem : ∀ e ∈ S, a e ∈ Jid F := by
      intro e he
      have h := mem_of_sum_fpow_smul_mem_of_unique hinj (k + 1) S d a
        hd_deg hrel e he (fun _ _ hEq => add_right_cancel hEq)
      rwa [ideal_smul_top_eq] at h
    rw [hy_sum, pow_succ]
    refine Submodule.sum_mem _ fun e he => Ideal.mul_mem_mul ?_ (ha_mem e he)
    rw [← (hmemS e).mp he]
    exact fpow_mem F e

private theorem kernel_colon_eq [Smooth f] (C : DiagonalChart f) (a : ℕ)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) (r : ℕ)
    (x : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A)
    (hx : algebraMap A (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A) h * x ∈
      C.kernel a ^ (r + 1)) :
    x ∈ C.kernel a ^ r := by
  let ι := Fin (a + 1) × {v // v ∈ C.V}
  let P := MvPolynomial ι A
  let R₀ : DividedPowerRing.{u} := botDPRing (A ⧸ G.I)
  let P₀ := MvPolynomial ι R₀
  let K : Ideal P := C.kernel a
  let K₀ : Ideal P₀ := RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
    (fun i : ι => i.2.val))
  let hP : P := algebraMap A P h
  let φP : P →+* P₀ := MvPolynomial.map (Ideal.Quotient.mk G.I)
  have hφP_surj : Function.Surjective φP :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker_φP : RingHom.ker φP = Ideal.span {hP} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hcoeff : ∀ d, p.coeff d ∈ Ideal.span {h} := fun d => by
        rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map]
        change (φP p).coeff d = 0
        rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      choose c hc using fun d => Ideal.mem_span_singleton.mp (hcoeff d)
      have hpeq : p = hP * (∑ d ∈ p.support, MvPolynomial.monomial d (c d)) := by
        ext d
        rw [show hP = MvPolynomial.C h from rfl, MvPolynomial.coeff_C_mul]
        classical
        have hsum_coeff : ∀ (s : Finset (ι →₀ ℕ)),
            (∑ d' ∈ s, MvPolynomial.monomial d' (c d')).coeff d =
            ∑ d' ∈ s, (MvPolynomial.monomial d' (c d')).coeff d := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply]
          | insert u s hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, ih]
        rw [hsum_coeff]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        split_ifs with hmem
        · exact hc d
        · rw [mul_zero]
          exact MvPolynomial.notMem_support_iff.mp hmem
      rw [hpeq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C h) = 0
      rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm ▸ Ideal.subset_span rfl),
        map_zero]
  have hhP_mem : hP ∈ K := by
    change C.evaluation a (MvPolynomial.C h) = 0
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm ▸ Ideal.subset_span rfl), map_zero]
  have hhP_reg : IsLeftRegular hP := by
    intro p₁ p₂ hEq
    ext d
    apply hh
    have hc := congrArg (fun p : P => p.coeff d) hEq
    change (MvPolynomial.C h * p₁).coeff d = (MvPolynomial.C h * p₂).coeff d at hc
    rwa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hc
  have hloc : Crystalline.HasLocalFlatCoordinates (A := R₀) K₀ :=
    chart_hasLocalFlatCoordinates C a
  let S₀ : Set P₀ := Crystalline.flatCoordinateElements (A := R₀) K₀
  let S : Set P := φP ⁻¹' S₀
  have hspan_top : Ideal.span (S ∪ (K : Set P)) = ⊤ := by
    have himg : (Ideal.span (S ∪ (K : Set P))).map φP = ⊤ := by
      rw [Ideal.map_span, Set.image_union, Set.image_preimage_eq _ hφP_surj]
      have hKimg : Ideal.span (φP '' (K : Set P)) = K₀ := by
        rw [← Ideal.map_span, Ideal.span_eq]
        exact map_kernel_eq_pdKernel C a
      rw [Ideal.span_union, hKimg, ← Ideal.span_eq K₀, ← Ideal.span_union]
      exact Crystalline.span_flatCoordinateElements_union_eq_top hloc
    have h1 : (1 : P₀) ∈ (Ideal.span (S ∪ (K : Set P))).map φP := himg.symm ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ hφP_surj] at h1
    obtain ⟨z, hz, hz1⟩ := h1
    have hsub : 1 - z ∈ RingHom.ker φP := by
      rw [RingHom.mem_ker, map_sub, map_one, hz1, sub_self]
    rw [hker_φP] at hsub
    have hsub_mem : 1 - z ∈ Ideal.span (S ∪ (K : Set P)) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inr hhP_mem))) hsub
    exact Ideal.eq_top_of_isUnit_mem _ (by simpa only [add_sub_cancel] using add_mem hz hsub_mem)
      isUnit_one
  let L : Ideal P := (K ^ r).colon {x}
  have hle_rad : Ideal.span (S ∪ (K : Set P)) ≤ L.radical := by
    rw [Ideal.span_le]
    rintro g (hgS | hgK)
    · rcases hgS with ⟨c, t, ht, htJ⟩
      let g₀ : P₀ := φP g
      let R := Localization.Away g
      let hR : R := algebraMap P R hP
      have hhR_reg : IsLeftRegular hR := by
        have hhP_full : IsRegular hP :=
          ⟨hhP_reg, fun p₁ p₂ hp => hhP_reg (by
            dsimp only at hp ⊢
            rw [mul_comm hP p₁, mul_comm hP p₂]
            exact hp)⟩
        have _ : Module.Flat P R := IsLocalization.flat R (Submonoid.powers g)
        have hsm := Module.Flat.isSMulRegular_of_isRegular (M := R) hhP_full
        intro u v huv
        exact hsm (by simpa only [Algebra.smul_def] using huv)
      let eP : (P ⧸ Ideal.span {hP}) ≃+* P₀ :=
        (Ideal.quotEquivOfEq hker_φP.symm).trans
          (RingHom.quotientKerEquivOfSurjective hφP_surj)
      have heP_mk : ∀ p : P, eP (Ideal.Quotient.mk (Ideal.span {hP}) p) = φP p := fun p => by
        rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
          RingHom.quotientKerEquivOfSurjective_apply_mk]
      let Q₁ := R ⧸ (Ideal.span {hP}).map (algebraMap P R)
      let φQ₁ : (P ⧸ Ideal.span {hP}) →+* Q₁ :=
        Ideal.quotientMap _ (algebraMap P R) Ideal.le_comap_map
      let _ : Algebra (P ⧸ Ideal.span {hP}) Q₁ := φQ₁.toAlgebra
      have _ : IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {hP}) g) Q₁ :=
        isLocalization_away_quotient (Ideal.span {hP}) g
      have hM_map : (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {hP}) g)).map eP.toMonoidHom =
          Submonoid.powers g₀ := by
        rw [Submonoid.map_powers]
        change Submonoid.powers (eP (Ideal.Quotient.mk (Ideal.span {hP}) g)) = _
        rw [heP_mk]
      let eLoc : Q₁ ≃+* Localization.Away g₀ :=
        IsLocalization.ringEquivOfRingEquiv Q₁ (Localization.Away g₀) eP hM_map
      have hspan_hR : (Ideal.span {hP}).map (algebraMap P R) = Ideal.span {hR} := by
        rw [Ideal.map_span, Set.image_singleton]
      let eR : Q₁ ≃+* (R ⧸ Ideal.span {hR}) := Ideal.quotEquivOfEq hspan_hR
      let eQuot : Localization.Away g₀ ≃+* (R ⧸ Ideal.span {hR}) := eLoc.symm.trans eR
      have heQuot_map : ∀ p : P,
          eQuot (algebraMap P₀ (Localization.Away g₀) (φP p)) =
            Ideal.Quotient.mk (Ideal.span {hR}) (algebraMap P R p) := by
        intro p
        have h1 : eLoc (φQ₁ (Ideal.Quotient.mk (Ideal.span {hP}) p)) =
            algebraMap P₀ (Localization.Away g₀) (φP p) := by
          rw [← heP_mk p]
          exact IsLocalization.ringEquivOfRingEquiv_eq hM_map (Ideal.Quotient.mk (Ideal.span {hP}) p)
        change eR (eLoc.symm (algebraMap P₀ (Localization.Away g₀) (φP p))) = _
        rw [← h1, eLoc.symm_apply_apply]
        change Ideal.quotEquivOfEq hspan_hR
          (Ideal.Quotient.mk _ (algebraMap P R p)) = _
        rw [Ideal.quotEquivOfEq_mk]
      choose s hs using fun j : Fin c => Ideal.Quotient.mk_surjective (eQuot (t j))
      have ht_h1 : Koszul.IsH1Regular t := by
        let _ : Algebra (MvPolynomial (Fin c) R₀) (Localization.Away g₀) :=
          (MvPolynomial.aeval t).toRingHom.toAlgebra
        have _ : Module.Flat (MvPolynomial (Fin c) R₀) (Localization.Away g₀) :=
          RingHom.flat_algebraMap_iff.mp ht
        have hwr := isWeaklyRegular_flat_baseChange (R := MvPolynomial (Fin c) R₀)
          (S := Localization.Away g₀) (MvPolynomial.X : Fin c → MvPolynomial (Fin c) R₀)
          (isWeaklyRegular_mvPoly_X R₀ c)
        have hteq : (fun j : Fin c =>
            algebraMap (MvPolynomial (Fin c) R₀) (Localization.Away g₀) (MvPolynomial.X j)) = t :=
          funext fun j => MvPolynomial.aeval_X t j
        rw [hteq] at hwr
        exact (Koszul.isH1RegularOn_self_iff t).mp
          ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 hwr).isH1RegularOn)
      have hs_h1 : Koszul.IsH1Regular
          (fun j : Fin c => Ideal.Quotient.mk (Ideal.span (Set.range ![hR])) (s j)) := by
        have hrange : Set.range (![hR] : Fin 1 → R) = {hR} := by
          ext y
          simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun hy => ⟨0, hy.symm⟩⟩
        rw [hrange]
        have heq : (fun j : Fin c => Ideal.Quotient.mk (Ideal.span {hR}) (s j)) =
            (fun j : Fin c => eQuot (t j)) := funext hs
        rw [heq]
        exact isH1Regular_map_ringEquiv eQuot t ht_h1
      let F : Fin (1 + c) → R := Fin.append ![hR] s
      have hF_qr : RingTheory.Sequence.IsQuasiRegular R (List.ofFn F) :=
        Koszul.isQuasiRegular_append_of_isH1Regular_quotient ![hR] s
          (isQuasiRegular_singleton_of_isLeftRegular hhR_reg) hs_h1
      have hK_map : K.map (algebraMap P R) = Ideal.span (Set.range F) := by
        let πR := Ideal.Quotient.mk (Ideal.span {hR})
        have hker_πR : RingHom.ker πR = Ideal.span {hR} := Ideal.mk_ker
        have hle1 : RingHom.ker πR ≤ K.map (algebraMap P R) := by
          rw [hker_πR, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem _ hhP_mem
        have hle2 : RingHom.ker πR ≤ Ideal.span (Set.range F) := by
          rw [hker_πR, Ideal.span_singleton_le_iff_mem]
          exact Ideal.subset_span ⟨0, rfl⟩
        have himg_eq : (K.map (algebraMap P R)).map πR = (Ideal.span (Set.range F)).map πR := by
          have hL : (K.map (algebraMap P R)).map πR =
              (K₀.map (algebraMap P₀ (Localization.Away g₀))).map eQuot.toRingHom := by
            have hK0_eq : K₀ = K.map φP := (map_kernel_eq_pdKernel C a).symm
            rw [Ideal.map_map, Ideal.map_map, hK0_eq, Ideal.map_map]
            congr 1
            apply RingHom.ext
            intro p
            exact (heQuot_map p).symm
          rw [hL, htJ, show R₀.ideal = ⊥ from rfl, Ideal.map_bot, bot_sup_eq,
            Ideal.map_span, Ideal.map_span]
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            apply Ideal.subset_span
            refine ⟨F (Fin.natAdd 1 j), ⟨Fin.natAdd 1 j, rfl⟩, ?_⟩
            have hFj : F (Fin.natAdd 1 j) = s j := Fin.append_right ![hR] s j
            rw [hFj]
            exact hs j
          · rw [Ideal.span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
            refine Fin.addCases (fun i₀ => ?_) (fun j => ?_) i
            · have hi0 : i₀ = 0 := Fin.eq_zero i₀
              subst hi0
              have hzero : πR (F (Fin.castAdd c 0)) = 0 := by
                change Ideal.Quotient.mk (Ideal.span {hR}) hR = 0
                exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              rw [hzero]
              exact Ideal.zero_mem _
            · apply Ideal.subset_span
              refine ⟨t j, ⟨j, rfl⟩, ?_⟩
              have hFj : F (Fin.natAdd 1 j) = s j := Fin.append_right ![hR] s j
              rw [hFj]
              exact (hs j).symm
        apply le_antisymm
        · intro z hz
          have hmz : πR z ∈ (Ideal.span (Set.range F)).map πR :=
            himg_eq ▸ Ideal.mem_map_of_mem πR hz
          rw [Ideal.mem_map_iff_of_surjective πR Ideal.Quotient.mk_surjective] at hmz
          obtain ⟨w, hw, hwz⟩ := hmz
          have hsub : z - w ∈ RingHom.ker πR := by
            rw [RingHom.mem_ker, map_sub, hwz, sub_self]
          simpa only [add_sub_cancel] using add_mem hw (hle2 hsub)
        · intro z hz
          have hmz : πR z ∈ (K.map (algebraMap P R)).map πR :=
            himg_eq.symm ▸ Ideal.mem_map_of_mem πR hz
          rw [Ideal.mem_map_iff_of_surjective πR Ideal.Quotient.mk_surjective] at hmz
          obtain ⟨w, hw, hwz⟩ := hmz
          have hsub : z - w ∈ RingHom.ker πR := by
            rw [RingHom.mem_ker, map_sub, hwz, sub_self]
          simpa only [add_sub_cancel] using add_mem hw (hle1 hsub)
      have hxR : F 0 * algebraMap P R x ∈ (Ideal.span (Set.range F)) ^ (r + 1) := by
        rw [← hK_map, ← Ideal.map_pow]
        change hR * algebraMap P R x ∈ _
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ hx
      have hxR' : algebraMap P R x ∈ (K ^ r).map (algebraMap P R) := by
        rw [Ideal.map_pow, hK_map]
        exact colon_first_of_isQuasiRegular F hF_qr r (algebraMap P R x) hxR
      obtain ⟨⟨⟨k, hk⟩, ⟨s', n, rfl⟩⟩, hks⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) R).mp hxR'
      have hks' : algebraMap P R (x * g ^ n) = algebraMap P R k := by
        rw [map_mul]
        exact hks
      obtain ⟨⟨t', m, rfl⟩, htm⟩ :=
        IsLocalization.exists_of_eq (M := Submonoid.powers g) (S := R) hks'
      refine ⟨m + n, ?_⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have hmem : g ^ m * k ∈ K ^ r := (K ^ r).mul_mem_left _ hk
      have htm' : g ^ m * (x * g ^ n) = g ^ m * k := htm
      rw [pow_add, mul_assoc, mul_comm (g ^ n) x, htm']
      exact hmem
    · refine ⟨r, ?_⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact Ideal.mul_mem_right x _ (Ideal.pow_mem_pow hgK r)
  have h1 : (1 : P) ∈ L.radical := hle_rad (hspan_top.symm ▸ Submodule.mem_top)
  obtain ⟨m, hm⟩ := h1
  rw [one_pow, Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at hm
  exact hm

end ColonHelpers

section DerivedHelpers

private theorem smul_exact_extendScalars {R : Type u} [CommRing R] (h : R)
    (X : ModuleCat.{u} R) :
    let q := Ideal.Quotient.mk (Ideal.span {h})
    let F := ModuleCat.extendScalars.{u,u,u} q
    let G := ModuleCat.restrictScalars.{u} q
    let f : X ⟶ X := ModuleCat.ofHom (LinearMap.lsmul R X h)
    let g : X ⟶ G.obj (F.obj X) := (ModuleCat.extendRestrictScalarsAdj q).unit.app X
    f ≫ g = 0 ∧ Function.Surjective g.hom ∧ Function.Exact f.hom g.hom := by
  intro q F G f g
  have hcomp : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    ext x
    change (1 : R ⧸ Ideal.span {h}) ⊗ₜ[R] (h • x) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hq0 : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change q h ⊗ₜ[R] x = 0
    rw [hq0, TensorProduct.zero_tmul]
  have hsurj : Function.Surjective g.hom := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r₀ x =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
      refine ⟨r • x, ?_⟩
      change (1 : R ⧸ Ideal.span {h}) ⊗ₜ[R] (r • x) = q r ⊗ₜ[R] x
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁
      obtain ⟨x₂, hx₂⟩ := ih₂
      exact ⟨x₁ + x₂, (map_add g.hom x₁ x₂).trans (by rw [hx₁, hx₂]; rfl)⟩
  have hex : Function.Exact f.hom g.hom := by
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      let Q := X ⧸ LinearMap.range (LinearMap.lsmul R X h)
      let bil : (R ⧸ Ideal.span {h}) →ₗ[R] X →ₗ[R] Q :=
        Submodule.liftQ (Ideal.span {h})
          { toFun := fun r => Submodule.mkQ _ ∘ₗ LinearMap.lsmul R X r
            map_add' := fun r₁ r₂ => by
              ext y; change Submodule.mkQ _ ((r₁ + r₂) • y) = _; rw [add_smul, map_add]; rfl
            map_smul' := fun s r => by
              ext y; change Submodule.mkQ _ ((s * r) • y) = _; rw [mul_smul, map_smul]; rfl }
          (by
            intro r hr
            obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
            ext y
            change Submodule.mkQ _ ((h * s) • y) = 0
            rw [mul_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨s • y, rfl⟩)
      let ψ : TensorProduct R (R ⧸ Ideal.span {h}) X →ₗ[R] Q := TensorProduct.lift bil
      have hψ : ψ (g.hom x) = Submodule.mkQ _ x := by
        change bil (1 : R ⧸ Ideal.span {h}) x = Submodule.mkQ _ x
        change Submodule.mkQ _ ((1 : R) • x) = Submodule.mkQ _ x
        rw [one_smul]
      have hx' : (g.hom x : TensorProduct R (R ⧸ Ideal.span {h}) ↑X) = 0 := hx
      have h0 : Submodule.mkQ (LinearMap.range (LinearMap.lsmul R X h)) x = 0 :=
        hψ.symm.trans ((congrArg ψ hx').trans (map_zero ψ))
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [LinearMap.mem_ker]
      have hfg := congrArg (fun φ : X ⟶ G.obj (F.obj X) => φ.hom y) hcomp
      exact hfg
  exact ⟨hcomp, hsurj, hex⟩

private theorem reductionDiscrete_of_regular_principal
    {R : Type u} [CommRing R] (I : Ideal R)
    (hI : I = ⊥ ∨ ∃ h : R, IsLeftRegular h ∧ I = Ideal.span {h})
    (M : Type u) [AddCommGroup M] [Module R M]
    (hM : ∀ h : R, IsLeftRegular h → I = Ideal.span {h} → IsSMulRegular M h) :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M))) := by
  let q := Ideal.Quotient.mk I
  let F := ModuleCat.extendScalars.{u,u,u} q
  let G := ModuleCat.restrictScalars.{u} q
  let _ : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q
  let M₀ : ModuleCat.{u} R := ModuleCat.of R M
  let sM : CochainComplex (ModuleCat.{u} R) ℤ := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M₀
  let P : ProjectiveResolution M₀ := ProjectiveResolution.of M₀
  let K : CochainComplex (ModuleCat.{u} R) ℤ := P.complex.extend ComplexShape.embeddingDownNat
  have _ : K.IsStrictlyLE 0 := inferInstance
  have hprojK : ∀ i : ℤ, Projective (K.X i) := by
    intro i
    by_cases hi : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      exact Projective.of_iso (P.complex.extendXIso ComplexShape.embeddingDownNat hn).symm
        (P.projective n)
    · have hz : Limits.IsZero (K.X i) :=
        HomologicalComplex.isZero_extend_X P.complex ComplexShape.embeddingDownNat i
          (fun n hn => hi ⟨n, hn⟩)
      exact ⟨fun {E X} f e _ => ⟨0, hz.eq_of_src _ _⟩⟩
  let π : K ⟶ sM :=
    HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M₀ 0 0 rfl).hom
  have _ : QuasiIso (HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff P.π ComplexShape.embeddingDownNat).mpr P.quasiIso
  have _ : QuasiIso π := inferInstance
  have hcompK : IsIso (D.comparison.app K) := D.comparison_isIso_of_projective K 0
  have hQπ : IsIso (DerivedCategory.Q.map π) := inferInstance
  have hDπ : IsIso (D.functor.map (DerivedCategory.Q.map π)) := inferInstance
  have _ : G.ReflectsIsomorphisms := ⟨fun f hf => by
    rw [ConcreteCategory.isIso_iff_bijective] at hf ⊢
    exact hf⟩
  have hQGF : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map
      ((F.mapHomologicalComplex (.up ℤ)).map π)) := by
    rcases hI with rfl | ⟨h, hh, rfl⟩
    · let eBot : (R ⧸ (⊥ : Ideal R)) ≃ₗ[R] R := Submodule.quotEquivOfEqBot ⊥ rfl
      let eObj : ∀ X : ModuleCat.{u} R, G.obj (F.obj X) ≅ X := fun X =>
        ((TensorProduct.congr eBot (LinearEquiv.refl R X)).trans
          (TensorProduct.lid R X)).toModuleIso
      have hnat_e : ∀ {X Y : ModuleCat.{u} R} (φ : X ⟶ Y),
          G.map (F.map φ) ≫ (eObj Y).hom = (eObj X).hom ≫ φ := by
        intro X Y φ
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro r₀ x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        change (eBot (Ideal.Quotient.mk ⊥ r)) • φ.hom x =
          φ.hom ((eBot (Ideal.Quotient.mk ⊥ r)) • x)
        rw [map_smul]
      let eGF : F ⋙ G ≅ 𝟭 (ModuleCat.{u} R) := NatIso.ofComponents eObj (fun φ => hnat_e φ)
      let eC : (F.mapHomologicalComplex (.up ℤ)) ⋙ (G.mapHomologicalComplex (.up ℤ)) ≅
          𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) :=
        NatIso.ofComponents
          (fun C => HomologicalComplex.Hom.isoOfComponents (fun i => eGF.app (C.X i))
            (fun i j _ => (eGF.hom.naturality (C.d i j)).symm))
          (fun φ => HomologicalComplex.hom_ext _ _ fun i => eGF.hom.naturality (φ.f i))
      have heq : (G.mapHomologicalComplex (.up ℤ)).map ((F.mapHomologicalComplex (.up ℤ)).map π) =
          (eC.app K).hom ≫ π ≫ (eC.app sM).inv := by
        have hnatC : (G.mapHomologicalComplex (.up ℤ)).map
            ((F.mapHomologicalComplex (.up ℤ)).map π) ≫ (eC.app sM).hom =
            (eC.app K).hom ≫ π := eC.hom.naturality π
        calc
          (G.mapHomologicalComplex (.up ℤ)).map ((F.mapHomologicalComplex (.up ℤ)).map π)
              = ((G.mapHomologicalComplex (.up ℤ)).map
                  ((F.mapHomologicalComplex (.up ℤ)).map π) ≫ (eC.app sM).hom) ≫
                  (eC.app sM).inv := by
                rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (eC.app K).hom ≫ π ≫ (eC.app sM).inv := by
                rw [hnatC, Category.assoc]
      rw [heq]
      infer_instance
    · have hh_full : IsRegular h :=
        ⟨hh, fun x₁ x₂ h12 => hh (by
          dsimp only at h12 ⊢
          rw [mul_comm h x₁, mul_comm h x₂]
          exact h12)⟩
      let mkMulH : ∀ (C : CochainComplex (ModuleCat.{u} R) ℤ), C ⟶ C := fun C =>
        { f := fun i => ModuleCat.ofHom (LinearMap.lsmul R (C.X i) h)
          comm' := fun i j _ => by
            apply ModuleCat.hom_ext
            ext x
            exact map_smul (C.d i j).hom h x }
      let mkEta : ∀ (C : CochainComplex (ModuleCat.{u} R) ℤ),
          C ⟶ (G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj C) :=
        fun C =>
          { f := fun i => (ModuleCat.extendRestrictScalarsAdj q).unit.app (C.X i)
            comm' := fun i j _ => (ModuleCat.extendRestrictScalarsAdj q).unit.naturality (C.d i j) }
      have hShort : ∀ (C : CochainComplex (ModuleCat.{u} R) ℤ),
          (∀ i, IsSMulRegular (C.X i) h) →
          (ShortComplex.mk (mkMulH C) (mkEta C) (HomologicalComplex.hom_ext _ _ fun i =>
            (smul_exact_extendScalars h (C.X i)).1)).ShortExact := by
        intro C hreg
        rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
        intro i
        obtain ⟨_, hsurj, hex⟩ := smul_exact_extendScalars h (C.X i)
        have hmono : Mono (mkMulH C |>.f i) := (ModuleCat.mono_iff_injective _).mpr (hreg i)
        have hepi : Epi (mkEta C |>.f i) := (ModuleCat.epi_iff_surjective _).mpr hsurj
        exact
          { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex
            mono_f := hmono
            epi_g := hepi }
      have hregK : ∀ i, IsSMulRegular (K.X i) h := fun i => by
        have _ : Projective (K.X i) := hprojK i
        have _ : Module.Projective R (K.X i) := inferInstance
        have _ : Module.Flat R (K.X i) := Module.Flat.of_projective
        exact Module.Flat.isSMulRegular_of_isRegular (M := K.X i) hh_full
      have hregM : ∀ i, IsSMulRegular (sM.X i) h := fun i => by
        by_cases hi : i = 0
        · subst hi
          let e0 := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀).toLinearEquiv
          intro x y hxy
          apply e0.injective
          apply hM h hh rfl
          change h • e0 x = h • e0 y
          rw [← map_smul, ← map_smul]
          exact congrArg e0 hxy
        · have hz : Limits.IsZero (sM.X i) :=
            HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi
          have hsub : Subsingleton (sM.X i) := ModuleCat.isZero_iff_subsingleton.mp hz
          intro x y _
          exact Subsingleton.elim x y
      let SK := ShortComplex.mk (mkMulH K) (mkEta K) (HomologicalComplex.hom_ext _ _ fun i =>
        (smul_exact_extendScalars h (K.X i)).1)
      let SM := ShortComplex.mk (mkMulH sM) (mkEta sM) (HomologicalComplex.hom_ext _ _ fun i =>
        (smul_exact_extendScalars h (sM.X i)).1)
      have hSK : SK.ShortExact := hShort K hregK
      have hSM : SM.ShortExact := hShort sM hregM
      have hcommF : mkMulH K ≫ π = π ≫ mkMulH sM :=
        HomologicalComplex.hom_ext _ _ fun i => by
          apply ModuleCat.hom_ext
          ext x
          exact map_smul (π.f i).hom h x
      have hcommG : mkEta K ≫ (G.mapHomologicalComplex (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map π) = π ≫ mkEta sM :=
        HomologicalComplex.hom_ext _ _ fun i =>
          ((ModuleCat.extendRestrictScalarsAdj q).unit.naturality (π.f i)).symm
      let GFπ := (G.mapHomologicalComplex (.up ℤ)).map ((F.mapHomologicalComplex (.up ℤ)).map π)
      have hzeroM : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (sM.homology i) := fun i hi =>
        (sM.sc i).isZero_homology_of_isZero_X₂
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi)
      have hzeroK : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (K.homology i) := fun i hi =>
        (hzeroM i hi).of_iso (asIso (HomologicalComplex.homologyMap π i))
      have hzeroGFM : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (SM.X₃.homology i) := fun i hi =>
        (SM.X₃.sc i).isZero_homology_of_isZero_X₂
          (G.map_isZero (F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi)))
      have hmonoM0 : Mono (HomologicalComplex.homologyMap SM.f 0) := by
        let eH : sM.homology 0 ≅ M₀ := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M₀
        have hsq : HomologicalComplex.homologyMap SM.f 0 ≫ eH.hom =
            eH.hom ≫ ModuleCat.ofHom (LinearMap.lsmul R M₀ h) := by
          have hnat := HomologicalComplex.singleObjHomologySelfIso_hom_naturality (.up ℤ) 0
            (ModuleCat.ofHom (LinearMap.lsmul R M₀ h))
          have hf_eq : SM.f = (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map
              (ModuleCat.ofHom (LinearMap.lsmul R M₀ h)) :=
            HomologicalComplex.hom_ext _ _ fun i => by
              by_cases hi : i = 0
              · subst hi
                apply ModuleCat.hom_ext
                ext x
                have hsf := HomologicalComplex.single_map_f_self (.up ℤ) 0
                  (ModuleCat.ofHom (LinearMap.lsmul R M₀ h))
                change h • x = (((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).map
                  (ModuleCat.ofHom (LinearMap.lsmul R M₀ h))).f 0).hom x
                rw [hsf]
                change h • x = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀).inv.hom
                  (h • (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀).hom.hom x)
                rw [← map_smul]
                exact (congrArg (fun φ : sM.X 0 ⟶ sM.X 0 => φ.hom (h • x))
                  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M₀).hom_inv_id).symm
              · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M₀ i hi).eq_of_src _ _
          rw [hf_eq]
          exact hnat
        have hmono_lsmul : Mono (ModuleCat.ofHom (LinearMap.lsmul R M₀ h)) :=
          (ModuleCat.mono_iff_injective _).mpr (hM h hh rfl)
        have hmono_rhs : Mono (eH.hom ≫ ModuleCat.ofHom (LinearMap.lsmul R M₀ h)) :=
          mono_comp _ _
        rw [← hsq] at hmono_rhs
        exact mono_of_mono (HomologicalComplex.homologyMap SM.f 0) eH.hom
      have hmonoK0 : Mono (HomologicalComplex.homologyMap SK.f 0) := by
        have hHcomm : HomologicalComplex.homologyMap SK.f 0 ≫ HomologicalComplex.homologyMap π 0 =
            HomologicalComplex.homologyMap π 0 ≫ HomologicalComplex.homologyMap SM.f 0 := by
          rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcommF]
        have hmono_rhs : Mono (HomologicalComplex.homologyMap π 0 ≫
            HomologicalComplex.homologyMap SM.f 0) := mono_comp _ _
        rw [← hHcomm] at hmono_rhs
        exact mono_of_mono (HomologicalComplex.homologyMap SK.f 0) (HomologicalComplex.homologyMap π 0)
      rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap]
      by_cases hi : i = 0
      · subst hi
        have hExK := hSK.homology_exact₂ 0
        have hExM := hSM.homology_exact₂ 0
        have hEpiK : Epi (HomologicalComplex.homologyMap SK.g 0) :=
          (hSK.homology_exact₃ 0 1 rfl).epi_f ((hzeroK 1 one_ne_zero).eq_of_tgt _ _)
        have hEpiM : Epi (HomologicalComplex.homologyMap SM.g 0) :=
          (hSM.homology_exact₃ 0 1 rfl).epi_f ((hzeroM 1 one_ne_zero).eq_of_tgt _ _)
        have hHcommF : HomologicalComplex.homologyMap SK.f 0 ≫ HomologicalComplex.homologyMap π 0 =
            HomologicalComplex.homologyMap π 0 ≫ HomologicalComplex.homologyMap SM.f 0 := by
          rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcommF]
        have hHcommG : HomologicalComplex.homologyMap SK.g 0 ≫ HomologicalComplex.homologyMap GFπ 0 =
            HomologicalComplex.homologyMap π 0 ≫ HomologicalComplex.homologyMap SM.g 0 := by
          rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcommG]
        have hπ_bij : Function.Bijective (HomologicalComplex.homologyMap π 0).hom :=
          (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
        have hgK_surj : Function.Surjective (HomologicalComplex.homologyMap SK.g 0).hom :=
          (ModuleCat.epi_iff_surjective _).mp hEpiK
        have hgM_surj : Function.Surjective (HomologicalComplex.homologyMap SM.g 0).hom :=
          (ModuleCat.epi_iff_surjective _).mp hEpiM
        rw [ShortComplex.moduleCat_exact_iff] at hExK hExM
        rw [ConcreteCategory.isIso_iff_bijective]
        constructor
        · intro x₁ x₂ hEq
          apply sub_eq_zero.mp
          have hx0 : (HomologicalComplex.homologyMap GFπ 0).hom (x₁ - x₂) = 0 := by
            rw [map_sub, hEq, sub_self]
          obtain ⟨w, hw⟩ := hgK_surj (x₁ - x₂)
          have hgw : (HomologicalComplex.homologyMap SM.g 0).hom
              ((HomologicalComplex.homologyMap π 0).hom w) = 0 := by
            have hc := congrArg (fun φ : K.homology 0 ⟶ SM.X₃.homology 0 => φ.hom w) hHcommG
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
            rw [← hc, hw, hx0]
          obtain ⟨z, hz⟩ := hExM _ hgw
          obtain ⟨u, hu⟩ := hπ_bij.2 z
          have hwu : (HomologicalComplex.homologyMap SK.f 0).hom u = w := by
            apply hπ_bij.1
            have hc := congrArg (fun φ : K.homology 0 ⟶ sM.homology 0 => φ.hom u) hHcommF
            dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
            rw [hc, hu, hz]
          rw [← hw, ← hwu]
          have h0 := congrArg (fun φ : K.homology 0 ⟶ SK.X₃.homology 0 => φ.hom u)
            (show HomologicalComplex.homologyMap SK.f 0 ≫ HomologicalComplex.homologyMap SK.g 0 = 0 from
              by rw [← HomologicalComplex.homologyMap_comp, SK.zero, HomologicalComplex.homologyMap_zero])
          exact h0
        · intro y
          obtain ⟨z, hz⟩ := hgM_surj y
          obtain ⟨w, hw⟩ := hπ_bij.2 z
          refine ⟨(HomologicalComplex.homologyMap SK.g 0).hom w, ?_⟩
          have hc := congrArg (fun φ : K.homology 0 ⟶ SM.X₃.homology 0 => φ.hom w) hHcommG
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
          rw [hc, hw, hz]
      · have hKi : Limits.IsZero (K.homology i) := hzeroK i hi
        have hGFMi : Limits.IsZero (SM.X₃.homology i) := hzeroGFM i hi
        have hmonoδ : Mono (hSK.δ i (i + 1) rfl) := hSK.mono_δ i (i + 1) rfl hKi
        have hδ0 : hSK.δ i (i + 1) rfl = 0 := by
          by_cases hi1 : i + 1 = 0
          · have hmonoF : Mono (HomologicalComplex.homologyMap SK.f (i + 1)) := by
              rw [hi1]; exact hmonoK0
            have hcomp := hSK.δ_comp i (i + 1) rfl
            rw [← Limits.zero_comp (f := HomologicalComplex.homologyMap SK.f (i + 1))] at hcomp
            exact (cancel_mono (HomologicalComplex.homologyMap SK.f (i + 1))).mp hcomp
          · exact (hzeroK (i + 1) hi1).eq_of_tgt _ _
        have hGFKi : Limits.IsZero (SK.X₃.homology i) := by
          rw [Limits.IsZero.iff_id_eq_zero]
          apply (cancel_mono (hSK.δ i (i + 1) rfl)).mp
          rw [Category.id_comp, Limits.zero_comp]
          exact hδ0
        exact ⟨⟨0, hGFKi.eq_of_src _ _, hGFMi.eq_of_src _ _⟩⟩
  have hQF : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map π) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G).mp hQGF
  have hQ_Fπ : IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map π)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} (R ⧸ I)) _).mpr hQF
  have hnat : D.functor.map (DerivedCategory.Q.map π) ≫ D.comparison.app sM =
      D.comparison.app K ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map π) :=
    D.comparison.naturality π
  have hcomp_iso : IsIso (D.functor.map (DerivedCategory.Q.map π) ≫ D.comparison.app sM) := by
    rw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hcompK hQ_Fπ
  exact IsIso.of_isIso_comp_left (D.functor.map (DerivedCategory.Q.map π)) (D.comparison.app sM)

end DerivedHelpers

section JetBoundHelpers

private theorem integral_of_local_multiples {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : L)
    (hx : ∀ p : Nat.Primes, ∃ u : ℕ, ¬ p.val ∣ u ∧ u • x ∈ Set.range f) :
    x ∈ Set.range f := by
  let I : Ideal ℤ := f.range.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ L x)
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span {d} = I := Ideal.span_singleton_generator I
  have hu : d.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨u, hu, hux⟩ := hx ⟨p, hp⟩
    have hI : (u : ℤ) ∈ I := by
      change (u : ℤ) • x ∈ Set.range f
      simpa only [natCast_zsmul] using hux
    have hdu : d ∣ (u : ℤ) := Ideal.mem_span_singleton.mp (hd.symm ▸ hI)
    exact hu (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hpd).trans hdu))
  have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I)
    (Int.isUnit_iff_natAbs_eq.mpr hu)
  have h1 : (1 : ℤ) ∈ I := ht ▸ Submodule.mem_top
  change (1 : ℤ) • x ∈ Set.range f at h1
  rwa [one_smul] at h1

private theorem prime_mul_factorial_pow_dvd (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    p * m.factorial ^ p ∣ (p * m).factorial := by
  have hind (k : ℕ) : (m - 1).factorial * m.factorial ^ k ∣ (m - 1 + k * m).factorial := by
    induction k with
    | zero => simp only [pow_zero, mul_one, zero_mul, add_zero, dvd_refl]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.add_mul, one_mul, ← add_assoc]
      exact (Nat.mul_dvd_mul_right ih m.factorial).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h1 := Nat.mul_dvd_mul_left (p * m) (hind (p - 1))
  have hpm : p * m - 1 = m - 1 + (p - 1) * m := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul]
    omega
  have hLHS : p * m * ((m - 1).factorial * m.factorial ^ (p - 1)) = p * m.factorial ^ p := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_sub_one, mul_assoc p'.succ m, ← mul_assoc m, Nat.mul_factorial_pred hm.ne',
      pow_succ']
  have hRHS : p * m * (m - 1 + (p - 1) * m).factorial = (p * m).factorial := by
    rw [← hpm, Nat.mul_factorial_pred (Nat.mul_pos hp hm).ne']
  rwa [hLHS, hRHS] at h1

private theorem padicValNat_mul_of_not_dvd {p a b : ℕ} (hp : p.Prime)
    (ha : ¬ p ∣ a) (hb : b ≠ 0) : padicValNat p (a * b) = padicValNat p b := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr ha
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  apply le_antisymm
  · rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb]
    have hd : p ^ multiplicity p (a * b) ∣ a * b :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_ne_zero ha0 hb)).mpr le_rfl
    exact (hcop.pow_left _).dvd_of_dvd_mul_left hd
  · rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_ne_zero ha0 hb)]
    have hd : p ^ multiplicity p b ∣ b :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb).mpr le_rfl
    exact hd.trans (dvd_mul_left b a)

private theorem padicValNat_factorial_le_pred {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    padicValNat p m.factorial ≤ m - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let q := m / p
    let rem := m % p
    have hm_eq : p * q + rem = m := Nat.div_add_mod m p
    have hrem : rem < p := Nat.mod_lt m hp.pos
    have hadd : ∀ t : ℕ, t < p → padicValNat p (p * q + t).factorial = padicValNat p (p * q).factorial := by
      intro t ht
      induction t with
      | zero => rw [add_zero]
      | succ t iht =>
        have hnot : ¬ p ∣ (p * q + t + 1) := by
          intro hdiv
          have h1 : p ∣ t + 1 := (Nat.dvd_add_right (dvd_mul_right p q)).mp
            (by simpa only [add_assoc] using hdiv)
          exact Nat.not_le_of_gt ht (Nat.le_of_dvd (Nat.succ_pos t) h1)
        have hfac : (p * q + (t + 1)).factorial = (p * q + t + 1) * (p * q + t).factorial := by
          rw [← add_assoc, Nat.factorial_succ]
        rw [hfac, padicValNat_mul_of_not_dvd hp hnot (Nat.factorial_ne_zero _),
          iht (Nat.lt_of_succ_lt ht)]
    rw [← hm_eq, hadd rem hrem, Masullo.padicValNat_factorial_prime_mul hp q]
    by_cases hq : q = 0
    · rw [hq]
      have h0 : padicValNat p (Nat.factorial 0) = 0 := by
        rw [Nat.factorial_zero, Nat.padicValNat_def]
        exact Nat.eq_zero_of_le_zero (by
          by_contra hpos
          have h1 : 1 ≤ multiplicity p 1 := by omega
          have hd : p ^ 1 ∣ 1 := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one one_ne_zero).mpr h1
          rw [pow_one] at hd
          exact hp.ne_one (Nat.eq_one_of_dvd_one hd))
      rw [h0]
      omega
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      have hp2 : 2 ≤ p := hp.two_le
      have h2q : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      have hq_lt : q < m := by omega
      have hih := ih q hq_lt hq_pos
      omega

private theorem denom_residue_mod (N : Normalization G) (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  induction j with
  | zero => exact N.residue p
  | succ j ih =>
    have hsub : N.denom p j - (p.val : A) ∈ G.I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ih, map_natCast, sub_self]
    have hmap : G.phi p (N.denom p j - (p.val : A)) ∈ G.I :=
      N.adams_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ hsub)
    rw [map_sub, map_natCast] at hmap
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmap
    rw [map_sub, map_natCast, sub_eq_zero] at h0
    rw [Normalization.denom, Function.iterate_succ_apply', ← Normalization.denom]
    exact h0

private theorem lambda_adams_algebraMap {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (n : ℕ) (a : A) :
    L.lambda.adams n (algebraMap A P a) = algebraMap A P (G.lambda.adams n a) := by
  simp only [TauCeti.PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
  rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, L.map_lambda]

private theorem base_denom_decomp (N : Normalization G) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e) :
    ∃ a₁ b₀ : A, N.d p = (p.val : A) * (1 + h * a₁) + h ^ e * b₀ := by
  have hd_mem : N.d p ∈ Ideal.span {(p.val : A)} ⊔ Ideal.span {h ^ e} := by
    rw [← Ideal.span_singleton_pow, ← hI]
    exact hJe (N.generates p ▸ Ideal.subset_span rfl)
  obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hd_mem
  obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp hx₁
  obtain ⟨b₀, hb₀⟩ := Ideal.mem_span_singleton.mp hx₂
  have hhe_I : h ^ e ∈ G.I :=
    Ideal.pow_le_self he.ne' (Ideal.pow_mem_pow (hI ▸ Ideal.subset_span rfl) e)
  have ha₀_mod : Ideal.Quotient.mk G.I a₀ = 1 := by
    have hmk : Ideal.Quotient.mk G.I (N.d p) = (p.val : A ⧸ G.I) * Ideal.Quotient.mk G.I a₀ := by
      rw [← hsum, ha₀, hb₀, map_add, map_mul, map_mul, map_natCast,
        Ideal.Quotient.eq_zero_iff_mem.mpr hhe_I, zero_mul, add_zero]
    rw [N.residue p] at hmk
    have hsub0 : p.val • (Ideal.Quotient.mk G.I a₀ - 1) = 0 := by
      rw [smul_sub, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hmk, sub_self]
    have _ := N.torsionFree
    exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp hsub0)
  have ha₀_sub : a₀ - 1 ∈ Ideal.span {h} := by
    rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha₀_mod, map_one, sub_self]
  obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp ha₀_sub
  refine ⟨a₁, b₀, ?_⟩
  have ha₀_eq : a₀ = 1 + h * a₁ := by linear_combination ha₁
  rw [← hsum, ha₀, hb₀, ha₀_eq]

private theorem base_phi_h_decomp (N : Normalization G) (p : Nat.Primes) (h : A)
    (hI : G.I = Ideal.span {h}) :
    ∃ v : A, G.phi p h = h * N.d p * v := by
  have h1 : G.phi p h ∈ Ideal.span {N.d p} := by
    rw [N.generates p]
    exact G.map_I_le p (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp h1
  have h2 : G.phi p h ∈ G.I :=
    N.adams_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))
  have hw₂_0 : Ideal.Quotient.mk G.I w₂ = 0 := by
    have hmk : p.val • Ideal.Quotient.mk G.I w₂ = 0 := by
      rw [nsmul_eq_mul, ← N.residue p, ← map_mul, ← hw₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have _ := N.torsionFree
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp hmk
  have hw₂_I : w₂ ∈ Ideal.span {h} := by
    rw [← hI]; exact Ideal.Quotient.eq_zero_iff_mem.mp hw₂_0
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw₂_I
  exact ⟨v, by rw [hw₂, hv]; ring⟩

private def localOrderTerms {P T : Type u} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T) : Set T :=
  {t | ∃ j k u : ℕ, ¬ p.val ∣ u ∧ ∃ b ∈ K ^ (j + e * k),
    (u * (j.factorial * p.val ^ k * k.factorial)) • t = toT b}

private theorem localOrderTerms_mem_of_ringHom {P T : Type u} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T) (b : P) :
    toT b ∈ localOrderTerms K p e toT :=
  ⟨0, 0, 1, p.property.not_dvd_one, b,
    by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
    by rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, one_smul]⟩

private theorem localOrderTerms_mul {P T : Type u} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ localOrderTerms K p e toT)
    (ht₂ : t₂ ∈ localOrderTerms K p e toT) :
    t₁ * t₂ ∈ localOrderTerms K p e toT := by
  obtain ⟨j₁, k₁, u₁, hu₁, b₁, hb₁, h1⟩ := ht₁
  obtain ⟨j₂, k₂, u₂, hu₂, b₂, hb₂, h2⟩ := ht₂
  refine ⟨j₁ + j₂, k₁ + k₂, u₁ * u₂,
    fun hd => (p.property.dvd_mul.mp hd).elim hu₁ hu₂,
    (((j₁ + j₂).choose j₁ * (k₁ + k₂).choose k₁ : ℕ) : P) * (b₁ * b₂), ?_, ?_⟩
  · apply Ideal.mul_mem_left
    have hexp : (j₁ + e * k₁) + (j₂ + e * k₂) = (j₁ + j₂) + e * (k₁ + k₂) := by ring
    rw [← hexp, pow_add]
    exact Ideal.mul_mem_mul hb₁ hb₂
  · have hj : (j₁ + j₂).choose j₁ * j₁.factorial * j₂.factorial = (j₁ + j₂).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j₁ j₂)
    have hk : (k₁ + k₂).choose k₁ * k₁.factorial * k₂.factorial = (k₁ + k₂).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k₁ k₂)
    have hden : u₁ * u₂ * ((j₁ + j₂).factorial * p.val ^ (k₁ + k₂) * (k₁ + k₂).factorial) =
        ((j₁ + j₂).choose j₁ * (k₁ + k₂).choose k₁) *
          ((u₁ * (j₁.factorial * p.val ^ k₁ * k₁.factorial)) *
            (u₂ * (j₂.factorial * p.val ^ k₂ * k₂.factorial))) := by
      rw [← hj, ← hk, pow_add]
      ring
    rw [hden, nsmul_eq_mul, map_mul, map_natCast, map_mul,
      ← h1, ← h2, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_mul]
    ring

private theorem localOrderSpan_mul {P T : Type u} [CommRing P] [CommRing T]
    (K : Ideal P) (p : Nat.Primes) (e : ℕ) (toT : P →+* T)
    {t₁ t₂ : T} (h1 : t₁ ∈ Submodule.span ℤ (localOrderTerms K p e toT))
    (h2 : t₂ ∈ Submodule.span ℤ (localOrderTerms K p e toT)) :
    t₁ * t₂ ∈ Submodule.span ℤ (localOrderTerms K p e toT) := by
  let M := Submodule.span ℤ (localOrderTerms K p e toT)
  induction h1 using Submodule.span_induction with
  | mem x₁ hx₁ =>
    induction h2 using Submodule.span_induction with
    | mem x₂ hx₂ => exact Submodule.subset_span (localOrderTerms_mul K p e toT hx₁ hx₂)
    | zero => rw [mul_zero]; exact M.zero_mem
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact M.add_mem hy₁ hy₂
    | smul n y _ hy => rw [mul_smul_comm]; exact M.smul_mem n hy
  | zero => rw [zero_mul]; exact M.zero_mem
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact M.add_mem hx₁ hx₂
  | smul n x _ hx => rw [smul_mul_assoc]; exact M.smul_mem n hx

private theorem localOrderSpan_other_prime (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (e : ℕ)
    {P T : Type u} [CommRing P] [CommRing T] [Algebra A P]
    (K : Ideal P) (toT : P →+* T) (ψ_all : Localization (N.allDenoms P) →+* T)
    (hψ_all_P : ∀ b : P, ψ_all (algebraMap P (Localization (N.allDenoms P)) b) = toT b)
    (hK_I : G.I.map (algebraMap A P) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r.val, toT b = 0)
    (ℓ : Nat.Primes) (hne : p ≠ ℓ) (z : Localization (N.primeDenoms P ℓ)) :
    ψ_all (N.includeLocalization ℓ z) ∈ Submodule.span ℤ (localOrderTerms K p e toT) := by
  have hcong : ∀ s ∈ N.primeDenoms P ℓ, ∃ m : ℕ, ((ℓ.val ^ m : ℕ) : P) - s ∈ K := by
    let S_cong : Submonoid P :=
      { carrier := {s | ∃ m : ℕ, ((ℓ.val ^ m : ℕ) : P) - s ∈ K}
        one_mem' := ⟨0, by rw [pow_zero, Nat.cast_one, sub_self]; exact K.zero_mem⟩
        mul_mem' := by
          rintro s₁ s₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
          refine ⟨m₁ + m₂, ?_⟩
          have hsplit : ((ℓ.val ^ (m₁ + m₂) : ℕ) : P) - s₁ * s₂ =
              ((ℓ.val ^ m₁ : ℕ) : P) * (((ℓ.val ^ m₂ : ℕ) : P) - s₂) +
                (((ℓ.val ^ m₁ : ℕ) : P) - s₁) * s₂ := by
            rw [pow_add, Nat.cast_mul]; ring
          rw [hsplit]
          exact K.add_mem (K.mul_mem_left _ hm₂) (K.mul_mem_right _ hm₁) }
    have hle : N.primeDenoms P ℓ ≤ S_cong := by
      refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
      · rintro _ ⟨m, rfl⟩
        exact ⟨m, by rw [Nat.cast_pow, sub_self]; exact K.zero_mem⟩
      · rintro _ ⟨j, rfl⟩
        refine ⟨1, ?_⟩
        rw [pow_one]
        have hsub : (ℓ.val : A) - N.denom ℓ j ∈ G.I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, denom_residue_mod N ℓ j, sub_self]
        have h1 : algebraMap A P ((ℓ.val : A) - N.denom ℓ j) ∈ G.I.map (algebraMap A P) :=
          Ideal.mem_map_of_mem _ hsub
        rw [map_sub, map_natCast] at h1
        exact hK_I h1
    exact fun s hs => hle hs
  obtain ⟨⟨a', ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj (N.primeDenoms P ℓ) z
  obtain ⟨m, hm⟩ := hcong s hs
  have hkill : toT (((ℓ.val ^ m : ℕ) : P) - s) ^ r.val = 0 := by
    rw [← map_pow]
    exact htoT_kill _ (Ideal.pow_mem_pow hm r.val)
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow ((ℓ.val ^ m : ℕ) : P) (((ℓ.val ^ m : ℕ) : P) - s) r.val
  rw [sub_sub_cancel] at hv
  have hvT : ((ℓ.val ^ m : ℕ) : T) ^ r.val = toT s * toT v := by
    have h1 := congrArg toT hv
    rw [map_sub, map_pow, map_natCast, map_pow, hkill, sub_zero, map_mul] at h1
    exact h1
  have hinc_eq : ψ_all (N.includeLocalization ℓ z) * toT s = toT a' := by
    have h1 := congrArg (fun w => ψ_all (N.includeLocalization ℓ w)) hzs
    rw [map_mul, map_mul] at h1
    have hP : ∀ b : P, ψ_all (N.includeLocalization ℓ (algebraMap P (Localization (N.primeDenoms P ℓ)) b)) =
        toT b := fun b => by
      rw [show N.includeLocalization ℓ (algebraMap P _ b) = algebraMap P (Localization (N.allDenoms P)) b from
        IsLocalization.map_eq (g := RingHom.id P) (N.primeDenoms_le ℓ) b]
      exact hψ_all_P b
    rwa [hP s, hP a'] at h1
  have hcop : ¬ p.val ∣ ℓ.val := fun hd =>
    hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property ℓ.property).mp hd))
  apply Submodule.subset_span
  refine ⟨0, 0, (ℓ.val ^ m) ^ r.val,
    fun hd => hcop (p.property.dvd_of_dvd_pow (p.property.dvd_of_dvd_pow hd)),
    v * a', by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
  rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, nsmul_eq_mul, Nat.cast_pow,
    hvT, map_mul, mul_comm (toT s) (toT v), mul_assoc, mul_comm (toT s), hinc_eq]

private theorem delta_divpow_mem {P F : Type u} [CommRing P] [CommRing F] [Algebra P F]
    (p : Nat.Primes) [Fact p.val.Prime] [TauCeti.DeltaRing p.val F]
    (hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : F))
    (A_sub : Subalgebra P F)
    (hinv_mem : ∀ u : ℕ, ¬ p.val ∣ u → Ring.inverse (u : F) ∈ A_sub)
    (w : F)
    (hφw : Ring.inverse (p.val : F) * TauCeti.DeltaRing.frobenius p.val F w ∈ A_sub)
    (hdivw : ∀ k : ℕ, 0 < k → Ring.inverse (k.factorial : F) * w ^ k ∈ A_sub)
    (m : ℕ) (hm : 0 < m) (y : F) (hy : (m.factorial : F) * y = w ^ m) :
    TauCeti.DeltaRing.delta p.val y ∈ A_sub := by
  let invN (n : ℕ) : F := Ring.inverse (n : F)
  have hinvN (n : ℕ) (hn : n ≠ 0) : (n : F) * invN n = 1 :=
    Ring.mul_inverse_cancel (n : F) (hnat_unit n hn)
  have hp0 : p.val ≠ 0 := p.property.ne_zero
  have hpuF : IsUnit (p.val : F) := hnat_unit p.val hp0
  let φF : F →+* F := TauCeti.DeltaRing.frobenius p.val F
  let δF : F → F := TauCeti.DeltaRing.delta p.val
  have hpow_div_fac : invN m.factorial * (p.val : F) ^ (m - 1) ∈ A_sub := by
    let ev := padicValNat p.val m.factorial
    let u := m.factorial.divMaxPow p.val
    have hu : ¬ p.val ∣ u := Nat.not_dvd_divMaxPow p.property.one_lt (Nat.factorial_ne_zero m)
    have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
    have hfac : u * p.val ^ ev = m.factorial := Nat.divMaxPow_mul_pow_padicValNat p.val m.factorial
    have hle : ev ≤ m - 1 := padicValNat_factorial_le_pred p.property hm
    have heq : invN m.factorial * (p.val : F) ^ (m - 1) =
        invN u * (p.val : F) ^ (m - 1 - ev) := by
      apply (hnat_unit m.factorial (Nat.factorial_ne_zero m)).mul_left_cancel
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← hfac,
        Nat.cast_mul, Nat.cast_pow]
      calc
        (p.val : F) ^ (m - 1)
            = (p.val : F) ^ ev * (p.val : F) ^ (m - 1 - ev) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
        _ = ((u : F) * invN u) * (p.val : F) ^ ev * (p.val : F) ^ (m - 1 - ev) := by
              rw [hinvN u hu0, one_mul]
        _ = (u : F) * (p.val : F) ^ ev * (invN u * (p.val : F) ^ (m - 1 - ev)) := by ring
    rw [heq]
    exact A_sub.mul_mem (hinv_mem u hu) (A_sub.pow_mem (A_sub.natCast_mem _) _)
  have hterm1 : invN p.val * φF y =
      (invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by
    apply (hnat_unit (p.val * m.factorial)
      (Nat.mul_ne_zero hp0 (Nat.factorial_ne_zero m))).mul_left_cancel
    rw [Nat.cast_mul]
    have hL : (p.val : F) * (m.factorial : F) * (invN p.val * φF y) = (φF w) ^ m := by
      calc
        (p.val : F) * (m.factorial : F) * (invN p.val * φF y)
            = ((p.val : F) * invN p.val) * ((m.factorial : F) * φF y) := by ring
        _ = φF ((m.factorial : F) * y) := by
              rw [hinvN p.val hp0, one_mul, map_mul, map_natCast]
        _ = (φF w) ^ m := by rw [hy, map_pow]
    have hR : (p.val : F) * (m.factorial : F) *
        ((invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m) = (φF w) ^ m := by
      calc
        _ = ((m.factorial : F) * invN m.factorial) *
              ((p.val : F) * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by ring
        _ = ((p.val : F) * (invN p.val * φF w)) ^ m := by
              rw [hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← pow_succ',
                Nat.sub_add_cancel hm, ← mul_pow]
        _ = (φF w) ^ m := by rw [← mul_assoc, hinvN p.val hp0, one_mul]
    exact hL.trans hR.symm
  obtain ⟨q, hq⟩ := prime_mul_factorial_pow_dvd p.val m p.property.pos hm
  have hterm2 : invN p.val * y ^ p.val =
      (q : F) * (invN (p.val * m).factorial * w ^ (p.val * m)) := by
    apply (hnat_unit (p.val * m.factorial ^ p.val)
      (Nat.mul_ne_zero hp0 (pow_ne_zero _ (Nat.factorial_ne_zero m)))).mul_left_cancel
    rw [Nat.cast_mul, Nat.cast_pow]
    have hL : (p.val : F) * (m.factorial : F) ^ p.val * (invN p.val * y ^ p.val) =
        w ^ (p.val * m) := by
      calc
        _ = ((p.val : F) * invN p.val) * ((m.factorial : F) * y) ^ p.val := by
              rw [mul_pow]; ring
        _ = w ^ (p.val * m) := by rw [hinvN p.val hp0, one_mul, hy, ← pow_mul, mul_comm]
    have hR : (p.val : F) * (m.factorial : F) ^ p.val *
        ((q : F) * (invN (p.val * m).factorial * w ^ (p.val * m))) = w ^ (p.val * m) := by
      have hqF : (p.val : F) * (m.factorial : F) ^ p.val * (q : F) = ((p.val * m).factorial : F) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← hq]
      rw [← mul_assoc, ← mul_assoc, hqF,
        hinvN (p.val * m).factorial (Nat.factorial_ne_zero _), one_mul]
    exact hL.trans hR.symm
  have hδy : δF y = invN p.val * φF y - invN p.val * y ^ p.val := by
    apply hpuF.mul_left_cancel
    have hf : φF y = y ^ p.val + (p.val : F) * δF y := TauCeti.DeltaRing.frobenius_apply y
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hinvN p.val hp0, one_mul, one_mul, hf]
    ring
  change δF y ∈ A_sub
  rw [hδy, hterm1, hterm2]
  exact A_sub.sub_mem (A_sub.mul_mem hpow_div_fac (A_sub.pow_mem hφw m))
    (A_sub.mul_mem (A_sub.natCast_mem q) (hdivw (p.val * m) (Nat.mul_pos p.property.pos hm)))

private theorem localOrderSpan_same_prime (N : Normalization G) (r : ℕ+) (p : Nat.Primes)
    (h : A) (hI : G.I = Ideal.span {h}) (e : ℕ) (he : 0 < e)
    (hJe : G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e)
    {P T : Type u} [CommRing P] [CommRing T] [Algebra A P]
    (K : Ideal P) (L : LambdaAlgebra G P) (toT : P →+* T) (ψ_all : Localization (N.allDenoms P) →+* T)
    (hψ_all_P : ∀ b : P, ψ_all (algebraMap P (Localization (N.allDenoms P)) b) = toT b)
    (hK_I : G.I.map (algebraMap A P) ≤ K)
    (htoT_kill : ∀ b ∈ K ^ r.val, toT b = 0)
    (hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T))
    (z : Localization (N.primeDenoms P p)) (hz : z ∈ N.primeFractions L K p) :
    ψ_all (N.includeLocalization p z) ∈ Submodule.span ℤ (localOrderTerms K p e toT) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let M_span : Submodule ℤ T := Submodule.span ℤ (localOrderTerms K p e toT)
  let M_p : Submonoid P := N.primeDenoms P p ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom
  have hle_p : N.primeDenoms P p ≤ M_p := le_sup_left
  have hMp_right : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ M_p := le_sup_right
  have hpow_le : Submonoid.powers (p.val : P) ≤ N.primeDenoms P p := le_sup_left
  have hclo_le : Submonoid.closure (Set.range fun j => algebraMap A P (N.denom p j)) ≤ N.primeDenoms P p :=
    le_sup_right
  have hMp_le : M_p ≤ N.allDenoms P := by
    refine sup_le (N.primeDenoms_le p) ?_
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨(n : A), (le_sup_left : _ ≤ N.denoms) ⟨n, hn, rfl⟩, map_intCast (algebraMap A P) n⟩
  let F := Localization M_p
  let cP : P →+* F := algebraMap P F
  let ι_p : Localization (N.primeDenoms P p) →+* F :=
    IsLocalization.map (M := N.primeDenoms P p) (T := M_p) F (RingHom.id P) hle_p
  let j_p : F →+* Localization (N.allDenoms P) :=
    IsLocalization.map (M := M_p) (T := N.allDenoms P) (Localization (N.allDenoms P)) (RingHom.id P) hMp_le
  have hι_P (b : P) : ι_p (algebraMap P (Localization (N.primeDenoms P p)) b) = cP b :=
    IsLocalization.map_eq (M := N.primeDenoms P p) (T := M_p) (g := RingHom.id P) hle_p b
  have hj_P (b : P) : j_p (cP b) = algebraMap P (Localization (N.allDenoms P)) b :=
    IsLocalization.map_eq (M := M_p) (T := N.allDenoms P) (g := RingHom.id P) hMp_le b
  have hinc_P (b : P) : N.includeLocalization p (algebraMap P (Localization (N.primeDenoms P p)) b) =
      algebraMap P (Localization (N.allDenoms P)) b :=
    IsLocalization.map_eq (M := N.primeDenoms P p) (T := N.allDenoms P) (g := RingHom.id P)
      (N.primeDenoms_le p) b
  have hjι : j_p.comp ι_p = N.includeLocalization p := by
    apply IsLocalization.ringHom_ext (N.primeDenoms P p)
    apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply]
    rw [hι_P b, hj_P b, hinc_P b]
  let g : F →+* T := ψ_all.comp j_p
  have hg_cP : ∀ b : P, g (cP b) = toT b := fun b => by
    change ψ_all (j_p (cP b)) = toT b
    rw [hj_P b, hψ_all_P b]
  have hg_ι : ∀ w, g (ι_p w) = ψ_all (N.includeLocalization p w) := fun w => by
    change ψ_all ((j_p.comp ι_p) w) = _
    rw [hjι]
  have hnat_unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : F) := fun n hn => by
    have hmem : (n : P) ∈ M_p :=
      hMp_right ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn), Int.cast_natCast n⟩
    simpa only [map_natCast] using IsLocalization.map_units F (⟨(n : P), hmem⟩ : M_p)
  have hp0 : p.val ≠ 0 := p.property.ne_zero
  have hpuF : IsUnit (p.val : F) := hnat_unit p.val hp0
  have hadams_Mp : M_p ≤ M_p.comap (L.special.adamsRingHom hp0) := by
    refine sup_le ?_ ?_
    · refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
      · change L.special.adamsRingHom hp0 (p.val : P) ∈ M_p
        rw [map_natCast]
        exact hle_p (hpow_le (Submonoid.mem_powers _))
      · rintro _ ⟨j, rfl⟩
        change L.special.adamsRingHom hp0 (algebraMap A P (N.denom p j)) ∈ M_p
        have had : L.special.adamsRingHom hp0 (algebraMap A P (N.denom p j)) =
            algebraMap A P (N.denom p (j + 1)) := by
          rw [L.special.coe_adamsRingHom hp0, lambda_adams_algebraMap, ← G.special.coe_adamsRingHom hp0]
          change algebraMap A P (G.phi p (N.denom p j)) = _
          rw [Normalization.denom, Normalization.denom, Function.iterate_succ_apply']
        rw [had]
        exact hle_p (hclo_le (Submonoid.subset_closure ⟨j + 1, rfl⟩))
    · rintro _ ⟨n, hn, rfl⟩
      change L.special.adamsRingHom hp0 (n : P) ∈ M_p
      rw [map_intCast]
      exact hMp_right ⟨n, hn, rfl⟩
  let φF_raw : F →+* F := IsLocalization.map F (L.special.adamsRingHom hp0) hadams_Mp
  have hφF_lift : TauCeti.DeltaRing.IsFrobeniusLift p.val φF_raw :=
    ⟨fun w => isUnit_iff_dvd_one.mp hpuF |>.trans (one_dvd _)⟩
  let _ : TauCeti.DeltaRing p.val F := TauCeti.DeltaRing.ofFrobeniusLift hpuF.isRegular φF_raw hφF_lift
  let φF : F →+* F := TauCeti.DeltaRing.frobenius p.val F
  let δF : F → F := TauCeti.DeltaRing.delta p.val
  have hφF_eq : φF = φF_raw := TauCeti.DeltaRing.frobenius_ofFrobeniusLift hpuF.isRegular φF_raw hφF_lift
  have hφ_cP : ∀ b : P, φF (cP b) = cP (L.lambda.adams p.val b) := fun b => by
    rw [hφF_eq, ← L.special.coe_adamsRingHom hp0]
    exact IsLocalization.map_eq hadams_Mp b
  have hδ_cP : ∀ b : P, ∃ d : P, δF (cP b) = cP d := fun b => by
    obtain ⟨d, hd⟩ := L.lambda.natCast_dvd_adams_sub_pow p.property b
    refine ⟨d, ?_⟩
    apply hpuF.mul_left_cancel
    have h1 : (p.val : F) * δF (cP b) = φF (cP b) - (cP b) ^ p.val := by
      have hf : φF (cP b) = (cP b) ^ p.val + (p.val : F) * δF (cP b) :=
        TauCeti.DeltaRing.frobenius_apply (cP b)
      linear_combination -hf
    rw [h1, hφ_cP, ← map_pow, ← map_sub, hd, map_mul, map_natCast]
  have hι_δ : ∀ w : Localization (N.primeDenoms P p),
      ι_p ((N.localizedDelta L p).delta w) = δF (ι_p w) := by
    have hφ_comm : φF.comp ι_p =
        ι_p.comp (@TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P p)) _ _
          (N.localizedDelta L p)) := by
      apply IsLocalization.ringHom_ext (N.primeDenoms P p)
      apply RingHom.ext
      intro b
      simp only [RingHom.comp_apply]
      rw [hι_P b, hφ_cP b]
      have h2 : algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val b) =
          @TauCeti.DeltaRing.frobenius p.val _ _ _ (N.localizedDelta L p)
            (algebraMap P (Localization (N.primeDenoms P p)) b) := by
        rw [@TauCeti.DeltaRing.frobenius_apply p.val _ _ _ (N.localizedDelta L p)]
        exact (N.existsUnique_localizedDelta L p).exists.choose_spec b
      rw [← h2, hι_P (L.lambda.adams p.val b)]
    intro w
    apply hpuF.mul_left_cancel
    have hL : (p.val : F) * ι_p ((N.localizedDelta L p).delta w) =
        ι_p (@TauCeti.DeltaRing.frobenius p.val _ _ _ (N.localizedDelta L p) w) - (ι_p w) ^ p.val := by
      have hf := @TauCeti.DeltaRing.frobenius_apply p.val _ _ _ (N.localizedDelta L p) w
      have h1 := congrArg ι_p hf
      rw [map_add, map_pow, map_mul, map_natCast] at h1
      linear_combination -h1
    have hR : (p.val : F) * δF (ι_p w) = φF (ι_p w) - (ι_p w) ^ p.val := by
      have hf : φF (ι_p w) = (ι_p w) ^ p.val + (p.val : F) * δF (ι_p w) :=
        TauCeti.DeltaRing.frobenius_apply (ι_p w)
      linear_combination -hf
    rw [hL, hR, show φF (ι_p w) = ι_p (@TauCeti.DeltaRing.frobenius p.val _ _ _ (N.localizedDelta L p) w) from
      RingHom.congr_fun hφ_comm w]
  let invN (n : ℕ) : F := Ring.inverse (n : F)
  have hinvN (n : ℕ) (hn : n ≠ 0) : (n : F) * invN n = 1 :=
    Ring.mul_inverse_cancel (n : F) (hnat_unit n hn)
  let hF : F := cP (algebraMap A P h)
  let zF : F := invN p.val * hF ^ e
  have hpz : (p.val : F) * zF = hF ^ e := by
    dsimp only [zF]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  let UF : F := invN p.val * cP (algebraMap A P (N.d p))
  have hpU : (p.val : F) * UF = cP (algebraMap A P (N.d p)) := by
    dsimp only [UF]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  obtain ⟨a₁, b₀, hdp_eq⟩ := base_denom_decomp N p h hI e he hJe
  obtain ⟨v_phi, hv_phi⟩ := base_phi_h_decomp N p h hI
  let genSet : Set F :=
    {y | ∃ u : ℕ, ¬ p.val ∣ u ∧ (u : F) * y = 1} ∪
    {y | ∃ m : ℕ, 0 < m ∧ ∃ b ∈ K, (m.factorial : F) * y = (cP b) ^ m} ∪
    {y | ∃ m : ℕ, 0 < m ∧ (m.factorial : F) * y = zF ^ m}
  let A_sub : Subalgebra P F := Algebra.adjoin P genSet
  have hinv_mem (u : ℕ) (hu : ¬ p.val ∣ u) : invN u ∈ A_sub :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, hinvN u (fun h0 => hu (h0 ▸ dvd_zero _))⟩))
  have hda_mem (m : ℕ) (hm : 0 < m) (b : P) (hb : b ∈ K) :
      invN m.factorial * (cP b) ^ m ∈ A_sub :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, hm, b, hb, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩))
  have hdz_mem (m : ℕ) (hm : 0 < m) : invN m.factorial * zF ^ m ∈ A_sub :=
    Algebra.subset_adjoin (Or.inr ⟨m, hm, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩)
  have hz_mem : zF ∈ A_sub := by
    have h1 := hdz_mem 1 Nat.one_pos
    have hu := hinvN 1 one_ne_zero
    simp only [Nat.cast_one, one_mul] at hu
    simpa only [Nat.factorial_one, pow_one, hu, one_mul] using h1
  have hU_eq : UF = 1 + cP (algebraMap A P a₁) * hF + cP (algebraMap A P b₀) * zF := by
    apply hpuF.mul_left_cancel
    rw [hpU, hdp_eq, map_add, map_add, map_mul, map_mul, map_add, map_add, map_one, map_one,
      map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      mul_add, mul_add, mul_one]
    have h1 : (p.val : F) * (cP (algebraMap A P b₀) * zF) = hF ^ e * cP (algebraMap A P b₀) := by
      rw [mul_left_comm, hpz, mul_comm]
    rw [h1]
    ring
  have hU_mem : UF ∈ A_sub := by
    rw [hU_eq]
    exact A_sub.add_mem (A_sub.add_mem A_sub.one_mem
      (A_sub.mul_mem (A_sub.algebraMap_mem _) (A_sub.algebraMap_mem _)))
      (A_sub.mul_mem (A_sub.algebraMap_mem _) hz_mem)
  have hφh : φF hF = (p.val : F) * hF * UF * cP (algebraMap A P v_phi) := by
    have had : L.lambda.adams p.val (algebraMap A P h) = algebraMap A P (G.phi p h) := by
      rw [lambda_adams_algebraMap, ← G.special.coe_adamsRingHom hp0]
      rfl
    rw [hφ_cP, had, hv_phi, map_mul, map_mul, map_mul, map_mul, ← hpU]
    ring
  have hφz : φF zF = (p.val : F) ^ e * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
    apply hpuF.mul_left_cancel
    have h1 := congrArg φF hpz
    rw [map_mul, map_natCast, map_pow, hφh] at h1
    rw [h1]
    calc
      ((p.val : F) * hF * UF * cP (algebraMap A P v_phi)) ^ e
          = (p.val : F) ^ e * hF ^ e * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by ring
      _ = (p.val : F) ^ e * ((p.val : F) * zF) * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
            rw [hpz]
      _ = (p.val : F) * ((p.val : F) ^ e * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e) := by
            ring
  have hφz_div : invN p.val * φF zF ∈ A_sub := by
    have hp_pow : (p.val : F) ^ e = (p.val : F) * (p.val : F) ^ (e - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel he).symm]
      rw [pow_succ']
    have heq : invN p.val * φF zF =
        (p.val : F) ^ (e - 1) * zF * UF ^ e * (cP (algebraMap A P v_phi)) ^ e := by
      apply hpuF.mul_left_cancel
      rw [← mul_assoc, hinvN p.val hp0, one_mul, hφz, hp_pow]
      ring
    rw [heq]
    exact A_sub.mul_mem (A_sub.mul_mem (A_sub.mul_mem
      (A_sub.pow_mem (A_sub.natCast_mem _) _) hz_mem)
      (A_sub.pow_mem hU_mem _)) (A_sub.pow_mem (A_sub.algebraMap_mem _) _)
  have hφa_div (b : P) (hb : b ∈ K) : invN p.val * φF (cP b) ∈ A_sub := by
    obtain ⟨d, hd⟩ := hδ_cP b
    have heq : invN p.val * φF (cP b) =
        ((p.val - 1).factorial : F) * (invN p.val.factorial * (cP b) ^ p.val) + cP d := by
      apply hpuF.mul_left_cancel
      have hf : φF (cP b) = (cP b) ^ p.val + (p.val : F) * δF (cP b) :=
        TauCeti.DeltaRing.frobenius_apply (cP b)
      rw [← mul_assoc, hinvN p.val hp0, one_mul, hf, hd, mul_add]
      congr 1
      have hfac : (p.val : F) * ((p.val - 1).factorial : F) = (p.val.factorial : F) := by
        rw [← Nat.cast_mul, Nat.mul_factorial_pred hp0]
      rw [← mul_assoc, ← mul_assoc, hfac, hinvN p.val.factorial (Nat.factorial_ne_zero _), one_mul]
    rw [heq]
    exact A_sub.add_mem (A_sub.mul_mem (A_sub.natCast_mem _) (hda_mem p.val p.property.pos b hb))
      (A_sub.algebraMap_mem d)
  have hδA : ∀ y ∈ A_sub, δF y ∈ A_sub := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => δF y ∈ A_sub) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, b, hb, hmy⟩) | ⟨m, hm, hmy⟩)
      · have hφy : φF y = y := by
          have h1 := congrArg φF huy
          rw [map_mul, map_natCast, map_one] at h1
          calc
            φF y = ((u : F) * y) * φF y := by rw [huy, one_mul]
            _ = y * ((u : F) * φF y) := by ring
            _ = y := by rw [h1, mul_one]
        have hδu : δF (u : F) ∈ A_sub := by
          obtain ⟨d, hd⟩ := hδ_cP (u : P)
          rw [map_natCast] at hd
          rw [hd]
          exact A_sub.algebraMap_mem d
        have hδy : δF y = -δF (u : F) * y ^ (p.val + 1) := by
          apply hpuF.mul_left_cancel
          have hfu : (u : F) = (u : F) ^ p.val + (p.val : F) * δF (u : F) := by
            have hf : φF (u : F) = (u : F) ^ p.val + (p.val : F) * δF (u : F) :=
              TauCeti.DeltaRing.frobenius_apply (u : F)
            rwa [map_natCast] at hf
          have hfy : y ^ p.val + (p.val : F) * δF y = y := by
            have hf : φF y = y ^ p.val + (p.val : F) * δF y :=
              TauCeti.DeltaRing.frobenius_apply y
            rw [← hf, hφy]
          have hmul1 : (p.val : F) * δF y = y - y ^ p.val := by linear_combination hfy
          have hmul2 : (p.val : F) * (-δF (u : F) * y ^ (p.val + 1)) =
              ((u : F) ^ p.val - (u : F)) * y ^ (p.val + 1) := by
            have h1 : (p.val : F) * (-δF (u : F)) = (u : F) ^ p.val - (u : F) := by
              linear_combination hfu
            rw [← mul_assoc, h1]
          rw [hmul1, hmul2, sub_mul]
          have hp1 : (u : F) ^ p.val * y ^ (p.val + 1) = y := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, huy, one_pow, one_mul]
          have hp2 : (u : F) * y ^ (p.val + 1) = y ^ p.val := by
            rw [pow_succ', ← mul_assoc, huy, one_mul]
          rw [hp1, hp2]
        rw [hδy]
        exact A_sub.mul_mem (A_sub.neg_mem hδu)
          (A_sub.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, huy⟩))) _)
      · exact delta_divpow_mem p hnat_unit A_sub hinv_mem (cP b) (hφa_div b hb)
          (fun k hk => hda_mem k hk b hb) m hm y hmy
      · exact delta_divpow_mem p hnat_unit A_sub hinv_mem zF hφz_div hdz_mem m hm y hmy
    · intro b
      obtain ⟨d, hd⟩ := hδ_cP b
      rw [hd]
      exact A_sub.algebraMap_mem d
    · intro x₁ x₂ hx₁ hx₂ hdx₁ hdx₂
      have hcor : TauCeti.DeltaRing.addCorrection p.val x₁ x₂ ∈ A_sub := by
        have heq : A_sub.val (TauCeti.DeltaRing.addCorrection p.val ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩) =
            TauCeti.DeltaRing.addCorrection p.val x₁ x₂ :=
          TauCeti.DeltaRing.map_addCorrection (p := p.val) A_sub.val _ _
        rw [← heq]
        exact Subtype.property _
      change TauCeti.DeltaRing.delta p.val (x₁ + x₂) ∈ A_sub
      rw [TauCeti.DeltaRing.delta_add]
      exact A_sub.add_mem (A_sub.add_mem hdx₁ hdx₂) hcor
    · intro x₁ x₂ hx₁ hx₂ hdx₁ hdx₂
      change TauCeti.DeltaRing.delta p.val (x₁ * x₂) ∈ A_sub
      rw [TauCeti.DeltaRing.delta_mul]
      exact A_sub.add_mem (A_sub.add_mem (A_sub.mul_mem (A_sub.pow_mem hx₁ _) hdx₂)
        (A_sub.mul_mem (A_sub.pow_mem hx₂ _) hdx₁))
        (A_sub.mul_mem (A_sub.mul_mem (A_sub.natCast_mem _) hdx₁) hdx₂)
  have hφA : ∀ y ∈ A_sub, φF y ∈ A_sub := fun y hy => by
    have hf : φF y = y ^ p.val + (p.val : F) * δF y := TauCeti.DeltaRing.frobenius_apply y
    rw [hf]
    exact A_sub.add_mem (A_sub.pow_mem hy _) (A_sub.mul_mem (A_sub.natCast_mem _) (hδA y hy))
  let W : Submonoid F := Submonoid.closure (Set.range fun k : ℕ => φF^[k] UF)
  have hWA : ∀ w ∈ W, w ∈ A_sub := fun w hw => by
    refine Submonoid.closure_induction ?_ A_sub.one_mem
      (fun _ _ _ _ ha hb => A_sub.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact hU_mem
    | succ k ih => dsimp only; rw [Function.iterate_succ_apply']; exact hφA _ ih
  have hφW : ∀ w ∈ W, φF w ∈ W := fun w hw => by
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact W.one_mem)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact W.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    exact Submonoid.subset_closure ⟨k + 1, by dsimp only; rw [Function.iterate_succ_apply']⟩
  let B_pull : Subalgebra P (Localization (N.primeDenoms P p)) :=
    { carrier := {w | ∃ u ∈ W, u * ι_p w ∈ A_sub}
      mul_mem' := fun {x₁ x₂} ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ =>
        ⟨u₁ * u₂, W.mul_mem hu₁ hu₂, by
          rw [map_mul, show u₁ * u₂ * (ι_p x₁ * ι_p x₂) = (u₁ * ι_p x₁) * (u₂ * ι_p x₂) by ring]
          exact A_sub.mul_mem hx₁ hx₂⟩
      one_mem' := ⟨1, W.one_mem, by rw [map_one, one_mul]; exact A_sub.one_mem⟩
      add_mem' := fun {x₁ x₂} ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ =>
        ⟨u₁ * u₂, W.mul_mem hu₁ hu₂, by
          rw [map_add, show u₁ * u₂ * (ι_p x₁ + ι_p x₂) =
            u₂ * (u₁ * ι_p x₁) + u₁ * (u₂ * ι_p x₂) by ring]
          exact A_sub.add_mem (A_sub.mul_mem (hWA u₂ hu₂) hx₁) (A_sub.mul_mem (hWA u₁ hu₁) hx₂)⟩
      zero_mem' := ⟨1, W.one_mem, by rw [map_zero, mul_zero]; exact A_sub.zero_mem⟩
      algebraMap_mem' := fun b =>
        ⟨1, W.one_mem, by
          rw [one_mul, hι_P b]
          exact A_sub.algebraMap_mem b⟩ }
  have hprime_le : N.primeFractions L K p ≤ B_pull := by
    change sInf {B | (∀ x ∈ K, N.fraction L p x ∈ B) ∧
      ∀ w ∈ B, (N.localizedDelta L p).delta w ∈ B} ≤ B_pull
    refine sInf_le ⟨?_, ?_⟩
    · intro b hb
      refine ⟨UF, Submonoid.subset_closure ⟨0, rfl⟩, ?_⟩
      have hfrac : UF * ι_p (N.fraction L p b) = invN p.val * φF (cP b) := by
        apply hpuF.mul_left_cancel
        rw [← mul_assoc, hpU, ← mul_assoc, hinvN p.val hp0, one_mul, hφ_cP b]
        let d_elem : N.primeDenoms P p := ⟨algebraMap A P (N.d p),
          hclo_le (Submonoid.subset_closure ⟨0, rfl⟩)⟩
        have hspec : algebraMap P (Localization (N.primeDenoms P p)) d_elem.val *
            N.fraction L p b = algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val b) := by
          change algebraMap P _ d_elem.val * Localization.mk (L.lambda.adams p.val b) d_elem = _
          rw [Localization.mk_eq_mk']
          exact IsLocalization.mk'_spec' _ (L.lambda.adams p.val b) d_elem
        have hmap := congrArg ι_p hspec
        rw [map_mul, hι_P, hι_P] at hmap
        exact hmap
      rw [hfrac]
      exact hφa_div b hb
    · intro w hw
      obtain ⟨u, huW, huw⟩ := hw
      have hδeq : φF u * δF (ι_p w) + δF u * (ι_p w) ^ p.val = δF (u * ι_p w) := by
        have h1 : δF (u * ι_p w) = u ^ p.val * δF (ι_p w) + (ι_p w) ^ p.val * δF u +
            (p.val : F) * δF u * δF (ι_p w) := TauCeti.DeltaRing.delta_mul u (ι_p w)
        have h2 : φF u = u ^ p.val + (p.val : F) * δF u := TauCeti.DeltaRing.frobenius_apply u
        linear_combination -h1 + δF (ι_p w) * h2
      have hclear : (φF u * u ^ p.val) * δF (ι_p w) =
          u ^ p.val * δF (u * ι_p w) - δF u * (u * ι_p w) ^ p.val := by
        have hpow : u ^ p.val * (ι_p w) ^ p.val = (u * ι_p w) ^ p.val := (mul_pow _ _ _).symm
        linear_combination u ^ p.val * hδeq - δF u * hpow
      refine ⟨φF u * u ^ p.val, W.mul_mem (hφW u huW) (W.pow_mem huW _), ?_⟩
      rw [hι_δ w, hclear]
      exact A_sub.sub_mem (A_sub.mul_mem (A_sub.pow_mem (hWA u huW) _) (hδA _ huw))
        (A_sub.mul_mem (hδA u (hWA u huW)) (A_sub.pow_mem huw _))
  have hgA : ∀ y ∈ A_sub, g y ∈ M_span := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => g y ∈ M_span) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, b, hb, hmy⟩) | ⟨m, hm, hmy⟩)
      · apply Submodule.subset_span
        refine ⟨0, 0, u, hu, 1, by rw [mul_zero, add_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, ?_⟩
        rw [Nat.factorial_zero, pow_zero, mul_one, mul_one, mul_one, nsmul_eq_mul, map_one]
        have h1 := congrArg g huy
        rwa [map_mul, map_natCast, map_one] at h1
      · apply Submodule.subset_span
        refine ⟨m, 0, 1, p.property.not_dvd_one, b ^ m, by
          simpa only [mul_zero, add_zero] using Ideal.pow_mem_pow hb m, ?_⟩
        rw [pow_zero, Nat.factorial_zero, mul_one, mul_one, one_mul, nsmul_eq_mul]
        have h1 := congrArg g hmy
        rwa [map_mul, map_natCast, map_pow, hg_cP, ← map_pow] at h1
      · apply Submodule.subset_span
        refine ⟨0, m, 1, p.property.not_dvd_one, (algebraMap A P h) ^ (e * m), ?_, ?_⟩
        · rw [zero_add]
          exact Ideal.pow_mem_pow (hK_I (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl))) _
        · rw [Nat.factorial_zero, one_mul, one_mul, nsmul_eq_mul]
          have h1 : ((p.val ^ m * m.factorial : ℕ) : F) * y = hF ^ (e * m) := by
            rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, hmy, ← mul_pow, hpz, ← pow_mul]
          have h2 := congrArg g h1
          rw [map_mul, map_natCast, map_pow, hg_cP, ← map_pow] at h2
          exact h2
    · intro b
      rw [hg_cP b]
      exact Submodule.subset_span (localOrderTerms_mem_of_ringHom K p e toT b)
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_add]; exact M_span.add_mem hy₁ hy₂
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_mul]; exact localOrderSpan_mul K p e toT hy₁ hy₂
  have hiter_sub (k : ℕ) : ∃ aA bA, aA ∈ A_sub ∧ bA ∈ A_sub ∧
      φF^[k] UF - 1 = aA * hF + bA * zF := by
    induction k with
    | zero =>
      refine ⟨cP (algebraMap A P a₁), cP (algebraMap A P b₀),
        A_sub.algebraMap_mem _, A_sub.algebraMap_mem _, ?_⟩
      rw [Function.iterate_zero_apply, hU_eq]; ring
    | succ k ih =>
      obtain ⟨aA, bA, haA, hbA, heq⟩ := ih
      have hstep : φF^[k + 1] UF - 1 = φF (φF^[k] UF - 1) := by
        rw [Function.iterate_succ_apply', map_sub, map_one]
      rw [hstep, heq, map_add, map_mul, map_mul, hφh, hφz]
      refine ⟨φF aA * ((p.val : F) * UF * cP (algebraMap A P v_phi)),
        φF bA * ((p.val : F) ^ e * UF ^ e * (cP (algebraMap A P v_phi)) ^ e),
        A_sub.mul_mem (hφA aA haA) (A_sub.mul_mem (A_sub.mul_mem (A_sub.natCast_mem _) hU_mem)
          (A_sub.algebraMap_mem _)),
        A_sub.mul_mem (hφA bA hbA) (A_sub.mul_mem (A_sub.mul_mem
          (A_sub.pow_mem (A_sub.natCast_mem _) _) (A_sub.pow_mem hU_mem _))
          (A_sub.pow_mem (A_sub.algebraMap_mem _) _)), ?_⟩
      ring
  have h1M : (1 : T) ∈ M_span := by
    have h1 : toT 1 ∈ M_span := Submodule.subset_span (localOrderTerms_mem_of_ringHom K p e toT 1)
    rwa [map_one] at h1
  have hW_inv : ∀ w ∈ W, ∃ v ∈ M_span, g w * v = 1 := by
    intro w hw
    refine Submonoid.closure_induction ?_ ⟨1, h1M, by rw [map_one, one_mul]⟩
      (fun w₁ w₂ _ _ ⟨v₁, hv₁, hw₁⟩ ⟨v₂, hv₂, hw₂⟩ => ⟨v₁ * v₂, localOrderSpan_mul K p e toT hv₁ hv₂, by
        rw [map_mul]; calc g w₁ * g w₂ * (v₁ * v₂) = (g w₁ * v₁) * (g w₂ * v₂) := by ring
          _ = 1 := by rw [hw₁, hw₂, mul_one]⟩) hw
    rintro _ ⟨k, rfl⟩
    obtain ⟨aA, bA, haA, hbA, heq⟩ := hiter_sub k
    let η : T := g (φF^[k] UF - 1)
    have hηM : η ∈ M_span := hgA _ (heq.symm ▸
      A_sub.add_mem (A_sub.mul_mem haA (A_sub.algebraMap_mem _)) (A_sub.mul_mem hbA hz_mem))
    have hK_h : g hF ∈ K.map toT := by
      rw [hg_cP]
      exact Ideal.mem_map_of_mem _ (hK_I (Ideal.mem_map_of_mem _ (hI ▸ Ideal.subset_span rfl)))
    have hK_z : g zF ∈ K.map toT := by
      have hpuT : IsUnit (p.val : T) := hunit_nat p.val hp0
      have h1 := congrArg g hpz
      rw [map_mul, map_natCast, map_pow] at h1
      have hpow : g hF ^ e ∈ K.map toT := Ideal.pow_le_self he.ne' (Ideal.pow_mem_pow hK_h e)
      rw [← h1] at hpow
      have hmul := (K.map toT).mul_mem_left (↑(hpuT.unit⁻¹) : T) hpow
      rwa [← mul_assoc, hpuT.val_inv_mul, one_mul] at hmul
    have hηK : η ∈ K.map toT := by
      change g (φF^[k] UF - 1) ∈ _
      rw [heq, map_add, map_mul, map_mul]
      exact (K.map toT).add_mem ((K.map toT).mul_mem_left _ hK_h)
        ((K.map toT).mul_mem_left _ hK_z)
    have hη_pow : η ^ r.val = 0 := by
      have hm : η ^ r.val ∈ (K ^ r.val).map toT := by
        rw [Ideal.map_pow]; exact Ideal.pow_mem_pow hηK r.val
      have hbot : (K ^ r.val).map toT = ⊥ :=
        le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun b hb => Ideal.mem_bot.mpr (htoT_kill b hb))
      exact Ideal.mem_bot.mp (hbot ▸ hm)
    have hpow_M (i : ℕ) : (-η) ^ i ∈ M_span := by
      induction i with
      | zero => rw [pow_zero]; exact h1M
      | succ i ih => rw [pow_succ]; exact localOrderSpan_mul K p e toT ih (M_span.neg_mem hηM)
    refine ⟨∑ i ∈ Finset.range r.val, (-η) ^ i, M_span.sum_mem fun i _ => hpow_M i, ?_⟩
    have hgw : g (φF^[k] UF) = 1 - (-η) := by
      dsimp only [η]; rw [map_sub, map_one]; ring
    rw [hgw, mul_comm, geom_sum_mul_neg, neg_pow, hη_pow, mul_zero, sub_zero]
  obtain ⟨w, hwW, hwa⟩ := hprime_le hz
  obtain ⟨v, hvM, hwv⟩ := hW_inv w hwW
  rw [← hg_ι z]
  have hgz : g (ι_p z) = g (w * ι_p z) * v := by
    rw [map_mul]
    calc
      g (ι_p z) = g (ι_p z) * (g w * v) := by rw [hwv, mul_one]
      _ = g w * g (ι_p z) * v := by ring
  rw [hgz]
  exact localOrderSpan_mul K p e toT (hgA _ hwa) hvM

private theorem prime_local_jet_bound (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
    (r : ℕ+) (p : Nat.Primes) (h : A) (hI : G.I = Ideal.span {h})
    (e : ℕ) (he : 0 < e) (hJe : G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ e)
    (c : ℕ)
    (hc : ∀ j k : ℕ, j + e * k < r.val →
      p.val ^ padicValNat p.val (j.factorial * p.val ^ k * k.factorial) ∣ c)
    (x : C.envelope a N) :
    ∃ u : ℕ, ¬ p.val ∣ u ∧
      u • ((c : TensorProduct ℤ ℚ (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A ⧸ C.kernel a ^ r.val)) *
        C.rationalJet a N r x) ∈ Set.range (C.polynomialJet a r) := by
  let ι := Fin (a + 1) × {v // v ∈ C.V}
  let P := MvPolynomial ι A
  let K : Ideal P := C.kernel a
  let L : LambdaAlgebra G P := C.polynomialLambda a N
  let T := TensorProduct ℤ ℚ (P ⧸ K ^ r.val)
  let toT : P →+* T := C.polynomialJet a r
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  have hK_I : G.I.map (algebraMap A P) ≤ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    change C.evaluation a (MvPolynomial.C y) = 0
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
  have htoT_kill : ∀ b ∈ K ^ r.val, toT b = 0 := fun b hb => by
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (K ^ r.val) b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  have hunit_int : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T) := fun n hn => by
    have hnQ : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
    simpa only [map_intCast] using hnQ.map (algebraMap ℚ T)
  have hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T) := fun n hn => by
    have hnQ : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    simpa only [map_natCast] using hnQ.map (algebraMap ℚ T)
  have hall_units : ∀ s : N.allDenoms P, IsUnit (toT s.val) := by
    have hle : N.denoms ≤ (IsUnit.submonoid T).comap (toT.comp (algebraMap A P)) := by
      refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
      · rintro _ ⟨n, hn, rfl⟩
        change IsUnit (toT (algebraMap A P (n : A)))
        rw [map_intCast, map_intCast]
        exact hunit_int n (mem_nonZeroDivisors_iff_ne_zero.mp hn)
      · rintro _ ⟨⟨ℓ, j⟩, rfl⟩
        change IsUnit (toT (algebraMap A P (N.denom ℓ j)))
        have hsub : N.denom ℓ j - (ℓ.val : A) ∈ G.I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, denom_residue_mod N ℓ j, map_natCast, sub_self]
        have hdiff : algebraMap A P (N.denom ℓ j) - (ℓ.val : P) ∈ K := by
          have h1 : algebraMap A P (N.denom ℓ j - (ℓ.val : A)) ∈ G.I.map (algebraMap A P) :=
            Ideal.mem_map_of_mem _ hsub
          rw [map_sub, map_natCast] at h1
          exact hK_I h1
        let η : T := toT (algebraMap A P (N.denom ℓ j)) - (ℓ.val : T)
        have hnil : η ^ r.val = 0 := by
          dsimp only [η]
          rw [← map_natCast toT ℓ.val, ← map_sub, ← map_pow]
          exact htoT_kill _ (Ideal.pow_mem_pow hdiff r.val)
        have hℓu : IsUnit (ℓ.val : T) := hunit_nat ℓ.val ℓ.property.ne_zero
        let ℓinv : T := ↑(hℓu.unit⁻¹)
        have hℓinv : (ℓ.val : T) * ℓinv = 1 := hℓu.mul_val_inv
        let ξ : T := -(ℓinv * η)
        have hξ : ξ ^ r.val = 0 := by
          dsimp only [ξ]
          rw [neg_pow, mul_pow, hnil, mul_zero, mul_zero]
        refine isUnit_iff_exists_inv.mpr ⟨ℓinv * ∑ i ∈ Finset.range r.val, ξ ^ i, ?_⟩
        have h1 : toT (algebraMap A P (N.denom ℓ j)) * ℓinv = 1 - ξ := by
          have h2 : toT (algebraMap A P (N.denom ℓ j)) = (ℓ.val : T) + η := by
            dsimp only [η]; ring
          rw [h2, add_mul, hℓinv]
          dsimp only [ξ]; ring
        rw [← mul_assoc, h1, mul_comm, geom_sum_mul_neg, hξ, sub_zero]
    rintro ⟨s, y, hy, rfl⟩
    exact hle hy
  let ψ_all : Localization (N.allDenoms P) →+* T :=
    IsLocalization.lift (M := N.allDenoms P) (g := toT) hall_units
  have hψ_all_P : ∀ b : P, ψ_all (algebraMap P (Localization (N.allDenoms P)) b) = toT b :=
    fun b => IsLocalization.lift_eq hall_units b
  let F_alg := N.fractions L K
  let J_frac := N.fractionIdeal L K
  let ψ_F : F_alg →+* T := ψ_all.comp F_alg.val.toRingHom
  have hψ_F_P : ∀ b : P, ψ_F (algebraMap P F_alg b) = toT b := fun b => hψ_all_P b
  have hJ_ker : J_frac ^ r.val ≤ RingHom.ker ψ_F := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P F_alg)) ^ r.val ≤ RingHom.ker ψ_F
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    have hpow : ∀ n : ℕ, (G.I.map (algebraMap A P)) ^ n ≤ K ^ n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact Ideal.mul_mono ih hK_I
    refine (hpow r.val).trans ?_
    intro b hb
    change ψ_F (algebraMap P F_alg b) = 0
    rw [hψ_F_P b]
    exact htoT_kill b hb
  have hJ_kill : ∀ a ∈ J_frac ^ r.val, ψ_F a = 0 := fun b hb => RingHom.mem_ker.mp (hJ_ker hb)
  let τ' : C.envelope a N →+* T :=
    (Ideal.Quotient.lift (J_frac ^ r.val) ψ_F hJ_kill).comp
      (AdicCompletion.evalₐ J_frac r.val).toRingHom
  have hτ'_eq : C.rationalJet a N r = τ' := by
    refine ((C.jet_exists a N r).unique (C.jet_exists a N r).exists.choose_spec ?_)
    apply RingHom.ext
    intro b
    change Ideal.Quotient.lift (J_frac ^ r.val) ψ_F hJ_kill
      (AdicCompletion.evalₐ J_frac r.val (AdicCompletion.of J_frac F_alg (algebraMap P F_alg b))) = toT b
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk, hψ_F_P b]
  obtain ⟨y_frac, hy_frac⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J_frac r.val x)
  have hτx : C.rationalJet a N r x = ψ_all y_frac.val := by
    rw [hτ'_eq]
    change Ideal.Quotient.lift (J_frac ^ r.val) ψ_F hJ_kill (AdicCompletion.evalₐ J_frac r.val x) = ψ_F y_frac
    rw [← hy_frac, Ideal.Quotient.lift_mk]
  let M_span : Submodule ℤ T := Submodule.span ℤ (localOrderTerms K p e toT)
  have hy_mem : ψ_all y_frac.val ∈ M_span := by
    have hyprop : y_frac.val ∈
        Algebra.adjoin P (⋃ ℓ : Nat.Primes, N.includeLocalization ℓ '' (N.primeFractions L K ℓ : Set _)) :=
      y_frac.property
    refine Algebra.adjoin_induction (p := fun w _ => ψ_all w ∈ M_span) ?_ ?_ ?_ ?_ hyprop
    · intro w hw
      obtain ⟨ℓ, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
      by_cases hℓ : p = ℓ
      · subst hℓ
        exact localOrderSpan_same_prime N r p h hI e he hJe K L toT ψ_all hψ_all_P hK_I htoT_kill
          hunit_nat z hz
      · exact localOrderSpan_other_prime N r p e K toT ψ_all hψ_all_P hK_I htoT_kill ℓ hℓ z
    · intro b
      rw [hψ_all_P b]
      exact Submodule.subset_span (localOrderTerms_mem_of_ringHom K p e toT b)
    · intro w₁ w₂ _ _ h1 h2
      rw [map_add]; exact M_span.add_mem h1 h2
    · intro w₁ w₂ _ _ h1 h2
      rw [map_mul]; exact localOrderSpan_mul K p e toT h1 h2
  have hclear_span : ∀ t ∈ M_span, ∃ u : ℕ, ¬ p.val ∣ u ∧ u • ((c : T) * t) ∈ Set.range toT := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, k, u, hu, b, hb, hEq⟩ := ht
      let Dm := j.factorial * p.val ^ k * k.factorial
      have hDm : Dm ≠ 0 := Nat.mul_ne_zero
        (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (pow_ne_zero k p.property.ne_zero))
        (Nat.factorial_ne_zero k)
      by_cases hd : j + e * k < r.val
      · obtain ⟨q_c, hqc⟩ := hc j k hd
        refine ⟨u * Dm.divMaxPow p.val,
          fun hdiv => (p.property.dvd_mul.mp hdiv).elim hu
            (Nat.not_dvd_divMaxPow p.property.one_lt hDm),
          q_c • b, ?_⟩
        rw [map_nsmul, ← hEq, ← nsmul_eq_mul, smul_smul, smul_smul, hqc]
        apply congrArg (· • t)
        change q_c * (u * Dm) = u * Dm.divMaxPow p.val * (p.val ^ padicValNat p.val Dm * q_c)
        have hdm := Nat.divMaxPow_mul_pow_padicValNat p.val Dm
        calc
          q_c * (u * Dm) = u * (Dm.divMaxPow p.val * p.val ^ padicValNat p.val Dm) * q_c := by
                rw [hdm]; ring
          _ = u * Dm.divMaxPow p.val * (p.val ^ padicValNat p.val Dm * q_c) := by ring
      · have hb' : b ∈ K ^ r.val := Ideal.pow_le_pow_right (Nat.le_of_not_gt hd) hb
        have hzero : toT b = 0 := htoT_kill b hb'
        have hn : u * Dm ≠ 0 := Nat.mul_ne_zero (fun h0 => hu (h0 ▸ dvd_zero _)) hDm
        have ht0 : t = 0 := (hunit_nat (u * Dm) hn).mul_left_cancel (by
          rw [mul_zero, ← nsmul_eq_mul]; exact hEq.trans hzero)
        exact ⟨1, p.property.not_dvd_one, 0, by rw [ht0, mul_zero, smul_zero, map_zero]⟩
    | zero => exact ⟨1, p.property.not_dvd_one, 0, by rw [mul_zero, smul_zero, map_zero]⟩
    | add t₁ t₂ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁, b₁, hb₁⟩ := ih₁
      obtain ⟨u₂, hu₂, b₂, hb₂⟩ := ih₂
      refine ⟨u₁ * u₂, fun hdiv => (p.property.dvd_mul.mp hdiv).elim hu₁ hu₂,
        u₂ • b₁ + u₁ • b₂, ?_⟩
      rw [map_add, map_nsmul, map_nsmul, hb₁, hb₂, mul_add, smul_add,
        smul_smul, smul_smul, mul_comm u₂ u₁]
    | smul z t _ ih =>
      obtain ⟨u, hu, b, hb⟩ := ih
      refine ⟨u, hu, z • b, ?_⟩
      rw [map_zsmul, hb, mul_smul_comm, smul_comm u z]
  rw [hτx]
  exact hclear_span (ψ_all y_frac.val) hy_mem

end JetBoundHelpers

section AtChart
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "γ" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "Jfac" => Masullo.System.level (pdSystem γ)
local notation "E" => C.envelope a N
local notation "Ê" => C.completedEnvelope a N

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. The positive integer c clears denominators in all
rational jets of E at this order, into the integral polynomial image. -/
@[expose] def ClearsJets (r c : ℕ+) : Prop :=
  ∀ x : E, (c.val : _) * C.rationalJet a N r x ∈ Set.range (C.polynomialJet a r)

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. A denominator bound gives the lower inclusion at order r. -/
theorem estimate [Smooth f] (r c : ℕ+) (hc : C.ClearsJets a N r c) :
    (c.val : D) • Jfac r.val ≤ (C.weightedIdeal a N r).map (C.reduction a N) := by
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  have hρ_surj : Function.Surjective (C.reduction a N) := by
    rw [← he]
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨φ, hφ_comp, hφ_kill⟩ := pdJet_exists C a r
  have hcomm := jetToPDJet_comp_rationalJet C a N r φ hφ_comp
  have _ := quotient_pow_isAddTorsionFree C a N r
  obtain ⟨b, hb_mem, hb_res⟩ := exists_factorial_lift N r.val
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨z, hz⟩ := hρ_surj v
  obtain ⟨p, hp⟩ := hc z
  have hq0 : jetToPDJet C a r (C.polynomialJet a r p) = 0 := by
    rw [hp, map_mul, map_natCast]
    have hc_z := RingHom.congr_fun hcomm z
    change jetToPDJet C a r (C.rationalJet a N r z) = φ (C.reduction a N z) at hc_z
    rw [hc_z, hz, hφ_kill v hv, mul_zero]
  rw [jetToPDJet_polynomialJet] at hq0
  have hmk0 : Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk G.I) p) = 0 :=
    (map_eq_zero_iff _ (rational_includeRight_injective _)).mp hq0
  have hp_mem : MvPolynomial.map (Ideal.Quotient.mk G.I) p ∈
      (C.kernel a ^ r.val).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
    rw [Ideal.map_pow, map_kernel_eq_pdKernel]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  have hsurjP : Function.Surjective (MvPolynomial.map (σ := Fin (a + 1) × {v // v ∈ C.V})
      (Ideal.Quotient.mk G.I)) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨k, hk_mem, hk_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurjP).mp hp_mem
  let w : E := (c.val : E) * z - C.polynomialMap a N (p - k)
  have hw_ord : w ∈ C.orderIdeal a N r := by
    rw [orderIdeal, RingHom.mem_ker]
    have hjet_sub := RingHom.congr_fun (C.jet_exists a N r).exists.choose_spec (p - k)
    change C.rationalJet a N r (C.polynomialMap a N (p - k)) = C.polynomialJet a r (p - k) at hjet_sub
    change C.rationalJet a N r ((c.val : E) * z - C.polynomialMap a N (p - k)) = 0
    rw [map_sub, map_mul, map_natCast, hjet_sub, map_sub, hp]
    have hk0 : C.polynomialJet a r k = 0 := by
      change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (Ideal.Quotient.mk (C.kernel a ^ r.val) k) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hk_mem, map_zero]
    rw [hk0, sub_zero, sub_self]
  have hbw : algebraMap A E b * w ∈ C.weightedIdeal a N r :=
    Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb_mem) hw_ord
  have hred_pk : C.reduction a N (C.polynomialMap a N (p - k)) = 0 := by
    have hred := RingHom.congr_fun (C.reduction_exists a N).exists.choose_spec (p - k)
    change C.reduction a N (C.polynomialMap a N (p - k)) =
      (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) (p - k)) at hred
    rw [hred, map_sub, hk_eq, sub_self]
    exact map_zero (C.pdEnvelope a).algebraMap.toRingHom
  have hρ_bw : C.reduction a N (algebraMap A E b * w) =
      (c.val : D) • ((r.val.factorial : D) • v) := by
    rw [map_mul, reduction_algebraMap C a N b, hb_res]
    have hfac : (C.pdEnvelope a).structureMap.toRingHom (r.val.factorial : A ⧸ G.I) =
        (r.val.factorial : D) := map_natCast (C.pdEnvelope a).structureMap.toRingHom r.val.factorial
    rw [hfac]
    have hρ_w : C.reduction a N w = (c.val : D) * v := by
      change C.reduction a N ((c.val : E) * z - C.polynomialMap a N (p - k)) = _
      rw [map_sub, map_mul, map_natCast, hz, hred_pk, sub_zero]
    rw [hρ_w, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hρ_bw]
  exact Ideal.mem_map_of_mem _ hbw

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. Each factorial multiple at a later order gives a
containment of an entire factorial PD level. -/
theorem estimate_cofinal [Smooth f] (r c s : ℕ+) (hc : C.ClearsJets a N r c)
    (hrs : r ≤ s) (hd : r.val.factorial * c.val ∣ s.val.factorial) :
    Jfac s.val ≤ (C.weightedIdeal a N r).map (C.reduction a N) := by
  obtain ⟨k, hk⟩ := hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hy' : y ∈ (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val :=
    (C.pdEnvelope a).object.dividedPowers.pdFiltration_antitone hrs hy
  have hmem : (c.val : D) • ((r.val.factorial : D) • y) ∈
      (C.weightedIdeal a N r).map (C.reduction a N) :=
    C.estimate a N r c hc ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(r.val.factorial : D) • y,
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy', rfl⟩, rfl⟩)
  have heq : (s.val.factorial : D) • y =
      (k : D) * ((c.val : D) • ((r.val.factorial : D) • y)) := by
    simp only [smul_eq_mul, hk, Nat.cast_mul]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ hmem

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The uniform integer also bounds the image of the
rational jets before passage to the PD fibre. -/
theorem uniform_jet_bound [Smooth f] (hc : G.IsICrystalline) (r : ℕ+) (x : E) :
    (cofinalConstant hc r : _) * C.rationalJet a N r x ∈ Set.range (C.polynomialJet a r) := by
  have hprinc : ∃ h : A, G.I = Ideal.span {h} := by
    rcases N.principal with hI | ⟨h, _, hI⟩
    · exact ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
    · exact ⟨h, hI⟩
  obtain ⟨h, hI⟩ := hprinc
  apply integral_of_local_multiples (C.polynomialJet a r)
  intro p
  by_cases hp : p ∈ (hc r.val r.property).toFinset
  · have hJe : G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ 1 := by
      rw [pow_one, ← N.generates p, Ideal.span_singleton_le_iff_mem]
      have hsub : N.d p - (p.val : A) ∈ G.I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, N.residue p, map_natCast, sub_self]
      have hadd : N.d p = (p.val : A) + (N.d p - (p.val : A)) := by ring
      rw [hadd]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) hsub
    refine prime_local_jet_bound C a N r p h hI 1 Nat.one_pos hJe (cofinalConstant hc r)
      (fun j k hjk => ?_) x
    have hD_dvd : p.val ^ padicValNat p.val (j.factorial * p.val ^ k * k.factorial) ∣
        j.factorial * p.val ^ k * k.factorial :=
      (Nat.pow_dvd_iff_le_multiplicity p.property.ne_one
        (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (pow_ne_zero k p.property.ne_zero))
          (Nat.factorial_ne_zero k))).mpr (by rw [← Nat.padicValNat_def])
    have hjk_le : j + k ≤ r.val - 1 := by omega
    have hk_le : k ≤ r.val - 1 := by omega
    have hfac_dvd : j.factorial * k.factorial ∣ (r.val - 1).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add j k).trans (Nat.factorial_dvd_factorial hjk_le)
    have hpow_dvd : p.val ^ k ∣ ∏ q ∈ (hc r.val r.property).toFinset, q.val ^ (r.val - 1) :=
      (Nat.pow_dvd_pow p.val hk_le).trans
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val ^ (r.val - 1)) hp)
    have hmul_dvd : j.factorial * p.val ^ k * k.factorial ∣ cofinalConstant hc r := by
      rw [show j.factorial * p.val ^ k * k.factorial = (j.factorial * k.factorial) * p.val ^ k by ring]
      exact mul_dvd_mul hfac_dvd hpow_dvd
    exact hD_dvd.trans hmul_dvd
  · have hJe : G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ r.val := by
      have hnot : p ∉ {ℓ : Nat.Primes | ¬ G.J ℓ ≤ Ideal.span {(ℓ.val : A)} ⊔ G.I ^ r.val} := by
        simpa only [Set.Finite.mem_toFinset] using hp
      exact Classical.not_not.mp hnot
    refine prime_local_jet_bound C a N r p h hI r.val r.property hJe (cofinalConstant hc r)
      (fun j k hjk => ?_) x
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
      have h1 : r.val ≤ r.val * k := Nat.le_mul_of_pos_right r.val hk1
      omega
    subst hk0
    have hj_le : j ≤ r.val - 1 := by omega
    rw [pow_zero, Nat.factorial_zero, mul_one, mul_one]
    have hD_dvd : p.val ^ padicValNat p.val j.factorial ∣ j.factorial :=
      (Nat.pow_dvd_iff_le_multiplicity p.property.ne_one (Nat.factorial_ne_zero j)).mpr
        (by rw [← Nat.padicValNat_def])
    exact hD_dvd.trans ((Nat.factorial_dvd_factorial hj_le).trans (dvd_mul_right _ _))

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The lower half of (II.1.4.3.5) at every diagonal
presentation. The upper half is DiagonalChart.reduction_upper. -/
theorem uniform_lower [Smooth f] (h : G.IsICrystalline) (r : ℕ+) :
    (cofinalConstant h r : D) • Jfac r.val ≤
      (C.weightedIdeal a N r).map (C.reduction a N) :=
  C.estimate a N r ⟨cofinalConstant h r, cofinalConstant_pos h r⟩
    (C.uniform_jet_bound a N h r)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Fix the base, r and any admissible s first.
The same s works on every smooth scheme, affine open, generator set and degree. -/
theorem uniform_cofinality (N : Normalization G) (h : G.IsICrystalline) (r s : ℕ+)
    (hrs : r ≤ s) (hd : r.val.factorial * cofinalConstant h r ∣ s.val.factorial) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level s.val ≤
        (C.weightedIdeal a N r).map (C.reduction a N) :=
  fun {_} _ _ C a => C.estimate_cofinal a N r ⟨cofinalConstant h r, cofinalConstant_pos h r⟩ s
    (C.uniform_jet_bound a N h r) hrs hd

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. An admissible positive order exists already
at the base, before choosing the scheme or any of its diagonal charts. -/
theorem exists_uniform_order (N : Normalization G) (hc : G.IsICrystalline) (r : ℕ+) :
    ∃ s : ℕ+, r ≤ s ∧ r.val.factorial * cofinalConstant hc r ∣ s.val.factorial ∧
      ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
        (C : DiagonalChart f) (a : ℕ),
        (pdSystem (C.pdEnvelope a).object.dividedPowers).level s.val ≤
          (C.weightedIdeal a N r).map (C.reduction a N) := by
  let m := r.val.factorial * cofinalConstant hc r
  have hm : 0 < m := Nat.mul_pos (Nat.factorial_pos _) (cofinalConstant_pos hc r)
  let s : ℕ+ := ⟨m, hm⟩
  have hrs : r ≤ s :=
    (Nat.self_le_factorial r.val).trans (Nat.le_mul_of_pos_right _ (cofinalConstant_pos hc r))
  have hd : m ∣ m.factorial := Nat.dvd_factorial hm le_rfl
  exact ⟨s, hrs, hd, uniform_cofinality N hc r s hrs hd⟩

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Under primewise factorization (ADIV 1.1.4), the
factorial of 2r−2 clears the additional denominators at every chart. -/
theorem factorization_lower [Smooth f] (_h : G.IsICrystalline)
    (hf : ∀ p, G.I.map (G.phi p) = G.I * G.J p) (r : ℕ+) :
    ((2*r.val - 2).factorial : D) • Jfac r.val ≤
      (C.weightedIdeal a N r).map (C.reduction a N) := by
  refine C.estimate a N r ⟨(2 * r.val - 2).factorial, Nat.factorial_pos _⟩ fun x => ?_
  apply integral_of_local_multiples (C.polynomialJet a r)
  intro p
  have hp1 : 0 < p.val - 1 := by have := p.property.two_le; omega
  have hbase : ∃ h : A, G.I = Ideal.span {h} ∧ G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ (p.val - 1) := by
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · refine ⟨0, hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, ?_⟩
      have hdp : N.d p = (p.val : A) := by
        have hsub : N.d p - (p.val : A) ∈ (⊥ : Ideal A) := by
          rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, N.residue p, map_natCast, sub_self]
        exact sub_eq_zero.mp (Ideal.mem_bot.mp hsub)
      rw [← N.generates p, hdp]
      exact le_sup_left
    · refine ⟨h, hI, ?_⟩
      let π := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
      have hmap : (G.J p).map π ≤ (G.I ^ (p.val - 1)).map π := by
        rw [G.map_J_mod_prime p h hI hh N.torsionFree (hf p), Ideal.map_pow, hI, Ideal.map_span,
          Set.image_singleton, ← Ideal.span_singleton_pow]
      rw [← Ideal.comap_map_quotientMk]
      exact Ideal.map_le_iff_le_comap.mp hmap
  obtain ⟨h, hI, hJe⟩ := hbase
  refine prime_local_jet_bound C a N r p h hI (p.val - 1) hp1 hJe (2 * r.val - 2).factorial
    (fun j k hjk => ?_) x
  have hle : j + (p.val - 1) * k + k ≤ 2 * r.val - 2 := by
    have hk_le : k ≤ (p.val - 1) * k := Nat.le_mul_of_pos_left k hp1
    omega
  have h1 := Masullo.denominatorPrimePart_dvd_factorial (∅ : Finset Unit) (fun _ => 0) p.property j k
  simp only [Finset.prod_empty, Finset.sum_empty, one_mul, Nat.zero_add] at h1
  exact h1.trans (Nat.factorial_dvd_factorial hle)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Under (ADIV 1.1.4), order 3r−2 works simultaneously. -/
theorem factorization_cofinal [Smooth f] (_h : G.IsICrystalline)
    (hf : ∀ p, G.I.map (G.phi p) = G.I * G.J p) (r : ℕ+) :
    Jfac (3*r.val - 2) ≤ (C.weightedIdeal a N r).map (C.reduction a N) := by
  have hr : 1 ≤ r.val := r.property
  have hle : r.val ≤ 3 * r.val - 2 := by omega
  have hadd : r.val + (2 * r.val - 2) = 3 * r.val - 2 := by omega
  have hdvd : r.val.factorial * (2 * r.val - 2).factorial ∣ (3 * r.val - 2).factorial := by
    rw [← hadd]
    exact Nat.factorial_mul_factorial_dvd_factorial_add r.val (2 * r.val - 2)
  obtain ⟨k, hk⟩ := hdvd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hy' : y ∈ (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val :=
    (C.pdEnvelope a).object.dividedPowers.pdFiltration_antitone hle hy
  have hmem : ((2 * r.val - 2).factorial : D) • ((r.val.factorial : D) • y) ∈
      (C.weightedIdeal a N r).map (C.reduction a N) :=
    C.factorization_lower a N _h hf r ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(r.val.factorial : D) • y,
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy', rfl⟩, rfl⟩)
  have heq : ((3 * r.val - 2).factorial : D) • y =
      (k : D) * (((2 * r.val - 2).factorial : D) • ((r.val.factorial : D) • y)) := by
    simp only [smul_eq_mul, hk, Nat.cast_mul]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ hmem

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. In the zero-ideal case the image is exactly
the factorial PD level already before taking limits. -/
theorem zeroIdeal_level [Smooth f] (hI : G.I = ⊥) (r : ℕ+) :
    (C.weightedIdeal a N r).map (C.reduction a N) = Jfac r.val := by
  apply le_antisymm (C.reduction_upper a N r)
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  obtain ⟨φ, hφ_comp, hφ_kill⟩ := pdJet_exists C a r
  have hcomm := jetToPDJet_comp_rationalJet C a N r φ hφ_comp
  have hq_bij : Function.Bijective (Ideal.Quotient.mk G.I) := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hI]
  let eqA : A ≃+* A ⧸ G.I := RingEquiv.ofBijective _ hq_bij
  let eqP : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A ≃+*
      MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) :=
    MvPolynomial.mapEquiv _ eqA
  have hmap_eq : (eqP : MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A →+* _) =
      MvPolynomial.map (Ideal.Quotient.mk G.I) := rfl
  have hjet_inj : Function.Injective (jetToPDJet C a r) := by
    let eqQ : (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) A ⧸ (C.kernel a) ^ r.val) ≃+*
        (MvPolynomial (Fin (a + 1) × {v // v ∈ C.V}) (A ⧸ G.I) ⧸
          (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
            (fun i : Fin (a + 1) × {v // v ∈ C.V} => i.2.val))) ^ r.val) :=
      Ideal.quotientEquiv _ _ eqP (by
        rw [Ideal.map_pow, hmap_eq, map_kernel_eq_pdKernel])
    let eqT := Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℤ) (A₁ := ℚ)) eqQ.toIntAlgEquiv
    have heq : (jetToPDJet C a r : _ → _) = eqT := by
      ext t
      induction t using TensorProduct.inductionOn with
      | tmul q x =>
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    rw [heq]
    exact eqT.injective
  obtain ⟨b, hb_mem, hb_res⟩ := exists_factorial_lift N r.val
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z, hz⟩ := (show Function.Surjective (C.reduction a N) from by
    rw [← he]
    exact e.surjective.comp Ideal.Quotient.mk_surjective) v
  have hz_ord : z ∈ C.orderIdeal a N r := by
    rw [orderIdeal, RingHom.mem_ker]
    apply hjet_inj
    rw [map_zero]
    have hc := RingHom.congr_fun hcomm z
    change jetToPDJet C a r (C.rationalJet a N r z) = φ (C.reduction a N z) at hc
    rw [hc, hz]
    exact hφ_kill v hv
  have hbw : algebraMap A E b * z ∈ C.weightedIdeal a N r :=
    Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb_mem) hz_ord
  have hρ : C.reduction a N (algebraMap A E b * z) = (r.val.factorial : D) • v := by
    rw [map_mul, reduction_algebraMap C a N b, hb_res, hz, smul_eq_mul]
    congr 1
    exact map_natCast (C.pdEnvelope a).structureMap.toRingHom r.val.factorial
  rw [← hρ]
  exact Ideal.mem_map_of_mem _ hbw

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The completed ordinary PD envelope over A/I. -/
@[expose] def completedPD : CommAlgCat.{u} (A ⧸ G.I) :=
  let F := pdSystem γ
  letI : Algebra (A ⧸ G.I) F.limit := (F.of.comp (C.pdEnvelope a).structureMap.toRingHom).toAlgebra
  CommAlgCat.of (A ⧸ G.I) F.limit

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Reduction sends each positive diagonal precision
into the corresponding factorial PD ideal (and hence into the preceding level). -/
theorem precision_le_pd [Smooth f] (n : ℕ) :
    (C.precisionSystem a N).level n ≤ ((pdSystem γ).level n).comap (C.reduction a N) := by
  change C.precisionIdeal a N n.succPNat n.succPNat ≤ _
  rw [precisionIdeal]
  refine sup_le ?_ ?_
  · obtain ⟨e, he⟩ := C.discrete_fibre a N
    have hker : G.I.map (algebraMap A E) ≤ RingHom.ker (C.reduction a N) := by
      intro x hx
      rw [RingHom.mem_ker, ← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        map_zero]
    have hpow : (G.I ^ n.succPNat.val).map (algebraMap A E) ≤ G.I.map (algebraMap A E) :=
      Ideal.map_mono (Ideal.pow_le_self n.succPNat.ne_zero)
    exact (hpow.trans hker).trans (fun x hx => by
      rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
      exact Ideal.zero_mem _)
  · rw [← Ideal.map_le_iff_le_comap]
    exact (C.reduction_upper a N n.succPNat).trans ((pdSystem γ).anti (Nat.le_succ n))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The actual comparison on inverse limits is induced
by reduction. The construction is independent of the cofinality bound. -/
@[expose] def completedReduction [Smooth f] : Ê →+* C.completedPD a :=
  (C.precisionSystem a N).map (pdSystem γ) (C.reduction a N) id monotone_id
    (C.precision_le_pd a N)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. For I = 0, completion of reduction itself is
an isomorphism, without cancellation by a regular element. -/
theorem completedReduction_zero [Smooth f] (hI : G.I = ⊥) :
    Function.Bijective (C.completedReduction a N) := by
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  have hρ_bij : Function.Bijective (C.reduction a N) := by
    rw [← he]
    refine e.bijective.comp ⟨?_, Ideal.Quotient.mk_surjective⟩
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hI, Ideal.map_bot]
  let eρ : E ≃+* D := RingEquiv.ofBijective (C.reduction a N) hρ_bij
  have hlevel : ∀ n : ℕ, (C.precisionSystem a N).level n =
      (Jfac (n + 1)).comap (C.reduction a N) := by
    intro n
    have h1 : (C.precisionSystem a N).level n = C.weightedIdeal a N n.succPNat := by
      change C.precisionIdeal a N n.succPNat n.succPNat = _
      rw [precisionIdeal, hI, Ideal.bot_pow n.succPNat.ne_zero, Ideal.map_bot, bot_sup_eq]
    have h2 : (C.weightedIdeal a N n.succPNat).map (C.reduction a N) = Jfac (n + 1) :=
      C.zeroIdeal_level a N hI n.succPNat
    rw [h1, ← h2]
    exact (Ideal.comap_map_of_bijective (C.reduction a N) hρ_bij).symm
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    have hcoord := congrArg (fun z : C.completedPD a => z.val (n + 1)) hxy
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
    have hmk : Ideal.Quotient.mk (Jfac (n + 1)) (C.reduction a N u) =
        Ideal.Quotient.mk (Jfac (n + 1)) (C.reduction a N v) := by
      have hx1 : (C.completedReduction a N x).val (n + 1) =
          Ideal.Quotient.mk (Jfac (n + 1)) (C.reduction a N u) := by
        change Ideal.quotientMap _ _ _ (x.val (n + 1)) = _
        rw [← hu]
        rfl
      have hy1 : (C.completedReduction a N y).val (n + 1) =
          Ideal.Quotient.mk (Jfac (n + 1)) (C.reduction a N v) := by
        change Ideal.quotientMap _ _ _ (y.val (n + 1)) = _
        rw [← hv]
        rfl
      rw [← hx1, ← hy1, hcoord]
    have hsub : u - v ∈ (C.precisionSystem a N).level n := by
      rw [hlevel n, Ideal.mem_comap, map_sub]
      exact Ideal.Quotient.eq.mp hmk
    have hx0 : x.val n = Ideal.Quotient.mk ((C.precisionSystem a N).level n) u := by
      rw [← (C.precisionSystem a N).compat x (Nat.le_succ n), ← hu]
      rfl
    have hy0 : y.val n = Ideal.Quotient.mk ((C.precisionSystem a N).level n) v := by
      rw [← (C.precisionSystem a N).compat y (Nat.le_succ n), ← hv]
      rfl
    rw [hx0, hy0]
    exact Ideal.Quotient.eq.mpr hsub
  · intro z
    let d : ℕ → D := fun n => (Ideal.Quotient.mk_surjective (z.val (n + 1))).choose
    have hd : ∀ n, Ideal.Quotient.mk (Jfac (n + 1)) (d n) = z.val (n + 1) :=
      fun n => (Ideal.Quotient.mk_surjective (z.val (n + 1))).choose_spec
    let xval : ∀ n, E ⧸ (C.precisionSystem a N).level n :=
      fun n => Ideal.Quotient.mk _ (eρ.symm (d n))
    have hx_mem : xval ∈ (C.precisionSystem a N).limit := by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ (eρ.symm (d (n + 1)))) =
        Ideal.Quotient.mk _ (eρ.symm (d n))
      rw [Ideal.Quotient.factor_mk]
      apply Ideal.Quotient.eq.mpr
      rw [hlevel n, Ideal.mem_comap, map_sub]
      have he1 : C.reduction a N (eρ.symm (d (n + 1))) = d (n + 1) := eρ.apply_symm_apply _
      have he0 : C.reduction a N (eρ.symm (d n)) = d n := eρ.apply_symm_apply _
      rw [he1, he0]
      apply Ideal.Quotient.eq.mp
      rw [hd n, ← (pdSystem γ).compat z (Nat.le_succ (n + 1)), ← hd (n + 1)]
      rfl
    refine ⟨⟨xval, hx_mem⟩, ?_⟩
    apply Subtype.ext
    funext n
    have hc : (C.completedReduction a N ⟨xval, hx_mem⟩).val n =
        Ideal.Quotient.mk (Jfac n) (d n) := by
      change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ (eρ.symm (d n))) = _
      rw [Ideal.quotientMap_mk]
      exact congrArg (Ideal.Quotient.mk _) (eρ.apply_symm_apply (d n))
    rw [hc, ← (pdSystem γ).compat z (Nat.le_succ n), ← hd n]
    rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. For a regular generator the one-step colon
containment (3.2.6) holds at every positive diagonal precision. -/
theorem precision_colon [Smooth f] (_hc : G.IsICrystalline) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r : ℕ+) (x : E)
    (hx : algebraMap A E h * x ∈ C.precisionIdeal a N (r + 1) (r + 1)) :
    x ∈ C.precisionIdeal a N r r := by
  let b : A := N.factorialGenerator (r + 1).val
  have hIpow : (G.I ^ (r + 1).val).map (algebraMap A E) =
      Ideal.span {algebraMap A E h ^ (r + 1).val} := by
    rw [hI, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
  have hW : C.weightedIdeal a N (r + 1) =
      Ideal.span {algebraMap A E b} * C.orderIdeal a N (r + 1) :=
    C.weightedIdeal_generator a N (r + 1)
  rw [precisionIdeal, hIpow, hW, Submodule.mem_sup] at hx
  obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hz₁
  have hz₂' : z₂ ∈ (algebraMap A E b) • C.orderIdeal a N (r + 1) := by
    rwa [← Ideal.smul_eq_mul, Submodule.ideal_span_singleton_smul] at hz₂
  obtain ⟨w, hw, hw_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz₂'
  let u : E := x - algebraMap A E h ^ r.val * y
  have hu_eq : algebraMap A E h * u = algebraMap A E b * w := by
    have hr1 : (r + 1).val = r.val + 1 := rfl
    have hpow : algebraMap A E h ^ (r + 1).val = algebraMap A E h * algebraMap A E h ^ r.val := by
      rw [hr1, pow_succ']
    calc
      algebraMap A E h * u
          = algebraMap A E h * x - algebraMap A E h ^ (r + 1).val * y := by
            rw [hpow]; ring
      _ = (z₁ + z₂) - z₁ := by rw [← hsum, ← hy]
      _ = z₂ := add_sub_cancel_left z₁ z₂
      _ = algebraMap A E b * w := by rw [← hw_eq, smul_eq_mul]
  have hρh : C.reduction a N (algebraMap A E h) = 0 := by
    rw [reduction_algebraMap C a N h,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm ▸ Ideal.subset_span rfl)]
    exact map_zero _
  have hρbw : C.reduction a N (algebraMap A E b) * C.reduction a N w = 0 := by
    rw [← map_mul, ← hu_eq, map_mul, hρh, zero_mul]
  have hfac_span : Ideal.span {((r + 1).val.factorial : A ⧸ G.I)} =
      Ideal.span {Ideal.Quotient.mk G.I b} := by
    rw [← factorialIdeal_specialFibre N (r + 1).val, factorialIdeal_eq_span N (r + 1).val,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp (hfac_span ▸ Ideal.subset_span rfl)
  have hfac_D : ((r + 1).val.factorial : D) =
      C.reduction a N (algebraMap A E b) * (C.pdEnvelope a).structureMap.toRingHom c₀ := by
    let str := (C.pdEnvelope a).structureMap.toRingHom
    rw [reduction_algebraMap C a N b]
    exact (map_natCast str _).symm.trans ((congrArg str hc₀).trans (map_mul str _ _))
  have hρw : C.reduction a N w = 0 := by
    have h0 : ((r + 1).val.factorial : D) * C.reduction a N w = 0 := by
      rw [hfac_D, mul_assoc, mul_comm ((C.pdEnvelope a).structureMap.toRingHom c₀),
        ← mul_assoc, hρbw, zero_mul]
    have _ := pdEnvelope_isAddTorsionFree C a N
    exact (nsmul_eq_zero_iff_right (Nat.factorial_ne_zero (r + 1).val)).mp
      (by rwa [nsmul_eq_mul])
  obtain ⟨eF, heF⟩ := C.discrete_fibre a N
  have hw_I : w ∈ G.I.map (algebraMap A E) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply eF.injective
    rw [map_zero]
    change (eF.toRingHom.comp (Ideal.Quotient.mk _)) w = 0
    rw [heF]
    exact hρw
  rw [hI, Ideal.map_span, Set.image_singleton] at hw_I
  obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton.mp hw_I
  have hu_bw' : u = algebraMap A E b * w' := by
    have _ : Module.Flat A E := C.envelope_flat a N
    have hh_full : IsRegular h :=
      ⟨hh, fun x₁ x₂ h12 => hh (by
        dsimp only at h12 ⊢
        rw [mul_comm h x₁, mul_comm h x₂]
        exact h12)⟩
    have hsm := Module.Flat.isSMulRegular_of_isRegular (M := E) hh_full
    apply hsm
    change algebraMap A E h * u = algebraMap A E h * (algebraMap A E b * w')
    rw [hu_eq, hw']
    ring
  have hw'_ord : w' ∈ C.orderIdeal a N r := by
    rw [orderIdeal, RingHom.mem_ker]
    let ι := Fin (a + 1) × {v // v ∈ C.V}
    let P := MvPolynomial ι A
    let K₁ := P ⧸ C.kernel a ^ (r + 1).val
    let K₀ := P ⧸ C.kernel a ^ r.val
    let π : K₁ →+* K₀ := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ r.val))
    let πQ : TensorProduct ℤ ℚ K₁ →+* TensorProduct ℤ ℚ K₀ :=
      (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) π.toIntAlgHom).toRingHom
    have hπQ : πQ.comp (C.rationalJet a N (r + 1)) = C.rationalJet a N r := by
      refine (C.jet_exists a N r).unique ?_ (C.jet_exists a N r).exists.choose_spec
      have hcomp : (C.rationalJet a N (r + 1)).comp (C.polynomialMap a N) =
          C.polynomialJet a (r + 1) := (C.jet_exists a N (r + 1)).exists.choose_spec
      rw [RingHom.comp_assoc, hcomp]
      apply RingHom.ext
      intro p
      rfl
    let _ : Algebra K₁ (TensorProduct ℤ ℚ K₁) := Algebra.TensorProduct.rightAlgebra
    let M := Algebra.algebraMapSubmonoid K₁ (Submonoid.pos ℤ)
    have _ : IsLocalization M (TensorProduct ℤ ℚ K₁) := IsLocalization.tensorRight _ _
    obtain ⟨⟨q₁, ⟨_, m, hm, rfl⟩⟩, hmq⟩ := IsLocalization.surj M (C.rationalJet a N (r + 1) w')
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    have hτh : C.rationalJet a N (r + 1) (algebraMap A E h) =
        (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ (r + 1).val) (algebraMap A P h) := by
      have hc := RingHom.congr_fun (C.jet_exists a N (r + 1)).exists.choose_spec (algebraMap A P h)
      exact hc
    have hzero₁ : algebraMap K₁ (TensorProduct ℤ ℚ K₁)
        (Ideal.Quotient.mk (C.kernel a ^ (r + 1).val) (algebraMap A P h * p)) = 0 := by
      have h1 : algebraMap K₁ (TensorProduct ℤ ℚ K₁)
          (Ideal.Quotient.mk (C.kernel a ^ (r + 1).val) (algebraMap A P h * p)) =
          ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ (r + 1).val) (algebraMap A P h)) *
            algebraMap K₁ (TensorProduct ℤ ℚ K₁)
              (Ideal.Quotient.mk (C.kernel a ^ (r + 1).val) p) := by
        change (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ (algebraMap A P h * p) =
          ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ (algebraMap A P h)) *
            ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ p)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
      rw [h1, ← hmq, ← hτh, ← mul_assoc, ← map_mul, ← hw']
      have hw0 : C.rationalJet a N (r + 1) w = 0 := hw
      rw [hw0, zero_mul]
    obtain ⟨⟨_, n, hn, rfl⟩, hnp⟩ :=
      (IsLocalization.map_eq_zero_iff M (TensorProduct ℤ ℚ K₁) _).mp hzero₁
    have hmem_r1 : algebraMap A P h * ((n : P) * p) ∈ C.kernel a ^ (r + 1).val := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : algebraMap A P h * ((n : P) * p) = (n : P) * (algebraMap A P h * p) := by
        rw [mul_left_comm]
      rw [h1, map_mul, map_intCast]
      exact hnp
    have hmem_r : (n : P) * p ∈ C.kernel a ^ r.val :=
      kernel_colon_eq C a h hh hI r.val ((n : P) * p) hmem_r1
    have hmq₀ : πQ (C.rationalJet a N (r + 1) w') *
        πQ (algebraMap K₁ (TensorProduct ℤ ℚ K₁) (algebraMap ℤ K₁ m)) =
        πQ (algebraMap K₁ (TensorProduct ℤ ℚ K₁) (Ideal.Quotient.mk _ p)) := by
      rw [← map_mul]
      exact congrArg πQ hmq
    have hτr_eq : C.rationalJet a N r w' * ((1 : ℚ) ⊗ₜ[ℤ] (m : K₀)) =
        (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ r.val) p := by
      rw [← hπQ, RingHom.comp_apply]
      have hL : πQ (algebraMap K₁ (TensorProduct ℤ ℚ K₁) (algebraMap ℤ K₁ m)) =
          ((1 : ℚ) ⊗ₜ[ℤ] (m : K₀)) := by
        change (1 : ℚ) ⊗ₜ[ℤ] π (m : K₁) = _
        rw [map_intCast]
      have hR : πQ (algebraMap K₁ (TensorProduct ℤ ℚ K₁) (Ideal.Quotient.mk _ p)) =
          (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ r.val) p := rfl
      rwa [hL, hR] at hmq₀
    have hnm_zero : (((n * m : ℤ) : ℚ) ⊗ₜ[ℤ] (1 : K₀)) * C.rationalJet a N r w' = 0 := by
      have hsplit : (((n * m : ℤ) : ℚ) ⊗ₜ[ℤ] (1 : K₀)) * C.rationalJet a N r w' =
          ((n : ℚ) ⊗ₜ[ℤ] (1 : K₀)) *
            (C.rationalJet a N r w' * ((1 : ℚ) ⊗ₜ[ℤ] (m : K₀))) := by
        have hm_tmul : ((1 : ℚ) ⊗ₜ[ℤ] (m : K₀)) = ((m : ℚ) ⊗ₜ[ℤ] (1 : K₀)) := by
          rw [← zsmul_one m, ← TensorProduct.smul_tmul, zsmul_one]
        rw [hm_tmul, mul_comm (C.rationalJet a N r w'), ← mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, Int.cast_mul]
      rw [hsplit, hτr_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hn_tmul : ((n : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ r.val) p) =
          (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (C.kernel a ^ r.val) ((n : P) * p) := by
        rw [← zsmul_one n, TensorProduct.smul_tmul, map_mul, map_intCast, zsmul_eq_mul]
      rw [hn_tmul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem_r, TensorProduct.tmul_zero]
    have hnm_ne : ((n * m : ℤ) : ℚ) ≠ 0 := by
      have hpos : 0 < n * m := mul_pos hn hm
      exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
    calc
      C.rationalJet a N r w'
          = ((((n * m : ℤ) : ℚ)⁻¹) ⊗ₜ[ℤ] (1 : K₀)) *
              ((((n * m : ℤ) : ℚ) ⊗ₜ[ℤ] (1 : K₀)) * C.rationalJet a N r w') := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hnm_ne,
              mul_one]
            exact (one_mul _).symm
      _ = 0 := by rw [hnm_zero, mul_zero]
  have hb_mem : b ∈ factorialIdeal G r.val :=
    factorialIdeal_antitone N (Nat.le_succ r.val) (by
      change b ∈ factorialIdeal G (r + 1).val
      rw [factorialIdeal_eq_span N (r + 1).val]
      exact Ideal.subset_span rfl)
  have hu_mem : u ∈ C.weightedIdeal a N r := by
    rw [hu_bw']
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb_mem) hw'_ord
  have hx_eq : x = algebraMap A E h ^ r.val * y + u := by
    dsimp only [u]; ring
  rw [hx_eq, precisionIdeal]
  refine Submodule.add_mem_sup ?_ hu_mem
  rw [hI, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. For a regular principal ideal its generator
continues to act injectively after factorial completion. -/
theorem completed_regular [Smooth f] (_hc : G.IsICrystalline)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    IsLeftRegular (algebraMap A Ê h) := by
  have hcol : (C.precisionSystem a N).ColonShrinks (algebraMap A E h) := by
    intro n
    refine ⟨n + 1, Nat.le_succ n, fun x hx => ?_⟩
    exact C.precision_colon a N _hc h hh hI n.succPNat x hx
  exact Masullo.System.regular_of_colonShrinks (C.precisionSystem a N) (algebraMap A E h) hcol

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Derived reduction of the completed envelope
is discrete. The companion algebra isomorphism specifies its degree-zero map. -/
theorem completed_derived [Smooth f] (_h : G.IsICrystalline) :
    Toric.reductionDiscrete G Ê := by
  refine reductionDiscrete_of_regular_principal G.I N.principal Ê (fun h hh hI => ?_)
  have hreg := C.completed_regular a N _h h hh hI
  intro x y hxy
  exact hreg (by simpa only [Algebra.smul_def] using hxy)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. On degree zero the derived comparison is the
A₀-algebra isomorphism induced by completed reduction. -/
theorem completed_fibre [Smooth f] (_h : G.IsICrystalline) :
    ∃ e : (TensorProduct A (A ⧸ G.I) Ê) ≃ₐ[A ⧸ G.I] C.completedPD a,
      ∀ x : Ê, e (TensorProduct.tmul A 1 x) = C.completedReduction a N x := by
  have hcomp_alg : ∀ r : A, C.completedReduction a N (algebraMap A Ê r) =
      algebraMap (A ⧸ G.I) (C.completedPD a) (Ideal.Quotient.mk G.I r) := by
    intro r
    change (C.precisionSystem a N).map (pdSystem γ) (C.reduction a N) id monotone_id
      (C.precision_le_pd a N) ((C.precisionSystem a N).of (algebraMap A E r)) = _
    rw [Masullo.System.map_of, reduction_algebraMap C a N r]
    rfl
  let e1 : TensorProduct A (A ⧸ G.I) Ê ≃ₐ[A] TensorProduct A Ê (A ⧸ G.I) :=
    Algebra.TensorProduct.comm A (A ⧸ G.I) Ê
  let e2 : (Ê ⧸ G.I.map (algebraMap A Ê)) ≃ₐ[Ê] TensorProduct A Ê (A ⧸ G.I) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ê G.I
  let eTensor : TensorProduct A (A ⧸ G.I) Ê ≃+* (Ê ⧸ G.I.map (algebraMap A Ê)) :=
    e1.toRingEquiv.trans e2.symm.toRingEquiv
  have heTensor_tmul : ∀ (r : A) (x : Ê),
      eTensor (Ideal.Quotient.mk G.I r ⊗ₜ[A] x) =
        Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) (algebraMap A Ê r * x) := by
    intro r x
    apply e2.injective
    have hL : e2 (eTensor (Ideal.Quotient.mk G.I r ⊗ₜ[A] x)) = x ⊗ₜ[A] Ideal.Quotient.mk G.I r := by
      change e2 (e2.symm (e1 (Ideal.Quotient.mk G.I r ⊗ₜ[A] x))) = _
      rw [e2.apply_symm_apply]
      rfl
    have hR : e2 (Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) (algebraMap A Ê r * x)) =
        x ⊗ₜ[A] Ideal.Quotient.mk G.I r := by
      change Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ê G.I
        (Ideal.Quotient.mk _ (algebraMap A Ê r * x)) = _
      rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, ← Algebra.smul_def,
        TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hL, hR]
  have heTensor_one : ∀ x : Ê, eTensor (1 ⊗ₜ[A] x) =
      Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) x := by
    intro x
    have h := heTensor_tmul 1 x
    rwa [map_one, map_one, one_mul] at h
  have heTensor_alg : ∀ r : A,
      eTensor (algebraMap (A ⧸ G.I) (TensorProduct A (A ⧸ G.I) Ê) (Ideal.Quotient.mk G.I r)) =
        Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) (algebraMap A Ê r) := by
    intro r
    have h := heTensor_tmul r 1
    rwa [mul_one] at h
  have hQuot : ∃ eQ : (Ê ⧸ G.I.map (algebraMap A Ê)) ≃+* C.completedPD a,
      ∀ x : Ê, eQ (Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) x) = C.completedReduction a N x := by
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · have hGI_bot : G.I.map (algebraMap A Ê) = ⊥ := by rw [hI, Ideal.map_bot]
      let eBot : (Ê ⧸ G.I.map (algebraMap A Ê)) ≃+* Ê :=
        (Ideal.quotEquivOfEq hGI_bot).trans (RingEquiv.quotientBot Ê)
      let eRed : Ê ≃+* C.completedPD a :=
        RingEquiv.ofBijective (C.completedReduction a N) (C.completedReduction_zero a N hI)
      refine ⟨eBot.trans eRed, fun x => ?_⟩
      change C.completedReduction a N
        ((RingEquiv.quotientBot Ê) (Ideal.quotEquivOfEq hGI_bot (Ideal.Quotient.mk _ x))) = _
      rw [Ideal.quotEquivOfEq_mk]
      rfl
    · let F := C.precisionSystem a N
      have hcol : F.ColonShrinks (algebraMap A E h) := by
        intro n
        exact ⟨n + 1, Nat.le_succ n, fun x hx => C.precision_colon a N _h h hh hI n.succPNat x hx⟩
      have hGI_map' : G.I.map (algebraMap A Ê) = Ideal.span {algebraMap A Ê h} := by
        rw [hI, Ideal.map_span, Set.image_singleton]
      have hGI_map : (G.I.map (algebraMap A Ê) : Ideal F.limit) =
          Ideal.span {F.of (algebraMap A E h)} := hGI_map'
      let eAdd : (Ê ⧸ G.I.map (algebraMap A Ê)) ≃+* (F.addIdeal (Ideal.span {algebraMap A E h})).limit :=
        (Ideal.quotEquivOfEq hGI_map).trans (F.quotientAddIdealEquiv (algebraMap A E h) hcol)
      let H : Masullo.System D :=
        { level := fun n => (C.weightedIdeal a N n.succPNat).map (C.reduction a N)
          anti := fun _ _ hle => Ideal.map_mono (C.weightedIdeal_antitone a N (Nat.succPNat_mono hle)) }
      obtain ⟨eF, heF⟩ := C.discrete_fibre a N
      have hρ_surj : Function.Surjective (C.reduction a N) := by
        rw [← heF]
        exact eF.surjective.comp Ideal.Quotient.mk_surjective
      have hρ_ker : RingHom.ker (C.reduction a N) = Ideal.span {algebraMap A E h} := by
        ext z
        rw [RingHom.mem_ker, ← heF, RingHom.comp_apply,
          map_eq_zero_iff eF.toRingHom eF.injective,
          Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.map_span, Set.image_singleton]
      have hlevel : ∀ n : ℕ, (F.addIdeal (Ideal.span {algebraMap A E h})).level n =
          (H.level n).comap (C.reduction a N) := by
        intro n
        rw [Masullo.System.addIdeal_level]
        change C.precisionIdeal a N n.succPNat n.succPNat ⊔ Ideal.span {algebraMap A E h} =
          ((C.weightedIdeal a N n.succPNat).map (C.reduction a N)).comap (C.reduction a N)
        rw [Ideal.comap_map_of_surjective (C.reduction a N) hρ_surj,
          show Ideal.comap (C.reduction a N) ⊥ = RingHom.ker (C.reduction a N) from rfl,
          hρ_ker, precisionIdeal]
        have hpow_le : (G.I ^ n.succPNat.val).map (algebraMap A E) ≤
            Ideal.span {algebraMap A E h} := by
          have h1 : G.I ^ n.succPNat.val ≤ G.I := Ideal.pow_le_self n.succPNat.ne_zero
          have hGI_span : G.I.map (algebraMap A E) = Ideal.span {algebraMap A E h} := by
            rw [hI, Ideal.map_span, Set.image_singleton]
          exact (Ideal.map_mono (f := algebraMap A E) h1).trans hGI_span.le
        rw [sup_assoc, sup_comm (C.weightedIdeal a N n.succPNat), ← sup_assoc,
          sup_eq_right.mpr hpow_le, sup_comm]
      let φLim : (F.addIdeal (Ideal.span {algebraMap A E h})).limit →+* H.limit :=
        (F.addIdeal (Ideal.span {algebraMap A E h})).map H (C.reduction a N) id monotone_id
          (fun n => (hlevel n).le)
      have hbij_n : ∀ n : ℕ, Function.Bijective
          (Ideal.quotientMap (H.level n) (C.reduction a N) (hlevel n).le) := by
        intro n
        constructor
        · intro x₁ x₂ hEq
          obtain ⟨u₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
          obtain ⟨u₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
          rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hEq
          rw [Ideal.Quotient.eq, hlevel n, Ideal.mem_comap, map_sub]
          exact hEq
        · intro y
          obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨u, rfl⟩ := hρ_surj d
          exact ⟨Ideal.Quotient.mk _ u, Ideal.quotientMap_mk⟩
      have hφLim_bij : Function.Bijective φLim := by
        constructor
        · intro x₁ x₂ hEq
          apply Subtype.ext
          funext n
          exact (hbij_n n).1 (congrArg (fun z : H.limit => z.val n) hEq)
        · intro y
          let eN : ∀ n, (E ⧸ (F.addIdeal (Ideal.span {algebraMap A E h})).level n) ≃+*
              (D ⧸ H.level n) := fun n => RingEquiv.ofBijective _ (hbij_n n)
          let xval : ∀ n, E ⧸ (F.addIdeal (Ideal.span {algebraMap A E h})).level n :=
            fun n => (eN n).symm (y.val n)
          have hx_mem : xval ∈ (F.addIdeal (Ideal.span {algebraMap A E h})).limit := by
            rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
            intro n
            apply (eN n).injective
            obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (xval (n + 1))
            have hL : eN n ((F.addIdeal (Ideal.span {algebraMap A E h})).step n (xval (n + 1))) =
                H.step n (eN (n + 1) (xval (n + 1))) := by
              rw [← hu]
              rfl
            rw [hL, show eN (n + 1) (xval (n + 1)) = y.val (n + 1) from (eN (n + 1)).apply_symm_apply _,
              show eN n (xval n) = y.val n from (eN n).apply_symm_apply _]
            exact H.compat y (Nat.le_succ n)
          refine ⟨⟨xval, hx_mem⟩, ?_⟩
          apply Subtype.ext
          funext n
          exact (eN n).apply_symm_apply (y.val n)
      let eLim : (F.addIdeal (Ideal.span {algebraMap A E h})).limit ≃+* H.limit :=
        RingEquiv.ofBijective φLim hφLim_bij
      choose s hs_ge _ hs_le using fun n : ℕ => exists_uniform_order N _h n.succPNat
      let v : ℕ → ℕ := Nat.rec (s 0).val (fun n prev => max prev (s (n + 1)).val)
      have hv_mono : Monotone v := monotone_nat_of_le_succ fun n => le_max_left _ _
      have hv_s : ∀ n, (s n).val ≤ v n := fun n => by
        cases n with
        | zero => exact le_rfl
        | succ k => exact le_max_right _ _
      have hv_ge : ∀ n, n ≤ v n := fun n =>
        (Nat.le_succ n).trans ((show n.succPNat.val ≤ (s n).val from hs_ge n).trans (hv_s n))
      have hle_H : ∀ n, H.level n ≤ (pdSystem γ).level n := fun n =>
        (C.reduction_upper a N n.succPNat).trans ((pdSystem γ).anti (Nat.le_succ n))
      have hle_J : ∀ n, (pdSystem γ).level (v n) ≤ H.level n := fun n =>
        ((pdSystem γ).anti (hv_s n)).trans (hs_le n f C a)
      let eCof : H.limit ≃+* (pdSystem γ).limit :=
        H.cofinal (pdSystem γ) id v monotone_id hv_mono hle_H hle_J (fun _ => le_rfl) hv_ge
      refine ⟨(eAdd.trans eLim).trans eCof, fun x => ?_⟩
      apply Subtype.ext
      funext n
      let xF : F.limit := x
      have h1 : eAdd (Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) x) =
          F.addIdealMap (Ideal.span {algebraMap A E h}) xF := by
        change F.quotientAddIdealEquiv (algebraMap A E h) hcol
          (Ideal.quotEquivOfEq hGI_map (Ideal.Quotient.mk _ xF)) = _
        rw [Ideal.quotEquivOfEq_mk, F.quotientAddIdealEquiv_mk]
      change (eCof (eLim (eAdd (Ideal.Quotient.mk (G.I.map (algebraMap A Ê)) x)))).val n =
        (C.completedReduction a N x).val n
      rw [h1]
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (xF.val n)
      have hadd_n : (F.addIdealMap (Ideal.span {algebraMap A E h}) xF).val n =
          Ideal.Quotient.mk ((F.addIdeal (Ideal.span {algebraMap A E h})).level n) u := by
        rw [F.addIdealMap_apply, ← hu, Ideal.Quotient.factor_mk]
      change Ideal.quotientMap _ (RingHom.id D) _
          (Ideal.quotientMap _ (C.reduction a N) _
            ((F.addIdealMap (Ideal.span {algebraMap A E h}) xF).val n)) =
        Ideal.quotientMap _ (C.reduction a N) _ (xF.val n)
      rw [hadd_n, ← hu]
      exact (congrArg (Ideal.quotientMap _ (RingHom.id D) _) (Ideal.quotientMap_mk (x := u))).trans
        ((Ideal.quotientMap_mk (x := C.reduction a N u)).trans (Ideal.quotientMap_mk (x := u)).symm)
  obtain ⟨eQ, heQ⟩ := hQuot
  let eAll : TensorProduct A (A ⧸ G.I) Ê ≃+* C.completedPD a := eTensor.trans eQ
  refine ⟨AlgEquiv.ofCommutes eAll (fun r₀ => ?_), fun x => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
    change eQ (eTensor (algebraMap (A ⧸ G.I) (TensorProduct A (A ⧸ G.I) Ê)
      (Ideal.Quotient.mk G.I r))) = _
    rw [heTensor_alg r, heQ (algebraMap A Ê r), hcomp_alg r]
  · change eQ (eTensor (1 ⊗ₜ[A] x)) = C.completedReduction a N x
    rw [heTensor_one x, heQ x]

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. On the ordinary tensor product the comparison is
specified by its values on 1 ⊗ x. This map exists before invoking cofinality. -/
theorem tensorMap_exists [Smooth f] :
    let q := Ideal.Quotient.mk G.I
    let M := ModuleCat.of A Ê
    let T := ModuleCat.of (A ⧸ G.I) (C.completedPD a)
    ∃! k : (ModuleCat.extendScalars q).obj M ⟶ T, ∀ x : Ê,
      ((ModuleCat.extendRestrictScalarsAdj q).homEquiv M T k) x =
        C.completedReduction a N x := by
  intro q M T
  have hred_alg : ∀ r : A, C.reduction a N (algebraMap A E r) =
      (C.pdEnvelope a).structureMap.toRingHom (q r) := by
    intro r
    have hcomp := (C.reduction_exists a N).exists.choose_spec
    have hr := RingHom.congr_fun hcomp (MvPolynomial.C r)
    change C.reduction a N (C.polynomialMap a N (MvPolynomial.C r)) =
      (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map q (MvPolynomial.C r)) at hr
    have halg : algebraMap A E r = C.polynomialMap a N (MvPolynomial.C r) := rfl
    rw [halg, hr, MvPolynomial.map_C]
    exact RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp (q r)
  have hcomp_alg : ∀ r : A, C.completedReduction a N (algebraMap A Ê r) =
      algebraMap (A ⧸ G.I) (C.completedPD a) (q r) := by
    intro r
    change (C.precisionSystem a N).map (pdSystem γ) (C.reduction a N) id monotone_id
      (C.precision_le_pd a N) ((C.precisionSystem a N).of (algebraMap A E r)) = _
    rw [Masullo.System.map_of, hred_alg r]
    rfl
  let fA : Ê →ₗ[A] ((ModuleCat.restrictScalars q).obj T) :=
    { toFun := C.completedReduction a N
      map_add' := map_add _
      map_smul' := fun r x => by
        change C.completedReduction a N (algebraMap A Ê r * x) =
          algebraMap (A ⧸ G.I) (C.completedPD a) (q r) * C.completedReduction a N x
        rw [map_mul, hcomp_alg r] }
  let l : M ⟶ (ModuleCat.restrictScalars q).obj T :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars q).obj T) fA
  let e := (ModuleCat.extendRestrictScalarsAdj q).homEquiv M T
  refine ⟨e.symm l, ?_, ?_⟩
  · intro x
    change (e (e.symm l)) x = C.completedReduction a N x
    rw [e.apply_symm_apply]
    rfl
  · intro k hk
    apply e.injective
    rw [e.apply_symm_apply]
    ext x
    exact hk x

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The map (II.1.5.3.3) in D(A₀) first compares derived
and ordinary scalar extension, then applies actual reduction of compatible families. -/
@[expose] def derivedFibreMap [Smooth f] :
    (derivedReduction G).obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A Ê)) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of (A ⧸ G.I) (C.completedPD a)) :=
  liftReduction (C.tensorMap_exists a N).exists.choose

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The specified derived reduction map is an isomorphism. -/
theorem derivedFibreMap_isIso [Smooth f] (_hc : G.IsICrystalline) :
    IsIso (C.derivedFibreMap a N) := by
  let q := Ideal.Quotient.mk G.I
  let F := ModuleCat.extendScalars.{u, u, u} q
  let _ : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let M := ModuleCat.of A Ê
  let T := ModuleCat.of (A ⧸ G.I) (C.completedPD a)
  let k : F.obj M ⟶ T := (C.tensorMap_exists a N).exists.choose
  have hτ : IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q).comparison.app
      ((CochainComplex.singleFunctor _ 0).obj M)) := C.completed_derived a N _hc
  have hs : IsIso (DerivedCategory.Q.map
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app M)) :=
    Functor.map_isIso _ _
  have hk_iso : IsIso k := by
    obtain ⟨e, he⟩ := C.completed_fibre a N _hc
    let η : M ⟶ (ModuleCat.restrictScalars q).obj (F.obj M) :=
      (ModuleCat.extendRestrictScalarsAdj q).unit.app M
    let ηF : Ê → F.obj M := fun x => η x
    let _ : Module A (F.obj M) := Module.compHom (F.obj M) q
    let _ : IsScalarTower A (A ⧸ G.I) (F.obj M) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let bilin : (A ⧸ G.I) →ₗ[A ⧸ G.I] Ê →ₗ[A] F.obj M :=
      { toFun := fun s =>
          { toFun := fun x => s • ηF x
            map_add' := fun x y => by
              have hadd : ηF (x + y) = ηF x + ηF y := map_add η.hom x y
              rw [hadd, smul_add]
            map_smul' := fun r x => by
              change s • ηF (r • x) = q r • (s • ηF x)
              have hη : ηF (r • x) = q r • ηF x := map_smul η.hom r x
              rw [hη, smul_comm] }
        map_add' := fun s₁ s₂ => by ext x; exact add_smul s₁ s₂ (ηF x)
        map_smul' := fun s₁ s₂ => by ext x; exact mul_smul s₁ s₂ (ηF x) }
    let u : (TensorProduct A (A ⧸ G.I) Ê) →ₗ[A ⧸ G.I] F.obj M :=
      TensorProduct.AlgebraTensorModule.lift bilin
    have hu_tmul : ∀ (s : A ⧸ G.I) (x : Ê), u (TensorProduct.tmul A s x) = s • ηF x := fun _ _ => rfl
    let kinv : T ⟶ F.obj M := ModuleCat.ofHom (X := T) (Y := F.obj M) (u.comp e.symm.toLinearMap)
    have hk_η : ∀ x : Ê, k (ηF x) = C.completedReduction a N x := fun x => by
      have hspec := (C.tensorMap_exists a N).exists.choose_spec x
      rw [Adjunction.homEquiv_unit] at hspec
      exact hspec
    refine ⟨⟨kinv, ?_, ?_⟩⟩
    · apply ((ModuleCat.extendRestrictScalarsAdj q).homEquiv M (F.obj M)).injective
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
        Adjunction.homEquiv_unit]
      ext x
      change kinv (k (ηF x)) = ηF x
      rw [hk_η x, ← he x]
      change u (e.symm (e (TensorProduct.tmul A 1 x))) = ηF x
      rw [e.symm_apply_apply, hu_tmul, one_smul]
    · ext y
      change k (u (e.symm y)) = y
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      induction z using TensorProduct.inductionOn with
      | tmul s x =>
        rw [hu_tmul, map_smul k.hom, hk_η x, ← he x, ← map_smul e,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  have hkT : IsIso ((DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).map k) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ hk_iso
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hτ (@IsIso.comp_isIso _ _ _ _ _ _ _ hs hkT)

end AtChart

section Substitution
variable (N : Normalization G)
variable {C D : DiagonalChart f} {a b : SimplexCategory}
/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The divided power map on the ordinary envelopes
is specified by its restriction to the reduced polynomial rings. -/
theorem pdMap_exists (g : C.Refines D) (θ : a ⟶ b) :
    let P := C.pdEnvelope a.len
    let Q := D.pdEnvelope b.len
    let σ := MvPolynomial.rename (R := A ⧸ G.I) fun i : Fin (a.len+1) × C.V =>
      (θ.toOrderHom i.1, (⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val,
        g.members _ i.2.property⟩ : D.V))
    ∃! k : P.object →+* Q.object,
      DividedPowers.IsDPMorphism P.object.dividedPowers Q.object.dividedPowers k ∧
      k.comp P.algebraMap.toRingHom = Q.algebraMap.toRingHom.comp σ.toRingHom := by
  intro P Q σ
  let res : Γ(X, C.U) →+* Γ(X, D.U) := (X.presheaf.map (homOfLE g.subset).op).hom
  have hres_scal : res.comp (openScalars f C.U) = openScalars f D.U := by
    have hcomp : ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
        X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op) ≫
        X.presheaf.map (homOfLE g.subset).op =
        (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
        X.presheaf.map (homOfLE (le_top : D.U ≤ ⊤)).op := by
      simp only [Category.assoc, ← Functor.map_comp]
      rfl
    exact congrArg CommRingCat.Hom.hom hcomp
  have heval : (MvPolynomial.eval₂Hom (openScalars f D.U)
      (fun i : Fin (b.len + 1) × D.V => i.2.val)).comp σ.toRingHom =
      res.comp (MvPolynomial.eval₂Hom (openScalars f C.U)
        (fun i : Fin (a.len + 1) × C.V => i.2.val)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      exact (RingHom.congr_fun hres_scal r).symm
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      rfl
  have hK : (RingHom.ker (MvPolynomial.eval₂Hom (openScalars f C.U)
      (fun i : Fin (a.len + 1) × C.V => i.2.val))).map
      (Q.algebraMap.toRingHom.comp σ.toRingHom) ≤ Q.object.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : σ x ∈ RingHom.ker (MvPolynomial.eval₂Hom (openScalars f D.U)
        (fun i : Fin (b.len + 1) × D.V => i.2.val)) := by
      rw [RingHom.mem_ker] at hx ⊢
      have := RingHom.congr_fun heval x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [this, hx, map_zero]
    exact Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx')
  obtain ⟨k, hk_comp, hk_dp⟩ := envelope_exists P Q.object
    (Q.algebraMap.toRingHom.comp σ.toRingHom) hK (isDPMorphism_bot Q.object _)
  refine ⟨k, ⟨hk_dp, hk_comp⟩, ?_⟩
  intro k' ⟨hk'_dp, hk'_comp⟩
  exact envelope_hom_ext P Q.object hk'_dp hk_dp (hk'_comp.trans hk_comp.symm)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The induced factorial PD map applies the
ordinary divided power morphism to the compatible families of residues. -/
@[expose] def completedPDMap (g : C.Refines D) (θ : a ⟶ b) :
    C.completedPD a.len →+* D.completedPD b.len :=
  Masullo.pdMap (pdMap_exists g θ).exists.choose_spec.1

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Ordinary reduction commutes with every
substitution of diagonal presentations before factorial completion. -/
theorem reduction_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    (pdMap_exists g θ).exists.choose.comp (C.reduction a.len N) =
      (D.reduction b.len N).comp (envelopeMap N g θ).toRingHom := by
  let rhs : C.envelope a.len N →+* (D.pdEnvelope b.len).object :=
    (D.reduction b.len N).comp (envelopeMap N g θ).toRingHom
  obtain ⟨eD, heD⟩ := D.discrete_fibre b.len N
  have hrhs_ker : G.I.map (algebraMap A (C.envelope a.len N)) ≤ RingHom.ker rhs := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change D.reduction b.len N (envelopeMap N g θ (algebraMap A (C.envelope a.len N) x)) = 0
    rw [AlgHom.commutes, ← heD, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), map_zero]
  obtain ⟨eC, heC⟩ := C.discrete_fibre a.len N
  let rhsD : (C.pdEnvelope a.len).object →+* (D.pdEnvelope b.len).object :=
    (Ideal.Quotient.lift (G.I.map (algebraMap A (C.envelope a.len N))) rhs
      (fun x hx => RingHom.mem_ker.mp (hrhs_ker hx))).comp eC.symm.toRingHom
  have hrhsD_comp : rhsD.comp (C.reduction a.len N) = rhs := by
    ext z
    change Ideal.Quotient.lift (G.I.map (algebraMap A (C.envelope a.len N))) rhs
      (fun x hx => RingHom.mem_ker.mp (hrhs_ker hx)) (eC.symm (C.reduction a.len N z)) = rhs z
    rw [← heC, RingHom.comp_apply]
    exact (congrArg (Ideal.Quotient.lift _ rhs _) (eC.symm_apply_apply _)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  let k := (pdMap_exists g θ).exists.choose
  have hcomp_eq : k.comp (C.pdEnvelope a.len).algebraMap.toRingHom =
      rhsD.comp (C.pdEnvelope a.len).algebraMap.toRingHom := by
    have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin (a.len + 1) × {v // v ∈ C.V})
        (Ideal.Quotient.mk G.I)) :=
      MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    apply RingHom.ext
    intro p₀
    obtain ⟨p, hp⟩ := hsurj p₀
    rw [← hp]
    have hk := RingHom.congr_fun (pdMap_exists g θ).exists.choose_spec.2
      (MvPolynomial.map (Ideal.Quotient.mk G.I) p)
    have hredC := RingHom.congr_fun (C.reduction_exists a.len N).exists.choose_spec p
    have hredD := RingHom.congr_fun (D.reduction_exists b.len N).exists.choose_spec
      (substitution g θ p)
    have henv := RingHom.congr_fun (envelopeMap_exists N g θ).exists.choose_spec p
    have hren : MvPolynomial.rename (R := A ⧸ G.I) (fun i : Fin (a.len + 1) × C.V =>
          (θ.toOrderHom i.1, (⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val,
            g.members _ i.2.property⟩ : D.V)))
          (MvPolynomial.map (Ideal.Quotient.mk G.I) p) =
        MvPolynomial.map (Ideal.Quotient.mk G.I) (substitution g θ p) := by
      change (MvPolynomial.rename _).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) p =
        (MvPolynomial.map (Ideal.Quotient.mk G.I)).comp (substitution g θ).toRingHom p
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.rename_C, substitution]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.rename_X, substitution]
    calc k ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p))
        = (D.pdEnvelope b.len).algebraMap.toRingHom
            (MvPolynomial.map (Ideal.Quotient.mk G.I) (substitution g θ p)) :=
          hk.trans (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom hren)
      _ = D.reduction b.len N (D.polynomialMap b.len N (substitution g θ p)) := hredD.symm
      _ = D.reduction b.len N (envelopeMap N g θ (C.polynomialMap a.len N p)) :=
          congrArg (D.reduction b.len N) henv.symm
      _ = rhsD (C.reduction a.len N (C.polynomialMap a.len N p)) :=
          (RingHom.congr_fun hrhsD_comp (C.polynomialMap a.len N p)).symm
      _ = rhsD ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p)) :=
          congrArg rhsD hredC
  have _ := pdEnvelope_isAddTorsionFree D b.len N
  have hk_eq : k = rhsD :=
    dp_hom_eq_of_comp_eq_of_isAddTorsionFree (C.pdEnvelope a.len) hcomp_eq
  exact (congrArg (·.comp (C.reduction a.len N)) hk_eq).trans hrhsD_comp

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The fibre comparison commutes with restriction
and enlargement, and with every coface and codegeneracy. -/
theorem completedReduction_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    (completedPDMap g θ).comp (C.completedReduction a.len N) =
      (D.completedReduction b.len N).comp (completedMap N g θ) := by
  ext x
  apply Subtype.ext
  funext n
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have h1 : (((completedPDMap g θ).comp (C.completedReduction a.len N)) x).val n =
      Ideal.Quotient.mk ((pdSystem (D.pdEnvelope b.len).object.dividedPowers).level n)
        ((pdMap_exists g θ).exists.choose (C.reduction a.len N e)) := by
    change Ideal.quotientMap _ _ _ (Ideal.quotientMap _ _ _ (x.val n)) = _
    rw [← he]
    rfl
  have h2 : (((D.completedReduction b.len N).comp (completedMap N g θ)) x).val n =
      Ideal.Quotient.mk ((pdSystem (D.pdEnvelope b.len).object.dividedPowers).level n)
        (D.reduction b.len N (envelopeMap N g θ e)) := by
    change Ideal.quotientMap _ _ _ (Ideal.quotientMap _ _ _ (x.val n)) = _
    rw [← he]
    rfl
  rw [h1, h2]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (reduction_natural N g θ) e)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Substitution on the completed PD side is linear
over the special fibre. -/
theorem completedPDMap_commutes (g : C.Refines D) (θ : a ⟶ b) (x : A ⧸ G.I) :
    completedPDMap g θ (algebraMap (A ⧸ G.I) _ x) = algebraMap (A ⧸ G.I) _ x := by
  change Masullo.pdMap (pdMap_exists g θ).exists.choose_spec.1
    ((pdSystem (C.pdEnvelope a.len).object.dividedPowers).of
      ((C.pdEnvelope a.len).structureMap.toRingHom x)) =
    (pdSystem (D.pdEnvelope b.len).object.dividedPowers).of
      ((D.pdEnvelope b.len).structureMap.toRingHom x)
  rw [Masullo.pdMap_of]
  congr 1
  have hk := (pdMap_exists g θ).exists.choose_spec.2
  have h1 := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp x
  have h2 := RingHom.congr_fun (D.pdEnvelope b.len).algebraMap_comp x
  have h3 := RingHom.congr_fun hk (MvPolynomial.C x)
  have hren : MvPolynomial.rename (R := A ⧸ G.I) (fun i : Fin (a.len+1) × C.V =>
      (θ.toOrderHom i.1, (⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val,
        g.members _ i.2.property⟩ : D.V))) (MvPolynomial.C x) = MvPolynomial.C x :=
    MvPolynomial.rename_C _ x
  rw [← h1, ← h2]
  exact h3.trans (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom hren)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The naturality square in D(A₀) uses derived
scalar extension of the chart substitution on the left and the completed PD
substitution in degree zero on the right. -/
theorem derivedFibreMap_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    let k : C.completedPD a.len →ₐ[A ⧸ G.I] D.completedPD b.len :=
      { completedPDMap g θ with commutes' := completedPDMap_commutes g θ }
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    (derivedReduction G).map (S.map (ModuleCat.ofHom (completedAlgMap N g θ).toLinearMap)) ≫
        D.derivedFibreMap b.len N =
      C.derivedFibreMap a.len N ≫ T.map (ModuleCat.ofHom k.toLinearMap) := by
  intro k S T
  let q := Ideal.Quotient.mk G.I
  let F := ModuleCat.extendScalars.{u, u, u} q
  let _ : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let DF := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q).functor
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q).comparison
  let MC := ModuleCat.of A (C.completedEnvelope a.len N)
  let MD := ModuleCat.of A (D.completedEnvelope b.len N)
  let TC := ModuleCat.of (A ⧸ G.I) (C.completedPD a.len)
  let TD := ModuleCat.of (A ⧸ G.I) (D.completedPD b.len)
  let φ : MC ⟶ MD := ModuleCat.ofHom (completedAlgMap N g θ).toLinearMap
  let ψ : TC ⟶ TD := ModuleCat.ofHom k.toLinearMap
  let kC : F.obj MC ⟶ TC := (C.tensorMap_exists a.len N).exists.choose
  let kD : F.obj MD ⟶ TD := (D.tensorMap_exists b.len N).exists.choose
  have hmod : F.map φ ≫ kD = kC ≫ ψ := by
    apply ((ModuleCat.extendRestrictScalarsAdj q).homEquiv MC TD).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    ext x
    change ((ModuleCat.extendRestrictScalarsAdj q).homEquiv MD TD kD) (completedMap N g θ x) =
      completedPDMap g θ (((ModuleCat.extendRestrictScalarsAdj q).homEquiv MC TC kC) x)
    rw [(D.tensorMap_exists b.len N).exists.choose_spec,
      (C.tensorMap_exists a.len N).exists.choose_spec]
    exact (RingHom.congr_fun (completedReduction_natural N g θ) x).symm
  let S0 := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let T0 := CochainComplex.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
  let sNat := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom
  have h1 := τ.naturality (S0.map φ)
  have h2 : (F.mapHomologicalComplex (.up ℤ)).map (S0.map φ) ≫ sNat.app MD =
      sNat.app MC ≫ T0.map (F.map φ) :=
    sNat.naturality φ
  have h3 : DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (S0.map φ)) ≫
      DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD =
    DerivedCategory.Q.map (sNat.app MC) ≫ T.map kC ≫ T.map ψ := by
    rw [← Category.assoc, ← DerivedCategory.Q.map_comp, h2, DerivedCategory.Q.map_comp,
      Category.assoc]
    congr 1
    change T.map (F.map φ) ≫ T.map kD = T.map kC ≫ T.map ψ
    rw [← T.map_comp, ← T.map_comp, hmod]
  have hstep1 : (derivedReduction G).map (S.map φ) ≫ D.derivedFibreMap b.len N =
      ((DerivedCategory.Q ⋙ DF).map (S0.map φ) ≫ τ.app (S0.obj MD)) ≫
        (DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) :=
    (Category.assoc _ _ _).symm
  have hstep2 : ((DerivedCategory.Q ⋙ DF).map (S0.map φ) ≫ τ.app (S0.obj MD)) ≫
        (DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) =
      (τ.app (S0.obj MC) ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (S0.map φ))) ≫
        (DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) :=
    congrArg (· ≫ _) h1
  have hstep3 : (τ.app (S0.obj MC) ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (S0.map φ))) ≫
        (DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) =
      τ.app (S0.obj MC) ≫
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (S0.map φ)) ≫
          DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) :=
    Category.assoc _ _ _
  have hstep4 : τ.app (S0.obj MC) ≫
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (S0.map φ)) ≫
          DerivedCategory.Q.map (sNat.app MD) ≫ T.map kD) =
      τ.app (S0.obj MC) ≫ (DerivedCategory.Q.map (sNat.app MC) ≫ T.map kC ≫ T.map ψ) :=
    congrArg (_ ≫ ·) h3
  have hstep5 : τ.app (S0.obj MC) ≫ (DerivedCategory.Q.map (sNat.app MC) ≫ T.map kC ≫ T.map ψ) =
      C.derivedFibreMap a.len N ≫ T.map ψ :=
    (congrArg (τ.app (S0.obj MC) ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

end Substitution

end DiagonalChart
end Masullo.ADIV
