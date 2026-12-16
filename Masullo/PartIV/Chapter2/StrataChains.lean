module

public import Masullo.PartIV.Chapter2.StrataGrassmannian
public import Masullo.PartIV.Chapter2.ModuliLocalConditions
import Masullo.PartIV.Chapter2.StrataChains_Imports

/-! Complete IV.2.4.2. After extension to the last residue field, transport all lattices
to the last punctured space. The parameter changes have order one, so the transported
filtrations are the ordinary z-adic ones. Globally the vertex rings remain distinct. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

section

private theorem uniformizer_chart_properties {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] {z : A} (hz : Irreducible z)
    (f : A →+* PowerSeries K) (hf : Associated (f z) PowerSeries.X) :
    Function.Injective f ∧ RingHom.ker (PowerSeries.constantCoeff.comp f) = Ideal.span {z} := by
  have hcoeff : PowerSeries.constantCoeff (f z) = 0 := by
    obtain ⟨u, hu⟩ := hf.symm
    rw [← hu, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  refine ⟨(RingHom.injective_iff_ker_eq_bot f).mpr ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hz
    have hz' : f z ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := hf
      exact PowerSeries.X_ne_zero (by rw [← hv, h, zero_mul])
    exact (mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero n hz'))
      (by simpa only [RingHom.mem_ker, map_mul, map_pow] using hx)
  · rw [← hz.maximalIdeal_eq]
    apply le_antisymm
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact (hu.map (PowerSeries.constantCoeff.comp f)).ne_zero (RingHom.mem_ker.mp hx)
    · rw [hz.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]
      exact hcoeff

end

section Branch
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

/-- Paper: Complete IV.2.4.2, p. 419. Transport along the specified branch
to the last disc. Each map has order one, and the induced residue embeddings
give the common field E_{w,m} for the finite chain. -/
theorem chain_last_branch {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (m : ℕ) :
    let O := fun j => DivisionDisc G v w (𝓞 F) j
    let z := fun j => divisionFactorDisc G v w (𝓞 F) j
    letI := divisionDisc_isDomain G hw m
    letI := divisionDisc_isDiscreteValuationRing G hw m
    let E := IsLocalRing.ResidueField (O m)
    ∃ f : ∀ j : Fin (m+1), O j.val →+* PowerSeries E,
      Function.Bijective (f (Fin.last m)) ∧ f (Fin.last m) (z m) = PowerSeries.X ∧
      (∀ j, Function.Injective (f j) ∧ Associated (f j (z j.val)) PowerSeries.X ∧
        RingHom.ker (PowerSeries.constantCoeff.comp (f j)) = Ideal.span {z j.val}) ∧
      ∀ j : Fin m, (f j.succ).comp
        (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j.val) = f j.castSucc := by
  dsimp only
  have := divisionDisc_isDomain G hw m
  have := divisionDisc_isDiscreteValuationRing G hw m
  obtain ⟨e, he, _⟩ := divisionDisc_expansion G hw m
  let f : ∀ j : Fin (m+1), DivisionDisc G v w (𝓞 F) j.val →+* _ :=
    Fin.reverseInduction e.toRingHom (fun j next =>
      next.comp (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j.val))
  have hlast : f (Fin.last m) = e.toRingHom := Fin.reverseInduction_last
  have hstep (j : Fin m) : f j.castSucc =
      (f j.succ).comp (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j.val) :=
    Fin.reverseInduction_castSucc j
  have hassoc (j : Fin (m+1)) :
      Associated (f j (divisionFactorDisc G v w (𝓞 F) j.val)) PowerSeries.X := by
    induction j using Fin.reverseInduction with
    | last => rw [hlast]; exact Associated.of_eq he
    | cast j ih =>
      rw [hstep, RingHom.comp_apply]
      exact ((divisionDiscFrob_uniformizer_associated G hw j.val).map (f j.succ)).trans ih
  refine ⟨f, ?_, ?_, ?_, fun j => (hstep j).symm⟩
  · rw [hlast]
    exact e.bijective
  · rw [hlast]
    exact he
  · intro j
    have := divisionDisc_isDomain G hw j.val
    have := divisionDisc_isDiscreteValuationRing G hw j.val
    obtain ⟨hinj, hker⟩ :=
      uniformizer_chart_properties (divisionFactorDisc_irreducible G hw j.val) (f j) (hassoc j)
    exact ⟨hinj, hassoc j, hker⟩
end Branch

section

open LinearMap

-- Modulo the image of z - H, a tensor a ⊗ q reduces to 1 ⊗ (a • q).
-- Peeling off constant coefficients terminates because H is nilpotent.
private theorem series_presentation_ker {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] [Module (PowerSeries R) Q] [IsScalarTower R (PowerSeries R) Q]
    (n : ℕ) (hn : ∀ q : Q, (PowerSeries.X : PowerSeries R)^n • q = 0)
    (d : Module.End (PowerSeries R) (PowerSeries R ⊗[R] Q))
    (hdiff : ∀ (a : PowerSeries R) (q : Q), d (a ⊗ₜ q) =
      (a * PowerSeries.X) ⊗ₜ q - a ⊗ₜ ((PowerSeries.X : PowerSeries R) • q)) :
    ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange (PowerSeries R)).ker ≤ d.range := by
  let S := PowerSeries R
  let P := S ⊗[R] Q
  let X : S := PowerSeries.X
  let ε := (LinearMap.id : Q →ₗ[R] Q).liftBaseChange S
  have hpure (k : ℕ) (a : S) (q : Q) (hq : X^k • q = 0) :
      a ⊗ₜ q - (1 : S) ⊗ₜ (a • q) ∈ d.range := by
    induction k generalizing a q with
    | zero =>
      rw [pow_zero, one_smul] at hq
      simp only [hq, smul_zero, TensorProduct.tmul_zero, sub_self, Submodule.zero_mem]
    | succ k ih =>
      let b := PowerSeries.mk fun p => PowerSeries.coeff (p+1) a
      have ha : a = X * b + algebraMap R S (PowerSeries.constantCoeff a) :=
        PowerSeries.eq_X_mul_shift_add_const a
      have hq' : X^k • (X • q) = 0 := by rwa [← mul_smul, ← pow_succ]
      have hd := LinearMap.mem_range_self d (b ⊗ₜ q)
      have hi := Submodule.add_mem _ hd (ih b (X • q) hq')
      let c := PowerSeries.constantCoeff a
      have hc : (algebraMap R S c) ⊗ₜ[R] q = (1 : S) ⊗ₜ[R] (algebraMap R S c • q) := by
        rw [algebraMap_smul S c q, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [ha, TensorProduct.add_tmul, add_smul, TensorProduct.tmul_add, hc,
        add_sub_add_right_eq_sub, mul_comm X b, mul_smul]
      rwa [hdiff, sub_add_sub_cancel] at hi
  have hall (z : P) : z - (1 : S) ⊗ₜ (ε z) ∈ d.range := by
    induction z using TensorProduct.inductionOn with
    | tmul a q => simpa only [ε, liftBaseChange_tmul, LinearMap.id_apply] using hpure n a q (hn q)
    | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
  intro z hz
  have he : ε z = 0 := LinearMap.mem_ker.mp hz
  simpa only [he, TensorProduct.tmul_zero, sub_zero] using hall z

private theorem series_factor_injective {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module (PowerSeries R) P] [Module.Flat (PowerSeries R) P]
    (n : ℕ) (d g : Module.End (PowerSeries R) P)
    (h : ∀ a, g (d a) = (PowerSeries.X : PowerSeries R)^n • a) : Function.Injective d := by
  let S := PowerSeries R
  let X : S := PowerSeries.X
  have hreg : IsSMulRegular S (X^n) := by
    intro a b hab
    apply PowerSeries.mul_X_pow_injective (k := n)
    simpa only [smul_eq_mul, mul_comm] using hab
  have hP : IsSMulRegular P (X^n) :=
    Module.Flat.isSMulRegular_of_isRegular ⟨hreg, fun a b hab => hreg (by
      simpa only [smul_eq_mul, mul_comm] using hab)⟩
  intro a b hab
  exact hP ((h a).symm.trans ((congrArg g hab).trans (h b)))

private theorem series_nilpotent_presentation {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] [Module (PowerSeries R) Q] [IsScalarTower R (PowerSeries R) Q]
    [Module.Projective R Q] (n : ℕ) (hn : ∀ q : Q, (PowerSeries.X : PowerSeries R)^n • q = 0) :
    ∃ d : Module.End (PowerSeries R) (PowerSeries R ⊗[R] Q),
      Function.Injective d ∧
      d.range = ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange (PowerSeries R)).ker := by
  let S := PowerSeries R
  let P := S ⊗[R] Q
  let X : S := PowerSeries.X
  let x : Module.End S P := X • LinearMap.id
  let h : Module.End S P := (X • (LinearMap.id : Q →ₗ[R] Q)).baseChange S
  let d := x - h
  let ε := (LinearMap.id : Q →ₗ[R] Q).liftBaseChange S
  have hx (a : S) (q : Q) : x (a ⊗ₜ q) = (X * a) ⊗ₜ q := by
    rfl
  have hh (a : S) (q : Q) : h (a ⊗ₜ q) = a ⊗ₜ (X • q) := by
    exact LinearMap.baseChange_tmul (X • (LinearMap.id : Q →ₗ[R] Q)) a q
  have hcomm : Commute h x := by
    apply LinearMap.ext
    exact map_smul h X
  have hp (k : ℕ) (z : P) : (x ^ k) z = X ^ k • z := by
    induction k with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl
  have hpow (k : ℕ) (a : S) (q : Q) : (h^k) (a ⊗ₜ q) = a ⊗ₜ (X^k • q) := by
    induction k with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hh, pow_succ', mul_smul]
  have hnil : h^n = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a q
    rw [hpow, hn, TensorProduct.tmul_zero, LinearMap.zero_apply]
  let g := ∑ i ∈ Finset.range n, x ^ i * h ^ (n - 1 - i)
  have hfactor : g * d = x ^ n := by
    simpa only [hnil, sub_zero] using hcomm.symm.geom_sum₂_mul n
  refine ⟨d, ?_, ?_⟩
  · exact series_factor_injective n d g (fun a =>
      (congrArg (fun k : Module.End S P => k a) hfactor).trans (hp n a))
  · have hzero : ε.comp d = 0 := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a q
      simp only [LinearMap.comp_apply, d, LinearMap.sub_apply, hx, hh, map_sub, ε,
        liftBaseChange_tmul, LinearMap.id_apply,
        mul_comm X a, mul_smul, sub_self, LinearMap.zero_apply]
    apply le_antisymm (LinearMap.range_le_ker_iff.mpr hzero)
    apply series_presentation_ker n hn d
    intro a q
    simp only [d, LinearMap.sub_apply, hx, hh, mul_comm X a]
    rfl

end

section

open LinearMap

-- Schanuel compares the two presentations of Q. Keeping the stabilizing
-- summand explicit also gives equality of the ranks after cancellation.
private theorem series_kernel_stabilize {R B Q : Type*} [CommRing R] [AddCommGroup B]
    [Module (PowerSeries R) B] [Module.Projective (PowerSeries R) B] [AddCommGroup Q]
    [Module R Q] [Module (PowerSeries R) Q] [IsScalarTower R (PowerSeries R) Q]
    [Module.Projective R Q] (π : B →ₗ[PowerSeries R] Q) (hπ : Function.Surjective π)
    (n : ℕ) (hn : ∀ q : Q, (PowerSeries.X : PowerSeries R)^n • q = 0) :
    Nonempty ((π.ker × (PowerSeries R ⊗[R] Q)) ≃ₗ[PowerSeries R]
      (B × (PowerSeries R ⊗[R] Q))) := by
  let S := PowerSeries R
  let P := S ⊗[R] Q
  let ε := (LinearMap.id : Q →ₗ[R] Q).liftBaseChange S
  obtain ⟨d, hd, he⟩ := series_nilpotent_presentation n hn
  have hε : Function.Surjective ε := fun q => ⟨(1 : S) ⊗ₜ q, by
    rw [liftBaseChange_one_tmul, LinearMap.id_apply]⟩
  obtain ⟨e, he'⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := π) (b := ε) (by rw [range_eq_top.mpr hπ, range_eq_top.mpr hε])
  have hmap : (π.ker.prod (⊤ : Submodule S P)).map e.toLinearMap = (⊤ : Submodule S B).prod ε.ker := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext y
    have h := LinearMap.congr_fun he' (e.symm y)
    simp only [LinearMap.comp_apply, fst_apply, snd_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at h
    simp only [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_top, and_true, true_and,
      mem_ker, LinearEquiv.coe_toLinearMap, h]
  let e₀ := (Submodule.prodEquiv π.ker (⊤ : Submodule S P)).symm
  let e₁ := e.submoduleMap (π.ker.prod (⊤ : Submodule S P))
  let e₂ := (LinearEquiv.ofEq _ _ hmap).trans ((⊤ : Submodule S B).prodEquiv ε.ker)
  let e₃ := (Submodule.topEquiv : (⊤ : Submodule S B) ≃ₗ[S] B).prodCongr
    ((LinearEquiv.ofInjective d hd).trans (LinearEquiv.ofEq _ _ he)).symm
  exact ⟨((LinearEquiv.refl S π.ker).prodCongr Submodule.topEquiv.symm).trans
    (e₀.trans (e₁.trans (e₂.trans e₃)))⟩

end

section

open LinearMap
variable {R : Type*} [CommRing R] {r : ℕ}

private def laurentShift (a : ℤ) : (Fin r → LaurentSeries R) →ₗ[PowerSeries R]
    (Fin r → LaurentSeries R) where
  toFun x := (HahnSeries.single a 1 : LaurentSeries R) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' s x := by exact smul_comm (HahnSeries.single a 1 : LaurentSeries R) s x

private theorem laurentShift_apply (a : ℤ) (x : Fin r → LaurentSeries R) :
    laurentShift a x = (HahnSeries.single a 1 : LaurentSeries R) • x := rfl

private theorem laurentShift_add (a b : ℤ) (x : Fin r → LaurentSeries R) :
    laurentShift a (laurentShift b x) = laurentShift (a+b) x := by
  rw [laurentShift_apply, laurentShift_apply, smul_smul, HahnSeries.single_mul_single,
    mul_one, laurentShift_apply]

private theorem laurentShift_zero (x : Fin r → LaurentSeries R) : laurentShift 0 x = x := by
  rw [laurentShift_apply, HahnSeries.single_zero_one, one_smul]

private theorem shiftLattice_eq_map (a : ℤ) (U : Lat R r) :
    shiftLattice a U = U.map (laurentShift a) := by
  simpa only [shiftLattice, Submodule.map_coe, show ⇑(laurentShift (R := R) (r := r) a) =
    fun x => (HahnSeries.single a 1 : LaurentSeries R) • x from rfl] using Submodule.span_eq (U.map (laurentShift a))

private theorem shiftLattice_equiv (a : ℤ) (U : Lat R r) :
    Nonempty (U ≃ₗ[PowerSeries R] shiftLattice a U) := by
  have hinj : Function.Injective (laurentShift (R := R) (r := r) a) := by
    intro x y h
    have h' := congrArg (laurentShift (-a)) h
    simpa only [laurentShift_add, neg_add_cancel, laurentShift_zero] using h'
  refine ⟨(LinearEquiv.ofInjective ((laurentShift a).comp U.subtype)
    (hinj.comp Subtype.val_injective)).trans (LinearEquiv.ofEq _ _ ?_)⟩
  rw [shiftLattice_eq_map, LinearMap.range_comp, Submodule.range_subtype]

private theorem shiftLattice_nat_apply (n : ℕ) (x : Fin r → LaurentSeries R) :
    laurentShift (n : ℤ) x = (PowerSeries.X : PowerSeries R)^n • x := by
  rw [laurentShift_apply, ← HahnSeries.ofPowerSeries_X_pow,
    ← LaurentSeries.coe_algebraMap, algebraMap_smul]

private theorem instStrataLaurentScalarTower : IsScalarTower R (PowerSeries R) (LaurentSeries R) where
  smul_assoc a b x := by
    rw [Algebra.smul_def a b, Algebra.smul_def _ x, map_mul, PowerSeries.algebraMap_eq,
      LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C, mul_assoc,
      HahnSeries.C_mul_eq_smul, Algebra.smul_def b x]
    rfl

attribute [local instance] instStrataLaurentScalarTower

private theorem latticeImage_quotient (U B : Lat R r) :
    Nonempty ((B ⧸ U.submoduleOf B) ≃ₗ[R] latticeImage B U) := by
  let W := Submodule.span R (U : Set (Fin r → LaurentSeries R))
  have hW : W = U.restrictScalars R := Submodule.span_coe_eq_restrictScalars U
  let f := W.mkQ.comp (B.subtype.restrictScalars R)
  have hf : f.ker = (U.submoduleOf B).restrictScalars R := by
    ext b
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hW]
    rfl
  have hr : f.range = latticeImage B U := by
    simp only [f, latticeImage, LinearMap.range_comp, LinearMap.range_restrictScalars,
      Submodule.range_subtype, Submodule.span_coe_eq_restrictScalars B]
    rfl
  exact ⟨(LinearEquiv.refl R _ :
    (B ⧸ U.submoduleOf B) ≃ₗ[R] (B ⧸ (U.submoduleOf B).restrictScalars R)).trans
      ((Submodule.quotEquivOfEq _ _ hf.symm).trans
        (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)))⟩

private theorem bounded_lattice_step {L U : Lat R r} (n : ℕ) (h : latticeBound n L U)
    [Module.Finite (PowerSeries R) L] [Module.Projective (PowerSeries R) L] :
    Module.Finite (PowerSeries R) U ∧ Module.Projective (PowerSeries R) U ∧
      Module.rankAtStalk (R := PowerSeries R) U = Module.rankAtStalk L := by
  let S := PowerSeries R
  let B := shiftLattice (-(n : ℤ)) L
  let K := U.submoduleOf B
  let Q := B ⧸ K
  obtain ⟨eB⟩ := shiftLattice_equiv (-(n : ℤ)) L
  have : Module.Finite S B := Module.Finite.equiv eB
  have : Module.Projective S B := Module.Projective.of_equiv eB
  obtain ⟨eQ⟩ := latticeImage_quotient U B
  have := h.2.2.2.2.1
  have := h.2.2.2.2.2
  have : Module.Finite R Q := Module.Finite.equiv eQ.symm
  have : Module.Projective R Q := Module.Projective.of_equiv eQ.symm
  have hkill (q : Q) : (PowerSeries.X : S)^(2*n) • q = 0 := by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨x, hx, hxy⟩ := (Submodule.mem_map.mp ((shiftLattice_eq_map _ _).le y.property))
    apply h.1
    rw [shiftLattice_eq_map]
    refine Submodule.mem_map.mpr ⟨x, hx, ?_⟩
    rw [Submodule.subtype_apply, Submodule.coe_smul_of_tower, ← shiftLattice_nat_apply, ← hxy,
      laurentShift_add]
    congr 2
    omega
  obtain ⟨e⟩ := series_kernel_stabilize K.mkQ K.mkQ_surjective (2*n) hkill
  rw [Submodule.ker_mkQ] at e
  let eU := Submodule.submoduleOfEquivOfLe h.2.1
  let e' := (eU.symm.prodCongr (LinearEquiv.refl S (S ⊗[R] Q))).trans e
  have : Module.Projective S (U × (S ⊗[R] Q)) := Module.Projective.of_equiv e'.symm
  have : Module.Finite S (U × (S ⊗[R] Q)) := Module.Finite.equiv e'.symm
  let fst := LinearMap.fst S U (S ⊗[R] Q)
  have hfin : Module.Finite S U := Module.Finite.of_surjective fst (fun x => ⟨(x, 0), rfl⟩)
  have hproj : Module.Projective S U :=
    Module.Projective.of_split (LinearMap.inl S U (S ⊗[R] Q)) fst (LinearMap.fst_comp_inl ..)
  refine ⟨hfin, hproj, ?_⟩
  have he := Module.rankAtStalk_eq_of_equiv e'
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_prod] at he
  rw [← Module.rankAtStalk_eq_of_equiv eB] at he
  funext p
  exact Nat.add_right_cancel (congrFun he p)

private theorem standard_lattice_range :
    (LinearMap.piMap (fun _ : Fin r =>
      Algebra.linearMap (PowerSeries R) (LaurentSeries R))).range =
        seriesLattice (1 : Mat (LaurentSeries R) r) := by
  classical
  let S := PowerSeries R
  let f := LinearMap.piMap (fun _ : Fin r => Algebra.linearMap S (LaurentSeries R))
  have hcol (i : Fin r) : f (Pi.basisFun S (Fin r) i) = fun j => (1 : Mat (LaurentSeries R) r) j i := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [f, LinearMap.coe_piMap, Pi.map_apply, Pi.basisFun_apply, Pi.single_eq_same,
        Algebra.linearMap_apply, map_one, Matrix.one_apply_eq]
    · simp only [f, LinearMap.coe_piMap, Pi.map_apply, Pi.basisFun_apply, Pi.single_eq_of_ne h,
        map_zero, Matrix.one_apply_ne h]
  rw [seriesLattice, ← Submodule.map_top, ← (Pi.basisFun S (Fin r)).span_eq, Submodule.map_span]
  congr 1
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hcol)

private theorem standard_lattice_equiv :
    Nonempty ((Fin r → PowerSeries R) ≃ₗ[PowerSeries R] seriesLattice (1 : Mat (LaurentSeries R) r)) := by
  classical
  let S := PowerSeries R
  let f := LinearMap.piMap (fun _ : Fin r => Algebra.linearMap S (LaurentSeries R))
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact HahnSeries.ofPowerSeries_injective (congrFun h i)
  exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ standard_lattice_range)⟩

private theorem shiftLattice_mono_exp {a b : ℤ} (hab : a ≤ b) (L : Lat R r) :
    shiftLattice b L ≤ shiftLattice a L := by
  rw [shiftLattice_eq_map, shiftLattice_eq_map]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(PowerSeries.X : PowerSeries R)^(b-a).toNat • x, L.smul_mem _ hx, ?_⟩
  rw [← shiftLattice_nat_apply, laurentShift_add, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  rw [add_sub_cancel]

private theorem shiftLattice_zero (L : Lat R r) : shiftLattice 0 L = L := by
  rw [shiftLattice_eq_map, show laurentShift (R := R) (r := r) 0 = LinearMap.id from
    LinearMap.ext laurentShift_zero, Submodule.map_id]

open scoped Pointwise in
private theorem shiftLattice_interval {a b : ℤ} (hab : a ≤ b) (L : Lat R r) :
    Nonempty (latticeImage (shiftLattice a L) (shiftLattice b L) ≃ₗ[R]
      ((PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)^(b-a).toNat}) ⊗[PowerSeries R] L)) := by
  let S := PowerSeries R
  let I : Ideal S := Ideal.span {(PowerSeries.X : S)^(b-a).toNat}
  let B := shiftLattice a L
  let W := shiftLattice b L
  obtain ⟨eq⟩ := latticeImage_quotient W B
  have hshift (x : Fin r → LaurentSeries R) :
      (PowerSeries.X : S)^(b-a).toNat • laurentShift a x = laurentShift b x := by
    rw [← shiftLattice_nat_apply, laurentShift_add, Int.toNat_of_nonneg (sub_nonneg.mpr hab),
      sub_add_cancel]
  have hmem (y : B) : y ∈ W.submoduleOf B ↔ y ∈ I • (⊤ : Submodule S B) := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp ((shiftLattice_eq_map b L).le hy)
      refine ⟨⟨laurentShift a x, (shiftLattice_eq_map a L).ge (Submodule.mem_map_of_mem hx)⟩,
        Submodule.mem_top, Subtype.ext ?_⟩
      exact (hshift x).trans he
    · rintro ⟨z, _, hz⟩
      obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp ((shiftLattice_eq_map a L).le z.property)
      have hz' := congrArg Subtype.val hz
      rw [Submodule.coe_smul_of_tower, ← he, hshift] at hz'
      exact (shiftLattice_eq_map b L).ge (Submodule.mem_map.mpr ⟨x, hx, hz'⟩)
  obtain ⟨e⟩ := shiftLattice_equiv a L
  have hK : W.submoduleOf B = I • (⊤ : Submodule S B) := Submodule.ext hmem
  exact ⟨eq.symm.trans <| ((Submodule.quotEquivOfEq _ _ hK).trans
    ((TensorProduct.quotTensorEquivQuotSMul B I).symm.trans
      (TensorProduct.congr (LinearEquiv.refl S (S ⧸ I)) e.symm))).restrictScalars R⟩

private theorem seriesTruncEquiv (n : ℕ) :
    Nonempty ((PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)^n}) ≃ₗ[R] (Fin n → R)) := by
  let S := PowerSeries R
  let I : Ideal S := Ideal.span {(PowerSeries.X : S)^n}
  let coeffs : S →ₗ[R] (Fin n → R) := LinearMap.pi fun i => PowerSeries.coeff i.val
  have hker : coeffs.ker = I.restrictScalars R := by
    ext f
    rw [LinearMap.mem_ker, funext_iff]
    have hf : f ∈ I.restrictScalars R ↔ (PowerSeries.X : S)^n ∣ f := Ideal.mem_span_singleton
    rw [hf, PowerSeries.X_pow_dvd_iff]
    simp only [coeffs, LinearMap.pi_apply, Pi.zero_apply]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  have hs : Function.Surjective coeffs := by
    classical
    intro x
    refine ⟨PowerSeries.mk (fun i => if hi : i < n then x ⟨i, hi⟩ else 0), ?_⟩
    funext i
    exact (PowerSeries.coeff_mk i.val (fun j => if hj : j < n then x ⟨j, hj⟩ else 0)).trans
      (dite_eq_left i.isLt)
  exact ⟨(LinearEquiv.refl R _ : (S ⧸ I) ≃ₗ[R] (S ⧸ I.restrictScalars R)).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective coeffs hs))⟩

private theorem shifted_window_properties (L : Lat R r) {a b : ℤ} (hab : a ≤ b)
    [Module.Finite (PowerSeries R) L] [Module.Projective (PowerSeries R) L]
    (hr : ∀ p : PrimeSpectrum (PowerSeries R), Module.rankAtStalk L p = r) :
    let W := latticeImage (shiftLattice a L) (shiftLattice b L)
    Module.Finite R W ∧ Module.Projective R W ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) W p = (b-a).toNat * r := by
  let S := PowerSeries R
  let T := S ⧸ Ideal.span {(PowerSeries.X : S)^(b-a).toNat}
  obtain ⟨e⟩ := shiftLattice_interval hab L
  obtain ⟨et⟩ := seriesTruncEquiv (R := R) (b-a).toNat
  have : Module.Finite R T := Module.Finite.equiv et.symm
  have : Module.Projective R T := Module.Projective.of_equiv et.symm
  have : Module.Finite R (T ⊗[S] L) := Module.Finite.trans T _
  have : Module.Projective R (T ⊗[S] L) := Module.Projective.trans R T _
  refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun p => ?_⟩
  rw [Module.rankAtStalk_eq_of_equiv e, TauCeti.Module.rankAtStalk_eq_mul_of_rankAtStalk_eq
    (A := T) (fun q => (Module.rankAtStalk_baseChange (M := ↥L) q).trans (hr _)),
    Module.rankAtStalk_eq_of_equiv et, Module.rankAtStalk_eq_finrank_of_free]
  have := p.nontrivial
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.mul_comm _ _

private theorem latticeImage_le {A B : Lat R r} (V : Lat R r) (h : A ≤ B) :
    latticeImage A V ≤ latticeImage B V :=
  Submodule.map_mono (Submodule.span_mono h)

private theorem quotient_map_bot {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Submodule R M) : A.map B.mkQ = ⊥ ↔ A ≤ B := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]

private theorem latticeImage_bot_iff (A B : Lat R r) : latticeImage A B = ⊥ ↔ A ≤ B := by
  rw [latticeImage, quotient_map_bot, Submodule.span_coe_eq_restrictScalars,
    Submodule.span_coe_eq_restrictScalars]
  exact Iff.rfl

private theorem latticeImage_split {A B C : Lat R r} (hAB : A ≤ B) (hBC : B ≤ C)
    [Module.Projective R (latticeImage C B)] :
    ∃ J, latticeImage B A ⊓ J = ⊥ ∧ latticeImage B A ⊔ J = latticeImage C A := by
  let P := Submodule.span R (A : Set (Fin r → LaurentSeries R))
  let Q := Submodule.span R (B : Set (Fin r → LaurentSeries R))
  let M := Submodule.span R (C : Set (Fin r → LaurentSeries R))
  have hpq : P ≤ Q := Submodule.span_mono hAB
  let f := Submodule.factor hpq
  have hmap : (M.map P.mkQ).map f = M.map Q.mkQ := by
    rw [← Submodule.map_comp, Submodule.factor_comp_mk]
  let F : latticeImage C A →ₗ[R] latticeImage C B :=
    (LinearEquiv.ofEq _ _ hmap).toLinearMap.comp (f.submoduleMap (M.map P.mkQ))
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
    exact ⟨⟨P.mkQ x, Submodule.mem_map_of_mem hx⟩, Subtype.ext
      ((Submodule.factor_mk hpq x).trans hxy)⟩
  have hker : F.ker = (latticeImage B A).submoduleOf (latticeImage C A) := by
    ext y
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
    have hy : (F y).val = Q.mkQ x :=
      (congrArg f hxy.symm).trans (Submodule.factor_mk hpq x)
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, hy, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, ← hxy]
    exact ⟨fun h => Submodule.mem_map_of_mem h, fun h => by
      obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp h
      have hd : z - x ∈ P := (Submodule.Quotient.eq P).mp he
      exact sub_sub_cancel z x ▸ Q.sub_mem hz (Submodule.span_mono hAB hd)⟩
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let J := s.range.map (latticeImage C A).subtype
  have h₁ : Disjoint F.ker s.range := by
    rw [disjoint_iff_inf_le]
    rintro _ ⟨hx, y, rfl⟩
    have he : F (s y) = y := LinearMap.congr_fun hs y
    have hy : y = 0 := he.symm.trans (LinearMap.mem_ker.mp hx)
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  have h₂ : F.ker ⊔ s.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hmem : x - s (F x) ∈ F.ker := by
      rw [LinearMap.mem_ker, map_sub, show F (s (F x)) = F x from LinearMap.congr_fun hs _, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, hmem, _, LinearMap.mem_range_self s _, sub_add_cancel ..⟩
  have he : F.ker.map (latticeImage C A).subtype = latticeImage B A := by
    rw [hker, Submodule.map_subtype_submoduleOf, inf_eq_left.mpr (latticeImage_le _ hBC)]
  exact ⟨J, by rw [← he, ← Submodule.map_inf _ Subtype.val_injective, h₁.eq_bot,
      Submodule.map_bot], by rw [← he, ← Submodule.map_sup, h₂, Submodule.map_subtype_top]⟩

private theorem split_image_equiv {M : Type*} [AddCommGroup M] [Module R M]
    {A B C : Submodule R M} (h₁ : A ⊓ B = ⊥) (h₂ : A ⊔ B = C) :
    Nonempty ((A × B) ≃ₗ[R] C) := by
  let f := A.subtype.coprod B.subtype
  have hr : f.range = C := (Submodule.sup_eq_range A B).symm.trans h₂
  refine ⟨(LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp ?_)).trans (LinearEquiv.ofEq _ _ hr)⟩
  rw [LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype, Submodule.ker_subtype,
    Submodule.prod_bot]
  simpa only [Submodule.range_subtype] using disjoint_iff_inf_le.mpr h₁.le

private theorem split_image_rank_zero {M : Type*} [AddCommGroup M] [Module R M]
    {A B C : Submodule R M} [Module.Finite R C] [Module.Projective R C]
    (h₁ : A ⊓ B = ⊥) (h₂ : A ⊔ B = C)
    (hA : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = 0) : A = ⊥ := by
  obtain ⟨e⟩ := split_image_equiv h₁ h₂
  have : Module.Finite R (A × B) := Module.Finite.equiv e.symm
  have : Module.Projective R (A × B) := Module.Projective.of_equiv e.symm
  have : Module.Finite R A := Module.Finite.of_surjective (LinearMap.fst R A B)
    (fun x => ⟨(x, 0), rfl⟩)
  have : Module.Projective R A :=
    Module.Projective.of_split (LinearMap.inl ..) (LinearMap.fst R A B) (LinearMap.fst_comp_inl ..)
  have : Subsingleton A := Module.rankAtStalk_eq_zero_iff_subsingleton.mp (funext hA)
  exact (Submodule.eq_bot_iff A).mpr fun _ hx => congrArg Subtype.val (Subsingleton.elim ⟨_, hx⟩ 0)

private theorem split_image_eq_of_rank {M : Type*} [AddCommGroup M] [Module R M]
    {A B C W : Submodule R M} [Module.Finite R C] [Module.Projective R C]
    [Module.Finite R A] [Module.Projective R A] (hAC : A ≤ C) (hCW : C ≤ W)
    (h₁ : A ⊓ B = ⊥) (h₂ : A ⊔ B = W) (h : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) A p = Module.rankAtStalk (R := R) C p) : A = C := by
  have hd : (B ⊓ C) ⊓ A = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← h₁]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
  have hs : (B ⊓ C) ⊔ A = C := by
    apply le_antisymm (sup_le inf_le_right hAC)
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h₂.ge (hCW hx))
    exact Submodule.mem_sup.mpr
      ⟨b, ⟨hb, (C.add_mem_iff_right (hAC ha)).mp hx⟩, a, ha, add_comm b a⟩
  obtain ⟨e⟩ := split_image_equiv hd hs
  have : Module.Finite R (↥(B ⊓ C) × A) := Module.Finite.equiv e.symm
  have : Module.Finite R (B ⊓ C : Submodule R M) :=
    Module.Finite.of_surjective (LinearMap.fst R (B ⊓ C : Submodule R M) A)
      (fun x => ⟨(x, 0), rfl⟩)
  have : Module.Projective R (↥(B ⊓ C) × A) := Module.Projective.of_equiv e.symm
  have : Module.Projective R (B ⊓ C : Submodule R M) :=
    Module.Projective.of_split (LinearMap.inl ..) (LinearMap.fst R (B ⊓ C : Submodule R M) A)
      (LinearMap.fst_comp_inl ..)
  have he := Module.rankAtStalk_eq_of_equiv e
  rw [Module.rankAtStalk_prod] at he
  have hz := split_image_rank_zero hd hs fun p => by
    have hp := congrFun he p
    rw [Pi.add_apply, h p] at hp
    omega
  simpa only [hz, bot_sup_eq] using hs

private theorem smithRank_zero_type (r b k : ℕ) :
    smithRank (0 : Fin r → ℤ) b k = (b - k) * r := by
  simp only [smithRank, Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Int.toNat_sub]
  exact Nat.mul_comm _ _

-- The image at b vanishes, so V ≤ L. At zero the split inclusion of
-- V modulo the lower bound has full rank in L modulo that bound.
private theorem smith_zero_eq {L V : Lat R r} {b : ℕ}
    [Module.Finite (PowerSeries R) L] [Module.Projective (PowerSeries R) L]
    (hr : ∀ p : PrimeSpectrum (PowerSeries R), Module.rankAtStalk L p = r)
    (h : smithStratum 0 b L V) : V = L := by
  let A := shiftLattice (b : ℤ) L
  let C := shiftLattice (-(b : ℤ)) L
  have hLC : L ≤ C := by
    simpa only [shiftLattice_zero] using shiftLattice_mono_exp (neg_nonpos.mpr (Int.natCast_nonneg b)) L
  have hWin (a d : ℤ) (h : a ≤ d) := shifted_window_properties L h hr
  have hW := hWin (-(b : ℤ)) b (by omega)
  have hLeft := hWin 0 b (by omega)
  rw [shiftLattice_zero] at hLeft
  have hRank := smithRank_zero_type r b
  obtain ⟨⟨J, hd, hs⟩, hz⟩ := h.2 b (by omega)
  have := hW.1
  have := hW.2.1
  have hz' : latticeImage (shiftLattice (b : ℤ) V) A = ⊥ :=
    split_image_rank_zero hd hs (fun p => by rw [hz p, hRank, Nat.sub_self, zero_mul])
  have hVL : V ≤ L := by
    have hi := (latticeImage_bot_iff ..).mp hz'
    intro v hv
    have hm : laurentShift b v ∈ shiftLattice (b : ℤ) V :=
      (shiftLattice_eq_map _ _).ge (Submodule.mem_map_of_mem hv)
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp ((shiftLattice_eq_map _ _).le (hi hm))
    have he' := congrArg (laurentShift (-(b : ℤ))) he
    simp only [laurentShift_add, neg_add_cancel, laurentShift_zero] at he'
    exact he' ▸ hx
  obtain ⟨⟨J₀, hd₀, hs₀⟩, hr₀⟩ := h.2 0 (Nat.zero_le _)
  rw [Nat.cast_zero, shiftLattice_zero] at hd₀ hs₀ hr₀
  have := hLeft.1
  have := hLeft.2.1
  have := h.1.2.2.1
  have := h.1.2.2.2.1
  have hEq : latticeImage V A = latticeImage L A :=
    split_image_eq_of_rank (latticeImage_le _ hVL) (latticeImage_le _ hLC) hd₀ hs₀
      (fun p => by rw [hr₀ p, hRank, Nat.sub_zero, hLeft.2.2 p, sub_zero, Int.toNat_natCast])
  refine le_antisymm hVL fun x hx => ?_
  let Q := Submodule.span R (A : Set (Fin r → LaurentSeries R))
  have hm : Q.mkQ x ∈ latticeImage L A :=
    Submodule.mem_map_of_mem (Submodule.subset_span hx)
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hEq.ge hm)
  rw [Submodule.span_coe_eq_restrictScalars] at hy
  have hxy : x - y ∈ Q := (Submodule.Quotient.eq Q).mp he.symm
  have ha : x - y ∈ A := by
    rwa [show Q = A.restrictScalars R from Submodule.span_coe_eq_restrictScalars A] at hxy
  exact sub_add_cancel x y ▸ V.add_mem (h.1.1 ha) hy

end

section Chains
attribute [local instance] instStrataLaurentScalarTower

variable {m r : ℕ} {R : Type u} [CommRing R]

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. A framed origin and successive
lattices with bounds on both maps. Origin and targets are in common coordinates. -/
@[expose] def boundedChain (N : Fin m → ℕ) (U : Fin (m+1) → Lat R r) : Prop :=
  U 0 = seriesLattice 1 ∧ ∀ j : Fin m, latticeBound (N j) (U j.castSucc) (U j.succ)

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. The inverse comparison places
the new lattice in the previous punctured module, reversing and negating the type. -/
@[expose] def exactChain (μ : Fin m → Fin r → ℤ) (N : Fin m → ℕ)
    (U : Fin (m+1) → Lat R r) : Prop :=
  U 0 = seriesLattice 1 ∧ ∀ j : Fin m,
    smithStratum (fun i => -μ j i.rev) (N j) (U j.castSucc) (U j.succ)

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. Finite projective lattices
of constant rank r can be used at the next step, also in families. -/
theorem chain_lattice_projective (N : Fin m → ℕ) (U : Fin (m+1) → Lat R r)
    (hU : boundedChain N U) (j : Fin (m+1)) :
    Module.Finite (PowerSeries R) (U j) ∧ Module.Projective (PowerSeries R) (U j) ∧
    ∀ p : PrimeSpectrum (PowerSeries R), Module.rankAtStalk (U j) p = r := by
  induction j using Fin.induction with
  | zero =>
    rw [hU.1]
    obtain ⟨e⟩ := standard_lattice_equiv (R := R) (r := r)
    refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun p => ?_⟩
    have : Nontrivial (PowerSeries R) := p.nontrivial
    rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq_finrank_of_free,
      Module.finrank_pi_fintype]
    simp only [Pi.natCast_apply, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  | succ j ih =>
    have := ih.1
    have := ih.2.1
    obtain ⟨hfin, hproj, hr⟩ := bounded_lattice_step (N j) (hU.2 j)
    exact ⟨hfin, hproj, fun p => (congrFun hr p).trans (ih.2.2 p)⟩

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. The product of the finite
windows as a block diagonal summand of one finite free module. -/
@[expose] def chainWindow (N : Fin m → ℕ) (U : Fin (m+1) → Lat R r) :
    Submodule R (Fin m × Fin (2 * ∑ j, N j) × Fin r → R) :=
  Submodule.span R {x | ∀ j : Fin m,
    (fun p => x (j,p)) ∈ smithWindow (∑ i, N i) (U j.succ)}

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. Projectivity via a closed
immersion in a finite union of Grassmannians. All ranks within the bounds occur. -/
theorem boundedChain_projective (E : Type u) [Field E] (r : ℕ) (N : Fin m → ℕ) :
    ∃ (G : SummandModel E (Fin m × Fin (2 * ∑ j, N j) × Fin r))
      (Y : FiniteModel E (fun R _ _ => {U : Fin (m+1) → Lat R r // boundedChain N U}))
      (i : Y.X ⟶ G.X), i ≫ G.π = Y.π ∧ IsClosedImmersion i ∧
      ∀ (R : Type u) [CommRing R] [Algebra E R] x,
        ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = chainWindow N x.val := by sorry

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. Relative rank conditions give
a locally closed iterated family. The dimensions add, including the empty chain. -/
theorem exactChain_geometry (E : Type u) [Field E] (μ : Fin m → Fin r → ℤ)
    (N : Fin m → ℕ) (h : ∀ j, Antitone (μ j)) (hb : ∀ j i, (μ j i).natAbs ≤ N j) :
    ∃ (G : SummandModel E (Fin m × Fin (2 * ∑ j, N j) × Fin r))
      (Y : FiniteModel E (fun R _ _ => {U : Fin (m+1) → Lat R r // exactChain μ N U}))
      (i : Y.X ⟶ G.X), i ≫ G.π = Y.π ∧ IsImmersion i ∧
      topologicalKrullDim Y.X = ↑(∑ j, smithDimension (μ j) : ℕ) ∧
      ∀ (R : Type u) [CommRing R] [Algebra E R] x,
        ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = chainWindow N x.val := by sorry

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. Type zero forces the
transported lattice to be exactly the previous lattice. -/
theorem chain_zero_step (N : Fin m → ℕ) (U : Fin (m+1) → Lat R r)
    (hU : boundedChain N U) (V : Lat R r) (b : ℕ) :
    smithStratum 0 b (U (Fin.last m)) V ↔ V = U (Fin.last m) := by
  let L := U (Fin.last m)
  obtain ⟨hfin, hproj, hr⟩ := chain_lattice_projective N U hU (Fin.last m)
  let A := shiftLattice (b : ℤ) L
  let C := shiftLattice (-(b : ℤ)) L
  have hAL : A ≤ L := by
    simpa only [shiftLattice_zero] using shiftLattice_mono_exp (Int.natCast_nonneg b) L
  have hLC : L ≤ C := by
    simpa only [shiftLattice_zero] using shiftLattice_mono_exp (neg_nonpos.mpr (Int.natCast_nonneg b)) L
  have hWin (a d : ℤ) (h : a ≤ d) := shifted_window_properties L h hr
  have hLeft := hWin 0 b (by omega)
  have hRight := hWin (-(b : ℤ)) 0 (by omega)
  rw [shiftLattice_zero] at hLeft hRight
  have hRank := smithRank_zero_type r b
  constructor
  · exact smith_zero_eq hr
  · rintro rfl
    refine ⟨⟨hAL, hLC, hLeft.1, hLeft.2.1, hRight.1, hRight.2.1⟩, fun k _ => ?_⟩
    have hsplit (k : ℕ) (hk : k ≤ b) :
        (∃ J, latticeImage (shiftLattice (k : ℤ) L) A ⊓ J = ⊥ ∧
          latticeImage (shiftLattice (k : ℤ) L) A ⊔ J = latticeImage C A) ∧
        ∀ p : PrimeSpectrum R,
          Module.rankAtStalk (R := R) (latticeImage (shiftLattice (k : ℤ) L) A) p =
            smithRank (0 : Fin r → ℤ) b k := by
      have hp := hWin (-(b : ℤ)) k (by omega)
      have := hp.2.1
      refine ⟨latticeImage_split (shiftLattice_mono_exp (by exact_mod_cast hk) L)
        (shiftLattice_mono_exp (by omega) L), fun p => ?_⟩
      rw [(hWin k b (by exact_mod_cast hk)).2.2 p, hRank, Int.toNat_sub]
    by_cases hk : k ≤ b
    · exact hsplit k hk
    · have hz : latticeImage (shiftLattice (k : ℤ) L) A = ⊥ :=
        (latticeImage_bot_iff ..).mpr (shiftLattice_mono_exp (by omega) L)
      rw [hz]
      exact ⟨⟨latticeImage C A, bot_inf_eq _, bot_sup_eq _⟩, fun p => by
        rw [hRank, Nat.sub_eq_zero_of_le (by omega), zero_mul]
        exact congrFun Module.rankAtStalk_eq_zero_of_subsingleton p⟩

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. The unique integral tail
in transported coordinates is the constant sequence. -/
theorem chain_integral_tail (N : Fin m → ℕ) (U : Fin (m+1) → Lat R r)
    (hU : boundedChain N U) (B : ℕ → ℕ) :
    ∃! V : ℕ → Lat R r, V 0 = U (Fin.last m) ∧
      ∀ j, smithStratum 0 (B j) (V j) (V (j+1)) := by
  let L := U (Fin.last m)
  refine ⟨fun _ => L, ⟨rfl, fun j => (chain_zero_step N U hU L (B j)).mpr rfl⟩, ?_⟩
  rintro V ⟨hzero, hstep⟩
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
    have hj := hstep j
    rw [ih] at hj
    exact (chain_zero_step N U hU (V (j+1)) (B j)).mp hj

section

private def diagonalParam (a : Fin r → ℤ) :
    (Fin r → PowerSeries R) →ₗ[PowerSeries R] (Fin r → LaurentSeries R) :=
  LinearMap.piMap fun i => (HahnSeries.single (a i) 1 : LaurentSeries R) •
    Algebra.linearMap (PowerSeries R) (LaurentSeries R)

private theorem diagonalParam_apply (a : Fin r → ℤ) (x : Fin r → PowerSeries R) (i : Fin r) :
    diagonalParam a x i = HahnSeries.single (a i) 1 * HahnSeries.ofPowerSeries ℤ R (x i) := rfl

private def diagonalLattice (a : Fin r → ℤ) : Lat R r :=
  (diagonalParam a).range

private theorem diagonalLattice_zero :
    diagonalLattice (R := R) (0 : Fin r → ℤ) = seriesLattice 1 := by
  have he : diagonalParam (R := R) (0 : Fin r → ℤ) =
      LinearMap.piMap (fun _ : Fin r => Algebra.linearMap (PowerSeries R) (LaurentSeries R)) := by
    apply LinearMap.ext
    intro x
    funext i
    rw [diagonalParam_apply, Pi.zero_apply, HahnSeries.single_zero_one, one_mul]
    rfl
  rw [diagonalLattice, he]
  exact standard_lattice_range

private theorem diagonalLattice_shift (k : ℤ) (a : Fin r → ℤ) :
    shiftLattice k (diagonalLattice (R := R) a) = diagonalLattice (fun i => k + a i) := by
  rw [shiftLattice_eq_map, diagonalLattice, ← LinearMap.range_comp, diagonalLattice]
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.comp_apply, laurentShift_apply, Pi.smul_apply, smul_eq_mul,
    diagonalParam_apply, ← mul_assoc, HahnSeries.single_mul_single, mul_one, diagonalParam_apply]

private theorem single_mul_shift (a b : ℤ) (h : a ≤ b) (y : PowerSeries R) :
    HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ (b-a).toNat * y) =
    HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ R y := by
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel, mul_one]

private theorem single_shift_dvd (a b : ℤ) (x : PowerSeries R) :
    (∃ y : PowerSeries R, HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ R y =
      HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ R x) ↔
      PowerSeries.X ^ (b-a).toNat ∣ x := by
  rcases le_total a b with h | h
  · constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
      rw [← single_mul_shift a b h] at hy
      have he := congrArg (fun z => (HahnSeries.single (-a) 1 : LaurentSeries R) * z) hy.symm
      simpa only [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one, one_mul] using he
    · rintro ⟨y, rfl⟩
      exact ⟨y, (single_mul_shift a b h y).symm⟩
  · rw [Int.toNat_of_nonpos (sub_nonpos.mpr h), pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => ⟨_, single_mul_shift b a h x⟩⟩

private theorem diagonalParam_mem (a b : Fin r → ℤ) (x : Fin r → PowerSeries R) :
    diagonalParam a x ∈ diagonalLattice b ↔
      ∀ i, PowerSeries.X ^ (b i - a i).toNat ∣ x i := by
  constructor
  · rintro ⟨y, hy⟩ i
    exact (single_shift_dvd _ _ _).mp ⟨y i, congrFun hy i⟩
  · intro h
    choose y hy using fun i => (single_shift_dvd (a i) (b i) (x i)).mpr (h i)
    exact ⟨y, funext hy⟩

private theorem diagonalLattice_le {a b : Fin r → ℤ} (h : ∀ i, a i ≤ b i) :
    diagonalLattice (R := R) b ≤ diagonalLattice a := by
  rintro _ ⟨x, rfl⟩
  apply (diagonalParam_mem b a x).mpr
  intro i
  rw [Int.toNat_of_nonpos (sub_nonpos.mpr (h i)), pow_zero]
  exact one_dvd _

-- The kernel of the map to the relative quotient is the kernel of truncation
-- at the coordinatewise differences, even when those differences change sign.
private theorem diagonalImage_equiv (a b : Fin r → ℤ) :
    Nonempty (latticeImage (diagonalLattice (R := R) a) (diagonalLattice b) ≃ₗ[R]
      (∀ i : Fin r, Fin (b i - a i).toNat → R)) := by
  let n (i : Fin r) := (b i - a i).toNat
  let W := Submodule.span R (diagonalLattice (R := R) b : Set (Fin r → LaurentSeries R))
  let f := W.mkQ.comp ((diagonalParam a).restrictScalars R)
  let t : (Fin r → PowerSeries R) →ₗ[R] (∀ i, Fin (n i) → R) :=
    LinearMap.piMap fun i => LinearMap.pi fun j : Fin (n i) => PowerSeries.coeff j.val
  have ht : Function.Surjective t := by
    intro x
    refine ⟨fun i => PowerSeries.mk (fun j => if hj : j < n i then x i ⟨j, hj⟩ else 0), ?_⟩
    funext i j
    exact (PowerSeries.coeff_mk j.val (fun k => if hk : k < n i then x i ⟨k, hk⟩ else 0)).trans
      (dite_eq_left j.isLt)
  have hker : f.ker = t.ker := by
    ext x
    have hW (z : Fin r → LaurentSeries R) : z ∈ W ↔ z ∈ diagonalLattice b := by
      rw [show W = (diagonalLattice (R := R) b).restrictScalars R from
        Submodule.span_coe_eq_restrictScalars _]
      exact Iff.rfl
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.restrictScalars_apply,
      hW,
      diagonalParam_mem, LinearMap.mem_ker]
    simp only [PowerSeries.X_pow_dvd_iff]
    exact ⟨fun h => funext fun i => funext fun j => h i j j.isLt,
      fun h i j hj => congrFun (congrFun h i) ⟨j, hj⟩⟩
  have hr : f.range = latticeImage (diagonalLattice a) (diagonalLattice b) := by
    simp only [f, LinearMap.range_comp, LinearMap.range_restrictScalars, latticeImage,
      Submodule.span_coe_eq_restrictScalars (diagonalLattice (R := R) a)]
    rfl
  exact ⟨(LinearEquiv.ofEq _ _ hr.symm).trans (f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (t.quotKerEquivOfSurjective ht)))⟩

private theorem diagonal_stratum (E : Type u) [Field E] (a ν : Fin r → ℤ)
    (n : ℕ) (hb : ∀ i, (ν i).natAbs ≤ n) :
    smithStratum ν n (diagonalLattice (R := E) a) (diagonalLattice (a + ν)) := by
  let lo := fun i => (n : ℤ) + a i
  let hi := fun i => -(n : ℤ) + a i
  have hU : latticeBound n (diagonalLattice (R := E) a) (diagonalLattice (a + ν)) := by
    dsimp only [latticeBound]
    rw [diagonalLattice_shift, diagonalLattice_shift]
    obtain ⟨e₁⟩ := diagonalImage_equiv (R := E) (a + ν) lo
    obtain ⟨e₂⟩ := diagonalImage_equiv (R := E) hi (a + ν)
    refine ⟨diagonalLattice_le ?_, diagonalLattice_le ?_, Module.Finite.equiv e₁.symm,
      inferInstance, Module.Finite.equiv e₂.symm, inferInstance⟩
    · intro i
      rw [Pi.add_apply]
      have := hb i
      omega
    · intro i
      rw [Pi.add_apply]
      have := hb i
      omega
  refine ⟨hU, fun k _ => ?_⟩
  let V := diagonalLattice (R := E) (a + ν)
  have hV : shiftLattice (k : ℤ) V ≤ V := by
    simpa only [shiftLattice_zero] using shiftLattice_mono_exp (Int.natCast_nonneg k) V
  obtain ⟨J, hd, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (latticeImage_le (shiftLattice (n : ℤ) (diagonalLattice a)) (hV.trans hU.2.1))
  refine ⟨⟨J, hd.eq_bot, hs⟩, fun p => ?_⟩
  rw [diagonalLattice_shift, diagonalLattice_shift]
  obtain ⟨e⟩ := diagonalImage_equiv (R := E) (fun i => (k : ℤ) + (a + ν) i) lo
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_pi_fintype, Pi.natCast_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_pi, Fintype.card_fin, Pi.add_apply]
  dsimp only [lo]
  omega

end

/-- Paper: Complete Proposition IV.2.4.2.1, p. 419. The diagonal chain realizes
every prescribed sequence of decreasing types over a field. -/
theorem exactChain_nonempty (E : Type u) [Field E] (μ : Fin m → Fin r → ℤ)
    (N : Fin m → ℕ) (h : ∀ j, Antitone (μ j)) (hb : ∀ j i, (μ j i).natAbs ≤ N j) :
    ∃ U : Fin (m+1) → Lat E r, boundedChain N U ∧ exactChain μ N U := by
  -- Only the bounds are needed to realize the exponents in diagonal coordinates.
  let ν (j : Fin m) (i : Fin r) := -μ j i.rev
  let a : Fin (m+1) → Fin r → ℤ :=
    Fin.induction 0 (fun j aPrev => aPrev + ν j)
  have h₀ : diagonalLattice (R := E) (a 0) = seriesLattice 1 := by
    simpa only [a, Fin.induction_zero] using diagonalLattice_zero
  have hs (j : Fin m) : smithStratum (ν j) (N j) (diagonalLattice (R := E) (a j.castSucc))
      (diagonalLattice (R := E) (a j.succ)) := by
    have hn (i : Fin r) : (ν j i).natAbs ≤ N j := by
      simpa only [ν, Int.natAbs_neg] using hb j i.rev
    rw [show a j.succ = a j.castSucc + ν j from Fin.induction_succ _ _ j]
    exact diagonal_stratum E (a j.castSucc) (ν j) (N j) hn
  exact ⟨fun j => diagonalLattice (a j), ⟨h₀, fun j => (hs j).1⟩, ⟨h₀, hs⟩⟩
end Chains

section Global
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (R : Type u) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)

/-- Paper: Complete (IV.2.4.2.1), p. 419. Vertex j is indexed by level j,
including level zero. Edge j goes from vertex j to vertex j+1. -/
@[expose] def vertexBundles (x : PunctureIndex F H) :=
  Vect.{u,u} (DivisionDisc G x.v x.w R x.level) r

instance instGroupoidStrataVertex (x : PunctureIndex F H) : Groupoid (vertexBundles G R r x) :=
  inferInstanceAs (Groupoid (Vect.{u,u} (DivisionDisc G x.v x.w R x.level) r))

/-- Paper: Complete (IV.2.4.2.1), p. 419. Restriction of one global module
to every vertex over its own coefficient ring. -/
@[expose] def restrictVertices : Vect.{u,u} (GlobalDisc F H R) r ⥤
    PiGroupoid (vertexBundles G R r) where
  obj M := ⟨fun x => (Vect.pullback (globalToDivisionDisc G x.v x.w R x.level) r).obj M⟩
  map e := ⟨fun x => (Vect.pullback (globalToDivisionDisc G x.v x.w R x.level) r).map e⟩
  map_id M := by
    apply PiGroupoid.Hom.ext
    exact fun x => (Vect.pullback (globalToDivisionDisc G x.v x.w R x.level) r).map_id M
  map_comp e d := by
    apply PiGroupoid.Hom.ext
    exact fun x => (Vect.pullback (globalToDivisionDisc G x.v x.w R x.level) r).map_comp e d

/-- Paper: Complete (IV.2.4.2.1), p. 419. Both ends live over the target
disc after pullback. False indexes the source and true the target. -/
@[expose] def edgeBundles (x : PunctureIndex F H × Bool) :=
  Vect.{u,u} (DivisionDisc G x.1.v x.1.w R (x.1.level+1)) r

instance instGroupoidStrataEdge (x : PunctureIndex F H × Bool) : Groupoid (edgeBundles G R r x) :=
  inferInstanceAs (Groupoid (Vect.{u,u} (DivisionDisc G x.1.v x.1.w R (x.1.level+1)) r))

/-- Paper: Complete (IV.2.4.2.1), p. 419. Form the source and target of each
edge from a single collection of unframed lattices. -/
@[expose] def vertexEnds :
    PiGroupoid (vertexBundles G R r) ⥤ PiGroupoid (edgeBundles G R r) where
  obj M := ⟨fun
    | (x, false) => (Vect.pullback (divisionDiscFrob G R
        (canonicalLocalGround g x.liesOver) x.level) r).obj (M.eval x)
    | (x, true) => M.eval {x with level := x.level+1}⟩
  map e := ⟨fun
    | (x, false) => (Vect.pullback (divisionDiscFrob G R
        (canonicalLocalGround g x.liesOver) x.level) r).map (e.eval x)
    | (x, true) => e.eval {x with level := x.level+1}⟩
  map_id M := by
    apply PiGroupoid.Hom.ext
    rintro ⟨x, _ | _⟩
    · exact (Vect.pullback (divisionDiscFrob G R
        (canonicalLocalGround g x.liesOver) x.level) r).map_id (M.eval x)
    · rfl
  map_comp e d := by
    apply PiGroupoid.Hom.ext
    rintro ⟨x, _ | _⟩
    · exact (Vect.pullback (divisionDiscFrob G R
        (canonicalLocalGround g x.liesOver) x.level) r).map_comp (e.eval x) (d.eval x)
    · rfl

/-- Paper: Complete (IV.2.4.2.1), p. 419. Forget the punctured comparisons
after imposing the given local conditions. -/
@[expose] def comparisonEnds (Z : ∀ x : PunctureIndex F H, LocalCondition G x r) :
    PiGroupoid (fun x => FullSubgroupoid ((Z x).mem R)) ⥤
      PiGroupoid (edgeBundles G R r) where
  obj M := ⟨fun
    | (x, false) => (M.eval x).val.srcLat
    | (x, true) => (M.eval x).val.tgtLat⟩
  map e := ⟨fun
    | (x, false) => LocalLatticeGroupoid.Hom.homSrc (e.eval x)
    | (x, true) => LocalLatticeGroupoid.Hom.homTgt (e.eval x)⟩
  map_id _ := by apply PiGroupoid.Hom.ext; rintro ⟨_, _ | _⟩ <;> rfl
  map_comp _ _ := by apply PiGroupoid.Hom.ext; rintro ⟨_, _ | _⟩ <;> rfl

/-- Paper: Complete (IV.2.4.2.1), p. 419. The domain is M_loc, obtained by
identifying the two ends of every local comparison with the indicated vertices.
The projection remembers the vertices alone. -/
@[expose] def localVertices (Z : ∀ x : PunctureIndex F H, LocalCondition G x r) :
    TwoFiberProduct (vertexEnds G R r) (comparisonEnds G R r Z) ⥤
      PiGroupoid (vertexBundles G R r) where
  obj M := M.fst
  map e := e.homFst

section

variable (Z : (x : PunctureIndex F H) → LocalCondition G x r)

private def chainRestriction : Shtuka.{u,u,u,u} G R r ⥤
    PiGroupoid (fun x => LocalLattice G x r R) :=
  shtukaToLocalLattice G R r

private def chainInclusion : PiGroupoid (fun x => FullSubgroupoid ((Z x).mem R)) ⥤
    PiGroupoid (fun x => LocalLattice G x r R) :=
  piFullSubgroupoidIncl (fun x => (Z x).mem R)

local notation "ChainSrc" => TwoFiberProduct (chainRestriction G R r) (chainInclusion G R r Z)
local notation "ChainDst" => TwoFiberProduct (restrictVertices G R r) (localVertices G R r Z)

private def chainBundle (X : Shtuka.{u,u,u,u} G R r) : Vect.{u,u} (GlobalDisc F H R) r :=
  ⟨X.carrier, X.rank_eq⟩

-- Normalize the vertex data by using the actual restrictions of the global bundle.
private def chainProductObj (X : ChainSrc) : ChainDst :=
  let M := chainBundle G R r X.fst
  ⟨M, ⟨(restrictVertices G R r).obj M, X.snd, ⟨fun
    | (x, false) => (X.iso.eval x).homSrc
    | (x, true) => (X.iso.eval x).homTgt⟩⟩, 𝟙 _⟩

private def chainProductMap {X Y : ChainSrc} (e : X ⟶ Y) :
    chainProductObj G R r Z X ⟶ chainProductObj G R r Z Y := by
  let f : chainBundle G R r X.fst ⟶ chainBundle G R r Y.fst := e.homFst.toLinearEquiv
  let a := (restrictVertices G R r).map f
  refine ⟨f, ⟨a, e.homSnd, ?_⟩, (Category.comp_id a).trans (Category.id_comp a).symm⟩
  apply PiGroupoid.Hom.ext
  rintro ⟨x, _ | _⟩
  · have h := congrArg (fun f => PiGroupoid.Hom.eval f x) e.comm
    exact congrArg LocalLatticeGroupoid.Hom.homSrc h
  · have h := congrArg (fun f => PiGroupoid.Hom.eval f x) e.comm
    exact congrArg LocalLatticeGroupoid.Hom.homTgt h

private def chainProductFunctor : ChainSrc ⥤ ChainDst where
  obj := chainProductObj G R r Z
  map e := chainProductMap G R r Z e
  map_id X := by
    apply TwoFiberProduct.Hom.ext
    · rfl
    apply TwoFiberProduct.Hom.ext
    · exact (restrictVertices G R r).map_id (chainBundle G R r X.fst)
    · rfl
  map_comp {X Y W} e d := by
    apply TwoFiberProduct.Hom.ext
    · rfl
    apply TwoFiberProduct.Hom.ext
    · exact (restrictVertices G R r).map_comp
        (X := chainBundle G R r X.fst) (Y := chainBundle G R r Y.fst)
        (Z := chainBundle G R r W.fst) e.homFst.toLinearEquiv d.homFst.toLinearEquiv
    · rfl

private theorem chainProduct_faithful : (chainProductFunctor G R r Z).Faithful := by
  constructor
  intro X Y e d h
  apply TwoFiberProduct.Hom.ext
  · exact ShtukaEquiv.ext (congrArg (fun f => TwoFiberProduct.Hom.homFst f) h)
  · exact congrArg (fun f => TwoFiberProduct.Hom.homSnd (TwoFiberProduct.Hom.homSnd f)) h

private theorem chain_src_natural (X Y : Shtuka.{u,u,u,u} G R r)
    (e : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier) (x : PunctureIndex F H) :
  let s := canonicalLocalGround g x.liesOver
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let srcX := frobDivisionToPuncturedEquiv G s R x.level X.carrier
  let srcY := frobDivisionToPuncturedEquiv G s R x.level Y.carrier
  srcY.toLinearMap.comp
        (PullbackModule.map ι (PullbackModule.map (divisionDiscFrob G R s x.level)
          (PullbackModule.map (globalToDivisionDisc G x.v x.w R x.level) e.toLinearMap))) =
      (PullbackModule.map (puncturedDiscFrob G R s x.level)
        (PullbackModule.map (globalToPuncturedDisc G x.v x.w R x.level) e.toLinearMap)).comp
        srcX.toLinearMap := by
  dsimp only
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul a z =>
    induction z using PullbackModule.inductionOn with
    | tmul b m =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PullbackModule.map_tmul, frobDivisionToPuncturedEquiv_tmul]
    | add m n hm hn => rw [PullbackModule.tmul_add, PullbackModule.tmul_add, map_add, map_add, hm, hn]
  | add z w hz hw => rw [PullbackModule.tmul_add, map_add, map_add, hz, hw]

private theorem chain_tgt_natural (X Y : Shtuka.{u,u,u,u} G R r)
    (e : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier) (x : PunctureIndex F H) :
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let tgtX := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier
  let tgtY := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) Y.carrier
  tgtY.toLinearMap.comp
        (PullbackModule.map ι (PullbackModule.map (globalToDivisionDisc G x.v x.w R (x.level + 1)) e.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G x.v x.w R (x.level + 1)) e.toLinearMap).comp
        tgtX.toLinearMap := by
  dsimp only
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.map_tmul, divisionToPuncturedEquiv_tmul]
  | add z w hz hw => rw [PullbackModule.tmul_add, map_add, map_add, hz, hw]

-- Reflect a square on punctured lattices through the two reassociations of base change.
private theorem chainEdge_comm {X Y : Shtuka.{u,u,u,u} G R r}
    (e : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier) (x : PunctureIndex F H)
    (d : ((chainRestriction G R r).obj X).eval x ⟶ ((chainRestriction G R r).obj Y).eval x)
    (hs : d.homSrc = PullbackModule.mapEquiv
      (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
      (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R x.level) e))
    (ht : d.homTgt = PullbackModule.mapEquiv
      (globalToDivisionDisc G x.v x.w R (x.level + 1)) e) :
    (Y.edge x.v x.w x.liesOver x.level).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
          (PullbackModule.map (globalToPuncturedDisc G x.v x.w R x.level) e.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G x.v x.w R (x.level + 1)) e.toLinearMap).comp
        (X.edge x.v x.w x.liesOver x.level).toLinearMap := by
  let s := canonicalLocalGround g x.liesOver
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let srcX := frobDivisionToPuncturedEquiv G s R x.level X.carrier
  let srcY := frobDivisionToPuncturedEquiv G s R x.level Y.carrier
  let tgtX := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier
  let tgtY := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) Y.carrier
  have hsrc := chain_src_natural G R r X Y e x
  have htgt := chain_tgt_natural G R r X Y e x
  have hd := d.comm
  rw [hs, ht] at hd
  have hc : (PullbackModule.mapEquiv ι
        (PullbackModule.mapEquiv (divisionDiscFrob G R s x.level)
          (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R x.level) e))).trans
      ((srcY.trans (Y.edge x.v x.w x.liesOver x.level)).trans tgtY.symm) =
      ((srcX.trans (X.edge x.v x.w x.liesOver x.level)).trans tgtX.symm).trans
        (PullbackModule.mapEquiv ι
          (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R (x.level + 1)) e)) := hd
  apply LinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := srcX.surjective w
  have h₁ := LinearMap.congr_fun hsrc z
  have h₂ := LinearMap.congr_fun htgt (tgtX.symm (X.edge x.v x.w x.liesOver x.level (srcX z)))
  have h₃ := congrArg tgtY (LinearEquiv.congr_fun hc z)
  simp only [tgtX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h₁ h₂
  simp only [LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap (PullbackModule.mapEquiv _ _),
    PullbackModule.mapEquiv_toLinearMap, LinearEquiv.apply_symm_apply] at h₃
  exact (congrArg (Y.edge x.v x.w x.liesOver x.level) h₁.symm).trans (h₃.trans h₂)

private theorem chainProduct_full : (chainProductFunctor G R r Z).Full := by
  constructor
  intro X Y e
  let A := chainProductObj G R r Z X
  let B := chainProductObj G R r Z Y
  let f : chainBundle G R r X.fst ⟶ chainBundle G R r Y.fst := e.homFst
  let a := (restrictVertices G R r).map f
  have ha : a = e.homSnd.homFst :=
    (Category.comp_id a).symm.trans (e.comm.trans (Category.id_comp e.homSnd.homFst))
  have hedge : (vertexEnds G R r).map a ≫ B.snd.iso =
      A.snd.iso ≫ (comparisonEnds G R r Z).map e.homSnd.homSnd := by
    rw [ha]
    exact e.homSnd.comm
  let b := (chainInclusion G R r Z).map (X := X.snd) (Y := Y.snd) e.homSnd.homSnd
  let d := (X.iso ≫ b) ≫ Groupoid.inv Y.iso
  have hd : d ≫ Y.iso = X.iso ≫ b := by
    simp only [d, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  have hs (x : PunctureIndex F H) :
      (d.eval x).homSrc = ((vertexEnds G R r).map a).eval (x, false) := by
    apply (cancel_mono (Y.iso.eval x).homSrc).mp
    have he := congrArg (fun k => PiGroupoid.Hom.eval k x) hd
    exact (congrArg LocalLatticeGroupoid.Hom.homSrc he).trans
      (congrArg (fun k => PiGroupoid.Hom.eval k (x, false)) hedge.symm)
  have ht (x : PunctureIndex F H) :
      (d.eval x).homTgt = ((vertexEnds G R r).map a).eval (x, true) := by
    apply (cancel_mono (Y.iso.eval x).homTgt).mp
    have he := congrArg (fun k => PiGroupoid.Hom.eval k x) hd
    exact (congrArg LocalLatticeGroupoid.Hom.homTgt he).trans
      (congrArg (fun k => PiGroupoid.Hom.eval k (x, true)) hedge.symm)
  let t : ShtukaEquiv X.fst Y.fst := {
    toLinearEquiv := f
    comm := fun v w hw j =>
      let x : PunctureIndex F H := ⟨v, w, hw, j⟩
      chainEdge_comm G R r (X := X.fst) (Y := Y.fst) f x (d.eval x) (hs x) (ht x) }
  have he : (chainRestriction G R r).map t = d :=
    PiGroupoid.Hom.ext fun x => LocalLatticeGroupoid.Hom.ext (hs x).symm (ht x).symm
  exact ⟨⟨t, e.homSnd.homSnd, by rw [he]; exact hd⟩,
    TwoFiberProduct.Hom.ext rfl (TwoFiberProduct.Hom.ext ha rfl)⟩

-- Pull a comparison back along the two identifications, then pass to the punctured
-- global fibres. Restricting the resulting edge recovers the prescribed square.
private theorem transport_edge {K : Type*} [CommRing K]
    {A B C D E J : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup J]
    [Module K A] [Module K B] [Module K C] [Module K D] [Module K E] [Module K J]
    (s : A ≃ₗ[K] B) (t : C ≃ₗ[K] D) (a : A ≃ₗ[K] E) (b : C ≃ₗ[K] J)
    (p : E ≃ₗ[K] J) :
    a.trans p =
      ((s.trans ((((s.symm.trans a).trans p).trans b.symm).trans t)).trans t.symm).trans b := by
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

private def chainSrcIso (Y : ChainDst) (x : PunctureIndex F H) :
    PullbackModule (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
        (PullbackModule (globalToDivisionDisc G x.v x.w R x.level) Y.fst.carrier)
      ≃ₗ[DivisionDisc G x.v x.w R (x.level + 1)] (Y.snd.snd.eval x).val.srcLat.carrier :=
  ((vertexEnds G R r).map Y.iso ≫ Y.snd.iso).eval (x, false)

private def chainTgtIso (Y : ChainDst) (x : PunctureIndex F H) :
    PullbackModule (globalToDivisionDisc G x.v x.w R (x.level + 1)) Y.fst.carrier
      ≃ₗ[DivisionDisc G x.v x.w R (x.level + 1)] (Y.snd.snd.eval x).val.tgtLat.carrier :=
  ((vertexEnds G R r).map Y.iso ≫ Y.snd.iso).eval (x, true)

private def chainReconstruct (Y : ChainDst) : ChainSrc := by
  let e := (vertexEnds G R r).map Y.iso ≫ Y.snd.iso
  let X : Shtuka.{u,u,u,u} G R r := {
    carrier := Y.fst.carrier
    rank_eq := Y.fst.rank_eq
    edge := fun v w hw j =>
      let x : PunctureIndex F H := ⟨v, w, hw, j⟩
      let ι := algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))
      let s := frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) R j Y.fst.carrier
      let t := divisionToPuncturedEquiv G v w R (j + 1) Y.fst.carrier
      let a := PullbackModule.mapEquiv ι (chainSrcIso G R r Z Y x)
      let b := PullbackModule.mapEquiv ι (chainTgtIso G R r Z Y x)
      (((s.symm.trans a).trans (Y.snd.snd.eval x).val.comp).trans b.symm).trans t }
  refine ⟨X, Y.snd.snd, ⟨fun x => ⟨e.eval (x, false), e.eval (x, true), ?_⟩⟩⟩
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  exact transport_edge
    (frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level Y.fst.carrier)
    (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) Y.fst.carrier)
    (PullbackModule.mapEquiv ι (chainSrcIso G R r Z Y x))
    (PullbackModule.mapEquiv ι (chainTgtIso G R r Z Y x)) (Y.snd.snd.eval x).val.comp

private theorem comp_mapped_identity {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    (X : C) {W : D} (a : W ⟶ T.obj X) : a = a ≫ T.map (𝟙 X) := by
  rw [T.map_id, Category.comp_id]

private theorem chainProduct_essSurj : (chainProductFunctor G R r Z).EssSurj := by
  constructor
  intro Y
  let X := chainReconstruct G R r Z Y
  let A := chainProductObj G R r Z X
  have h : A.snd.iso = (vertexEnds G R r).map Y.iso ≫ Y.snd.iso := by
    apply PiGroupoid.Hom.ext
    rintro ⟨x, _ | _⟩ <;> rfl
  have hi : (vertexEnds G R r).map Y.iso ≫ Y.snd.iso =
      A.snd.iso ≫ (comparisonEnds G R r Z).map (𝟙 Y.snd.snd) := by
    exact h.symm.trans (comp_mapped_identity (comparisonEnds G R r Z) Y.snd.snd A.snd.iso)
  have hj : (restrictVertices G R r).map (𝟙 Y.fst) ≫ Y.iso = 𝟙 _ ≫ Y.iso := by
    rw [(restrictVertices G R r).map_id]
  let f : A.snd ⟶ Y.snd :=
    ⟨Y.iso, 𝟙 Y.snd.snd, hi⟩
  let d : A ⟶ Y :=
    ⟨𝟙 Y.fst, f, hj⟩
  exact ⟨X, ⟨⟨d, Groupoid.inv d, Groupoid.comp_inv d, Groupoid.inv_comp d⟩⟩⟩

end

/-- Paper: Complete (IV.2.4.2.1), p. 419. The global homotopy fibre product
over the original vertex fields, with the underlying global module unchanged. -/
theorem strata_globalProduct (Z : ∀ x : PunctureIndex F H, LocalCondition G x r) :
    ∃ e : ShtukaWithLocalConditions G r R Z ≌
      TwoFiberProduct (restrictVertices G R r) (localVertices G R r Z),
      ∀ M : ShtukaWithLocalConditions G r R Z, (e.functor.obj M).fst.carrier =
        (TwoFiberProduct.fst (F := shtukaToLocalLattice.{u,u,u,u} G R r)
          (G := piFullSubgroupoidIncl (fun x => (Z x).mem R)) M).carrier := by
  let : (chainProductFunctor G R r Z).IsEquivalence :=
    ⟨chainProduct_faithful G R r Z, chainProduct_full G R r Z, chainProduct_essSurj G R r Z⟩
  exact ⟨(chainProductFunctor G R r Z).asEquivalence, fun _ => rfl⟩

/-- Paper: Complete (IV.2.4.2.1), p. 419. The trivial object admits the
integral condition on every edge, including all tails. -/
theorem strata_global_nonempty :
    Nonempty (TwoFiberProduct (restrictVertices G R r)
      (localVertices G R r (fun x => LocalCondition.zeroOrder G x r))) := by
  let Z (x : PunctureIndex F H) := LocalCondition.zeroOrder G x r
  let V : PiGroupoid (vertexBundles G R r) :=
    ⟨fun x => Vect.freeObj (DivisionDisc G x.v x.w R x.level) r⟩
  let L (x : PunctureIndex F H) : LocalLattice G x r R :=
    let P := DivisionDisc G x.v x.w R (x.level + 1)
    let T : Vect.{u,u} P r := Vect.freeObj P r
    ⟨T, T, 𝟙 _⟩
  have hL (x : PunctureIndex F H) : (Z x).mem R (L x) :=
    ⟨𝟙 _, (Vect.pullback (algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
      (PuncturedDivisionDisc G x.v x.w R (x.level + 1))) r).map_id _⟩
  let W : TwoFiberProduct (vertexEnds G R r) (comparisonEnds G R r Z) :=
    ⟨V, ⟨fun x => ⟨L x, hL x⟩⟩,
      ⟨fun
        | (x, false) => PullbackModule.piEquiv
          (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) r
        | (x, true) => 𝟙 (Vect.freeObj (DivisionDisc G x.v x.w R (x.level + 1)) r)⟩⟩
  exact ⟨⟨Vect.freeObj (GlobalDisc F H R) r, W,
    ⟨fun x => PullbackModule.piEquiv (globalToDivisionDisc G x.v x.w R x.level) r⟩⟩⟩
end Global

/-- Paper: Complete (IV.2.4.2.1), p. 419. Joint arithmetic witness over ℚ
at 2 with positive rank and nonzero division and punctured rings. -/
theorem strata_arithmetic_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)), Nonempty (LocalGround g v v) ∧
      residueChar v = 2 ∧ Nontrivial (DivisionDisc G v v (𝓞 ℚ) 1) ∧
      Nontrivial (PuncturedDivisionDisc G v v (𝓞 ℚ) 1) ∧
      Nonempty (TwoFiberProduct (restrictVertices G (𝓞 ℚ) 2)
        (localVertices G (𝓞 ℚ) 2 (fun x => LocalCondition.zeroOrder G x 2))) := by
  obtain ⟨g, c, v, s, G, _, _, hv, _, _, _, hD, hP, _⟩ :=
    shtukas_nonvacuity_witness.{0} 2 Nat.prime_two 2
  exact ⟨g, c, G, v, ⟨s⟩, hv, hD, hP, strata_global_nonempty G (𝓞 ℚ) 2⟩

end Masullo.PartIV.Shtukas
