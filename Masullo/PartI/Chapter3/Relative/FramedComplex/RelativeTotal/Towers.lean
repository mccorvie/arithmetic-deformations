module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial

/-! Complete (I.3.5.4.2) and (I.3.5.5.1), pp. 106–107.
Finite polynomial Taylor coefficients with the actual Taylor action of ℋ.
The equivalence with the Habiro quotients is compatible with reduction,
so it transports the Milnor triangle, including its difference map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits Pretriangulated Hab CochainComplex.DerivedTensor
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "D" => DerivedCategory (ModuleCat Habiro)

local notation "I" => Ideal.span (Set.singleton h)
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0

/-- Paper: Complete (I.3.5.5.1), p. 107. The polynomial coefficient
module at precision m, with Habiro acting through the finite Taylor map. -/
@[expose] def polynomialLevel (m : ℕ) : ModuleCat.{0} Habiro :=
  letI := (taylorLevel m).toAlgebra
  ModuleCat.of Habiro (S ⧸ I ^ m)

/-- Reduction of the polynomial coefficients, linear for the Taylor action. -/
@[expose] def polynomialStep (m : ℕ) : polynomialLevel (m+1) ⟶ polynomialLevel m :=
  ModuleCat.ofHom (X := polynomialLevel (m+1)) (Y := polynomialLevel m)
    (show polynomialLevel (m+1) →ₗ[Habiro] polynomialLevel m from
      { Ideal.Quotient.factorPow I (Nat.le_succ m) with
        map_smul' := by
          intro r x
          change Ideal.Quotient.factorPow I (Nat.le_succ m) (taylorLevel (m+1) r * (show S ⧸ I ^ (m+1) from x)) =
            taylorLevel m r * Ideal.Quotient.factorPow I (Nat.le_succ m) x
          rw [map_mul]
          exact congrArg (· * _) (RingHom.congr_fun (taylorLevel_compat (Nat.le_succ m)) r) })

/-- Paper: Complete (I.3.5.5.1), p. 107. The tower S/(hᵐ). -/
@[expose] def polynomialTower : ℕᵒᵖ ⥤ ModuleCat.{0} Habiro :=
  Functor.ofOpSequence polynomialStep

section

private theorem level_of (m : ℕ) (p : S) :
    taylorLevel m (ι p) = Ideal.Quotient.mk (I ^ m) p := by
  change taylorLevel m (ofS p) = _
  rw [taylorLevel, RingHom.comp_apply, proj_ofS, Ideal.Quotient.factor_mk]

private theorem finite_ker (m : ℕ) :
    Ideal.span {ι (h ^ m)} ≤ RingHom.ker (taylorLevel m) := by
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change taylorLevel m (ι (h ^ m)) = 0
  rw [level_of, Ideal.Quotient.eq_zero_iff_mem]
  change h ^ m ∈ (Ideal.span {h} : Ideal S) ^ m
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

private def finite (m : ℕ) :
    (Habiro ⧸ Ideal.span {ι (h ^ m)}) →+* S ⧸ I ^ m :=
  Ideal.Quotient.lift _ (taylorLevel m) (finite_ker m)

private theorem polynomial_rep (m : ℕ) (x : Habiro ⧸ Ideal.span {ι (h ^ m)}) :
    ∃ p : S, Ideal.Quotient.mk _ (ι p) = x := by
  cases m with
  | zero =>
    refine ⟨0, ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_zero, map_one]
    exact one_dvd _
  | succ m =>
    obtain ⟨z, hz⟩ := (quotient_bijective isTaylorOrCyclotomic_h
      (Nat.succ_pos m)).surjective x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨p, hz⟩

private theorem finite_bijective (m : ℕ) : Function.Bijective (finite m) := by
  constructor
  · intro x y hxy
    obtain ⟨p, rfl⟩ := polynomial_rep m x
    obtain ⟨q, rfl⟩ := polynomial_rep m y
    change taylorLevel m (ι p) = taylorLevel m (ι q) at hxy
    rw [level_of, level_of] at hxy
    rw [Ideal.Quotient.eq] at hxy
    change p - q ∈ (Ideal.span {h} : Ideal S) ^ m at hxy
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxy
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub]
    exact map_dvd _ hxy
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ (ι p), level_of m p⟩

private def finiteLinear (m : ℕ) :
    (quotientTower (h ^ ·) h_pow_dvd_succ).obj ⟨m⟩ ⟶ polynomialLevel m :=
  ModuleCat.ofHom (X := ModuleCat.of Habiro (Habiro ⧸ Ideal.span {ι (h ^ m)}))
    (Y := polynomialLevel m)
    (show (Habiro ⧸ Ideal.span {ι (h ^ m)}) →ₗ[Habiro] polynomialLevel m from
      { finite m with
        map_smul' := fun r x => map_mul (finite m) (Ideal.Quotient.mk _ r) x })

private def finiteNat : quotientTower (h ^ ·) h_pow_dvd_succ ⟶ polynomialTower :=
  NatTrans.ofOpSequence finiteLinear fun m => by
    unfold polynomialTower quotientTower
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (RingHom.congr_fun (taylorLevel_compat (Nat.le_succ m)) y).symm

end

/-- Paper: Complete (I.3.5.5.1), p. 107. Identify all the coefficients
simultaneously, including the zeroth (zero) quotient. -/
def coefficientIso : quotientTower (h ^ ·) h_pow_dvd_succ ≅ polynomialTower :=
  have _hi (m : ℕᵒᵖ) : IsIso (finiteNat.app m) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (finite_bijective m.unop)
  have := NatIso.isIso_of_isIso_app finiteNat
  asIso finiteNat

theorem coefficientIso_mk (m : ℕ) (x : Habiro) :
    (coefficientIso.hom.app ⟨m⟩) (Ideal.Quotient.mk (Ideal.span {ι (h ^ m)}) x) =
      taylorLevel m x := by rfl

/-- The entire tower of derived tensor products, as a functor of the complex. -/
@[expose] def tensorTower (B : ℕᵒᵖ ⥤ ModuleCat.{0} Habiro) : D ⥤ ℕᵒᵖ ⥤ D :=
  (τ) ⋙ (Functor.whiskeringLeft _ _ _).obj (B ⋙ ι₀)

/-- Base change of the coefficient isomorphism, natural in the complex too. -/
def tensorTowerIso : tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ) ≅
    tensorTower polynomialTower :=
  NatIso.ofComponents (fun K =>
    Functor.isoWhiskerRight coefficientIso ((ι₀) ⋙ (τ).obj K))
    (fun f => NatTrans.ext (funext fun m => (((τ).map f).naturality
      ((ι₀).map (coefficientIso.hom.app m))).symm))


section

private def prodIso {F G : ℕᵒᵖ ⥤ D} (c : F ≅ G) :
    (∏ᶜ fun n : ℕ => F.obj ⟨n⟩) ≅ ∏ᶜ fun n : ℕ => G.obj ⟨n⟩ where
  hom := Limits.Pi.map fun n => c.hom.app ⟨n⟩
  inv := Limits.Pi.map fun n => c.inv.app ⟨n⟩
  hom_inv_id := Pi.hom_ext _ _ fun n => by simp
  inv_hom_id := Pi.hom_ext _ _ fun n => by simp

private def difference (F : ℕᵒᵖ ⥤ D) :
    (∏ᶜ fun n : ℕ => F.obj ⟨n⟩) ⟶ (∏ᶜ fun n : ℕ => F.obj ⟨n⟩) :=
  Pi.lift fun n : ℕ => Pi.π (fun n : ℕ => F.obj ⟨n⟩) n -
    Pi.π (fun n : ℕ => F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op

private theorem prodIso_comm {F G : ℕᵒᵖ ⥤ D} (c : F ≅ G) :
    difference G ≫ (prodIso c).inv = (prodIso c).inv ≫ difference F := by
  refine Pi.hom_ext _ _ fun n => ?_
  simp only [difference, prodIso, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    Pi.map_π, Pi.map_π_assoc,
    Preadditive.sub_comp, Preadditive.comp_sub, c.inv.naturality]

end

/-- Transport the whole Milnor triangle along an isomorphism of towers
and an isomorphism of proposed limits. -/
theorem transportLimit {F G : ℕᵒᵖ ⥤ D} {K L : D} (c : F ≅ G) (e : L ≅ K)
    (hK : IsDerivedLimit F K) : IsDerivedLimit G L := by
  obtain ⟨p, δ, hd⟩ := hK
  let u := prodIso c
  refine ⟨e.hom ≫ p ≫ u.hom, u.inv ≫ δ ≫ (shiftFunctor D (1 : ℤ)).map e.inv,
    isomorphic_distinguished _ hd _ (Triangle.isoMk _ _ e u.symm u.symm ?_ ?_ ?_)⟩
  · simp only [Triangle.mk_mor₁, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact prodIso_comm c
  · rw [Triangle.mk_mor₃, Triangle.mk_mor₃, Iso.symm_hom, Category.assoc, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, (shiftFunctor D (1 : ℤ)).map_id, Category.comp_id]

/-- Paper: Complete (I.3.5.5.1), p. 107. A derived Taylor completion is
the derived limit with polynomial coefficients and their quotient maps. -/
theorem polynomial_limit {K L : D} (hL : IsTaylorCompletion K L) :
    IsDerivedLimit ((tensorTower polynomialTower).obj K) L :=
  transportLimit (tensorTowerIso.app K) (Iso.refl L) hL

/-- A map inducing isomorphisms on the specified derived reductions is
an isomorphism on the whole derived quotient tower. -/
theorem tower_map_iso {K L : D} {f : K ⟶ L} {x : ℕ → S} (hx : ∀ n, x n ∣ x (n+1))
    (hf : ∀ m, IsIso ((derivedReduction (ι (x m))).map f)) :
    IsIso ((tensorTower (quotientTower x hx)).map f) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact fun m => hf m.unop

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Preservation modulo h
implies preservation of the entire Taylor tower for any map. -/
theorem taylor_map_iso {K L : D} {f : K ⟶ L}
    (hf : IsIso ((derivedReduction (ι h)).map f)) :
    IsIso ((tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ)).map f) := by
  obtain ⟨Z, v, w, hd⟩ := distinguished_cocone_triangle f
  have hr := (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left
  have hu : IsUnit (ι h • (1 : CategoryTheory.End Z)) :=
    (CategoryTheory.isUnit_iff_isIso _).mpr ((isIso_derivedReduction_map_iff hd hr).mp hf)
  apply tower_map_iso
  intro m
  rw [map_pow]
  apply (isIso_derivedReduction_map_iff hd (IsLeftRegular.pow m hr)).mpr
  rw [← smul_id_pow]
  exact (CategoryTheory.isUnit_iff_isIso _).mp (hu.pow m)

/-- The same comparison on the printed polynomial tower. -/
theorem polynomial_map_iso {K L : D} {f : K ⟶ L}
    (hf : IsIso ((derivedReduction (ι h)).map f)) :
    IsIso ((tensorTower polynomialTower).map f) := by
  have := taylor_map_iso hf
  rw [← isIso_comp_left_iff (tensorTowerIso.hom.app K), ← tensorTowerIso.hom.naturality]
  infer_instance

end Masullo.ADII.Scholze.RelativeTotal
