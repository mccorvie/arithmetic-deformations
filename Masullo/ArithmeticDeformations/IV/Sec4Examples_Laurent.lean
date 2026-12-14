module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Jets

/-! Laurent coordinates, formal smoothness and infinitesimal scalings. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open AddMonoidAlgebra Multiplicative
local notation "Λ" A:max => AddMonoidAlgebra A (ℤ × ℤ)

variable {A K : Type} [CommRing A] [CommRing K]

/-- A monomial with its Laurent inverse. -/
@[expose] public def mon (A : Type) [CommRing A] (i : ℤ × ℤ) : (Λ A)ˣ :=
  ⟨single i 1, single (-i) 1, by rw [single_mul_single, add_neg_cancel, one_mul]; rfl,
    by rw [single_mul_single, neg_add_cancel, one_mul]; rfl⟩

private def character (x y : Kˣ) : Multiplicative (ℤ × ℤ) →* K where
  toFun i := ↑(x ^ i.toAdd.1 * y ^ i.toAdd.2 : Kˣ)
  map_one' := by change ↑(x ^ (0 : ℤ) * y ^ (0 : ℤ) : Kˣ) = (1 : K); simp
  map_mul' i j := by
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, mul_mul_mul_comm]
    rfl

private theorem characters_eq (f g : Multiplicative (ℤ × ℤ) →* K)
    (hx : f (ofAdd (1,0)) = g (ofAdd (1,0))) (hy : f (ofAdd (0,1)) = g (ofAdd (0,1))) :
    f = g := by
  let l := f.toHomUnits
  let r := g.toHomUnits
  have hl : l (ofAdd (1,0)) = r (ofAdd (1,0)) := Units.ext hx
  have hr : l (ofAdd (0,1)) = r (ofAdd (0,1)) := Units.ext hy
  have he : l = r := by
    apply MonoidHom.ext
    intro i
    let a := i.toAdd.1
    let b := i.toAdd.2
    have h : ofAdd (a,b) = ofAdd ((1,0) : ℤ × ℤ) ^ a * ofAdd ((0,1) : ℤ × ℤ) ^ b := by
      apply toAdd.injective
      simp
    change l (ofAdd (a,b)) = r (ofAdd (a,b))
    rw [h, map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_zpow,hl,hr]
  exact MonoidHom.ext fun i => congrArg Units.val (DFunLike.congr_fun he i)

/-- Two coordinates and the constants determine a Laurent ring map. -/
public theorem laurent_ext {f g : Λ A →+* K} (hc : ∀ r, f (algebraMap A _ r) = g (algebraMap A _ r))
    (hx : f (single (1,0) 1) = g (single (1,0) 1)) (hy : f (single (0,1) 1) = g (single (0,1) 1)) :
    f = g := by
  have he := characters_eq (f.toMonoidHom.comp (of A (ℤ × ℤ)))
    (g.toMonoidHom.comp (of A (ℤ × ℤ))) hx hy
  exact AddMonoidAlgebra.ringHom_ext hc fun i => DFunLike.congr_fun he (ofAdd i)

private theorem lift_unit {I : Ideal K} (hI : I^2 = ⊥) (z : (K ⧸ I)ˣ) :
    ∃ u : Kˣ, Ideal.Quotient.mk I u = z := by
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (z : K ⧸ I)
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (↑z⁻¹ : K ⧸ I)
  have h : 1-b*c ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hb,hc,Units.mul_inv,sub_self]
  have hn : IsNilpotent (1-b*c) := ⟨2,Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow h 2)⟩
  have hu : IsUnit b := isUnit_of_dvd_unit (dvd_mul_right b c)
    (by simpa only [sub_sub_cancel] using hn.isUnit_one_sub)
  exact ⟨hu.unit,hb⟩

public theorem smooth_torus (A : Type) [CommRing A] [IsNoetherianRing A] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap A (Λ A)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  apply RingHom.smooth_algebraMap.mpr
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro K _ _ I hI f
  obtain ⟨x,hx⟩ := lift_unit hI (Units.map f.toMonoidHom (mon A (1,0)))
  obtain ⟨y,hy⟩ := lift_unit hI (Units.map f.toMonoidHom (mon A (0,1)))
  let g := AddMonoidAlgebra.lift A K (ℤ × ℤ) (character x y)
  let p := (Ideal.Quotient.mkₐ A I).comp g
  refine ⟨g, AlgHom.toRingHom_injective (laurent_ext (f := p.toRingHom) (g := f.toRingHom)
    (fun a => (p.commutes a).trans (f.commutes a).symm) ?_ ?_)⟩
  · have h : g (single (1,0) 1) = x := by
      rw [show g = _ from (rfl : g = AddMonoidAlgebra.lift A K _ (character x y)), lift_single,one_smul]
      change ↑(x^(1 : ℤ) * y^(0 : ℤ) : Kˣ) = (x : K)
      simp
    exact (congrArg (Ideal.Quotient.mk I) h).trans hx
  · have h : g (single (0,1) 1) = y := by
      unfold g
      rw [lift_single,one_smul]
      change ↑(x^(0 : ℤ) * y^(1 : ℤ) : Kˣ) = (y : K)
      simp
    exact (congrArg (Ideal.Quotient.mk I) h).trans hy

public theorem laurent_torsionFree (A : Type) [CommRing A] [IsAddTorsionFree A] :
    IsAddTorsionFree (Λ A) := by
  exact Function.Injective.isAddTorsionFree
    (show Λ A →+ ((ℤ × ℤ) →₀ A) from
      ⟨⟨fun x => x.coeff, rfl⟩,fun _ _ => rfl⟩) (fun x y h => by cases x; cases y; exact congrArg _ h)


/-- Extraction of the constant Laurent coefficient. -/
@[expose] public def ct (K : Type) [CommRing K] : Λ K →+ K where
  toFun z := z.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

public theorem ct_base (z : K) : ct K (algebraMap K _ z) = z := by
  change (AddMonoidAlgebra.single (0 : ℤ × ℤ) z).coeff 0 = z
  rw [coeff_single,Finsupp.single_eq_same]

private def scale (x y : Kˣ) : Λ K →ₐ[K] Λ K :=
  AddMonoidAlgebra.lift K _ _ (((algebraMap K (Λ K)).toMonoidHom.comp (character x y)) *
    AddMonoidAlgebra.of K _)

private theorem scaled (x y : Kˣ) (i : ℤ × ℤ) :
    scale x y (single i 1) = single i (character x y (ofAdd i)) := by
  rw [scale,lift_single,one_smul]
  change single (0 : ℤ × ℤ) (character x y (ofAdd i)) * single i 1 = _
  rw [single_mul_single, zero_add,mul_one]

private theorem ct_scale (x y : Kˣ) (z : Λ K) : ct K (scale x y z) = ct K z := by
  induction z using AddMonoidAlgebra.induction_on with
  | of i =>
    change ct K (scale x y (single i 1)) = ct K (single i 1)
    rw [scaled]
    by_cases hi : i = 0
    · subst i
      rw [ofAdd_zero,map_one]
    · change (single i _).coeff 0 = (single i _).coeff 0
      rw [coeff_single,coeff_single,Finsupp.single_eq_of_ne' hi,Finsupp.single_eq_of_ne' hi]
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw]
  | smul a z hz =>
    rw [map_smul]
    exact congrArg (a * ·) hz

/-- Scaling a variable by a unit infinitesimally close to one. -/
public theorem scaling (a b : K) (ha : a^2 = 0) (hb : b^2 = 0) :
    ∃ σ : Λ K →+* Λ K,
      (∀ z, σ (algebraMap K _ z) = algebraMap K _ z) ∧
      σ (single (1,0) 1) = (1 + algebraMap K _ a) * single (1,0) 1 ∧
      σ (single (0,1) 1) = (1 + algebraMap K _ b) * single (0,1) 1 ∧
      ∀ z, ct K (σ z) = ct K z := by
  let x := (show IsNilpotent a from ⟨2,ha⟩).isUnit_one_add.unit
  let y := (show IsNilpotent b from ⟨2,hb⟩).isUnit_one_add.unit
  refine ⟨(scale x y).toRingHom, (scale x y).commutes, ?_, ?_, ct_scale x y⟩
  · have h : character x y (ofAdd (1,0)) = 1+a := by
      change ↑(x^(1 : ℤ)*y^(0 : ℤ) : Kˣ) = (1 + a : K)
      rw [zpow_one,zpow_zero,mul_one]; rfl
    refine (scaled x y _).trans ?_
    rw [h, ← map_one (algebraMap K (Λ K)), ← map_add]
    change _ = single 0 (1+a) * single (1,0) 1
    rw [single_mul_single,zero_add,mul_one]
  · have h : character x y (ofAdd (0,1)) = 1+b := by
      change ↑(x^(0 : ℤ)*y^(1 : ℤ) : Kˣ) = (1 + b : K)
      rw [zpow_one,zpow_zero,one_mul]; rfl
    refine (scaled x y _).trans ?_
    rw [h, ← map_one (algebraMap K (Λ K)), ← map_add]
    change _ = single 0 (1+b) * single (0,1) 1
    rw [single_mul_single,zero_add,mul_one]

end Masullo.ADIV.Torus
