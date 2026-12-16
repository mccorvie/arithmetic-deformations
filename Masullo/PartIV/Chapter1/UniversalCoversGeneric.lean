module

public import Masullo.PartIV.Chapter1.UniversalCoversIntegral
public import Masullo.PartIV.Chapter1.GeometricGenericFibre
import Masullo.PartIV.Chapter1.UniversalCoversGeneric_Imports

/-! Complete (2026-12-13), §IV.1.10.2, p. 406 (iv:universalarith, iv:universalgeom). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.UniversalCovers

open Masullo.ADIII NumberField CategoryTheory TauCeti
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Hur" => (maximalUnramifiedExtension H)
local notation "SubD" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)

local notation "k" => AlgebraicClosure H
local notation "z" => HorizontalField.ofPowerSeries k PowerSeries.X

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.10.2, p. 406. The arithmetic cover [T_L/U] over [T_H/D],
written after pullback to T_H as a product indexed by D/U. The sheet is evaluation at
the identity coset via the given embedding of L. H may itself be a finite extension
of the original coefficient field. -/
structure Arithmetic (i : Index F H) where
  level : Pointed (genericFiberFunctor F H H Ω)
  split : level.cover.alg.obj ≃+* (Fˣ ⧸ i.U.toSubgroup → HorizontalField i.L)
  base : ∀ f q, split (algebraMap (HorizontalField H) _ f) q =
    HorizontalField.map (algebraMap H i.L) f
  action : ∀ d t q, split (level.cover.act d t) q =
    zScaleEquiv (Units.map ((algebraMap H i.L).comp (algebraMap F H)).toMonoidHom d)
      (split t (QuotientGroup.mk d * q))
  marked : ∀ t,
    letI := ((algebraMap (HorizontalField k) Ω).comp
      (HorizontalField.map (algebraMap H k))).toAlgebra
    let x : level.cover.alg.obj →ₐ[HorizontalField H] Ω := level.sheet
    x t = algebraMap (HorizontalField k) Ω (HorizontalField.map i.L.val.toRingHom (split t 1))

section

private theorem horizontal_map_comp {K L E : Type} [Field K] [Field L] [Field E]
    (f : K →+* L) (g : L →+* E) (x : HorizontalField K) :
    HorizontalField.map g (HorizontalField.map f x) = HorizontalField.map (g.comp f) x := by
  apply (HorizontalField.toLaurentSeries E).injective
  ext n
  rfl

private theorem horizontal_map_scale {K L : Type} [Field K] [Field L]
    (f : K →+* L) (a : Kˣ) (x : HorizontalField K) :
    HorizontalField.map f (zScaleEquiv a x) =
      zScaleEquiv (Units.map f.toMonoidHom a) (HorizontalField.map f x) := by
  apply (HorizontalField.toLaurentSeries L).injective
  ext n
  rw [zScaleEquiv_coeff]
  change f ((HorizontalField.toLaurentSeries K (zScaleEquiv a x)).coeff n) =
    (↑(Units.map f.toMonoidHom a ^ n) : L) * f ((HorizontalField.toLaurentSeries K x).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem horizontal_scale_one {K : Type} [Field K] (x : HorizontalField K) :
    zScaleEquiv (1 : Kˣ) x = x := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]

private theorem horizontal_scale_mul {K : Type} [Field K] (a b : Kˣ) (x : HorizontalField K) :
    zScaleEquiv (a * b) x = zScaleEquiv b (zScaleEquiv a x) := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul,
    mul_comm (↑(a ^ n) : K) (↑(b ^ n) : K), mul_assoc]

private theorem finite_horizontal_constants {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    let _ := (HorizontalField.map (algebraMap K L)).toAlgebra
    Module.Finite (HorizontalField K) (HorizontalField L) := by
  let _ := (HorizontalField.map (algebraMap K L)).toAlgebra
  let b := Module.finBasis K L
  let v (i : Fin (Module.finrank K L)) := algebraMap L (HorizontalField L) (b i)
  have hv : Submodule.span (HorizontalField K) (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    let l (i : Fin (Module.finrank K L)) : L →ₗ[K] K :=
      Finsupp.lapply i ∘ₗ b.repr.toLinearMap
    let y i := (HorizontalField.toLaurentSeries K).symm
      ((HorizontalField.toLaurentSeries L x).map (l i))
    have hx : x = ∑ i, y i • v i := by
      apply (HorizontalField.toLaurentSeries L).injective
      ext n
      simp only [map_sum, HahnSeries.coeff_sum, Algebra.smul_def, v, HorizontalField.algebraMap_eq,
        map_mul, HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_C]
      refine (b.sum_repr ((HorizontalField.toLaurentSeries L x).coeff n)).symm.trans ?_
      apply Finset.sum_congr rfl
      intro i _
      change _ = (_ * HahnSeries.single (0 : ℤ) (b i)).coeff n
      rw [HahnSeries.coeff_mul_single_zero, Algebra.smul_def]
      rfl
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨hv ▸ Submodule.fg_span (Set.finite_range v)⟩

end

/-- Paper: Complete IV.1.10.2, p. 406. No unramifiedness restriction over the number field. -/
theorem arithmetic_exists : Nonempty (∀ i : Index F H, Arithmetic Ω i) := by
  refine ⟨fun i ↦ ?_⟩
  let Q := Fˣ ⧸ i.U.toSubgroup
  let B := HorizontalField H
  let C := HorizontalField i.L
  let m := HorizontalField.map (algebraMap H i.L)
  letI : Algebra B C := m.toAlgebra
  letI : Module.Finite B C := finite_horizontal_constants
  letI : CharZero B := Algebra.charZero_of_charZero H B
  letI : Algebra.Etale B C :=
    ⟨Algebra.FormallyEtale.of_isSeparable B C,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let s := Units.map ((algebraMap H i.L).comp (algebraMap F H)).toMonoidHom
  let E : EquivariantGenericCover F H :=
    { alg := CommAlgCat.FiniteEtale.of B (Q → C)
      act := fun d ↦
        { toFun := fun t q ↦ zScaleEquiv (s d) (t (QuotientGroup.mk d * q))
          invFun := fun t q ↦ (zScaleEquiv (s d)).symm (t ((QuotientGroup.mk d)⁻¹ * q))
          left_inv := fun t ↦ funext fun q ↦ by
            simp only [← mul_assoc, mul_inv_cancel, one_mul, AlgEquiv.symm_apply_apply]
          right_inv := fun t ↦ funext fun q ↦ by
            simp only [← mul_assoc, inv_mul_cancel, one_mul, AlgEquiv.apply_symm_apply]
          map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _
          map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
      act_algebraMap := fun d f ↦ funext fun _ ↦
        (horizontal_map_scale (algebraMap H i.L) (Units.map (algebraMap F H).toMonoidHom d) f).symm
      act_one := fun t ↦ funext fun q ↦ by
        change zScaleEquiv (s 1) (t (QuotientGroup.mk 1 * q)) = t q
        rw [map_one, QuotientGroup.mk_one, one_mul, horizontal_scale_one]
      act_mul := fun a b t ↦ funext fun q ↦ by
        change zScaleEquiv (s (a * b)) (t (QuotientGroup.mk (a * b) * q)) =
          zScaleEquiv (s b) (zScaleEquiv (s a) (t (QuotientGroup.mk a * (QuotientGroup.mk b * q))))
        rw [QuotientGroup.mk_mul, mul_assoc, map_mul, horizontal_scale_mul] }
  letI : Algebra B Ω := ((algebraMap (HorizontalField k) Ω).comp
    (HorizontalField.map (algebraMap H k))).toAlgebra
  let e : C →+* Ω := (algebraMap (HorizontalField k) Ω).comp (HorizontalField.map i.L.val.toRingHom)
  let pt : (Q → C) →ₐ[B] Ω :=
    { toRingHom := e.comp (Pi.evalRingHom _ 1)
      commutes' := fun f ↦ by
        change algebraMap (HorizontalField k) Ω
          (HorizontalField.map i.L.val.toRingHom (m f)) = algebraMap (HorizontalField k) Ω
          (HorizontalField.map (algebraMap H k) f)
        rw [horizontal_map_comp]
        congr 2 }
  exact ⟨⟨E, pt⟩, RingEquiv.refl _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Paper: Complete IV.1.10.2, p. 406. Projection of the arithmetic product group. -/
@[expose] def arithmeticProjection (i : Index F H) :
    Aut (genericFiberFunctor F H H Ω) →* Gal(i.L/H) × (Fˣ ⧸ i.U.toSubgroup) :=
  ((AlgEquiv.restrictNormalHom i.L).prodMap (project i.U)).comp
    (arithPiToProd F H H Ω).toMonoidHom

/-- Paper: Complete IV.1.10.2, p. 406. The arithmetic group in (IV.1.2.2.2). -/
theorem arithmetic_product :
    Function.Bijective (arithPiToProd F H H Ω) ∧ IsHomeomorph (arithPiToProd F H H Ω) :=
  arithGenericPi_H_isHomeomorph_and_bijective F H Ω

section

private theorem regular_of_translations {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}
    {G : Type} [Group G] (X : Pointed Φ) (p : Aut Φ →* G) (hp : Function.Surjective p)
    (e : G ≃ Φ.obj X.cover) (h1 : e 1 = X.sheet)
    (ha : ∀ γ : Aut Φ, γ.asIso.hom.app X.cover X.sheet = e (p γ))
    (lift : ∀ g, ∃ d : X.cover ⟶ X.cover, ∀ h, Φ.map d (e h) = e (h * g))
    (hi : Function.Injective (fun d : X.cover ⟶ X.cover ↦ Φ.map d X.sheet)) :
    Nonempty (Regular X p) := by
  choose d hd using lift
  have mul (g h : G) : d g ≫ d h = d (g * h) := by
    apply hi
    simp only [← h1, Functor.map_comp, FintypeCat.comp_apply, hd, one_mul]
  have unit : d 1 = 𝟙 X.cover := by
    apply hi
    change Φ.map (d 1) X.sheet = Φ.map (𝟙 X.cover) X.sheet
    rw [← h1, hd, one_mul, Φ.map_id]
    rfl
  let δ : Gᵐᵒᵖ →* Aut X.cover :=
    { toFun := fun g ↦ Aut.of ⟨d g.unop, d g.unop⁻¹,
        by rw [mul, mul_inv_cancel, unit], by rw [mul, inv_mul_cancel, unit]⟩
      map_one' := congrArg Aut.of (Iso.ext unit)
      map_mul' := fun g h ↦ congrArg Aut.of (Iso.ext (mul h.unop g.unop).symm) }
  have eval (g : Gᵐᵒᵖ) : Φ.map (δ g).asIso.hom X.sheet = e g.unop := by
    change Φ.map (d g.unop) X.sheet = _
    rw [← h1, hd, one_mul]
  have bij : Function.Bijective δ := by
    constructor
    · intro g h hgh
      exact MulOpposite.unop_injective (e.injective (by rw [← eval, ← eval, hgh]))
    · rintro ⟨u⟩
      refine ⟨MulOpposite.op (e.symm (Φ.map u.hom X.sheet)), ?_⟩
      have hh := hi ((eval (MulOpposite.op (e.symm (Φ.map u.hom X.sheet)))).trans
        (e.apply_symm_apply _))
      exact congrArg Aut.of (Iso.ext hh)
  refine ⟨⟨hp, e.symm, e.symm_apply_eq.mpr h1.symm, ?_, (MulEquiv.ofBijective δ bij).symm, ?_⟩⟩
  · intro γ x
    obtain ⟨g, rfl⟩ := e.surjective x
    have h := FunctorToFintypeCat.naturality Φ Φ γ.asIso.hom (d g) X.sheet
    rw [ha, hd, show Φ.map (d g) X.sheet = e g from eval (MulOpposite.op g)] at h
    rw [h, e.symm_apply_apply, e.symm_apply_apply]
  · intro u x
    obtain ⟨g, rfl⟩ := (MulEquiv.ofBijective δ bij).surjective u
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [MulEquiv.symm_apply_apply, e.symm_apply_apply]
    exact (congrArg e.symm (hd g.unop h)).trans (e.symm_apply_apply _)

private theorem horizontal_constant_map {K L : Type} [Field K] [Field L] (i : K →+* L) (x : K) :
    HorizontalField.map i (algebraMap K (HorizontalField K) x) =
      algebraMap L (HorizontalField L) (i x) := by
  apply (HorizontalField.toLaurentSeries L).injective
  change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C x)).map i =
    HahnSeries.ofPowerSeries ℤ L (PowerSeries.C (i x))
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C, HahnSeries.map_C]

private theorem horizontal_constant_span {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    let _ := (HorizontalField.map (algebraMap K L)).toAlgebra
    Submodule.span (HorizontalField K) (Set.range fun i ↦
      algebraMap L (HorizontalField L) (Module.finBasis K L i)) = ⊤ := by
  let _ := (HorizontalField.map (algebraMap K L)).toAlgebra
  let b := Module.finBasis K L
  let v (i : Fin (Module.finrank K L)) := algebraMap L (HorizontalField L) (b i)
  change Submodule.span (HorizontalField K) (Set.range v) = ⊤
  apply top_unique
  intro x _
  let l (i : Fin (Module.finrank K L)) : L →ₗ[K] K :=
    Finsupp.lapply i ∘ₗ b.repr.toLinearMap
  let y i := (HorizontalField.toLaurentSeries K).symm
    ((HorizontalField.toLaurentSeries L x).map (l i))
  have hx : x = ∑ i, y i • v i := by
    apply (HorizontalField.toLaurentSeries L).injective
    ext n
    simp only [map_sum, HahnSeries.coeff_sum, Algebra.smul_def, v, HorizontalField.algebraMap_eq,
      map_mul, HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_C]
    refine (b.sum_repr ((HorizontalField.toLaurentSeries L x).coeff n)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change _ = (_ * HahnSeries.single (0 : ℤ) (b i)).coeff n
    rw [HahnSeries.coeff_mul_single_zero, Algebra.smul_def]
    rfl
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable {i : Index F H}

local notation "B" => HorizontalField H
local notation "C" => HorizontalField i.L
local notation "Q" => (Fˣ ⧸ i.U.toSubgroup)
local notation "G" => (Gal(i.L/H) × Q)
local notation "Φ" => genericFiberFunctor F H H Ω


private theorem arithmetic_card_bound (X : Arithmetic Ω i) :
    Nat.card ((Φ).obj X.level.cover) ≤ Nat.card G := by
  let _ := ((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ := (HorizontalField.map (algebraMap H i.L)).toAlgebra
  have : Module.Finite B C := finite_horizontal_constants
  let _ := Fintype.ofFinite Q
  let e : X.level.cover.alg.obj ≃ₐ[B] (Q → C) :=
    AlgEquiv.ofCommutes X.split (fun b ↦ funext (X.base b))
  refine (card_algHom_le_finrank B X.level.cover.alg.obj Ω).trans ?_
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_prod, IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, mul_comm]
  exact Nat.mul_le_mul_right _ ((finrank_le_of_span_eq_top
    (horizontal_constant_span (K := H) (L := i.L))).trans_eq (Fintype.card_fin _))

private theorem arithmetic_point_injective (X : Arithmetic Ω i) (Y : EquivariantGenericCover F H) :
    Function.Injective (fun u : X.level.cover ⟶ Y ↦ (Φ).map u X.level.sheet) := by
  let _ := ((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  intro u v h
  have h1 (t : Y.alg.obj) : X.split (u.toAlgHom t) 1 = X.split (v.toAlgHom t) 1 := by
    let x : X.level.cover.alg.obj →ₐ[B] Ω := X.level.sheet
    have hh : x (u.toAlgHom t) = x (v.toAlgHom t) := AlgHom.congr_fun h t
    rw [X.marked, X.marked] at hh
    exact (HorizontalField.map i.L.val.toRingHom).injective
      ((algebraMap (HorizontalField k) Ω).injective hh)
  refine EquivariantGenericCover.Hom.ext (AlgHom.ext fun t ↦ X.split.injective (funext fun q ↦ ?_))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective i.U.toSubgroup q
  have hh := h1 (Y.act a t)
  rw [← u.comm, ← v.comm, X.action, X.action, mul_one] at hh
  exact (zScaleEquiv _).injective hh

private theorem arithmetic_translate (X : Arithmetic Ω i) (g : G) :
    ∃ u : X.level.cover ⟶ X.level.cover, ∀ t q,
      X.split (u.toAlgHom t) q = HorizontalField.map g.1.toRingEquiv.toRingHom
        (X.split t (q * g.2)) := by
  let σ := g.1.toRingEquiv.toRingHom
  let u := X.split.symm.toRingHom.comp (RingHom.pi fun q : Q ↦
    (HorizontalField.map σ).comp ((Pi.evalRingHom _ (q * g.2)).comp X.split.toRingHom))
  have hu (t q) : X.split (u t) q = HorizontalField.map σ (X.split t (q * g.2)) :=
    congrFun (X.split.apply_symm_apply _) q
  have hb : σ.comp (algebraMap H i.L) = algebraMap H i.L := RingHom.ext g.1.commutes
  let v : X.level.cover.alg.obj →ₐ[B] X.level.cover.alg.obj :=
    { toRingHom := u
      commutes' := fun b ↦ X.split.injective (funext fun q ↦ by
        change X.split (u (algebraMap _ _ b)) q = X.split (algebraMap _ _ b) q
        rw [hu, X.base, X.base, horizontal_map_comp, hb]) }
  refine ⟨⟨v, fun a t ↦ X.split.injective (funext fun q ↦ ?_)⟩, hu⟩
  change X.split (X.level.cover.act a (u t)) q = X.split (u (X.level.cover.act a t)) q
  rw [X.action, hu, hu, X.action, horizontal_map_scale, mul_assoc]
  exact congrArg (fun b ↦ zScaleEquiv b _) (Units.ext (g.1.commutes (algebraMap F H a)).symm)

private def arithmetic_value (g : G) (x : C) : Ω :=
  algebraMap (HorizontalField k) Ω
    (HorizontalField.map (i.L.val.toRingHom.comp g.1.toRingEquiv.toRingHom) x)

private theorem arithmetic_value_const (g : G) (x : i.L) :
    arithmetic_value Ω g (algebraMap i.L C x) =
      algebraMap (HorizontalField k) Ω (algebraMap k (HorizontalField k) (g.1 x).val) := by
  rw [arithmetic_value, horizontal_constant_map]
  rfl

private theorem arithmetic_value_inj (g h : G)
    (he : ∀ t : Q → C, arithmetic_value Ω g (t g.2) = arithmetic_value Ω h (t h.2)) : g = h := by
  classical
  apply Prod.ext
  · apply AlgEquiv.ext
    intro x
    have hh := he (fun _ ↦ algebraMap i.L C x)
    rw [arithmetic_value_const, arithmetic_value_const] at hh
    exact Subtype.ext ((algebraMap k (HorizontalField k)).injective
      ((algebraMap (HorizontalField k) Ω).injective hh))
  · by_contra hne
    have hh := he (Function.update (0 : Q → C) g.2 1)
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hne), Pi.zero_apply,
      arithmetic_value, map_zero, map_one] at hh
    exact one_ne_zero hh

private theorem arithmetic_coeff_map (X : Arithmetic Ω i) :
    ∃ u : X.level.cover ⟶ coeffGaloisCover F H H i.L,
      ∀ x : i.L, ∀ q, X.split (u.toAlgHom (1 ⊗ₜ[H] x)) q = algebraMap i.L C x := by
  let E := X.level.cover
  let _ := ((algebraMap B E.alg.obj).comp (algebraMap H B)).toAlgebra
  have : IsScalarTower H B E.alg.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let v : i.L →+* E.alg.obj :=
    X.split.symm.toRingHom.comp (RingHom.pi fun _ ↦ algebraMap i.L C)
  have hv (x q) : X.split (v x) q = algebraMap i.L C x :=
    congrFun (X.split.apply_symm_apply _) q
  let t : i.L →ₐ[H] E.alg.obj :=
    { toRingHom := v
      commutes' := fun a ↦ X.split.injective (funext fun q ↦ by
        change X.split (v (algebraMap H i.L a)) q = X.split (algebraMap B _ (algebraMap H B a)) q
        rw [hv, X.base, horizontal_constant_map]) }
  let p := Algebra.TensorProduct.lift (Algebra.ofId B E.alg.obj) t (fun _ _ ↦ Commute.all _ _)
  have hp (b : B) (x : i.L) : p (b ⊗ₜ[H] x) = algebraMap B _ b * v x :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let D := coeffGaloisCover F H H i.L
  have hD (a : Fˣ) (b : B) (x : i.L) : D.act a (b ⊗ₜ[H] x) =
      zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) b ⊗ₜ[H] x := by
    have : Algebra.Etale H i.L := (coeffGaloisCover_finiteEtale H H i.L).2
    exact genericTensorAct_tmul F H ⟨Opposite.op (CommAlgCat.FiniteEtale.of H i.L), 1⟩ a b x
  refine ⟨⟨p, fun a y ↦ ?_⟩, fun x q ↦ ?_⟩
  · change E.act a (p y) = p (D.act a y)
    induction y using TensorProduct.inductionOn with
    | tmul b x =>
      have hfix : E.act a (v x) = v x := X.split.injective (funext fun q ↦ by
        rw [X.action, hv, hv, AlgEquiv.commutes])
      rw [hD, hp, hp, map_mul, E.act_algebraMap, hfix]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      exact (map_add p _ _).symm.trans (congrArg p (map_add (D.act a) x y).symm)
  · change X.split (p (1 ⊗ₜ[H] x)) q = _
    rw [hp, map_one, one_mul, hv]

private theorem arithmetic_gal (X : Arithmetic Ω i) (γ : Aut Φ) (g : G)
    (hg : let _ := ((algebraMap (HorizontalField k) Ω).comp
            (HorizontalField.map (algebraMap H k))).toAlgebra
          let y : X.level.cover.alg.obj →ₐ[B] Ω := γ.asIso.hom.app X.level.cover X.level.sheet
          ∀ t, y t = arithmetic_value Ω g (X.split t g.2)) :
    (arithmeticProjection Ω i γ).1 = g.1 := by
  let _ := ((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ := ((algebraMap (HorizontalField k) Ω).comp (algebraMap k (HorizontalField k))).toAlgebra
  let _ := ((algebraMap k Ω).comp (algebraMap H k)).toAlgebra
  have : IsScalarTower H k Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H B Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField k) Ω) (horizontal_constant_map _ x).symm
  obtain ⟨u, hu⟩ := arithmetic_coeff_map Ω X
  let pt : B ⊗[H] i.L →ₐ[B] Ω := Algebra.TensorProduct.lift (Algebra.ofId B Ω)
    ((IsScalarTower.toAlgHom H k Ω).comp i.L.val) (fun _ _ ↦ mul_comm _ _)
  have hp : (Φ).map u X.level.sheet = pt := by
    apply (Algebra.TensorProduct.liftEquivRight H B i.L Ω).symm.injective
    refine AlgHom.ext fun x ↦ ?_
    let y : X.level.cover.alg.obj →ₐ[B] Ω := X.level.sheet
    change y (u.toAlgHom (1 ⊗ₜ[H] x)) = pt (1 ⊗ₜ[H] x)
    rw [X.marked, hu, horizontal_constant_map]
    have ht : pt ((1 : B) ⊗ₜ[H] x) = (Algebra.ofId B Ω) 1 * algebraMap k Ω x.val :=
      Algebra.TensorProduct.lift_tmul (Algebra.ofId B Ω)
        ((IsScalarTower.toAlgHom H k Ω).comp i.L.val) (fun _ _ ↦ mul_comm _ _) 1 x
    rw [map_one, one_mul] at ht
    exact ht.symm
  have h := FunctorToFintypeCat.naturality Φ Φ γ.asIso.hom u X.level.sheet
  rw [hp] at h
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  refine (AlgEquiv.restrictNormal_commutes (arithPiToGal F H H Ω γ) i.L x).trans ?_
  apply (algebraMap k Ω).injective
  refine (arithPiToGal_spec F H H Ω γ i.L x).symm.trans ?_
  refine (AlgHom.congr_fun h (1 ⊗ₜ[H] x)).trans ?_
  refine (hg (u.toAlgHom (1 ⊗ₜ[H] x))).trans ?_
  rw [hu, arithmetic_value_const]
  rfl

private theorem arithmetic_scalar (X : Arithmetic Ω i) (γ : Aut Φ) (g : G)
    (hg : let _ := ((algebraMap (HorizontalField k) Ω).comp
            (HorizontalField.map (algebraMap H k))).toAlgebra
          let y : X.level.cover.alg.obj →ₐ[B] Ω := γ.asIso.hom.app X.level.cover X.level.sheet
          ∀ t, y t = arithmetic_value Ω g (X.split t g.2)) :
    (arithmeticProjection Ω i γ).2 = g.2 := by
  classical
  let _ := ((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let m := HorizontalField.map (algebraMap H i.L)
  let v : (Q → B) →+* X.level.cover.alg.obj :=
    X.split.symm.toRingHom.comp (RingHom.pi fun q ↦ m.comp (Pi.evalRingHom _ q))
  have hv (t q) : X.split (v t) q = m (t q) := congrFun (X.split.apply_symm_apply _) q
  let w : (Q → B) →ₐ[B] X.level.cover.alg.obj :=
    { toRingHom := v
      commutes' := fun b ↦ X.split.injective (funext fun q ↦ (hv _ q).trans (X.base b q).symm) }
  let D := scalarQuotientCover F H i.U
  let u : X.level.cover ⟶ D :=
    ⟨w, fun a t ↦ X.split.injective (funext fun q ↦ by
      change X.split (X.level.cover.act a (v t)) q = X.split (v (D.act a t)) q
      refine (X.action a (v t) q).trans ?_
      refine (congrArg (zScaleEquiv
        (Units.map ((algebraMap H i.L).comp (algebraMap F H)).toMonoidHom a))
          (hv t (QuotientGroup.mk a * q))).trans ?_
      exact (horizontal_map_scale (algebraMap H i.L) (Units.map (algebraMap F H).toMonoidHom a)
        (t (QuotientGroup.mk a * q))).symm.trans (hv (D.act a t) q).symm)⟩
  let ev (q : Q) : (Q → B) →ₐ[B] Ω := (Algebra.ofId B Ω).comp (Pi.evalAlgHom _ _ q)
  have hp : (Φ).map u X.level.sheet = ev 1 := by
    refine AlgHom.ext fun t ↦ ?_
    let y : X.level.cover.alg.obj →ₐ[B] Ω := X.level.sheet
    change y (v t) = _
    change _ = algebraMap (HorizontalField k) Ω (HorizontalField.map (algebraMap H k) (t 1))
    refine (X.marked (v t)).trans (congrArg (algebraMap (HorizontalField k) Ω) ?_)
    refine (congrArg (HorizontalField.map i.L.val.toRingHom) (hv t 1)).trans ?_
    exact (horizontal_map_comp (algebraMap H i.L) i.L.val.toRingHom (t 1)).trans
      (congrArg (fun f ↦ HorizontalField.map f (t 1))
        (show i.L.val.toRingHom.comp (algebraMap H i.L) =
          algebraMap H k from RingHom.ext i.L.val.commutes))
  have h := FunctorToFintypeCat.naturality Φ Φ γ.asIso.hom u X.level.sheet
  rw [hp] at h
  let q := (arithmeticProjection Ω i γ).2
  by_contra hne
  let t := Function.update (0 : Q → B) q 1
  have ht : ev q t = arithmetic_value Ω g (m (t g.2)) :=
    (AlgHom.congr_fun ((genericPiToScalar_spec F H H Ω γ i.U).symm.trans h) t).trans
      ((hg (v t)).trans (congrArg (arithmetic_value Ω g) (hv t g.2)))
  change algebraMap B Ω (t q) = _ at ht
  have hne' : g.2 ≠ q := Ne.symm hne
  simp only [t, Function.update_self, Function.update_of_ne hne', Pi.zero_apply,
    arithmetic_value, map_one, map_zero] at ht
  exact one_ne_zero ht

private theorem arithmetic_labels (X : Arithmetic Ω i) :
    ∃ e : G ≃ (Φ).obj X.level.cover, e 1 = X.level.sheet ∧
      (∀ γ : Aut Φ, γ.asIso.hom.app X.level.cover X.level.sheet = e (arithmeticProjection Ω i γ)) ∧
      ∀ g, ∃ u : X.level.cover ⟶ X.level.cover, ∀ h, (Φ).map u (e h) = e (h * g) := by
  let _ := ((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  choose d hd using arithmetic_translate Ω X
  let p (g : G) : X.level.cover.alg.obj →ₐ[B] Ω := (Φ).map (d g) X.level.sheet
  have hp (g : G) (t) : p g t = arithmetic_value Ω g (X.split t g.2) := by
    let x : X.level.cover.alg.obj →ₐ[B] Ω := X.level.sheet
    change x ((d g).toAlgHom t) = _
    rw [X.marked, hd, one_mul, horizontal_map_comp]
    rfl
  have hi : Function.Injective p := by
    intro g h he
    apply arithmetic_value_inj Ω
    intro t
    have hh := AlgHom.congr_fun he (X.split.symm t)
    rwa [hp, hp, X.split.apply_symm_apply] at hh
  have : Finite (X.level.cover.alg.obj →ₐ[B] Ω) := inferInstanceAs (Finite ((Φ).obj X.level.cover))
  let e : G ≃ (Φ).obj X.level.cover := Equiv.ofBijective p
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi, le_antisymm
      (Nat.card_le_card_of_injective _ hi) (arithmetic_card_bound Ω X)⟩)
  refine ⟨e, ?_, ?_, fun g ↦ ⟨d g, fun h ↦ ?_⟩⟩
  · refine AlgHom.ext fun t ↦ (hp 1 t).trans ?_
    exact (X.marked t).symm
  · intro γ
    obtain ⟨g, hg⟩ := e.surjective (γ.asIso.hom.app X.level.cover X.level.sheet)
    have hy (t) : (show X.level.cover.alg.obj →ₐ[B] Ω from
        γ.asIso.hom.app X.level.cover X.level.sheet) t = arithmetic_value Ω g (X.split t g.2) :=
      (AlgHom.congr_fun hg.symm t).trans (hp g t)
    rw [Prod.ext (arithmetic_gal Ω X γ g hy) (arithmetic_scalar Ω X γ g hy)]
    exact hg.symm
  · refine AlgHom.ext fun t ↦ ?_
    change p h ((d g).toAlgHom t) = p (h * g) t
    rw [hp, hp, hd, arithmetic_value, horizontal_map_comp]
    rfl

end

/-- Paper: Complete IV.1.10.2, p. 406. The regular set of the product quotient. -/
theorem arithmetic_regular {i : Index F H} (X : Arithmetic Ω i) :
    Nonempty (Regular X.level (arithmeticProjection Ω i)) := by
  obtain ⟨e, he, ha, hd⟩ := arithmetic_labels Ω X
  refine regular_of_translations X.level _ ?_ e he ha hd
    (arithmetic_point_injective Ω X X.level.cover)
  rintro ⟨σ, q⟩
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := i.L) (F := H) k σ
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective i.U.toSubgroup q
  obtain ⟨γ, hγ⟩ := (arithmetic_product (F := F) (H := H) Ω).1.2
    (τ, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) d)
  refine ⟨γ, ?_⟩
  change ((AlgEquiv.restrictNormalHom i.L).prodMap (project i.U)) (arithPiToProd F H H Ω γ) = _
  rw [hγ]
  exact Prod.ext hτ rfl

/-- Paper: Complete IV.1.10.2, p. 406. The arithmetic transition includes the constants
and projects the sheets. -/
theorem arithmetic_transition {i j : Index F H} (h : i.L ≤ j.L) (u : j.U ≤ i.U)
    (X : Arithmetic Ω i) (Y : Arithmetic Ω j) :
    ∃ f : Y.level.cover ⟶ X.level.cover,
      (genericFiberFunctor F H H Ω).map f Y.level.sheet = X.level.sheet ∧
      ∀ t q, Y.split (f.toAlgHom t) q =
        HorizontalField.map (IntermediateField.inclusion
          (show i.L.toIntermediateField ≤ j.L.toIntermediateField from h)).toRingHom
          (X.split t (QuotientGroup.map j.U.toSubgroup i.U.toSubgroup
            (MonoidHom.id Fˣ) u q)) := by
  let inc := IntermediateField.inclusion
    (show i.L.toIntermediateField ≤ j.L.toIntermediateField from h)
  let qmap := QuotientGroup.map j.U.toSubgroup i.U.toSubgroup (MonoidHom.id Fˣ) u
  let f₀ : X.level.cover.alg.obj →+* Y.level.cover.alg.obj :=
    Y.split.symm.toRingHom.comp (RingHom.pi fun q ↦
      (HorizontalField.map inc.toRingHom).comp
        ((Pi.evalRingHom _ (qmap q)).comp X.split.toRingHom))
  have hf (t) (q) : Y.split (f₀ t) q = HorizontalField.map inc.toRingHom (X.split t (qmap q)) :=
    congrFun (Y.split.apply_symm_apply _) q
  have hbase : inc.toRingHom.comp (algebraMap H i.L) = algebraMap H j.L :=
    RingHom.ext inc.commutes
  let f₁ : X.level.cover.alg.obj →ₐ[HorizontalField H] Y.level.cover.alg.obj :=
    { toRingHom := f₀
      commutes' := fun b ↦ Y.split.injective (funext fun q ↦ by
        change Y.split (f₀ (algebraMap _ _ b)) q = Y.split (algebraMap _ _ b) q
        rw [hf, X.base, Y.base, horizontal_map_comp, hbase]) }
  let f : Y.level.cover ⟶ X.level.cover :=
    ⟨f₁, fun a t ↦ Y.split.injective (funext fun q ↦ by
      change Y.split (Y.level.cover.act a (f₀ t)) q = Y.split (f₀ (X.level.cover.act a t)) q
      rw [Y.action, hf, hf, X.action, horizontal_map_scale, map_mul]
      have hs : Units.map inc.toRingHom.toMonoidHom
          (Units.map ((algebraMap H i.L).comp (algebraMap F H)).toMonoidHom a) =
          Units.map ((algebraMap H j.L).comp (algebraMap F H)).toMonoidHom a := by
        apply Units.ext
        exact DFunLike.congr_fun hbase ((algebraMap F H) a)
      rw [hs]
      rfl)⟩
  refine ⟨f, ?_, hf⟩
  let _ := ((algebraMap (HorizontalField k) Ω).comp
    (HorizontalField.map (algebraMap H k))).toAlgebra
  apply AlgHom.ext
  intro t
  let x : X.level.cover.alg.obj →ₐ[HorizontalField H] Ω := X.level.sheet
  let y : Y.level.cover.alg.obj →ₐ[HorizontalField H] Ω := Y.level.sheet
  change y (f₀ t) = x t
  rw [Y.marked, X.marked, hf, horizontal_map_comp, map_one]
  rfl

section

local notation "B" => HorizontalField H
local notation "W" => HorizontalField k
local notation "Φ" => genericFiberFunctor F H H Ω

-- Finite product quotients detect equality in the arithmetic fundamental group.
private theorem arithmetic_detect (T : ∀ i : Index F H, Arithmetic Ω i) (γ : Aut Φ)
    (h : ∀ i, γ.asIso.hom.app (T i).level.cover (T i).level.sheet = (T i).level.sheet) :
    γ = 1 := by
  have hp (i) : arithmeticProjection Ω i γ = 1 := by
    obtain ⟨r⟩ := arithmetic_regular Ω (T i)
    have a := r.action γ (T i).level.sheet
    rw [h, r.marked, mul_one] at a
    exact a.symm
  apply (arithmetic_product (F := F) (H := H) Ω).1.1
  rw [map_one]
  apply Prod.ext
  · apply AlgEquiv.ext
    intro x
    let L := FiniteGaloisIntermediateField.adjoin H {x}
    let i : Index F H := ⟨L, FiniteIndexNormalSubgroup.ofSubgroup ⊤⟩
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
    have hy : (arithPiToGal F H H Ω γ).restrictNormal L = 1 := congrArg Prod.fst (hp i)
    exact (AlgEquiv.restrictNormal_commutes (arithPiToGal F H H Ω γ) L y).symm.trans
      (congrArg (fun τ : Gal(L/H) ↦ (τ y).val) hy)
  · exact Subtype.ext (funext fun U ↦ congrArg Prod.snd (hp ⟨⊥, U⟩))

-- Postcomposition by an automorphism over k((z)) is trivial on every sheet.
private theorem arithmetic_sheet_range (T : ∀ i : Index F H, Arithmetic Ω i) :
    let _ := ((algebraMap W Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
    ∀ (Y : EquivariantGenericCover F H) (y : Y.alg.obj →ₐ[B] Ω) (x : Y.alg.obj),
      ∃ b, algebraMap W Ω b = y x := by
  let _ := ((algebraMap W Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ := (HorizontalField.map (algebraMap H k)).toAlgebra
  have : IsScalarTower B W Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero W := Algebra.charZero_of_charZero k W
  let L := algebraicClosure W Ω
  let t (Y : EquivariantGenericCover F H) (y : Y.alg.obj →ₐ[B] Ω) : Y.alg.obj →+* L :=
    y.toRingHom.codRestrict L fun x ↦ mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := B) x).map y).tower_top (A := W)).isAlgebraic
  intro _ Y y x
  suffices t Y y x ∈ Set.range (algebraMap W L) by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, congrArg Subtype.val hb⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let u (E : EquivariantGenericCover F H) (p : E.alg.obj →ₐ[B] Ω) : E.alg.obj →ₐ[B] Ω :=
    { toRingHom := L.val.toRingHom.comp (σ.toRingHom.comp (t E p))
      commutes' := fun b ↦ by
        have h : t E p (algebraMap B _ b) = algebraMap W L (algebraMap B W b) :=
          Subtype.ext (p.commutes b)
        exact congrArg Subtype.val ((congrArg σ h).trans (σ.commutes _)) }
  have hi (E) : Function.Injective (u E) := by
    intro p q h
    exact AlgHom.ext fun b ↦ congrArg Subtype.val (σ.injective (Subtype.ext (AlgHom.congr_fun h b)))
  let e (E) : (Φ).obj E ≃ (Φ).obj E :=
    Equiv.ofBijective (u E) ⟨hi E, Finite.surjective_of_injective (hi E)⟩
  let γ : Aut Φ := Aut.of (NatIso.ofComponents (fun E ↦ FintypeCat.equivEquivIso (e E))
    (fun _ ↦ rfl))
  have hγ : γ = 1 := by
    apply arithmetic_detect Ω T
    intro i
    let X := T i
    let p : X.level.cover.alg.obj →ₐ[B] Ω := X.level.sheet
    refine AlgHom.ext fun b ↦ ?_
    have h : t X.level.cover p b = algebraMap W L
        (HorizontalField.map i.L.val.toRingHom (X.split b 1)) := Subtype.ext (X.marked b)
    exact congrArg Subtype.val ((congrArg σ h).trans ((σ.commutes _).trans h.symm))
  have hy : u Y y = y := congrArg (fun δ : Aut Φ ↦ δ.asIso.hom.app Y y) hγ
  exact Subtype.ext (AlgHom.congr_fun hy x)

private theorem arithmetic_factor_range {A C E : Type} [CommRing A] [Field C] [Field E]
    (f : A →+* E) (j : C →+* E) (h : ∀ x, f x ∈ j.range) :
    ∃ g : A →+* C, ∀ x, j (g x) = f x := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun j.injective)
  exact ⟨e.symm.toRingHom.comp (f.codRestrict j.range h),
    fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨f x, h x⟩)⟩

-- A coefficient separating each competing sheet from p suffices to define p.
private theorem arithmetic_constants (Y : EquivariantGenericCover F H) (p : Y.alg.obj →+* W)
    (hb : ∀ b, p (algebraMap B _ b) = HorizontalField.map (algebraMap H k) b) :
    ∃ L : FiniteGaloisIntermediateField H k, ∀ x j,
      (HorizontalField.toLaurentSeries k (p x)).coeff j ∈ L.toIntermediateField := by
  classical
  let _ := (HorizontalField.map (algebraMap H k)).toAlgebra
  let φ : Y.alg.obj →ₐ[B] W := { toRingHom := p, commutes' := hb }
  let I := {ψ : Y.alg.obj →ₐ[B] W // ψ ≠ φ}
  let c (x : W) := (HorizontalField.toLaurentSeries k x).coeff
  have diff (ψ : I) : ∃ x j, c (ψ.val x) j ≠ c (p x) j := by
    by_contra! h
    exact ψ.property (AlgHom.ext fun x ↦ (HorizontalField.toLaurentSeries k).injective
      (HahnSeries.ext (funext (h x))))
  choose a j hj using diff
  let S := Set.range fun ψ : I ↦ c (p (a ψ)) (j ψ)
  have : Finite S := Set.finite_range _
  let L := FiniteGaloisIntermediateField.adjoin H S
  refine ⟨L, fun x u ↦ ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hbase : σ.toRingHom.comp (algebraMap H k) = algebraMap H k :=
    RingHom.ext σ.commutes
  let g : Y.alg.obj →ₐ[B] W :=
    { toRingHom := (HorizontalField.map σ.toRingHom).comp p
      commutes' := fun b ↦ by
        change HorizontalField.map σ.toRingHom (p (algebraMap B _ b)) =
          HorizontalField.map (algebraMap H k) b
        rw [hb, horizontal_map_comp, hbase] }
  have hg (x) (t : ℤ) : c (g x) t = σ (c (p x) t) := rfl
  have eq : g = φ := by
    by_contra h
    let ψ : I := ⟨g, h⟩
    exact hj ψ ((hg _ _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (FiniteGaloisIntermediateField.subset_adjoin H S (Set.mem_range_self ψ))))
  exact (hg x u).symm.trans (congrArg (fun ψ : Y.alg.obj →ₐ[B] W ↦ c (ψ x) u) eq)

private theorem horizontal_map_series {J K : Type} [Field J] [Field K] (m : J →+* K)
    (x : HorizontalField J) :
    HorizontalField.toLaurentSeries K (HorizontalField.map m x) =
      HahnSeries.mapRingHom m (HorizontalField.toLaurentSeries J x) :=
  (HahnSeries.mapRingHom_apply _ _).symm

private theorem arithmetic_sheet_factor (T : ∀ i : Index F H, Arithmetic Ω i)
    (Y : EquivariantGenericCover F H) :
    let _ := ((algebraMap W Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
    ∀ y : Y.alg.obj →ₐ[B] Ω, ∃ (L : FiniteGaloisIntermediateField H k)
      (f : Y.alg.obj →+* HorizontalField L),
      (∀ b, f (algebraMap B _ b) = HorizontalField.map (algebraMap H L) b) ∧
      ∀ x, algebraMap W Ω (HorizontalField.map L.val.toRingHom (f x)) = y x := by
  let _ := ((algebraMap W Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  intro _ y
  obtain ⟨p, hp⟩ := arithmetic_factor_range y.toRingHom (algebraMap W Ω)
    (arithmetic_sheet_range Ω T Y y)
  have hb (b) : p (algebraMap B _ b) = HorizontalField.map (algebraMap H k) b :=
    (algebraMap W Ω).injective ((hp _).trans (y.commutes b))
  obtain ⟨L, hL⟩ := arithmetic_constants Y p hb
  let m := HorizontalField.map L.val.toRingHom
  have hm (x) : ∃ u, m u = p x := by
    obtain ⟨u, hu⟩ := (HahnSeries.mem_map_rangeS (f := L.val.toRingHom)
      (x := HorizontalField.toLaurentSeries k (p x))).mpr fun j ↦ ⟨⟨_, hL x j⟩, rfl⟩
    exact ⟨u, (horizontal_map_series L.val.toRingHom u).trans hu⟩
  obtain ⟨f, hf⟩ := arithmetic_factor_range p m hm
  refine ⟨L, f, fun b ↦ m.injective ((hf _).trans ((hb _).trans ?_)), fun x ↦
    (congrArg (algebraMap W Ω) (hf x)).trans (hp x)⟩
  dsimp only [m]
  rw [horizontal_map_comp]
  congr 2

variable (L : Type) [Field L] [Algebra H L]
local notation "D" => HorizontalField L

-- Conjugating by the scalar substitutions permutes a finite set of algebra maps.
private theorem arithmetic_orbit (Y : EquivariantGenericCover F H) :
    let _ := (HorizontalField.map (algebraMap H L)).toAlgebra
    let s : Fˣ →* Lˣ := Units.map ((algebraMap H L).comp (algebraMap F H)).toMonoidHom
    ∀ f : Y.alg.obj →ₐ[B] D, ∃ (U : SubD)
      (w : (Fˣ ⧸ U.toSubgroup) → (Y.alg.obj →ₐ[B] D)),
      w 1 = f ∧ ∀ (a : Fˣ) (q : Fˣ ⧸ U.toSubgroup) (x : Y.alg.obj),
        zScaleEquiv (s a)
          (w (QuotientGroup.mk (s := U.toSubgroup) a * q) x) = w q (Y.act a x) := by
  let _ := (HorizontalField.map (algebraMap H L)).toAlgebra
  intro _ s f
  let P := Y.alg.obj →ₐ[B] D
  have : Finite P := inferInstanceAs (Finite (Y.alg.obj →ₐ[B] D))
  let u (a : Fˣ) (g : P) : P :=
    { toRingHom := (zScaleEquiv (s a)).symm.toRingHom.comp (g.toRingHom.comp (Y.act a).toRingHom)
      commutes' := fun b ↦ (zScaleEquiv (s a)).symm_apply_eq.mpr (by
        change g (Y.act a (algebraMap B _ b)) = zScaleEquiv (s a) (algebraMap B D b)
        rw [Y.act_algebraMap, g.commutes]
        exact horizontal_map_scale (algebraMap H L) (Units.map (algebraMap F H).toMonoidHom a) b) }
  have mul (a b : Fˣ) (g : P) : u (a * b) g = u a (u b g) := by
    refine AlgHom.ext fun x ↦ (zScaleEquiv (s (a * b))).symm_apply_eq.mpr ?_
    change g (Y.act (a * b) x) = zScaleEquiv (s (a * b))
      ((zScaleEquiv (s a)).symm ((zScaleEquiv (s b)).symm (g (Y.act b (Y.act a x)))))
    rw [Y.act_mul, map_mul, horizontal_scale_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  have unit (g : P) : u 1 g = g := by
    refine AlgHom.ext fun x ↦ (zScaleEquiv (s 1)).symm_apply_eq.mpr ?_
    change g (Y.act 1 x) = zScaleEquiv (s 1) (g x)
    rw [Y.act_one, map_one, horizontal_scale_one]
  let ρ : Fˣ →* Equiv.Perm P :=
    { toFun := fun a ↦ ⟨u a, u a⁻¹, fun g ↦ by rw [← mul, inv_mul_cancel, unit],
        fun g ↦ by rw [← mul, mul_inv_cancel, unit]⟩
      map_one' := Equiv.ext unit
      map_mul' := fun a b ↦ Equiv.ext (mul a b) }
  let r := QuotientGroup.kerLift ρ
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker, fun q ↦ r q f,
    congrArg (fun z' : Equiv.Perm P ↦ z' f) (map_one r), fun a q x ↦ ?_⟩
  have hh (q : Fˣ ⧸ ρ.ker) : zScaleEquiv (s a) (r (QuotientGroup.mk (s := ρ.ker) a * q) f x) =
      r q f (Y.act a x) := by
    rw [map_mul]
    exact (zScaleEquiv (s a)).apply_symm_apply _
  exact hh q

-- The translates assemble into a map to the product, marked by its identity coordinate.
private theorem arithmetic_exhaustive (T : ∀ i : Index F H, Arithmetic Ω i)
    (Y : EquivariantGenericCover F H) (y : (Φ).obj Y) :
    ∃ i, ∃ u : (T i).level.cover ⟶ Y, (Φ).map u (T i).level.sheet = y := by
  let _ := ((algebraMap W Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  obtain ⟨J, f, hb, hf⟩ := arithmetic_sheet_factor Ω T Y y
  let _ := (HorizontalField.map (algebraMap H J)).toAlgebra
  let p : Y.alg.obj →ₐ[B] HorizontalField J := { toRingHom := f, commutes' := hb }
  obtain ⟨U, w, hw, ha⟩ := arithmetic_orbit J Y p
  let i : Index F H := ⟨J, U⟩
  let X := T i
  let v := X.split.symm.toRingHom.comp (RingHom.pi fun q ↦ (w q).toRingHom)
  have hv (t q) : X.split (v t) q = w q t := congrFun (X.split.apply_symm_apply _) q
  let u : Y.alg.obj →ₐ[B] X.level.cover.alg.obj :=
    { toRingHom := v
      commutes' := fun b ↦ X.split.injective (funext fun q ↦
        (hv _ q).trans (((w q).commutes b).trans (X.base b q).symm)) }
  refine ⟨i, ⟨u, fun a t ↦ X.split.injective (funext fun q ↦ ?_)⟩, ?_⟩
  · refine (X.action a (v t) q).trans ?_
    refine (congrArg (zScaleEquiv (Units.map ((algebraMap H J).comp (algebraMap F H)).toMonoidHom a))
      (hv t (QuotientGroup.mk (s := U.toSubgroup) a * q))).trans ?_
    exact (ha a q t).trans (hv _ _).symm
  · refine AlgHom.ext fun t ↦ (X.marked (v t)).trans ?_
    exact (congrArg (fun b ↦ algebraMap W Ω (HorizontalField.map J.val.toRingHom b))
      ((hv t 1).trans (AlgHom.congr_fun hw t))).trans (hf t)

end

/-- Paper: Complete IV.1.10.2, p. 406. The full arithmetic system represents the fibre. -/
theorem arithmetic_universal (T : ∀ i : Index F H, Arithmetic Ω i) :
    Represents (fun i ↦ (T i).level) := by
  refine ⟨⟨⟨⊥, FiniteIndexNormalSubgroup.ofSubgroup ⊤⟩⟩, ?_,
    fun i ↦ arithmetic_point_injective Ω (T i), arithmetic_exhaustive Ω T⟩
  intro i j
  let l : Index F H := ⟨i.L ⊔ j.L, i.U ⊓ j.U⟩
  obtain ⟨f, hf, _⟩ := arithmetic_transition Ω le_sup_left inf_le_left (T i) (T l)
  obtain ⟨g, hg, _⟩ := arithmetic_transition Ω le_sup_right inf_le_right (T j) (T l)
  exact ⟨l, f, g, hf, hg⟩

/-- Paper: Complete IV.1.10.2, p. 406. On the generic fibre the integral system is exactly
the unramified subsystem. Lying inside Hᵘʳ is automatic for these finite extensions. -/
theorem unramified_subsystem (i : Index F H) :
    (∃ j : IntegralIndex F H, j.toIndex = i) ↔
      IsFiniteUnramifiedSubextension H i.L.toIntermediateField := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.unramified
  · intro h
    exact ⟨⟨i, h, by rw [maximalUnramifiedExtension_def]; exact le_iSup₂_of_le _ h le_rfl⟩, rfl⟩

section

local notation "B" => HorizontalField H

private theorem restriction_iso {E D : EquivariantGenericCover F H}
    (e : E.alg.obj ≃+* D.alg.obj)
    (hb : ∀ b, e (algebraMap B _ b) = algebraMap B _ b)
    (ha : ∀ a x, e (E.act a x) = D.act a (e x)) : Nonempty (E ≅ D) := by
  let v : E.alg.obj ≃ₐ[B] D.alg.obj := AlgEquiv.ofCommutes e hb
  have hi (a : Fˣ) (x : D.alg.obj) : E.act a (v.symm x) = v.symm (D.act a x) := by
    apply v.injective
    exact (ha _ _).trans ((congrArg (D.act a) (v.apply_symm_apply x)).trans
      (v.apply_symm_apply _).symm)
  exact ⟨⟨⟨v.symm.toAlgHom, hi⟩, ⟨v.toAlgHom, fun a x ↦ (ha a x).symm⟩,
    EquivariantGenericCover.Hom.ext (AlgHom.ext v.symm_apply_apply),
    EquivariantGenericCover.Hom.ext (AlgHom.ext v.apply_symm_apply)⟩⟩

private theorem restriction_inclusion (K J R : Type) [Field K] [Field J] [CommRing R]
    [Algebra K J] [Algebra K R] (h : Function.Bijective (algebraMap K J)) :
    ∃ e : R ≃+* J ⊗[K] R, (∀ x, e x = (1 : J) ⊗ₜ[K] x) ∧
      ∀ b t, algebraMap K J b = t → e (algebraMap K R b) = t ⊗ₜ[K] (1 : R) := by
  let u : R →ₐ[K] J ⊗[K] R := Algebra.TensorProduct.includeRight
  refine ⟨RingEquiv.ofBijective u.toRingHom (Algebra.TensorProduct.includeRight_bijective h),
    fun _ ↦ rfl, fun b t ht ↦ ?_⟩
  exact (u.commutes b).trans (congrArg (fun z' ↦ z' ⊗ₜ[K] (1 : R)) ht)

-- Remove the last base change, which is along coefficientwise identity.
private theorem restriction_self (E : EquivariantGenericCover F H) :
    Nonempty (E ≅ (genericCoverBaseChange F H H).obj E) := by
  let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
  have h (b : B) : algebraMap B B b = b := by
    apply (HorizontalField.toLaurentSeries H).injective
    ext n
    exact Algebra.algebraMap_self_apply ((HorizontalField.toLaurentSeries H b).coeff n)
  obtain ⟨u, hu, hb⟩ := restriction_inclusion B B E.alg.obj
    ⟨(algebraMap B B).injective, fun b ↦ ⟨b, h b⟩⟩
  refine restriction_iso u (fun b ↦ hb b b (h b)) (fun a x ↦ ?_)
  refine (hu _).trans ((congrArg (((genericCoverBaseChange F H H).obj E).act a) (hu x)).trans
    ((genericBaseChangeAct_tmul F (K₂ := H) E a 1 x).trans ?_)).symm
  rw [map_one]

variable (L : Type) [Field L] [Algebra H L] [FiniteDimensional H L] [IsGalois H L]
local notation "D" => HorizontalField L

-- The Galois conjugates of the constants give the lower bound on the degree.
private theorem restriction_degree :
    let _ := (HorizontalField.map (algebraMap H L)).toAlgebra
    Module.finrank H L ≤ Module.finrank B D := by
  let _ := (HorizontalField.map (algebraMap H L)).toAlgebra
  have : Module.Finite B D := finite_horizontal_constants
  let e (σ : Gal(L/H)) : D →ₐ[B] D :=
    { toRingHom := HorizontalField.map σ.toRingHom
      commutes' := fun b ↦ by
        change HorizontalField.map σ.toRingHom (HorizontalField.map (algebraMap H L) b) =
          HorizontalField.map (algebraMap H L) b
        rw [horizontal_map_comp, show σ.toRingHom.comp (algebraMap H L) =
          algebraMap H L from RingHom.ext σ.commutes] }
  have he : Function.Injective e := by
    intro σ τ h
    apply AlgEquiv.ext
    intro x
    have hh := AlgHom.congr_fun h (algebraMap L D x)
    change HorizontalField.map σ.toRingHom (algebraMap L D x) =
      HorizontalField.map τ.toRingHom (algebraMap L D x) at hh
    rw [horizontal_constant_map, horizontal_constant_map] at hh
    exact (algebraMap L D).injective hh
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_le_card_of_injective e he).trans (card_algHom_le_finrank B D D)

private theorem restriction_field :
    ∃ e : B ⊗[H] L ≃+* D, ∀ b x, e (b ⊗ₜ[H] x) =
      HorizontalField.map (algebraMap H L) b * algebraMap L D x := by
  let _ := (HorizontalField.map (algebraMap H L)).toAlgebra
  let _ := ((algebraMap L D).comp (algebraMap H L)).toAlgebra
  have : IsScalarTower H L D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H B D := IsScalarTower.of_algebraMap_eq
    fun x ↦ (horizontal_constant_map (algebraMap H L) x).symm
  have : Module.Finite B D := finite_horizontal_constants
  let e := Algebra.TensorProduct.lift (Algebra.ofId B D) (IsScalarTower.toAlgHom H L D)
    (fun _ _ ↦ Commute.all _ _)
  have he (b : B) (x : L) : e (b ⊗ₜ[H] x) = algebraMap B D b * algebraMap L D x :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have surj : Function.Surjective e.toLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← horizontal_constant_span (K := H) (L := L)]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : B) ⊗ₜ[H] Module.finBasis H L i, ?_⟩
    exact (he _ _).trans (by rw [map_one, one_mul])
  have dim : Module.finrank B (B ⊗[H] L) = Module.finrank B D := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective surj)
    rw [Module.finrank_baseChange]
    exact restriction_degree L
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj
  exact ⟨RingEquiv.ofBijective e.toRingHom ⟨inj, surj⟩, he⟩

private theorem restriction_integer :
    let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
    ∃ e : B ⊗[𝓞 H] 𝓞 L ≃+* D, ∀ b x, e (b ⊗ₜ[𝓞 H] x) =
      HorizontalField.map (algebraMap H L) b * algebraMap L D (x : L) := by
  let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
  have : IsScalarTower (𝓞 H) H B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField L := NumberField.of_module_finite H L
  let e := Algebra.IsPushout.equiv (𝓞 H) H (𝓞 L) L
  let u := Algebra.TensorProduct.cancelBaseChange (𝓞 H) H B B (𝓞 L)
  let v := Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) e
  obtain ⟨w, hw⟩ := restriction_field (H := H) L
  refine ⟨(u.symm.toRingEquiv.trans v.toRingEquiv).trans w, fun b x ↦ ?_⟩
  have he : e ((1 : H) ⊗ₜ[𝓞 H] x) = (x : L) :=
    (Algebra.IsPushout.equiv_tmul _ _ _ _ _ _).trans (by rw [map_one, one_mul])
  change w (v (u.symm (b ⊗ₜ[𝓞 H] x))) = _
  have hv : v (u.symm (b ⊗ₜ[𝓞 H] x)) = b ⊗ₜ[H] e ((1 : H) ⊗ₜ[𝓞 H] x) := by
    dsimp only [u, v]
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rfl
  rw [hv, he, hw]

end

section

local notation "B" => HorizontalField H
variable (i : IntegralIndex F H) (A : IntegralAlgebra i)
local notation "Q" => (Fˣ ⧸ i.U.toSubgroup)
local notation "D" => HorizontalField i.L

private theorem restriction_split :
    let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
    ∃ e : B ⊗[𝓞 H] A.obj.V.unop.obj ≃+* (Q → D),
      ∀ b x q, e (b ⊗ₜ[𝓞 H] x) q =
        HorizontalField.map (algebraMap H i.L) ((horizontalLogEquiv c).symm b) *
          algebraMap i.L D (A.split x q : i.L) := by
  classical
  let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
  have : IsScalarTower (𝓞 H) H B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ := Fintype.ofFinite Q
  let u := Algebra.TensorProduct.congr (horizontalLogEquiv c).symm A.split
  let v := Algebra.TensorProduct.piRight (𝓞 H) B B (fun _ : Q ↦ 𝓞 i.L)
  obtain ⟨w, hw⟩ := restriction_integer (H := H) i.L
  refine ⟨(u.toRingEquiv.trans v.toRingEquiv).trans (RingEquiv.piCongrRight fun _ ↦ w),
    fun b x q ↦ ?_⟩
  have hu : u (b ⊗ₜ[𝓞 H] x) = (horizontalLogEquiv c).symm b ⊗ₜ[𝓞 H] A.split x :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  change w (v (u (b ⊗ₜ[𝓞 H] x)) q) = _
  rw [hu]
  exact hw _ _

private theorem restriction_action (a : Fˣ) (b : B) (x : A.obj.V.unop.obj) :
    let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
    let E := (restrictToHorizontal M).obj ((pullbackToQuotient M).obj A.obj)
    E.act a (TensorProduct.tmul (𝓞 H) (M := B) (N := A.obj.V.unop.obj) b x) =
      TensorProduct.tmul (𝓞 H) (M := B) (N := A.obj.V.unop.obj) (horizontalActionEquiv c a b)
        ((A.obj.ρ a).asHom.unop.hom.hom x) := by
  let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
  refine (restrictToHorizontal_obj_act M ((pullbackToQuotient M).obj A.obj) a
    (TensorProduct.tmul (𝓞 H) (M := B) (N := A.obj.V.unop.obj) b x)).trans ?_
  have h : (horizontalActionTestHom M a).hom.toRingHom b = horizontalActionEquiv c a b := by
    rw [horizontalActionTestHom_hom, horizontalActionHom_toRingHom]
    rfl
  exact congrArg (fun t : B ↦ t ⊗ₜ[𝓞 H] (A.obj.ρ a).asHom.unop.hom.hom x) h

private theorem restriction_log (a : Fˣ) (b : B) :
    (horizontalLogEquiv c).symm (horizontalActionEquiv c a b) =
      zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) ((horizontalLogEquiv c).symm b) := by
  apply (horizontalLogEquiv c).injective
  rw [AlgEquiv.apply_symm_apply, horizontalLogEquiv_intertwines_zScale,
    AlgEquiv.apply_symm_apply]

private theorem restriction_compare (T : Arithmetic Ω i.toIndex) :
    let E := (restrictToHorizontal M).obj ((pullbackToQuotient M).obj A.obj)
    Nonempty ((horizontalToArithmeticGeneric c).obj E ≅ T.level.cover) := by
  let _ : Algebra (𝓞 H) B := (horizontalTest H).algebraMapB.toAlgebra
  let E := (restrictToHorizontal M).obj ((pullbackToQuotient M).obj A.obj)
  let R := B ⊗[𝓞 H] A.obj.V.unop.obj
  obtain ⟨v, hv⟩ := restriction_split (c := c) i A
  let e : R ≃+* T.level.cover.alg.obj := v.trans T.split.symm
  have he (b : B) (x : A.obj.V.unop.obj) (q : Q) :
      T.split (e (b ⊗ₜ[𝓞 H] x)) q =
        HorizontalField.map (algebraMap H i.L) ((horizontalLogEquiv c).symm b) *
          algebraMap i.L D (A.split x q : i.L) :=
    (congrFun (T.split.apply_symm_apply _) q).trans (hv b x q)
  refine restriction_iso (E := (horizontalToArithmeticGeneric c).obj E)
    ((LogCoordAlg.ringEquiv c E).trans e) (fun b ↦ ?_) (fun a t ↦ ?_)
  · apply T.split.injective
    funext q
    refine (he (horizontalLogEquiv c b) 1 q).trans ?_
    rw [AlgEquiv.symm_apply_apply, map_one, Pi.one_apply, T.base]
    exact (congrArg (_ * ·) (map_one (algebraMap i.L D))).trans (mul_one _)
  · suffices ∀ y : R, e (E.act a y) = T.level.cover.act a (e y) from this (LogCoordAlg.val t)
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b x =>
      apply T.split.injective
      funext q
      refine (congrArg (fun y ↦ T.split (e y) q) (restriction_action M i A a b x)).trans ?_
      rw [he, T.action, he, A.descent, restriction_log, horizontal_map_scale,
        map_mul, AlgEquiv.commutes]
      rfl
    | add x y hx hy =>
      exact (congrArg e (map_add (E.act a) x y)).trans ((map_add e _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((map_add (T.level.cover.act a) _ _).symm.trans
          (congrArg (T.level.cover.act a) (map_add e x y).symm))))

end

/-- Paper: Complete IV.1.10.2, p. 406. Levelwise pullback (IV.1.10.1.1) to (IV.1.10.2.1). -/
theorem arithmetic_restriction (i : IntegralIndex F H) (A : IntegralAlgebra i)
    (T : Arithmetic Ω i.toIndex) :
    Nonempty ((restrictIntegralToGeneric M H).obj ((pullbackToQuotient M).obj A.obj) ≅
      T.level.cover) := by
  let E := (restrictToHorizontal M).obj ((pullbackToQuotient M).obj A.obj)
  obtain ⟨u⟩ := restriction_self ((horizontalToArithmeticGeneric c).obj E)
  obtain ⟨v⟩ := restriction_compare M Ω i A T
  exact ⟨u.symm ≪≫ v⟩

/-- Paper: Complete IV.1.10.2, p. 406. An open finite-index subgroup of the lift group. -/
structure GeometricIndex (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] where
  J : OpenSubgroup (ScalarLift F H)
  finite : Finite (ScalarLift F H ⧸ J.toSubgroup)

/-- Paper: Complete IV.1.10.2, p. 406. U is the image of J on scalars. -/
@[expose] def image (i : GeometricIndex F H) : Subgroup Fˣ :=
  i.J.toSubgroup.map (ScalarLift.proj F H)

/-- Paper: Complete IV.1.10.2, p. 406. The scalar image still has finite index. -/
theorem image_finite (i : GeometricIndex F H) : Finite (Fˣ ⧸ image i) := by
  let : Finite (ScalarLift F H ⧸ i.J.toSubgroup) := i.finite
  let f := QuotientGroup.map i.J.toSubgroup (image i) (ScalarLift.proj F H)
    (Subgroup.le_comap_map _ _)
  apply Finite.of_surjective f
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (image i) y
  obtain ⟨x, rfl⟩ := ScalarLift.proj_surjective F H a
  exact ⟨QuotientGroup.mk x, rfl⟩

/-- Paper: Complete IV.1.10.2, p. 406. The integer n determined by J ∩ I_z = n I_z,
with multiplication by n written as powering. -/
structure Ramification (i : GeometricIndex F H) where
  n : ℕ+
  intersection : ∀ x : ParameterInertia H,
    ParameterInertia.toScalarLift F H x ∈ i.J ↔ ∃ y : ParameterInertia H, y ^ (n : ℕ) = x

section

private def inertiaCoord (H : Type) [Field H] [NumberField H] (n : ℕ+) :
    ParameterInertia H →* (AlgebraicClosure H)ˣ where
  toFun x := x.coord n
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem inertia_coord_one_iff_power (n : ℕ+) (x : ParameterInertia H) :
    inertiaCoord H n x = 1 ↔ ∃ y : ParameterInertia H, y ^ (n : ℕ) = x := by
  constructor
  · intro hx
    let y : ParameterInertia H :=
      { coord := fun m ↦ ⟨x.coord (n * m), (mem_rootsOfUnity _ _).mpr
          ((x.compat n m).trans hx)⟩
        compat := fun m d ↦ by
          change (x.coord (n * (m * d)) : kˣ) ^ (d : ℕ) = x.coord (n * m)
          rw [← mul_assoc, x.compat] }
    refine ⟨y, ParameterInertia.ext (funext fun m ↦ Subtype.ext ?_)⟩
    change inertiaCoord H m (y ^ (n : ℕ)) = inertiaCoord H m x
    rw [map_pow]
    exact (congrArg (fun j : ℕ+ ↦ (x.coord j : kˣ) ^ (n : ℕ)) (mul_comm n m)).trans
      (x.compat m n)
  · rintro ⟨y, rfl⟩
    rw [map_pow]
    exact (mem_rootsOfUnity _ _).mp (y.coord n).property

private theorem inertia_open_contains_coordinate_kernel (S : Subgroup (ParameterInertia H))
    (hS : IsOpen (S : Set (ParameterInertia H))) :
    ∃ m : ℕ+, (inertiaCoord H m).ker ≤ S := by
  classical
  let _ : TopologicalSpace kˣ := ⊥
  have : DiscreteTopology kˣ := ⟨rfl⟩
  let incl (x : ParameterInertia H) (n : ℕ+) := inertiaCoord H n x
  have h₀ := hS.mem_nhds S.one_mem
  obtain ⟨W, hW, hsub⟩ := (mem_nhds_induced incl 1 (S : Set (ParameterInertia H))).mp h₀
  rw [nhds_pi] at hW
  obtain ⟨A, V, hV, hW⟩ := Filter.mem_pi'.mp hW
  refine ⟨∏ a ∈ A, a, fun x hx ↦ hsub (hW ?_)⟩
  intro a ha
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem id ha
  change (∏ b ∈ A, b) = a * d at hd
  have h := x.compat a d
  change (x.coord (∏ b ∈ A, b) : kˣ) = 1 at hx
  change (x.coord a : kˣ) ∈ V a
  rw [← h, ← hd, hx, one_pow]
  exact mem_of_mem_nhds (hV a)

end

/-- Paper: Complete IV.1.10.2, p. 406. Every open finite-index J gives a ramification level. -/
theorem ramification_exists (i : GeometricIndex F H) : Nonempty (Ramification i) := by
  let j := ParameterInertia.toScalarLift F H
  let S := i.J.toSubgroup.comap j.toMonoidHom
  have hopen : IsOpen (S : Set (ParameterInertia H)) := j.continuous_toFun.isOpen_preimage _ i.J.isOpen'
  obtain ⟨m, hm⟩ := inertia_open_contains_coordinate_kernel S hopen
  let p := inertiaCoord H m
  let B := S.map p
  have hp (x) : p x ∈ rootsOfUnity (m : ℕ) k := (x.coord m).property
  have hB : B ≤ rootsOfUnity (m : ℕ) k := by
    rintro _ ⟨x, _, rfl⟩
    exact hp x
  have : Finite B := Finite.of_injective (Subgroup.inclusion hB) (Subgroup.inclusion_injective hB)
  let d : ℕ+ := ⟨Nat.card B, Nat.card_pos⟩
  have hd : (d : ℕ) ∣ (m : ℕ) :=
    (Subgroup.card_dvd_of_le hB).trans (TauCeti.card_rootsOfUnity_dvd (R := k) (m : ℕ))
  obtain ⟨n, hn⟩ := hd
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ m.ne_zero (by rw [hn, h, mul_zero])
  let nPos : ℕ+ := ⟨n, hnpos⟩
  have hmul : nPos * d = m := by
    apply Subtype.ext
    exact (Nat.mul_comm _ _).trans hn.symm
  have heq : B = rootsOfUnity (d : ℕ) k := by
    apply Subgroup.eq_of_le_of_card_ge
    · intro b hb
      exact (mem_rootsOfUnity _ _).mpr
        (congrArg Subtype.val (@pow_card_eq_one' B _ ⟨b, hb⟩))
    · exact _root_.card_rootsOfUnity k (d : ℕ)
  refine ⟨⟨nPos, fun x ↦ ?_⟩⟩
  change x ∈ S ↔ _
  have hx : x ∈ S ↔ p x ∈ B := by
    constructor
    · exact fun h ↦ ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have hker : x * y⁻¹ ∈ p.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using S.mul_mem (hm hker) hy
  rw [hx, heq, mem_rootsOfUnity]
  change (x.coord m : kˣ) ^ (d : ℕ) = 1 ↔ _
  rw [← hmul, x.compat]
  exact inertia_coord_one_iff_power nPos x

variable {i : GeometricIndex F H}

/-- Paper: Complete IV.1.10.2, p. 406. Independence of the chosen lift in J. -/
theorem coord_independent (r : Ramification i) (x y : ScalarLift F H)
    (hx : x ∈ i.J) (hy : y ∈ i.J) (h : x.scalar = y.scalar) :
    x.coord r.n = y.coord r.n := by
  have hxy : x * y⁻¹ ∈ (ScalarLift.proj F H).ker := by
    change x.scalar * y.scalar⁻¹ = 1
    rw [h, mul_inv_cancel]
  rw [← (ParameterInertia.toScalarLift_spec F H).2.1] at hxy
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, rfl⟩ := (r.intersection u).mp (hu.symm ▸ i.J.mul_mem hx (i.J.inv_mem hy))
  let nth : ParameterInertia H →* (AlgebraicClosure H)ˣ :=
    { toFun w := w.coord r.n
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hpow : nth (v ^ (r.n : ℕ)) = 1 :=
    (map_pow nth v _).trans ((mem_rootsOfUnity _ _).mp (v.coord r.n).property)
  exact mul_inv_eq_one.mp
    ((congrArg (fun s : ScalarLift F H ↦ s.coord r.n) hu.symm).trans hpow)

/-- Paper: Complete IV.1.10.2, p. 406. The character c_n on U and the chosen sheet. -/
structure Character (i : GeometricIndex F H) extends Ramification i where
  cn : image i →* kˣ
  lifts : ∀ x : ScalarLift F H, ∀ h : x ∈ i.J, cn ⟨x.scalar, x, h, rfl⟩ = x.coord n

/-- Paper: Complete IV.1.10.2, p. 406. The compatible coordinates induce a homomorphism. -/
theorem character_exists (i : GeometricIndex F H) : Nonempty (Character i) := by
  obtain ⟨r⟩ := ramification_exists i
  have hl (a : image i) : ∃ x : ScalarLift F H, x ∈ i.J ∧ x.scalar = a.val := a.property
  choose lift hmem hscalar using hl
  let c : image i →* kˣ :=
    { toFun := fun a ↦ (lift a).coord r.n
      map_one' := by
        have h : (lift 1).scalar = (1 : ScalarLift F H).scalar := hscalar 1
        exact coord_independent r (lift 1) 1 (hmem 1) i.J.one_mem h
      map_mul' := fun a b ↦ by
        have h : (lift (a * b)).scalar = (lift a * lift b).scalar := by
          change (lift (a * b)).scalar = (lift a).scalar * (lift b).scalar
          rw [hscalar, hscalar, hscalar]
          rfl
        exact coord_independent r (lift (a * b)) (lift a * lift b) (hmem (a * b))
          (i.J.mul_mem (hmem a) (hmem b)) h }
  refine ⟨⟨r, c, fun x hx ↦ ?_⟩⟩
  let a : image i := ⟨x.scalar, x, hx, rfl⟩
  exact coord_independent r (lift a) x (hmem a) hx (hscalar a)

/-- Paper: Complete IV.1.10.2, p. 406. The chosen coordinate is an nth root of the scalar. -/
theorem Character.power (χ : Character i) (d : image i) :
    χ.cn d ^ (χ.n : ℕ) = Units.map (groundToAlgClosure F H).toMonoidHom d.val := by
  obtain ⟨d, x, hx, rfl⟩ := d
  refine (congrArg (fun v : kˣ ↦ v ^ (χ.n : ℕ)) (χ.lifts x hx)).trans ?_
  have h := x.coord_pow 1 χ.n
  rw [one_mul, x.coord_one] at h
  exact h

/-- Paper: Complete IV.1.10.2, p. 406. The stabilizer condition cuts out precisely J. -/
theorem Character.stabilizer (χ : Character i) (x : ScalarLift F H) :
    x ∈ i.J ↔ ∃ h : x.scalar ∈ image i, x.coord χ.n = χ.cn ⟨x.scalar,h⟩ := by
  constructor
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, (χ.lifts x hx).symm⟩
  · rintro ⟨⟨y, hy, hscalar⟩, hcoord⟩
    have hs : y.scalar = x.scalar := hscalar
    have hc : x.coord χ.n = y.coord χ.n := hcoord.trans
      ((congrArg χ.cn (Subtype.ext hs.symm)).trans (χ.lifts y hy))
    have hxy : x * y⁻¹ ∈ (ScalarLift.proj F H).ker := by
      change x.scalar * y.scalar⁻¹ = 1
      rw [hs, mul_inv_cancel]
    rw [← (ParameterInertia.toScalarLift_spec F H).2.1] at hxy
    obtain ⟨u, hu⟩ := hxy
    have hzero : inertiaCoord H χ.n u = 1 :=
      (congrArg (fun γ : ScalarLift F H ↦ γ.coord χ.n) hu).trans
        (mul_inv_eq_one.mpr hc)
    have hmem := (χ.intersection u).mpr ((inertia_coord_one_iff_power χ.n u).mp hzero)
    change (ParameterInertia.toScalarLift F H).toMonoidHom u ∈ i.J at hmem
    rw [hu] at hmem
    change x ∈ i.J.toSubgroup
    simpa only [inv_mul_cancel_right] using i.J.mul_mem hmem hy

/-- Paper: Complete IV.1.10.2, p. 406. The cover (IV.1.10.2.2) in equivariant algebra
coordinates. Restriction to the identity sheet is a map to k((y)). Its translates
identify the whole algebra with the U-equivariant functions on D, the induced cover.
Continuity and the values on constants and the parameter specify z ↦ yⁿ. -/
structure Geometric (r : CompatibleZRoots k Ω) (i : GeometricIndex F H) where
  χ : Character i
  level : Pointed (genericFiberFunctor F H k Ω)
  restrict : level.cover.alg.obj →+* HorizontalField k
  base : Continuous (restrict.comp (algebraMap (HorizontalField k) level.cover.alg.obj))
  constants : ∀ b : k, restrict (algebraMap (HorizontalField k) _
    (algebraMap k (HorizontalField k) b)) = algebraMap k _ b
  power : restrict (algebraMap (HorizontalField k) _ z) = z ^ (χ.n : ℕ)
  unitAction : ∀ (a : image i) t,
    restrict (level.cover.act a.val t) = zScaleEquiv (χ.cn a) (restrict t)
  induced : ∀ f : Fˣ → HorizontalField k,
    (∀ (a : image i) d, f (a.val * d) = zScaleEquiv (χ.cn a) (f d)) →
      ∃! t, ∀ d : Fˣ, restrict (level.cover.act d t) = f d
  embedding : HorizontalField k →+* Ω
  root : embedding z = r.root χ.n
  marked : ∀ t,
    letI := ((algebraMap (HorizontalField k) Ω).comp
      (HorizontalField.map (algebraMap k k))).toAlgebra
    let x : level.cover.alg.obj →ₐ[HorizontalField k] Ω := level.sheet
    x t = embedding (restrict t)

variable (r : CompatibleZRoots (AlgebraicClosure H) Ω)

section

open scoped LaurentSeries nonZeroDivisors Polynomial RatFunc in
private theorem horizontal_continuous_ext {K : Type} [Field K]
    {f g : HorizontalField K →+* HorizontalField K} (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ b : K, f (algebraMap K _ b) = g (algebraMap K _ b))
    (hz : f (HorizontalField.ofPowerSeries K PowerSeries.X) =
      g (HorizontalField.ofPowerSeries K PowerSeries.X)) : f = g := by
  let p : RatFunc K →+* HorizontalField K := algebraMap (RatFunc K) (LaurentSeries K)
  have hd : DenseRange p := LaurentSeries.coe_range_dense
  refine RingHom.ext (congrFun (hd.equalizer hf hg ?_))
  suffices h : f.comp p = g.comp p from congrArg (fun u : RatFunc K →+* HorizontalField K ↦
    (u : RatFunc K → HorizontalField K)) h
  apply IsLocalization.ringHom_ext (K[X]⁰)
  apply Polynomial.ringHom_ext
  · intro b
    change f (p (algebraMap K[X] (RatFunc K) (Polynomial.C b))) =
      g (p (algebraMap K[X] (RatFunc K) (Polynomial.C b)))
    change f (((Polynomial.C b : Polynomial K) : RatFunc K) : LaurentSeries K) =
      g (((Polynomial.C b : Polynomial K) : RatFunc K) : LaurentSeries K)
    rw [← RatFunc.coe_coe]
    change f (HorizontalField.ofPowerSeries K (↑(Polynomial.C b))) =
      g (HorizontalField.ofPowerSeries K (↑(Polynomial.C b)))
    rw [Polynomial.coe_C]
    exact hc b
  · change f (p (algebraMap K[X] (RatFunc K) Polynomial.X)) =
      g (p (algebraMap K[X] (RatFunc K) Polynomial.X))
    change f (((Polynomial.X : Polynomial K) : RatFunc K) : LaurentSeries K) =
      g (((Polynomial.X : Polynomial K) : RatFunc K) : LaurentSeries K)
    rw [← RatFunc.coe_coe]
    change f (HorizontalField.ofPowerSeries K (↑(Polynomial.X : Polynomial K))) =
      g (HorizontalField.ofPowerSeries K (↑(Polynomial.X : Polynomial K)))
    rw [Polynomial.coe_X]
    exact hz

private def horizontal_expand (K : Type) [Field K] (n : ℕ+) :
    HorizontalField K →ₐ[K] HorizontalField K :=
  { toRingHom := (HorizontalField.toLaurentSeries K).symm.toRingHom.comp
      ((LaurentSeries.expand K n).toRingHom.comp (HorizontalField.toLaurentSeries K).toRingHom)
    commutes' := fun a ↦ (LaurentSeries.expand K n).commutes a }

private theorem horizontal_expand_apply (K : Type) [Field K] (n : ℕ+) (f : HorizontalField K) :
    HorizontalField.toLaurentSeries K (horizontal_expand K n f) =
      LaurentSeries.expand K n (HorizontalField.toLaurentSeries K f) :=
  (HorizontalField.toLaurentSeries K).apply_symm_apply _

private theorem horizontal_expand_parameter (K : Type) [Field K] (n : ℕ+) :
    horizontal_expand K n (HorizontalField.ofPowerSeries K PowerSeries.X) =
      HorizontalField.ofPowerSeries K PowerSeries.X ^ (n : ℕ) := by
  apply (HorizontalField.toLaurentSeries K).injective
  rw [horizontal_expand_apply, map_pow, HorizontalField.toLaurentSeries_ofPowerSeries,
    HahnSeries.ofPowerSeries_X, LaurentSeries.expand_single, ← RatFunc.single_one_eq_pow, mul_one]

private theorem horizontal_expand_ext {K R : Type} [Field K] [CommRing R] (n : ℕ+)
    (f g : HorizontalField K →+* R)
    (hbase : ∀ b, f (horizontal_expand K n b) = g (horizontal_expand K n b))
    (hz : f (HorizontalField.ofPowerSeries K PowerSeries.X) =
      g (HorizontalField.ofPowerSeries K PowerSeries.X)) : f = g := by
  let e := HorizontalField.toLaurentSeries K
  apply RingHom.ext
  intro v
  let c (j : Fin n) := e.symm (LaurentSeries.contract n (e v) j)
  have hv : (∑ j : Fin n, HorizontalField.ofPowerSeries K PowerSeries.X ^ (j : ℕ) *
      horizontal_expand K n (c j)) = v := by
    apply e.injective
    change (HorizontalField.toLaurentSeries K)
      (∑ j : Fin n, HorizontalField.ofPowerSeries K PowerSeries.X ^ (j : ℕ) *
        horizontal_expand K n (c j)) = _
    simp only [map_sum, map_mul, map_pow, horizontal_expand_apply,
      HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X,
      ← RatFunc.single_one_eq_pow, c]
    exact LaurentSeries.sum_single_mul_expand_contract n (e v)
  rw [← hv]
  simp only [map_sum, map_mul, map_pow, hz, hbase]

private theorem geometric_base_expand (T : Geometric Ω r i) :
    T.restrict.comp (algebraMap (HorizontalField k) T.level.cover.alg.obj) =
      (horizontal_expand k T.χ.n).toRingHom :=
  horizontal_continuous_ext T.base (show Continuous (LaurentSeries.expand k T.χ.n) from
    LaurentSeries.continuous_expand T.χ.n)
    (fun a ↦ (T.constants a).trans ((horizontal_expand k T.χ.n).commutes a).symm)
    (T.power.trans (horizontal_expand_parameter k T.χ.n).symm)

@[instance_reducible] private def geometric_sheet_algebra (K Ω : Type) [Field K] [Field Ω]
    [Algebra (HorizontalField K) Ω] : Algebra (HorizontalField K) Ω :=
  ((algebraMap (HorizontalField K) Ω).comp (HorizontalField.map (algebraMap K K))).toAlgebra

private theorem horizontal_map_self_apply {K : Type} [Field K] (b : HorizontalField K) :
    HorizontalField.map (algebraMap K K) b = b := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  exact Algebra.algebraMap_self_apply ((HorizontalField.toLaurentSeries K b).coeff n)

private theorem geometric_embedding_base (T : Geometric Ω r i) (b : HorizontalField k) :
    T.embedding (horizontal_expand k T.χ.n b) = algebraMap (HorizontalField k) Ω b := by
  let pt : @AlgHom (HorizontalField k) T.level.cover.alg.obj Ω _ _ _ _
    (geometric_sheet_algebra k Ω) := T.level.sheet
  have h := DFunLike.congr_fun (geometric_base_expand Ω r T) b
  change T.restrict (algebraMap (HorizontalField k) T.level.cover.alg.obj b) =
    horizontal_expand k T.χ.n b at h
  rw [← h, ← T.marked]
  have hc := algHomWith_commutes (geometric_sheet_algebra k Ω) pt b
  change pt (algebraMap (HorizontalField k) T.level.cover.alg.obj b) =
    algebraMap (HorizontalField k) Ω (HorizontalField.map (algebraMap k k) b) at hc
  rwa [horizontal_map_self_apply] at hc

end

section

open Classical in
private theorem geometric_supported (T : Geometric Ω r i) (v : HorizontalField k) :
    ∃ t, ∀ d,
      T.restrict (T.level.cover.act d t) =
        if h : d ∈ image i then zScaleEquiv (T.χ.cn ⟨d, h⟩) v else 0 := by
  classical
  let f (d : Fˣ) := if h : d ∈ image i then zScaleEquiv (T.χ.cn ⟨d, h⟩) v else 0
  have h (a : image i) (d : Fˣ) :
      f (a.val * d) = zScaleEquiv (T.χ.cn a) (f d) := by
    by_cases hd : d ∈ image i
    · have had := (image i).mul_mem a.property hd
      have he : (⟨a.val * d, had⟩ : image i) = a * ⟨d, hd⟩ := rfl
      simp only [f, dite_eq_left hd, dite_eq_left had, he, map_mul]
      rw [mul_comm (T.χ.cn a) _, horizontal_scale_mul]
    · have had : a.val * d ∉ image i := fun h ↦ hd (((image i).mul_mem_cancel_left a.property).mp h)
      simp only [f, dite_eq_right hd, dite_eq_right had, map_zero]
  exact (T.induced f h).exists

private theorem geometric_restrict_surjective (T : Geometric Ω r i) :
    Function.Surjective T.restrict := by
  classical
  intro v
  obtain ⟨t, ht⟩ := geometric_supported Ω r T v
  refine ⟨t, ?_⟩
  have h := ht 1
  rw [T.level.cover.act_one, dite_eq_left (image i).one_mem] at h
  exact h.trans (by
    change zScaleEquiv (T.χ.cn 1) v = v
    rw [map_one, horizontal_scale_one])

private def geometric_puiseux_embedding (T : Geometric Ω r i) :
    HorizontalField k →+* puiseuxField r :=
    T.embedding.codRestrict (puiseuxField r) (fun v ↦ by
      obtain ⟨t, rfl⟩ := geometric_restrict_surjective Ω r T v
      rw [← T.marked]
      exact finiteEtale_algHom_mem_puiseuxField H r T.level.cover.alg T.level.sheet t)

private theorem geometric_puiseux_base (T : Geometric Ω r i) (f : HorizontalField k) :
    geometric_puiseux_embedding Ω r T
      (T.restrict (algebraMap (HorizontalField k) T.level.cover.alg.obj f)) =
        algebraMap (HorizontalField k) (puiseuxField r) f := by
  let pt : @AlgHom (HorizontalField k) T.level.cover.alg.obj Ω _ _ _ _
    (geometric_sheet_algebra k Ω) := T.level.sheet
  apply Subtype.ext
  change T.embedding (T.restrict (algebraMap (HorizontalField k) T.level.cover.alg.obj f)) =
    algebraMap (HorizontalField k) Ω f
  rw [← T.marked]
  have hc := algHomWith_commutes (geometric_sheet_algebra k Ω) pt f
  change pt (algebraMap (HorizontalField k) T.level.cover.alg.obj f) =
    algebraMap (HorizontalField k) Ω (HorizontalField.map (algebraMap k k) f) at hc
  rwa [horizontal_map_self_apply] at hc

private theorem geometric_puiseux_scaled_root (T : Geometric Ω r i) (a : kˣ) :
    (geometric_puiseux_embedding Ω r T (zScaleEquiv a z) : Ω) =
      algebraMap (HorizontalField k) Ω (algebraMap k (HorizontalField k) (a : k)) *
        r.root T.χ.n := by
  rw [zScaleEquiv_X, Algebra.smul_def, map_mul]
  have h := geometric_puiseux_base Ω r T (algebraMap k (HorizontalField k) (a : k))
  rw [T.constants] at h
  rw [h]
  exact congrArg (_ * ·) T.root

private theorem geometric_sheet_fixed_iff (T : Geometric Ω r i) (x : ScalarLift F H) :
    geomGenericPointAct F H r T.level.cover x T.level.sheet = T.level.sheet ↔
      ∀ t, geometric_puiseux_embedding Ω r T (T.restrict (T.level.cover.act x.scalar t)) =
        puiseuxAut F H r x (geometric_puiseux_embedding Ω r T (T.restrict t)) := by
  let E := T.level.cover
  let emb := geometric_puiseux_embedding Ω r T
  let pt : @AlgHom (HorizontalField k) E.alg.obj Ω _ _ _ _
    (geometric_sheet_algebra k Ω) := T.level.sheet
  let φ := puiseuxAut F H r x
  constructor
  · intro h t
    have ht := congrArg (fun p : @AlgHom (HorizontalField k) T.level.cover.alg.obj Ω _ _ _ _
      (geometric_sheet_algebra k Ω) ↦ p t) h
    change (φ.symm ⟨pt (E.act x.scalar t), _⟩ : Ω) = pt t at ht
    have heval (u : E.alg.obj) : (emb (T.restrict u) : Ω) = pt u := (T.marked u).symm
    exact φ.symm_apply_eq.mp (Subtype.ext (by
      rw [heval]
      exact (congrArg (fun y : puiseuxField r ↦ (φ.symm y : Ω))
        (Subtype.ext (heval (E.act x.scalar t)))).trans ht))
  · intro h
    apply algHomWith_ext (geometric_sheet_algebra k Ω)
    intro t
    change (φ.symm ⟨pt (E.act x.scalar t), _⟩ : Ω) = pt t
    have heval (u : E.alg.obj) : (emb (T.restrict u) : Ω) = pt u := (T.marked u).symm
    exact (congrArg (fun y : puiseuxField r ↦ (φ.symm y : Ω))
      (Subtype.ext (heval (E.act x.scalar t)).symm)).trans
      ((congrArg Subtype.val (φ.symm_apply_eq.mpr (h t))).trans (heval t))

end

/-- Paper: Complete IV.1.10.2, p. 406. The compatible scalar lifts preserving the sheet
are exactly J. -/
theorem geometric_stabilizer (T : Geometric Ω r i) (x : ScalarLift F H) :
    geomGenericPointAct F H r T.level.cover x T.level.sheet = T.level.sheet ↔ x ∈ i.J := by
  classical
  let B := HorizontalField k
  let E := T.level.cover
  let φ := puiseuxAut F H r x
  let incl := algebraMap (HorizontalField k) Ω
  let b := T.restrict.comp (algebraMap B E.alg.obj)
  let emb := geometric_puiseux_embedding Ω r T
  have hemb (f : B) : emb (b f) = algebraMap B (puiseuxField r) f :=
    geometric_puiseux_base Ω r T f
  have hroot : (emb z : Ω) = r.root T.χ.n := T.root
  have hscale (a : kˣ) : (emb (zScaleEquiv a z) : Ω) =
      incl (algebraMap k B (a : k)) * r.root T.χ.n := geometric_puiseux_scaled_root Ω r T a
  have hφ : (φ (emb z) : Ω) = incl (algebraMap k B (x.coord T.χ.n : k)) * r.root T.χ.n := by
    exact (congrArg (fun t : puiseuxField r ↦ (φ t : Ω)) (Subtype.ext hroot)).trans
      ((puiseuxAut_spec F H r x).2 T.χ.n)
  rw [geometric_sheet_fixed_iff Ω r T x, T.χ.stabilizer]
  constructor
  · intro h
    have hx : x.scalar ∈ image i := by
      by_contra hn
      obtain ⟨t, ht⟩ := geometric_supported Ω r T 1
      have h₁ := ht 1
      rw [E.act_one, dite_eq_left (image i).one_mem, map_one] at h₁
      have h₂ := ht x.scalar
      rw [dite_eq_right hn] at h₂
      have he := h t
      rw [h₁, h₂, map_zero, map_one, map_one] at he
      exact zero_ne_one he
    let a : image i := ⟨x.scalar, hx⟩
    refine ⟨hx, ?_⟩
    obtain ⟨t, ht⟩ := geometric_restrict_surjective Ω r T z
    have he := congrArg Subtype.val (h t)
    rw [show x.scalar = a.val from rfl, T.unitAction, ht, hscale, hφ] at he
    have hz : r.root T.χ.n ≠ 0 := by
      rw [← T.root]
      exact (map_ne_zero_iff T.embedding T.embedding.injective).mpr
        (by
          intro h
          have h' := congrArg (HorizontalField.toLaurentSeries k) h
          rw [HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X, map_zero] at h'
          exact one_ne_zero (by
            simpa only [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using
              congrArg (fun q : LaurentSeries k ↦ q.coeff (1 : ℤ)) h'))
    exact Units.ext ((algebraMap k B).injective (incl.injective (mul_right_cancel₀ hz he.symm)))
  · rintro ⟨hx, hc⟩ t
    let a : image i := ⟨x.scalar, hx⟩
    change emb (T.restrict (E.act a.val t)) = φ (emb (T.restrict t))
    rw [T.unitAction]
    have hbase (f : B) : zScaleEquiv (T.χ.cn a) (b f) =
        b (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom x.scalar) f) := by
      change zScaleEquiv (T.χ.cn a) (T.restrict (algebraMap B _ f)) = _
      rw [← T.unitAction, E.act_algebraMap]
      rfl
    have h : emb.comp (zScaleEquiv (T.χ.cn a)).toRingHom = φ.toRingHom.comp emb := by
      apply horizontal_expand_ext T.χ.n
      · intro f
        have hb := DFunLike.congr_fun (geometric_base_expand Ω r T) f
        change b f = horizontal_expand k T.χ.n f at hb
        rw [← hb]
        change emb (zScaleEquiv (T.χ.cn a) (b f)) = φ (emb (b f))
        rw [hbase, hemb, hemb, (puiseuxAut_spec F H r x).1]
      · apply Subtype.ext
        change (emb (zScaleEquiv (T.χ.cn a) z) : Ω) = (φ (emb z) : Ω)
        rw [hscale, hφ, hc]
    exact DFunLike.congr_fun h (T.restrict t)

section

private theorem inertia_coord_surjective (n : ℕ+) (a : rootsOfUnity (n : ℕ) k) :
    ∃ x : ParameterInertia H, inertiaCoord H n x = a := by
  have hroot (m : ℕ) (x : kˣ) : ∃ y : kˣ, y ^ (m + 1) = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.succ_pos m)
    have hy₀ : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (hy.symm.trans (zero_pow (Nat.succ_ne_zero m)))
    exact ⟨Units.mk0 y hy₀, Units.ext hy⟩
  choose root hroot using hroot
  let B : ℕ → kˣ := Nat.rec (a : kˣ) root
  let b (m : ℕ+) := B m ^ ((m : ℕ).factorial / (m : ℕ))
  have step (m : ℕ) : B (m + 1) ^ (m + 1) = B m := hroot m (B m)
  have stable (m : ℕ+) (s : ℕ) (hms : (m : ℕ) ≤ s) :
      B s ^ (s.factorial / (m : ℕ)) = b m := by
    induction s, hms using Nat.le_induction with
    | base => rfl
    | succ s hms ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial m.pos hms),
        pow_mul, step, ih]
  have hb : b 1 = a := step 0
  have hcompat (m d : ℕ+) : b (m * d) ^ (d : ℕ) = b m := by
    let s := (m : ℕ) * (d : ℕ)
    change (B s ^ (s.factorial / s)) ^ (d : ℕ) = b m
    have hsd : s ∣ s.factorial := Nat.dvd_factorial (m * d).pos (le_refl s)
    have hmul : s.factorial / s * (d : ℕ) = s.factorial / (m : ℕ) := by
      calc
        _ = (s * (s.factorial / s)) / (m : ℕ) := by
          change _ = (((m : ℕ) * (d : ℕ)) * (s.factorial / s)) / (m : ℕ)
          rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ m.pos, Nat.mul_comm]
        _ = _ := by rw [Nat.mul_div_cancel' hsd]
    rw [← pow_mul, hmul, stable m s (Nat.le_mul_of_pos_right _ d.pos)]
  have hp (m : ℕ+) : b m ^ (m : ℕ) = a := by
    have h := hcompat 1 m
    rwa [one_mul, hb] at h
  let x : ParameterInertia H :=
    { coord := fun m ↦ ⟨b m ^ (n : ℕ), (mem_rootsOfUnity _ _).mpr (by
        rw [← pow_mul, mul_comm, pow_mul, hp]
        exact (mem_rootsOfUnity _ _).mp a.property)⟩
      compat := fun m d ↦ by
        change (b (m * d) ^ (n : ℕ)) ^ (d : ℕ) = b m ^ (n : ℕ)
        rw [← pow_mul, Nat.mul_comm (n : ℕ) (d : ℕ), pow_mul, hcompat] }
  exact ⟨x, hp n⟩

end

section

private theorem geometric_evals_injective (T : Geometric Ω r i) :
    Function.Injective (fun t (d : Fˣ) ↦ T.restrict (T.level.cover.act d t)) := by
  intro t u h
  let f (d : Fˣ) := T.restrict (T.level.cover.act d t)
  have hf (a : image i) (d : Fˣ) :
      f (a.val * d) = zScaleEquiv (T.χ.cn a) (f d) := by
    change T.restrict (T.level.cover.act (a.val * d) t) = _
    rw [mul_comm, T.level.cover.act_mul, T.unitAction]
  obtain ⟨v, _, hv⟩ := T.induced f hf
  exact (hv t (fun _ ↦ rfl)).trans (hv u (fun d ↦ (congrFun h d).symm)).symm

private theorem horizontal_expand_scale {K : Type} [Field K] (n : ℕ+) (a : Kˣ) :
    (horizontal_expand K n).toRingHom.comp (zScaleEquiv (a ^ (n : ℕ))).toRingHom =
      (zScaleEquiv a).toRingHom.comp (horizontal_expand K n).toRingHom := by
  apply horizontal_continuous_ext
  · exact (LaurentSeries.continuous_expand n).comp (zScaleEquiv_continuous _)
  · exact (zScaleEquiv_continuous _).comp (LaurentSeries.continuous_expand n)
  · intro t
    change horizontal_expand K n (zScaleEquiv (a ^ (n : ℕ)) (algebraMap K _ t)) =
      zScaleEquiv a (horizontal_expand K n (algebraMap K _ t))
    rw [(zScaleEquiv _).commutes, (horizontal_expand K n).commutes, (zScaleEquiv _).commutes]
  · let zK := HorizontalField.ofPowerSeries K PowerSeries.X
    change horizontal_expand K n (zScaleEquiv (a ^ (n : ℕ)) zK) =
      zScaleEquiv a (horizontal_expand K n zK)
    rw [zScaleEquiv_X, horizontal_expand_parameter, map_pow, zScaleEquiv_X,
      Algebra.smul_def, Algebra.smul_def, map_mul, (horizontal_expand K n).commutes,
      horizontal_expand_parameter, mul_pow, ← map_pow, Units.val_pow_eq_pow_val, map_pow]

private theorem geometric_ramification_dvd {i' : GeometricIndex F H} (h : i'.J ≤ i.J)
    (s : Ramification i) (s' : Ramification i') : (s.n : ℕ) ∣ (s'.n : ℕ) := by
  have : NeZero (s.n : ℕ) := ⟨s.n.ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (s.n : ℕ)
  let a : rootsOfUnity (s.n : ℕ) k := ⟨Units.mk0 ω (hω.ne_zero s.n.ne_zero),
    (mem_rootsOfUnity _ _).mpr (Units.ext hω.pow_eq_one)⟩
  obtain ⟨x, hx⟩ := inertia_coord_surjective s.n a
  have hx' := (s'.intersection (x ^ (s'.n : ℕ))).mpr ⟨x, rfl⟩
  have he := (inertia_coord_one_iff_power s.n (x ^ (s'.n : ℕ))).mpr
    ((s.intersection _).mp (h hx'))
  rw [map_pow, hx] at he
  exact hω.dvd_of_pow_eq_one _ (congrArg Units.val he)

private theorem geometric_parameter_transition {i' : GeometricIndex F H}
    (T : Geometric Ω r i) (T' : Geometric Ω r i') (d : ℕ+) (hd : T.χ.n * d = T'.χ.n) :
    (horizontal_expand k d).toRingHom.comp (horizontal_expand k T.χ.n).toRingHom =
      (horizontal_expand k T'.χ.n).toRingHom := by
  have hn : (T.χ.n : ℕ) * (d : ℕ) = (T'.χ.n : ℕ) := congrArg PNat.val hd
  apply horizontal_continuous_ext
  · exact (LaurentSeries.continuous_expand d).comp (LaurentSeries.continuous_expand T.χ.n)
  · exact LaurentSeries.continuous_expand T'.χ.n
  · intro a
    change horizontal_expand k d (horizontal_expand k T.χ.n (algebraMap k _ a)) =
      horizontal_expand k T'.χ.n (algebraMap k _ a)
    rw [(horizontal_expand k T.χ.n).commutes, (horizontal_expand k d).commutes,
      (horizontal_expand k T'.χ.n).commutes]
  · change horizontal_expand k d (horizontal_expand k T.χ.n z) = horizontal_expand k T'.χ.n z
    rw [horizontal_expand_parameter, map_pow, horizontal_expand_parameter,
      horizontal_expand_parameter, ← pow_mul, mul_comm, hn]

end

section

private def geometric_induced_ring (χ : Character i) : Subring (Fˣ → HorizontalField k) where
  carrier := {f | ∀ (a : image i) d, f (a.val * d) = zScaleEquiv (χ.cn a) (f d)}
  zero_mem' := fun a _ ↦ (map_zero (zScaleEquiv (χ.cn a))).symm
  one_mem' := fun a _ ↦ (map_one (zScaleEquiv (χ.cn a))).symm
  add_mem' := fun {f g} hf hg a d ↦ by
    change f (a.val * d) + g (a.val * d) = zScaleEquiv (χ.cn a) (f d + g d)
    rw [hf, hg, map_add]
  mul_mem' := fun {f g} hf hg a d ↦ by
    change f (a.val * d) * g (a.val * d) = zScaleEquiv (χ.cn a) (f d * g d)
    rw [hf, hg, map_mul]
  neg_mem' := fun {f} hf a d ↦ by
    change -f (a.val * d) = zScaleEquiv (χ.cn a) (-f d)
    rw [hf, map_neg]

private def geometric_induced_base (χ : Character i) :
    HorizontalField k →+* geometric_induced_ring χ :=
  let p := horizontal_expand k χ.n
  let s := Units.map (groundToAlgClosure F H).toMonoidHom
  (RingHom.pi fun d ↦ p.toRingHom.comp (zScaleEquiv (s d)).toRingHom).codRestrict _
    (fun b a d ↦ by
      change p (zScaleEquiv (s (a.val * d)) b) = zScaleEquiv (χ.cn a) (p (zScaleEquiv (s d) b))
      rw [map_mul, mul_comm, horizontal_scale_mul, ← χ.power a]
      exact DFunLike.congr_fun (horizontal_expand_scale χ.n (χ.cn a)) (zScaleEquiv (s d) b))

private def geometric_induced_shift (χ : Character i) (a : Fˣ) :
    geometric_induced_ring χ →+* geometric_induced_ring χ :=
  (RingHom.pi fun d ↦ (Pi.evalRingHom _ (d * a)).comp (geometric_induced_ring χ).subtype).codRestrict _
    (fun f b d ↦ by
      change f.val (b.val * d * a) = zScaleEquiv (χ.cn b) (f.val (d * a))
      rw [mul_assoc]
      exact f.property b (d * a))

private theorem geometric_induced_surj (χ : Character i)
    (s : (Fˣ ⧸ image i) → ScalarLift F H)
    (hs : ∀ q, QuotientGroup.mk' (image i) (s q).scalar = q) :
    Function.Surjective (fun f : geometric_induced_ring χ ↦ fun q ↦
      (zScaleEquiv ((s q).coord χ.n)).symm (f.val (s q).scalar)) := by
  let Q := Fˣ ⧸ image i
  let m := QuotientGroup.mk' (image i)
  let R := geometric_induced_ring χ
  let a (d : Fˣ) (q : Q) (h : m d = q) : image i :=
    ⟨d * (s q).scalar⁻¹, (QuotientGroup.eq_one_iff _).mp (by
      change m (d * (s q).scalar⁻¹) = 1
      rw [map_mul, map_inv, h, hs, mul_inv_cancel])⟩
  intro t
  let f (d : Fˣ) (q : Q) (h : m d = q) :=
    zScaleEquiv (χ.cn (a d q h)) (zScaleEquiv ((s q).coord χ.n) (t q))
  have hm (b : image i) (d : Fˣ) : m (b.val * d) = m d := by
    rw [map_mul, show m b.val = 1 from (QuotientGroup.eq_one_iff _).mpr b.property, one_mul]
  have hf (b : image i) (d : Fˣ) (q : Q) (h : m d = q) :
      f (b.val * d) q ((hm b d).trans h) = zScaleEquiv (χ.cn b) (f d q h) := by
    have ha' : a (b.val * d) q ((hm b d).trans h) = a d q h * b :=
      Subtype.ext (by
        change (b.val * d) * (s q).scalar⁻¹ = (d * (s q).scalar⁻¹) * b.val
        ac_rfl)
    dsimp only [f]
    rw [ha', map_mul, horizontal_scale_mul]
  let u : R := ⟨fun d ↦ f d (m d) rfl, fun b d ↦ by
    have h : ∀ q (h : m (b.val * d) = q), f (b.val * d) q h =
        zScaleEquiv (χ.cn b) (f d (m d) rfl) := by
      intro q h
      obtain rfl := ((hm b d).symm.trans h)
      exact hf b d (m d) rfl
    exact h _ rfl⟩
  refine ⟨u, funext fun q ↦ ?_⟩
  have h : ∀ q' (h : m (s q).scalar = q'), f (s q).scalar q' h =
      zScaleEquiv ((s q).coord χ.n) (t q) := by
    intro q' h
    obtain rfl := (hs q).symm.trans h
    have hu : a (s q).scalar q h = 1 := Subtype.ext (mul_inv_cancel _)
    dsimp only [f]
    rw [hu, map_one, horizontal_scale_one]
  change (zScaleEquiv ((s q).coord χ.n)).symm (f (s q).scalar (m (s q).scalar) rfl) = _
  rw [h _ rfl, AlgEquiv.symm_apply_apply]

private theorem geometric_induced_split (χ : Character i) :
    ∃ e : geometric_induced_ring χ ≃+* ((Fˣ ⧸ image i) → HorizontalField k),
      ∀ b q, e (geometric_induced_base χ b) q = horizontal_expand k χ.n b := by
  let B := HorizontalField k
  let Q := Fˣ ⧸ image i
  let m := QuotientGroup.mk' (image i)
  let R := geometric_induced_ring χ
  have hl (q : Q) : ∃ x : ScalarLift F H, m x.scalar = q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (image i) q
    obtain ⟨x, hx⟩ := ScalarLift.proj_surjective F H a
    exact ⟨x, congrArg m hx⟩
  choose s hs using hl
  let a (d : Fˣ) (q : Q) (h : m d = q) : image i :=
    ⟨d * (s q).scalar⁻¹, (QuotientGroup.eq_one_iff _).mp (by
      change m (d * (s q).scalar⁻¹) = 1
      rw [map_mul, map_inv, h, hs, mul_inv_cancel])⟩
  have ha (d : Fˣ) (q : Q) (h : m d = q) : (a d q h).val * (s q).scalar = d :=
    inv_mul_cancel_right _ _
  let e : R →+* Q → B := RingHom.pi fun q ↦
    (zScaleEquiv ((s q).coord χ.n)).symm.toRingHom.comp
      ((Pi.evalRingHom _ (s q).scalar).comp R.subtype)
  have he (f : R) (q : Q) : e f q = (zScaleEquiv ((s q).coord χ.n)).symm (f.val (s q).scalar) :=
    rfl
  have hinj : Function.Injective e := by
    intro f g hfg
    apply Subtype.ext
    funext d
    have h := congrFun hfg (m d)
    rw [he, he] at h
    have hf := f.property (a d (m d) rfl) (s (m d)).scalar
    have hg := g.property (a d (m d) rfl) (s (m d)).scalar
    rw [ha d (m d) rfl] at hf hg
    rw [hf, hg, (zScaleEquiv ((s (m d)).coord χ.n)).symm.injective h]
  refine ⟨RingEquiv.ofBijective e ⟨hinj, geometric_induced_surj χ s hs⟩, fun b q ↦ ?_⟩
  change (zScaleEquiv ((s q).coord χ.n)).symm
    (horizontal_expand k χ.n (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom
      (s q).scalar) b)) = horizontal_expand k χ.n b
  have h := (s q).coord_pow 1 χ.n
  rw [one_mul, (s q).coord_one] at h
  apply (zScaleEquiv ((s q).coord χ.n)).injective
  rw [AlgEquiv.apply_symm_apply, ← h]
  exact DFunLike.congr_fun (horizontal_expand_scale χ.n ((s q).coord χ.n)) b

private theorem geometric_ramified_chart (n : ℕ+) :
    ∃ f : HorizontalField k →+* Ω,
      f z = r.root n ∧ ∀ b, f (horizontal_expand k n b) = algebraMap (HorizontalField k) Ω b := by
  let v := (HorizontalField.toLaurentSeries k).trans
    (LaurentSeries.Level.ringEquivLaurentSeries k n).symm
  let _ : Algebra (LaurentSeries k) Ω := inferInstanceAs (Algebra (HorizontalField k) Ω)
  let b := LaurentSeries.Level.powerBasis k n
  have hn : r.root n ^ (n : ℕ) = algebraMap (HorizontalField k) Ω z := by
    have h := r.root_pow 1 n
    rwa [one_mul, r.root_one] at h
  have hroot : Polynomial.aeval (r.root n) (minpoly (LaurentSeries k) b.gen) = 0 := by
    rw [show b.gen = LaurentSeries.Level.parameter k n from LaurentSeries.Level.powerBasis_gen k n,
      LaurentSeries.Level.minpoly_parameter, map_sub, Polynomial.aeval_X_pow,
      Polynomial.aeval_C, sub_eq_zero]
    rw [← HahnSeries.ofPowerSeries_X]
    exact hn
  let f := b.lift (r.root n) hroot
  refine ⟨f.toRingHom.comp v.toRingHom, ?_, fun t ↦ ?_⟩
  · have hv : v z = b.gen := by
      apply (LaurentSeries.Level.ringEquivLaurentSeries k n).injective
      dsimp only [v, RingEquiv.trans_apply, b]
      rw [RingEquiv.apply_symm_apply, LaurentSeries.Level.powerBasis_gen,
        LaurentSeries.Level.ringEquiv_parameter, HorizontalField.toLaurentSeries_ofPowerSeries,
        HahnSeries.ofPowerSeries_X]
    exact (congrArg f hv).trans (b.lift_gen _ _)
  · have hv : v (horizontal_expand k n t) =
        algebraMap (LaurentSeries k) (LaurentSeries.Level k n) (HorizontalField.toLaurentSeries k t) :=
      (LaurentSeries.Level.ringEquivLaurentSeries k n).symm_apply_eq.mpr
        ((horizontal_expand_apply k n t).trans (LaurentSeries.Level.algebraMap_apply k n _).symm)
    exact (congrArg f hv).trans (f.commutes _)

private theorem geometric_induced_etale (χ : Character i) :
    let _ := (geometric_induced_base χ).toAlgebra
    Module.Finite (HorizontalField k) (geometric_induced_ring χ) ∧
      Algebra.Etale (HorizontalField k) (geometric_induced_ring χ) := by
  let R := geometric_induced_ring χ
  let b := geometric_induced_base χ
  let B₀ := LaurentSeries k
  let L := LaurentSeries.Level k χ.n
  let Q := Fˣ ⧸ image i
  let _ : Algebra B₀ R := b.toAlgebra
  have : NeZero ((χ.n : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr χ.n.ne_zero⟩
  have : Module.Finite B₀ L := (LaurentSeries.Level.powerBasis k χ.n).finite
  have : Algebra.Etale B₀ L :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Finite Q := image_finite i
  let split := geometric_induced_split χ
  let e₀ := split.choose
  let v := (HorizontalField.toLaurentSeries k).trans
    (LaurentSeries.Level.ringEquivLaurentSeries k χ.n).symm
  let e : R ≃ₐ[B₀] (Q → L) :=
    AlgEquiv.ofCommutes (R := B₀) (e₀.trans (RingEquiv.piCongrRight fun _ ↦ v)) (fun f ↦
      funext fun q ↦ by
        change v (e₀ (b f) q) = algebraMap B₀ L f
        refine (congrArg v (split.choose_spec f q)).trans ?_
        exact (LaurentSeries.Level.ringEquivLaurentSeries k χ.n).symm_apply_eq.mpr
          ((horizontal_expand_apply k χ.n f).trans
            (LaurentSeries.Level.algebraMap_apply k χ.n f).symm))
  have hf : Module.Finite B₀ R := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have he : Algebra.Etale B₀ R := Algebra.Etale.of_equiv (A := Q → L) e.symm
  exact ⟨hf, he⟩

private def geometric_induced_cover (χ : Character i) : EquivariantGenericCover F k := by
  let R := geometric_induced_ring χ
  let B := HorizontalField k
  let _ : Algebra B R := (geometric_induced_base χ).toAlgebra
  have hfin : Module.Finite B R := (geometric_induced_etale χ).1
  have het : Algebra.Etale B R := (geometric_induced_etale χ).2
  let u := geometric_induced_shift χ
  exact
    { alg := CommAlgCat.FiniteEtale.of B R
      act a := RingEquiv.ofRingHom (u a) (u a⁻¹)
        (RingHom.ext fun f ↦ Subtype.ext (funext fun d ↦ by
          change f.val (d * a * a⁻¹) = f.val d
          rw [mul_inv_cancel_right]))
        (RingHom.ext fun f ↦ Subtype.ext (funext fun d ↦ by
          change f.val (d * a⁻¹ * a) = f.val d
          rw [inv_mul_cancel_right]))
      act_algebraMap := fun a f ↦ Subtype.ext (funext fun d ↦ by
        let s := Units.map (groundToAlgClosure F H).toMonoidHom
        change horizontal_expand k χ.n (zScaleEquiv (s (d * a)) f) =
          horizontal_expand k χ.n (zScaleEquiv (s d) (zScaleEquiv (s a) f))
        rw [map_mul, mul_comm, horizontal_scale_mul])
      act_one := fun f ↦ Subtype.ext (funext fun d ↦ congrArg f.val (mul_one d))
      act_mul := fun a d f ↦ Subtype.ext (funext fun q ↦ by
        change f.val (q * (a * d)) = f.val (q * d * a)
        rw [mul_assoc, mul_comm d a]) }

end

/-- Paper: Complete IV.1.10.2, p. 406. The quotient construction exists for every J. -/
theorem geometric_exists : Nonempty (∀ j : GeometricIndex F H, Geometric Ω r j) := by
  classical
  refine ⟨fun i ↦ ?_⟩
  let χ := Classical.choice (character_exists i)
  let R := geometric_induced_ring χ
  let B := HorizontalField k
  let b := geometric_induced_base χ
  let chart := geometric_ramified_chart Ω r χ.n
  let emb := chart.choose
  have hroot := chart.choose_spec.1
  have hemb := chart.choose_spec.2
  let E := geometric_induced_cover χ
  let ev : R →+* B := (Pi.evalRingHom _ 1).comp R.subtype
  have hb (f : B) : ev (b f) = horizontal_expand k χ.n f := by
    change horizontal_expand k χ.n (zScaleEquiv
      (Units.map (groundToAlgClosure F H).toMonoidHom 1) f) = _
    rw [map_one, horizontal_scale_one]
  let pt : (genericFiberFunctor F H k Ω).obj E :=
    mkAlgHomWith (geometric_sheet_algebra k Ω) (emb.comp ev) fun f ↦ by
      change emb (ev (b f)) = algebraMap (HorizontalField k) Ω
        (HorizontalField.map (algebraMap k k) f)
      rw [hb, hemb, horizontal_map_self_apply]
  refine ⟨χ, ⟨E, pt⟩, ev, ?_, ?_, ?_, ?_, ?_, emb, hroot, fun _ ↦ rfl⟩
  · have h : ev.comp b = (horizontal_expand k χ.n).toRingHom := RingHom.ext hb
    change Continuous (ev.comp b)
    rw [h]
    exact LaurentSeries.continuous_expand χ.n
  · intro t
    exact (hb _).trans ((horizontal_expand k χ.n).commutes t)
  · exact (hb _).trans (horizontal_expand_parameter k χ.n)
  · intro a t
    change t.val (1 * a.val) = zScaleEquiv (χ.cn a) (t.val 1)
    rw [one_mul, ← mul_one a.val]
    exact t.property a 1
  · intro f hf
    refine ⟨⟨f, hf⟩, fun d ↦ ?_, fun t ht ↦ ?_⟩
    · change f (1 * d) = f d
      rw [one_mul]
    · apply Subtype.ext
      funext d
      have h := ht d
      change t.val (1 * d) = f d at h
      rwa [one_mul] at h

section

private theorem geometric_transition_morphism {i' : GeometricIndex F H} (h : i'.J ≤ i.J)
    (T : Geometric Ω r i) (T' : Geometric Ω r i') (d : ℕ+) (hd : T.χ.n * d = T'.χ.n) :
    ∃ f : T'.level.cover ⟶ T.level.cover,
      ∀ t, T'.restrict (f.toAlgHom t) = horizontal_expand k d (T.restrict t) := by
  let p := horizontal_expand k d
  let E := T.level.cover
  let E' := T'.level.cover
  let v (t : E.alg.obj) (a : Fˣ) := T.restrict (E.act a t)
  let v' (t : E'.alg.obj) (a : Fˣ) := T'.restrict (E'.act a t)
  have hv (t : E.alg.obj) (a : image i') (e : Fˣ) :
      p (v t (a.val * e)) = zScaleEquiv (T'.χ.cn a) (p (v t e)) := by
    obtain ⟨x, hx, hs⟩ := a.property
    let a₀ : image i := ⟨a.val, x, h hx, hs⟩
    have he₁ : T.χ.cn a₀ = x.coord T.χ.n :=
      (congrArg T.χ.cn (Subtype.ext hs.symm)).trans (T.χ.lifts x (h hx))
    have he₂ : T'.χ.cn a = x.coord T'.χ.n :=
      (congrArg T'.χ.cn (Subtype.ext hs.symm)).trans (T'.χ.lifts x hx)
    have hc : T'.χ.cn a ^ (d : ℕ) = T.χ.cn a₀ := by
      rw [he₁, he₂, ← hd, x.coord_pow]
    change p (T.restrict (E.act (a₀.val * e) t)) = _
    rw [mul_comm, E.act_mul, T.unitAction, ← hc]
    exact DFunLike.congr_fun (horizontal_expand_scale d (T'.χ.cn a)) (v t e)
  have hl (t : E.alg.obj) : ∃ u, ∀ e, v' u e = p (v t e) :=
    (T'.induced (fun e ↦ p (v t e)) (hv t)).exists
  choose f hf using hl
  have hinj := geometric_evals_injective Ω r T'
  have hb (b : HorizontalField k) :
      p (T.restrict (algebraMap (HorizontalField k) E.alg.obj b)) =
        T'.restrict (algebraMap (HorizontalField k) E'.alg.obj b) := by
    have h₁ := DFunLike.congr_fun (geometric_base_expand Ω r T) b
    have h₂ := DFunLike.congr_fun (geometric_base_expand Ω r T') b
    change T.restrict (algebraMap _ _ b) = horizontal_expand k T.χ.n b at h₁
    change T'.restrict (algebraMap _ _ b) = horizontal_expand k T'.χ.n b at h₂
    rw [h₁, h₂]
    exact DFunLike.congr_fun (geometric_parameter_transition Ω r T T' d hd) b
  let φ : E.alg.obj →ₐ[HorizontalField k] E'.alg.obj :=
    { toFun := f
      map_one' := hinj (funext fun e ↦ by
        change v' (f 1) e = T'.restrict (E'.act e 1)
        rw [hf, map_one, map_one]
        change p (T.restrict (E.act e 1)) = 1
        rw [map_one, map_one, map_one])
      map_mul' := fun x y ↦ hinj (funext fun e ↦ by
        change v' (f (x * y)) e = T'.restrict (E'.act e (f x * f y))
        rw [hf, map_mul, map_mul]
        change p (T.restrict (E.act e (x * y))) = v' (f x) e * v' (f y) e
        rw [hf, hf, map_mul, map_mul, map_mul])
      map_zero' := hinj (funext fun e ↦ by
        change v' (f 0) e = T'.restrict (E'.act e 0)
        rw [hf, map_zero, map_zero]
        change p (T.restrict (E.act e 0)) = 0
        rw [map_zero, map_zero, map_zero])
      map_add' := fun x y ↦ hinj (funext fun e ↦ by
        change v' (f (x + y)) e = T'.restrict (E'.act e (f x + f y))
        rw [hf, map_add, map_add]
        change p (T.restrict (E.act e (x + y))) = v' (f x) e + v' (f y) e
        rw [hf, hf, map_add, map_add, map_add])
      commutes' := fun b ↦ hinj (funext fun e ↦ by
        change v' (f (algebraMap _ _ b)) e = T'.restrict (E'.act e (algebraMap _ _ b))
        rw [hf, E'.act_algebraMap]
        change p (T.restrict (E.act e (algebraMap _ _ b))) = _
        rw [E.act_algebraMap, hb]) }
  let g : E' ⟶ E :=
    ⟨φ, fun a t ↦ hinj (funext fun e ↦ by
      change T'.restrict (E'.act e (E'.act a (f t))) = v' (f (E.act a t)) e
      rw [← E'.act_mul]
      change v' (f t) (a * e) = _
      rw [hf, hf]
      change p (T.restrict (E.act (a * e) t)) = p (T.restrict (E.act e (E.act a t)))
      rw [E.act_mul])⟩
  have hres (t : E.alg.obj) : T'.restrict (f t) = p (T.restrict t) := by
    have ht := hf t 1
    change T'.restrict (E'.act 1 (f t)) = p (T.restrict (E.act 1 t)) at ht
    rwa [E'.act_one, E.act_one] at ht
  exact ⟨g, hres⟩

end

/-- Paper: Complete IV.1.10.2, p. 406. Restriction J' ⊆ J gives y ↦ (y')^(n'/n). -/
theorem geometric_transition {i' : GeometricIndex F H} (h : i'.J ≤ i.J)
    (T : Geometric Ω r i) (T' : Geometric Ω r i') :
    (T.χ.n : ℕ) ∣ (T'.χ.n : ℕ) ∧
    ∃ (f : T'.level.cover ⟶ T.level.cover) (p : HorizontalField k →ₐ[k] HorizontalField k),
      (genericFiberFunctor F H k Ω).map f T'.level.sheet = T.level.sheet ∧
      Continuous p ∧ p z = z ^ ((T'.χ.n : ℕ) / (T.χ.n : ℕ)) ∧
      ∀ t, T'.restrict (f.toAlgHom t) = p (T.restrict t) := by
  have hn := geometric_ramification_dvd h T.χ.toRamification T'.χ.toRamification
  obtain ⟨m, hm⟩ := hn
  have hpos : 0 < m := Nat.pos_of_ne_zero fun he ↦ T'.χ.n.ne_zero (by rw [hm, he, mul_zero])
  let d : ℕ+ := ⟨m, hpos⟩
  have hd : T.χ.n * d = T'.χ.n := Subtype.ext hm.symm
  let p := horizontal_expand k d
  obtain ⟨g, hres⟩ := geometric_transition_morphism Ω r h T T' d hd
  have hEmb : T'.embedding.comp p.toRingHom = T.embedding := by
    apply horizontal_expand_ext T.χ.n
    · intro b
      change T'.embedding (p (horizontal_expand k T.χ.n b)) = _
      have he := DFunLike.congr_fun (geometric_parameter_transition Ω r T T' d hd) b
      change p (horizontal_expand k T.χ.n b) = horizontal_expand k T'.χ.n b at he
      rw [he, geometric_embedding_base Ω r T']
      exact (geometric_embedding_base Ω r T b).symm
    · change T'.embedding (p z) = T.embedding z
      rw [horizontal_expand_parameter, map_pow, T'.root, T.root, ← hd, r.root_pow]
  refine ⟨⟨m, hm⟩, g, p, ?_, LaurentSeries.continuous_expand d, ?_, hres⟩
  · apply algHomWith_ext (geometric_sheet_algebra k Ω)
    intro t
    exact (T'.marked (g.toAlgHom t)).trans (by
      rw [hres]
      exact (DFunLike.congr_fun hEmb (T.restrict t)).trans (T.marked t).symm)
  · rw [hm, Nat.mul_div_cancel_left _ T.χ.n.pos]
    exact horizontal_expand_parameter k d

section

private def geometric_two_cover (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] : EquivariantGenericCover F (AlgebraicClosure H) where
  alg := CommAlgCat.FiniteEtale.of (HorizontalField (AlgebraicClosure H))
    (Bool → HorizontalField (AlgebraicClosure H))
  act a := RingEquiv.piCongrRight fun _ ↦
    (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom a)).toRingEquiv
  act_algebraMap _ _ := rfl
  act_one f := funext fun q ↦ by
    change zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom 1) (f q) = f q
    rw [map_one, horizontal_scale_one]
  act_mul a b f := funext fun q ↦ by
    let s := Units.map (groundToAlgClosure F H).toMonoidHom
    change zScaleEquiv (s (a * b)) (f q) = zScaleEquiv (s b) (zScaleEquiv (s a) (f q))
    rw [map_mul, horizontal_scale_mul]

private def geometric_two_point (q : Bool) :
    (genericFiberFunctor F H k Ω).obj (geometric_two_cover F H) :=
  let j := geometric_sheet_algebra k Ω
  mkAlgHomWith j (j.algebraMap.comp (Pi.evalRingHom _ q)) (fun _ ↦ rfl)

private theorem geometric_two_point_fixed (a : ScalarLift F H) (q : Bool) :
    geomGenericPointAct F H r (geometric_two_cover F H) a (geometric_two_point Ω q) =
      geometric_two_point Ω q := by
  apply algHomWith_ext (geometric_sheet_algebra k Ω)
  intro t
  let φ := puiseuxAut F H r a
  let ι := algebraMap (HorizontalField k) Ω
  let b := zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom a.scalar) (t q)
  change (φ.symm ⟨ι (HorizontalField.map (algebraMap k k) b), _⟩ : Ω) =
    ι (HorizontalField.map (algebraMap k k) (t q))
  have h : (φ (algebraMap (HorizontalField k) (puiseuxField r) (t q)) : Ω) = ι b :=
    congrArg Subtype.val ((puiseuxAut_spec F H r a).1 (t q))
  exact (congrArg (fun y : puiseuxField r ↦ (φ.symm y : Ω))
    (Subtype.ext ((congrArg ι (horizontal_map_self_apply b)).trans h.symm))).trans
      ((congrArg Subtype.val (φ.symm_apply_apply _)).trans
        (congrArg ι (horizontal_map_self_apply (t q))).symm)

private theorem geometric_invariant_idempotent (T : Geometric Ω r i) (t : T.level.cover.alg.obj)
    (ht : t * t = t) (hfix : ∀ a, T.level.cover.act a t = t) :
    t = 0 ∨ t = 1 := by
  have he : (T.restrict t) * (T.restrict t - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, ht, sub_self]
  rcases mul_eq_zero.mp he with h | h
  · left
    apply geometric_evals_injective Ω r T
    funext e
    change T.restrict (T.level.cover.act e t) = T.restrict (T.level.cover.act e 0)
    rw [hfix, map_zero, map_zero, h]
  · right
    apply geometric_evals_injective Ω r T
    funext e
    change T.restrict (T.level.cover.act e t) = T.restrict (T.level.cover.act e 1)
    rw [hfix, map_one, map_one, sub_eq_zero.mp h]

private def geometric_orbit (T : Geometric Ω r i)
    (y : (genericFiberFunctor F H k Ω).obj T.level.cover) : Prop :=
  ∃ x : ScalarLift F H, geomGenericPointAct F H r T.level.cover x T.level.sheet = y

open Classical in
private theorem geometric_orbit_map (T : Geometric Ω r i) :
    ∃ u : T.level.cover ⟶ geometric_two_cover F H,
      ∀ y, (genericFiberFunctor F H k Ω).map u y =
        geometric_two_point Ω (if geometric_orbit Ω r T y then true else false) := by
  classical
  let C := geomGenericFiberAction F H Ω r
  have : C.IsEquivalence := geomGenericFiberAction_isEquivalence F H Ω r
  let E := geometric_two_cover F H
  let orbit := geometric_orbit Ω r T
  let f (y₀ : (genericFiberFunctor F H k Ω).obj T.level.cover) :=
    geometric_two_point Ω (F := F) (H := H) (if orbit y₀ then true else false)
  have hOrbit (a : ScalarLift F H) (y₀ : (genericFiberFunctor F H k Ω).obj T.level.cover) :
      orbit (geomGenericPointAct F H r T.level.cover a y₀) ↔ orbit y₀ := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨a⁻¹ * b, ?_⟩
      rw [geomGenericPointAct_mul, hb, ← geomGenericPointAct_mul,
        inv_mul_cancel, geomGenericPointAct_one]
    · rintro ⟨b, hb⟩
      exact ⟨a * b, (geomGenericPointAct_mul F H r _ _ _ _).trans (congrArg _ hb)⟩
  let w : C.obj T.level.cover ⟶ C.obj E :=
    ⟨⟨FintypeCat.homMk f, fun a ↦ by
      ext y₀
      change f (geomGenericPointAct F H r T.level.cover a y₀) = geomGenericPointAct F H r E a (f y₀)
      rw [show f (geomGenericPointAct F H r T.level.cover a y₀) = f y₀ from by
        by_cases ht : orbit y₀
        · simp only [f, ite_eq_left ht, ite_eq_left ((hOrbit a y₀).mpr ht)]
        · simp only [f, ite_eq_right ht, ite_eq_right (fun h ↦ ht ((hOrbit a y₀).mp h))]]
      exact (geometric_two_point_fixed Ω r a _).symm⟩⟩
  let u := C.preimage w
  have hu (y₀ : (genericFiberFunctor F H k Ω).obj T.level.cover) :
      (genericFiberFunctor F H k Ω).map u y₀ = f y₀ := by
    exact congrArg (fun w : C.obj T.level.cover ⟶ C.obj E ↦ w.hom.hom y₀) (C.map_preimage w)
  exact ⟨u, hu⟩

private theorem geometric_transitive (T : Geometric Ω r i)
    (y : (genericFiberFunctor F H k Ω).obj T.level.cover) :
    ∃ x : ScalarLift F H, geomGenericPointAct F H r T.level.cover x T.level.sheet = y := by
  classical
  let E := geometric_two_cover F H
  let orbit := geometric_orbit Ω r T
  obtain ⟨u, hu⟩ := geometric_orbit_map Ω r T
  let e : E.alg.obj := fun q ↦ if q then 1 else 0
  have he : e * e = e := funext fun q ↦ by
    cases q
    · exact mul_zero (0 : HorizontalField k)
    · exact mul_one (1 : HorizontalField k)
  have hfix (a : Fˣ) : E.act a e = e := funext fun q ↦ by
    change zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom a) (e q) = e q
    cases q
    · exact map_zero _
    · exact map_one _
  by_contra hy
  have htrue : orbit T.level.sheet := ⟨1, geomGenericPointAct_one F H r _ _⟩
  have lift_eval (y₀ : (genericFiberFunctor F H k Ω).obj T.level.cover) :
      algHomWith_toRingHom (geometric_sheet_algebra k Ω) y₀ (u.toAlgHom e) =
        if orbit y₀ then 1 else 0 := by
    have h₀ := congrArg (fun p : (genericFiberFunctor F H k Ω).obj E ↦
      algHomWith_toRingHom (geometric_sheet_algebra k Ω) p e) (hu y₀)
    refine h₀.trans ?_
    change (geometric_sheet_algebra k Ω).algebraMap (e (if orbit y₀ then true else false)) =
      if orbit y₀ then 1 else 0
    by_cases hz : orbit y₀
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact map_one _
    · rw [ite_eq_right hz, ite_eq_right hz]
      exact map_zero _
  have ht := geometric_invariant_idempotent Ω r T (u.toAlgHom e)
    ((map_mul u.toAlgHom e e).symm.trans (congrArg u.toAlgHom he))
    (fun a ↦ (u.comm a e).trans (congrArg u.toAlgHom (hfix a)))
  rcases ht with ht | ht
  · have hh := lift_eval T.level.sheet
    rw [ite_eq_left htrue, ht, map_zero] at hh
    exact zero_ne_one hh
  · have hh := lift_eval y
    rw [ite_eq_right (show ¬ orbit y from hy), ht, map_one] at hh
    exact one_ne_zero hh

@[instance_reducible] private def geometric_action (E : EquivariantGenericCover F k) :
    MulAction (ScalarLift F H) ((genericFiberFunctor F H k Ω).obj E) where
  smul := geomGenericPointAct F H r E
  one_smul := geomGenericPointAct_one F H r E
  mul_smul := geomGenericPointAct_mul F H r E

open FintypeCatDiscrete in
private theorem geometric_point_continuous (X : Pointed (genericFiberFunctor F H k Ω)) :
    letI : TopologicalSpace ((genericFiberFunctor F H k Ω).obj X.cover) := ⊥
    Continuous (fun x : ScalarLift F H ↦ geomGenericPointAct F H r X.cover x X.sheet) := by
  have h := geomGenericPointAct_isContinuous F H r X.cover
  exact (Action.isContinuous_def _).mp h |>.comp (continuous_id.prodMk continuous_const)

private def geometric_point_index (X : Pointed (genericFiberFunctor F H k Ω)) :
    GeometricIndex F H := by
  letI := geometric_action Ω r X.cover
  let S := MulAction.stabilizer (ScalarLift F H) X.sheet
  let _ : TopologicalSpace ((genericFiberFunctor F H k Ω).obj X.cover) := ⊥
  have : DiscreteTopology ((genericFiberFunctor F H k Ω).obj X.cover) := ⟨rfl⟩
  exact ⟨⟨S, (isOpen_discrete ({X.sheet} : Set ((genericFiberFunctor F H k Ω).obj X.cover))).preimage
    (geometric_point_continuous Ω r X)⟩,
    Finite.of_injective (MulAction.ofQuotientStabilizer _ _) (MulAction.injective_ofQuotientStabilizer _ _)⟩

private theorem geometric_point_map {X Y : Pointed (genericFiberFunctor F H k Ω)}
    (hx : ∀ y : (genericFiberFunctor F H k Ω).obj X.cover,
      ∃ a, geomGenericPointAct F H r X.cover a X.sheet = y)
    (hstab : (geometric_point_index Ω r X).J ≤ (geometric_point_index Ω r Y).J) :
    ∃ u : X.cover ⟶ Y.cover, (genericFiberFunctor F H k Ω).map u X.sheet = Y.sheet := by
  let C := geomGenericFiberAction F H Ω r
  have : C.IsEquivalence := geomGenericFiberAction_isEquivalence F H Ω r
  let _ := geometric_action Ω r X.cover
  let _ := geometric_action Ω r Y.cover
  choose a ha using hx
  let f (x : (genericFiberFunctor F H k Ω).obj X.cover) :=
    geomGenericPointAct F H r Y.cover (a x) Y.sheet
  have hf (b : ScalarLift F H) : f (b • X.sheet) = b • Y.sheet := by
    have ha' : a (b • X.sheet) • X.sheet = b • X.sheet := ha (b • X.sheet)
    have hm : b⁻¹ * a (b • X.sheet) ∈ (geometric_point_index Ω r X).J := by
      change (b⁻¹ * a (b • X.sheet)) • X.sheet = X.sheet
      rw [mul_smul, ha', inv_smul_smul]
    have hn := hstab hm
    change (b⁻¹ * a (b • X.sheet)) • Y.sheet = Y.sheet at hn
    change a (b • X.sheet) • Y.sheet = b • Y.sheet
    rw [mul_smul, inv_smul_eq_iff] at hn
    exact hn
  have hcomm (b : ScalarLift F H) (x : (genericFiberFunctor F H k Ω).obj X.cover) :
      f (b • x) = b • f x := by
    have hx : a x • X.sheet = x := ha x
    rw [← hx, ← mul_smul, hf, hf, mul_smul]
  let e : C.obj X.cover ⟶ C.obj Y.cover :=
    ⟨⟨FintypeCat.homMk f, fun b ↦ by
      ext x
      exact hcomm b x⟩⟩
  refine ⟨C.preimage e, ?_⟩
  have he := congrArg (fun w : C.obj X.cover ⟶ C.obj Y.cover ↦ w.hom.hom X.sheet)
    (C.map_preimage e)
  change (genericFiberFunctor F H k Ω).map (C.preimage e) X.sheet = f X.sheet at he
  exact he.trans (by simpa only [one_smul] using hf 1)

private theorem geometric_point_map_injective {X : Pointed (genericFiberFunctor F H k Ω)}
    (hx : ∀ y : (genericFiberFunctor F H k Ω).obj X.cover,
      ∃ a, geomGenericPointAct F H r X.cover a X.sheet = y)
    (Y : EquivariantGenericCover F k) : Function.Injective
      (fun u : X.cover ⟶ Y ↦ (genericFiberFunctor F H k Ω).map u X.sheet) := by
  let C := geomGenericFiberAction F H Ω r
  have : C.IsEquivalence := geomGenericFiberAction_isEquivalence F H Ω r
  intro u v h
  apply C.map_injective
  ext x
  obtain ⟨a, rfl⟩ := hx x
  have hu := ConcreteCategory.congr_hom ((C.map u).hom.comm a) X.sheet
  have hv := ConcreteCategory.congr_hom ((C.map v).hom.comm a) X.sheet
  exact hu.trans ((congrArg (geomGenericPointAct F H r Y a) h).trans hv.symm)

end

/-- Paper: Complete IV.1.10.2, p. 406. Every pointed connected geometric cover occurs. -/
theorem geometric_classification (T : ∀ j : GeometricIndex F H, Geometric Ω r j)
    (X : Pointed (genericFiberFunctor F H k Ω))
    (hc : ∀ x : (genericFiberFunctor F H k Ω).obj X.cover,
      ∃ γ : ScalarLift F H, geomGenericPointAct F H r X.cover γ X.sheet = x) :
    ∃ j, ∃ e : (T j).level.cover ≅ X.cover,
      (genericFiberFunctor F H k Ω).map e.hom (T j).level.sheet = X.sheet := by
  let j := geometric_point_index Ω r X
  let Y := (T j).level
  have hY : (geometric_point_index Ω r Y).J = j.J := by
    ext a
    exact geometric_stabilizer Ω r (T j) a
  have hf : (geometric_point_index Ω r Y).J ≤ (geometric_point_index Ω r X).J := hY.le
  have hg : (geometric_point_index Ω r X).J ≤ (geometric_point_index Ω r Y).J := hY.ge
  obtain ⟨f, hf⟩ := geometric_point_map Ω r (geometric_transitive Ω r (T j)) hf
  obtain ⟨g, hg⟩ := geometric_point_map Ω r hc hg
  refine ⟨j, ⟨f, g, ?_, ?_⟩, hf⟩
  · apply geometric_point_map_injective Ω r (geometric_transitive Ω r (T j))
    change (genericFiberFunctor F H k Ω).map (f ≫ g) Y.sheet =
      (genericFiberFunctor F H k Ω).map (𝟙 Y.cover) Y.sheet
    rw [Functor.map_comp, FintypeCat.comp_apply, hf, hg]
    rfl
  · apply geometric_point_map_injective Ω r hc
    change (genericFiberFunctor F H k Ω).map (g ≫ f) X.sheet =
      (genericFiberFunctor F H k Ω).map (𝟙 X.cover) X.sheet
    rw [Functor.map_comp, FintypeCat.comp_apply, hg, hf]
    rfl

/-- Paper: Complete IV.1.10.2, p. 406. The geometric tower represents the fibre. -/
theorem geometric_universal (T : ∀ j : GeometricIndex F H, Geometric Ω r j) :
    Represents (fun j ↦ (T j).level) := by
  have hj (j : GeometricIndex F H) : (geometric_point_index Ω r (T j).level).J = j.J := by
    ext a
    exact geometric_stabilizer Ω r (T j) a
  have htop : Finite (ScalarLift F H ⧸ (⊤ : Subgroup (ScalarLift F H))) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  refine ⟨⟨⟨⊤, htop⟩⟩, ?_, ?_, ?_⟩
  · intro i j
    have : i.J.toSubgroup.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr i.finite
    have : j.J.toSubgroup.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr j.finite
    let l : GeometricIndex F H :=
      ⟨i.J ⊓ j.J, Subgroup.finiteIndex_iff_finite_quotient.mp
        (show (i.J.toSubgroup ⊓ j.J.toSubgroup).FiniteIndex from inferInstance)⟩
    have h₁ : (geometric_point_index Ω r (T l).level).J ≤
        (geometric_point_index Ω r (T i).level).J := by
      rw [hj, hj]
      exact inf_le_left
    have h₂ : (geometric_point_index Ω r (T l).level).J ≤
        (geometric_point_index Ω r (T j).level).J := by
      rw [hj, hj]
      exact inf_le_right
    obtain ⟨f, hf⟩ := geometric_point_map Ω r (geometric_transitive Ω r (T l)) h₁
    obtain ⟨g, hg⟩ := geometric_point_map Ω r (geometric_transitive Ω r (T l)) h₂
    exact ⟨l, f, g, hf, hg⟩
  · intro j Y
    exact geometric_point_map_injective Ω r (geometric_transitive Ω r (T j)) Y
  · intro Y y
    let X : Pointed (genericFiberFunctor F H k Ω) := ⟨Y, y⟩
    let j := geometric_point_index Ω r X
    obtain ⟨f, hf⟩ := geometric_point_map Ω r (geometric_transitive Ω r (T j)) (hj j).le
    exact ⟨j, f, hf⟩

section

private theorem geometric_labels (T : Geometric Ω r i) :
    ∃ e : (genericFiberFunctor F H k Ω).obj T.level.cover ≃ (ScalarLift F H ⧸ i.J.toSubgroup),
      e T.level.sheet = 1 ∧ ∀ (x : ScalarLift F H) y,
        e (geomGenericPointAct F H r T.level.cover x y) = QuotientGroup.mk x * e y := by
  let _ := geometric_action Ω r T.level.cover
  let S := MulAction.stabilizer (ScalarLift F H) T.level.sheet
  have hS : i.J.toSubgroup = S := Subgroup.ext fun a ↦ (geometric_stabilizer Ω r T a).symm
  let q := QuotientGroup.congr i.J.toSubgroup S (MulEquiv.refl (ScalarLift F H))
    ((Subgroup.map_id _).trans hS)
  let f := MulAction.ofQuotientStabilizer (ScalarLift F H) T.level.sheet
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := geometric_transitive Ω r T y
    exact ⟨QuotientGroup.mk x, hx⟩
  let e := (q.toEquiv.trans (Equiv.ofBijective f
    ⟨MulAction.injective_ofQuotientStabilizer _ _, hf⟩)).symm
  have he (x : ScalarLift F H) : e (x • T.level.sheet) = QuotientGroup.mk x :=
    e.apply_symm_apply (QuotientGroup.mk x)
  refine ⟨e, ?_, ?_⟩
  · simpa only [one_smul, QuotientGroup.mk_one] using he 1
  · intro x y
    obtain ⟨a, rfl⟩ := geometric_transitive Ω r T y
    change e (x • (a • T.level.sheet)) = QuotientGroup.mk x * e (a • T.level.sheet)
    rw [← mul_smul, he, he, QuotientGroup.mk_mul]

private theorem geometric_deck_at (T : Geometric Ω r i)
    (y : (genericFiberFunctor F H k Ω).obj T.level.cover) :
    ∃ δ : Aut T.level.cover, (genericFiberFunctor F H k Ω).map δ.asIso.hom T.level.sheet = y := by
  let X := T.level
  let Y : Pointed (genericFiberFunctor F H k Ω) := ⟨T.level.cover, y⟩
  let _ := geometric_action Ω r T.level.cover
  obtain ⟨a, ha⟩ := geometric_transitive Ω r T y
  have ha' : a • X.sheet = Y.sheet := ha
  have hs : (geometric_point_index Ω r X).J = (geometric_point_index Ω r Y).J := by
    ext b
    change b • X.sheet = X.sheet ↔ b • Y.sheet = Y.sheet
    rw [← ha', smul_smul, mul_comm b a, mul_smul, smul_left_cancel_iff]
  have hY (w : (genericFiberFunctor F H k Ω).obj Y.cover) :
      ∃ b, geomGenericPointAct F H r Y.cover b Y.sheet = w := by
    obtain ⟨b, hb⟩ := geometric_transitive Ω r T w
    refine ⟨b * a⁻¹, ?_⟩
    change (b * a⁻¹) • Y.sheet = w
    rwa [← ha', ← mul_smul, inv_mul_cancel_right]
  obtain ⟨f, hf⟩ := geometric_point_map Ω r (geometric_transitive Ω r T) hs.le
  obtain ⟨g, hg⟩ := geometric_point_map Ω r hY hs.ge
  refine ⟨Aut.of ⟨f, g, ?_, ?_⟩, hf⟩
  · apply geometric_point_map_injective Ω r (geometric_transitive Ω r T)
    change (genericFiberFunctor F H k Ω).map (f ≫ g) X.sheet =
      (genericFiberFunctor F H k Ω).map (𝟙 X.cover) X.sheet
    rw [Functor.map_comp, FintypeCat.comp_apply, hf, hg]
    rfl
  · apply geometric_point_map_injective Ω r hY
    change (genericFiberFunctor F H k Ω).map (g ≫ f) Y.sheet =
      (genericFiberFunctor F H k Ω).map (𝟙 Y.cover) Y.sheet
    rw [Functor.map_comp, FintypeCat.comp_apply, hg, hf]
    rfl

end

/-- Paper: Complete IV.1.10.2, p. 406. Finite deck groups are the quotients by J. -/
theorem geometric_regular (T : Geometric Ω r i) :
    ∃ q : Aut (genericFiberFunctor F H k Ω) →* (ScalarLift F H ⧸ i.J.toSubgroup),
      Nonempty (Regular T.level q) ∧
        ∀ x, q (scalarLiftToGeomPi F H Ω r x) = QuotientGroup.mk x := by
  let Φ := genericFiberFunctor F H k Ω
  let E := T.level.cover
  let Q := ScalarLift F H ⧸ i.J.toSubgroup
  obtain ⟨e, he, ha⟩ := geometric_labels Ω r T
  have hright (δ : Aut E) (y : Φ.obj E) :
      e (Φ.map δ.asIso.hom y) = e y * e (Φ.map δ.asIso.hom T.level.sheet) := by
    obtain ⟨a, rfl⟩ := geometric_transitive Ω r T y
    have hδ := FunctorToFintypeCat.naturality Φ Φ
      (scalarLiftToGeomPi F H Ω r a).asIso.hom δ.asIso.hom T.level.sheet
    change geomGenericPointAct F H r E a (Φ.map δ.asIso.hom T.level.sheet) =
      Φ.map δ.asIso.hom (geomGenericPointAct F H r E a T.level.sheet) at hδ
    rw [← hδ, ha, ha, he, mul_one]
  let d : Aut E →* Qᵐᵒᵖ :=
    { toFun := fun δ ↦ MulOpposite.op (e (Φ.map δ.asIso.hom T.level.sheet))
      map_one' := congrArg MulOpposite.op he
      map_mul' := fun δ ε ↦ by
        apply MulOpposite.unop_injective
        change e (Φ.map (ε.asIso.hom ≫ δ.asIso.hom) T.level.sheet) = _
        rw [Φ.map_comp, FintypeCat.comp_apply, hright]
        rfl }
  have hd : Function.Bijective d := by
    constructor
    · intro δ ε h
      have huv := geometric_point_map_injective Ω r (geometric_transitive Ω r T) E
        (e.injective (congrArg MulOpposite.unop h))
      cases δ with
      | of δ =>
        cases ε with
        | of ε =>
          exact congrArg Aut.of (Iso.ext huv)
    · intro v
      obtain ⟨δ, hδ⟩ := geometric_deck_at Ω r T (e.symm v.unop)
      exact ⟨δ, MulOpposite.unop_injective (by
        change e (Φ.map δ.asIso.hom T.level.sheet) = v.unop
        rw [hδ, e.apply_symm_apply])⟩
  have hAct (γ : Aut Φ) (y : Φ.obj E) :
      e (γ.asIso.hom.app E y) = e (γ.asIso.hom.app E T.level.sheet) * e y := by
    obtain ⟨δ, rfl⟩ := geometric_deck_at Ω r T y
    rw [FunctorToFintypeCat.naturality Φ Φ γ.asIso.hom δ.asIso.hom T.level.sheet, hright]
  let q : Aut Φ →* Q :=
    { toFun := fun γ ↦ e (γ.asIso.hom.app E T.level.sheet)
      map_one' := he
      map_mul' := fun γ η ↦ by
        change e (γ.asIso.hom.app E (η.asIso.hom.app E T.level.sheet)) = _
        exact hAct γ _ }
  have hq (x : ScalarLift F H) : q (scalarLiftToGeomPi F H Ω r x) = QuotientGroup.mk x := by
    change e (geomGenericPointAct F H r E x T.level.sheet) = _
    rw [ha, he, mul_one]
  refine ⟨q, ⟨⟨?_, e, he, hAct, MulEquiv.ofBijective d hd, hright⟩⟩, hq⟩
  intro v
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective i.J.toSubgroup v
  exact ⟨scalarLiftToGeomPi F H Ω r x, hq x⟩

/-- Paper: Complete IV.1.10.2, p. 406. The pro-cover's deck group has parameter inertia
as the kernel in (IV.1.2.3.3). -/
theorem geometric_deck (r : CompatibleZRoots k Ω) :
    Function.Injective (inertiaToGeomPi F H Ω r) ∧
    Function.Surjective (genericPiToScalar F H k Ω) ∧
    (inertiaToGeomPi F H Ω r).toMonoidHom.range =
      (genericPiToScalar F H k Ω).toMonoidHom.ker :=
  (geomGenericPi_exact_seq F H Ω r).2

section

private theorem disc_factor {A B C : Type} [Field A] [Field B] [Field C]
    (f : A →+* C) (j : B →+* C) (h : ∀ x, ∃ y, j y = f x) :
    ∃ g : A →+* B, ∀ x, j (g x) = f x := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_one' := j.injective (by rw [hg, map_one, map_one])
           map_zero' := j.injective (by rw [hg, map_zero, map_zero])
           map_add' := fun x y ↦ j.injective (by rw [hg, map_add, map_add, hg, hg])
           map_mul' := fun x y ↦ j.injective (by rw [hg, map_mul, map_mul, hg, hg]) }, hg⟩

variable (K : Type) [Field K] [CharZero K]
variable (A : Type) [Field A] [Algebra (LaurentSeries K) A] [FiniteDimensional (LaurentSeries K) A]

private theorem disc_level :
    ∃ (n : ℕ+) (f : A →+* LaurentSeries (AlgebraicClosure K)),
      ∀ b, f (algebraMap (LaurentSeries K) A b) =
        HahnSeries.mapRingHom (algebraMap K (AlgebraicClosure K)) (LaurentSeries.expand K n b) := by
  let P := TauCeti.puiseuxField (AlgebraicClosure K)
  let m : LaurentSeries K →+* LaurentSeries (AlgebraicClosure K) :=
    HahnSeries.mapRingHom (algebraMap K (AlgebraicClosure K))
  let _ : Algebra (LaurentSeries K) P :=
    ((algebraMap (LaurentSeries (AlgebraicClosure K)) P).comp m).toAlgebra
  let e : A →ₐ[LaurentSeries K] P := IsAlgClosed.lift
  let v := Module.finBasis (LaurentSeries K) A
  obtain ⟨n, hn⟩ := TauCeti.puiseuxField.exists_forall_mem_range_levelEmbedding
    (fun i ↦ e (v i))
  let j := TauCeti.puiseuxField.levelEmbedding (AlgebraicClosure K) n
  have hb (b) : j (m (LaurentSeries.expand K n b)) = e (algebraMap (LaurentSeries K) A b) := by
    rw [e.commutes]
    dsimp only [m, j]
    rw [LaurentSeries.mapRingHom_expand, TauCeti.puiseuxField.levelEmbedding_expand_self]
    rfl
  have h (x : A) : e x ∈ j.range := by
    rw [← v.sum_repr x, map_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    exact j.range.mul_mem ⟨_, hb _⟩ (hn i)
  obtain ⟨f, hf⟩ := disc_factor e.toRingHom j.toRingHom h
  exact ⟨n, f, fun b ↦ j.injective ((hf _).trans (hb b).symm)⟩

-- A finite set of coefficients distinguishes the given embedding among its conjugates.
private theorem disc_constants (n : ℕ+) (f : A →+* LaurentSeries (AlgebraicClosure K))
    (hf : ∀ b, f (algebraMap (LaurentSeries K) A b) =
      HahnSeries.mapRingHom (algebraMap K (AlgebraicClosure K)) (LaurentSeries.expand K n b)) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      ∀ x j, (f x).coeff j ∈ L.toIntermediateField := by
  classical
  let E := AlgebraicClosure K
  let m : LaurentSeries K →+* LaurentSeries E := HahnSeries.mapRingHom (algebraMap K E)
  let _ : Algebra (LaurentSeries K) (LaurentSeries E) :=
    (m.comp (LaurentSeries.expand K n).toRingHom).toAlgebra
  let φ : A →ₐ[LaurentSeries K] LaurentSeries E := { toRingHom := f, commutes' := hf }
  let I := {ψ : A →ₐ[LaurentSeries K] LaurentSeries E // ψ ≠ φ}
  have diff (ψ : I) : ∃ x j, (ψ.val x).coeff j ≠ (f x).coeff j := by
    by_contra! h
    exact ψ.property (AlgHom.ext fun x ↦ HahnSeries.ext (funext (h x)))
  choose a j hj using diff
  let S := Set.range fun ψ : I ↦ (f (a ψ)).coeff (j ψ)
  have : Finite S := Set.finite_range _
  let L := FiniteGaloisIntermediateField.adjoin K S
  refine ⟨L, fun x u ↦ ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  let g : A →ₐ[LaurentSeries K] LaurentSeries E :=
    { toRingHom := (HahnSeries.mapRingHom σ.toRingHom).comp f
      commutes' := fun b ↦ by
        change HahnSeries.mapRingHom σ.toRingHom (f (algebraMap (LaurentSeries K) A b)) = _
        rw [hf]
        change _ = HahnSeries.mapRingHom (algebraMap K E) (LaurentSeries.expand K n b)
        apply HahnSeries.ext
        funext t
        simp only [HahnSeries.coeff_mapRingHom]
        exact σ.commutes _ }
  have hg (x : A) (t : ℤ) : (g x).coeff t = σ ((f x).coeff t) :=
    HahnSeries.coeff_mapRingHom _ _ _
  have eq : g = φ := by
    by_contra h
    let ψ : I := ⟨g, h⟩
    exact hj ψ ((hg _ _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (FiniteGaloisIntermediateField.subset_adjoin K S (Set.mem_range_self ψ))))
  rw [← hg, eq]
  rfl

private theorem disc_descent :
    ∃ (L : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (n : ℕ+)
      (g : A →+* LaurentSeries L), ∀ b, g (algebraMap (LaurentSeries K) A b) =
        HahnSeries.mapRingHom (algebraMap K L) (LaurentSeries.expand K n b) := by
  obtain ⟨n, f, hf⟩ := disc_level K A
  obtain ⟨L, hL⟩ := disc_constants K A n f hf
  let i : LaurentSeries L →+* LaurentSeries (AlgebraicClosure K) :=
    HahnSeries.mapRingHom L.val.toRingHom
  have h (x) : ∃ y, i y = f x :=
    (HahnSeries.mem_map_rangeS (f := L.val.toRingHom) (x := f x)).mpr fun t ↦
      ⟨⟨_, hL x t⟩, rfl⟩
  obtain ⟨g, hg⟩ := disc_factor f i h
  refine ⟨L, n, g, fun b ↦ i.injective ?_⟩
  rw [hg, hf]
  apply HahnSeries.ext
  funext t
  dsimp only [i]
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
  exact (L.val.commutes _).symm

end

/-- Paper: Complete IV.1.10.2, p. 406. Before scalar descent a finite field cover embeds
in a root extension after a finite extension of constants. Over an algebraically closed
base the extension of constants is trivial. No completion of the union occurs. -/
theorem disc_cofinal (K : Type) [Field K] [CharZero K]
    (A : Type) [Field A] [Algebra (HorizontalField K) A] [FiniteDimensional (HorizontalField K) A] :
    ∃ (L : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (n : ℕ+)
      (f : A →+* HorizontalField L),
      let b := f.comp (algebraMap (HorizontalField K) A)
      Continuous b ∧ (∀ t : K, b (algebraMap K _ t) = algebraMap L _ (algebraMap K L t)) ∧
      b (HorizontalField.ofPowerSeries K PowerSeries.X) =
        HorizontalField.ofPowerSeries L PowerSeries.X ^ (n : ℕ) := by
  let _ : Algebra (LaurentSeries K) A := inferInstanceAs (Algebra (HorizontalField K) A)
  have : FiniteDimensional (LaurentSeries K) A :=
    inferInstanceAs (FiniteDimensional (HorizontalField K) A)
  obtain ⟨L, n, f, hf⟩ := disc_descent K A
  refine ⟨L, n, f, ?_⟩
  let m : LaurentSeries K →+* LaurentSeries L := HahnSeries.mapRingHom (algebraMap K L)
  have h : f.comp (algebraMap (LaurentSeries K) A) = m.comp (LaurentSeries.expand K n).toRingHom :=
    RingHom.ext hf
  refine ⟨?_, fun t ↦ ?_, ?_⟩
  · exact h.symm ▸ (LaurentSeries.continuous_mapRingHom (algebraMap K L)).comp
      (LaurentSeries.continuous_expand n)
  · refine (hf (algebraMap K (LaurentSeries K) t)).trans ?_
    rw [(LaurentSeries.expand K n).commutes]
    change HahnSeries.mapRingHom (algebraMap K L)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C t)) =
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.C (algebraMap K L t))
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C, HahnSeries.mapRingHom_apply,
      HahnSeries.map_C]
  · refine (hf (HahnSeries.ofPowerSeries ℤ K PowerSeries.X)).trans ?_
    change _ = (HahnSeries.ofPowerSeries ℤ L PowerSeries.X) ^ (n : ℕ)
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_X, LaurentSeries.expand_single,
      HahnSeries.mapRingHom_single, map_one, ← RatFunc.single_one_eq_pow, mul_one]

section

private def cubic_defect (c : ℚˣ →* (AlgebraicClosure ℚ)ˣ)
    (hc : ∀ a, c a ^ 3 = Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom a) :
    ScalarLift ℚ ℚ →* rootsOfUnity 3 (AlgebraicClosure ℚ) := by
  let K := AlgebraicClosure ℚ
  let p := ScalarLift.proj ℚ ℚ
  exact
    { toFun := fun x ↦ ⟨x.coord 3 * (c (p x))⁻¹, by
        rw [mem_rootsOfUnity, mul_pow, inv_pow, hc]
        have h := x.coord_pow 1 3
        rw [one_mul, x.coord_one] at h
        exact (congrArg (fun a : Kˣ ↦ a * (Units.map (algebraMap ℚ K).toMonoidHom (p x))⁻¹)
          h).trans (mul_inv_cancel _)⟩
      map_one' := by
        apply Subtype.ext
        change 1 * (c (p 1))⁻¹ = 1
        rw [map_one, map_one, inv_one, mul_one]
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change (x.coord 3 * y.coord 3) * (c (p (x * y)))⁻¹ =
          (x.coord 3 * (c (p x))⁻¹) * (y.coord 3 * (c (p y))⁻¹)
        rw [map_mul, map_mul, mul_inv]
        ac_rfl }

private theorem scalar_coord_continuous (n : ℕ+) :
    let _ : TopologicalSpace kˣ := ⊥
    Continuous (fun x : ScalarLift F H ↦ x.coord n) := by
  let _ : TopologicalSpace kˣ := ⊥
  exact (continuous_apply n).comp continuous_induced_dom

private theorem scalar_proj_discrete_continuous {A : Type} [TopologicalSpace A] (c : Fˣ → A) :
    Continuous (fun x : ScalarLift F H ↦ c x.scalar) := by
  classical
  let _ : TopologicalSpace kˣ := ⊥
  have : DiscreteTopology kˣ := ⟨rfl⟩
  let e := Units.map (groundToAlgClosure F H).toMonoidHom
  let g : kˣ → A := fun a ↦ if h : a ∈ Set.range e then c h.choose else c 1
  have hg : Continuous g := continuous_of_discreteTopology
  convert hg.comp (scalar_coord_continuous (F := F) (H := H) 1) using 1
  funext x
  change c x.scalar = g (x.coord 1)
  rw [x.coord_one]
  have hx : e x.scalar ∈ Set.range e := ⟨x.scalar, rfl⟩
  rw [show g (e x.scalar) = c hx.choose from dite_eq_left hx]
  exact congrArg c ((Units.map_injective (groundToAlgClosure F H).injective) hx.choose_spec).symm

end

/-- Paper: Complete IV.1.10.2, p. 406. Sanity check with genuine cubic parameter
ramification and full image in the rational scalars. -/
theorem cubic_witness :
    ∃ (j : GeometricIndex ℚ ℚ) (χ : Character j), χ.n = 3 ∧ image j = ⊤ ∧
      ∃ x : ScalarLift ℚ ℚ, x ∉ j.J ∧ x.scalar = 1 := by
  classical
  let K := AlgebraicClosure ℚ
  obtain ⟨c, hc⟩ := exists_rat_cubeRoot_hom
  let p := ScalarLift.proj ℚ ℚ
  let ι := ParameterInertia.toScalarLift ℚ ℚ
  let q := cubic_defect c hc
  let _ : TopologicalSpace Kˣ := ⊥
  have : DiscreteTopology Kˣ := ⟨rfl⟩
  have hp : Continuous ((c.comp p) : ScalarLift ℚ ℚ → Kˣ) :=
    scalar_proj_discrete_continuous c
  let j : GeometricIndex ℚ ℚ :=
    { J :=
        { toSubgroup := q.ker
          isOpen' := by
            have hker : (q.ker : Set (ScalarLift ℚ ℚ)) =
                (fun x ↦ x.coord 3 * (c (p x))⁻¹) ⁻¹' ({1} : Set Kˣ) := by
              ext x
              exact Subtype.ext_iff
            rw [show q.ker.carrier = (q.ker : Set (ScalarLift ℚ ℚ)) from rfl, hker]
            exact (isOpen_discrete _).preimage ((scalar_coord_continuous 3).mul hp.inv) }
      finite := Finite.of_injective (QuotientGroup.quotientKerEquivRange q)
        (QuotientGroup.quotientKerEquivRange q).injective }
  have hq (x : ParameterInertia ℚ) : (q (ι x) : Kˣ) = inertiaCoord ℚ 3 x := by
    change (x.coord 3 : Kˣ) * (c 1)⁻¹ = x.coord 3
    rw [map_one, inv_one, mul_one]
  let hram : Ramification j :=
    ⟨3, fun x ↦ by
      change q (ι x) = 1 ↔ _
      rw [← Subtype.coe_inj, hq]
      exact inertia_coord_one_iff_power 3 x⟩
  let χ : Character j :=
    ⟨hram, c.comp (image j).subtype, fun x hx ↦ by
      change q x = 1 at hx
      exact (mul_inv_eq_one.mp (congrArg Subtype.val hx)).symm⟩
  have himage : image j = ⊤ := by
    apply eq_top_iff.mpr
    intro d _
    obtain ⟨x, hx⟩ := ScalarLift.proj_surjective ℚ ℚ d
    obtain ⟨v, hv⟩ := inertia_coord_surjective 3 (q x)⁻¹
    have hqx : q (ι v) = (q x)⁻¹ := Subtype.ext ((hq v).trans hv)
    refine ⟨ι v * x, ?_, ?_⟩
    · change q (ι v * x) = 1
      rw [map_mul, hqx, inv_mul_cancel]
    · change 1 * p x = d
      rw [one_mul, hx]
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  let a : rootsOfUnity 3 K :=
    ⟨Units.mk0 ω (hω.ne_zero (by decide)), (mem_rootsOfUnity _ _).mpr
      (Units.ext hω.pow_eq_one)⟩
  have ha : a ≠ 1 := fun ha ↦ hω.ne_one (by decide)
    (congrArg (fun x : rootsOfUnity 3 K ↦ ((x : Kˣ) : K)) ha)
  obtain ⟨x, hx⟩ := inertia_coord_surjective 3 a
  refine ⟨j, χ, rfl, himage, ι x, ?_, rfl⟩
  intro h
  apply ha
  apply Subtype.ext
  rw [← hx, ← hq, show q (ι x) = 1 from h]

end Masullo.PartIV.Chapter1.UniversalCovers
