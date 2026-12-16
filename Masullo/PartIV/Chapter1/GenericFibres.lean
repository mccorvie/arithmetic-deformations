module

public import Masullo.PartIV.Chapter1.GenericFibreAnalytic
import Masullo.PartIV.Chapter1.GenericFibres_Imports

/-! Complete, Part IV, Chapter 1, Sections IV.1.2.1–IV.1.2.2 (pp. 379–381):
"The arithmetic and geometric generic fibres" — choice of generic fibre and finite extensions of
the coefficient field.

This module and its public imports formalize:
1. Section IV.1.2.1 (`iv:whichgeneric`, pp. 379–380): the fibre `T_K = Spa(K((z)), K⟦z⟧)` of the
   punctured division tower `X` over `Spa(K, K)` with `h_n = ℓ⁻¹(z / n)` and scalar action
   `z ↦ a z` (eq. (IV.1.2.1.1) / `iv:genericpoint`), the change-of-parameter identification
   `T_H ≃ T` via `z = ℓ(h)`, and the category `FEt(𝒳_K)` of `D`-equivariant finite étale covers
   of `T_K` with base change and restriction from `FEt(𝒳)`.
2. Remark IV.1.2.1.1 (`iv:genplus`, p. 380): the Gauss valuation `|∑ b_i h^i|_r = max_i |b_i| r^i`
   over `Spa(K, 𝓞_K)` where `|h| > |b|` is possible, and the refined integral structure
   `T_K^+ = Spa(K((z)), 𝓞_K + z K⟦z⟧)` (eq. (IV.1.2.1.2) / `iv:genrefined`) on which `|z| < |b|`
   for every `b ∈ Kˣ`, every principal unit has valuation `1`, and restriction to `T_K` gives an
   equivalence on `D`-equivariant finite étale covers.
3. Section IV.1.2.2 (`iv:arithgen`, pp. 380–381): compatible geometric points (compatible roots
   `z^{1/n}` in an algebraically closed field over `k((z))`), the étale fundamental groups
   `Π_H`, `Π_{H'}`, `Π_{\overline H}` (eq. (IV.1.2.2.1) / `iv:genpi`), the canonical coordinate
   projections to `Gal(k / H')` and `\widehat{D}`, and Proposition IV.1.2.2.1 (`iv:arithpi`,
   eq. (IV.1.2.2.2) / `iv:arithprod`): `Π_{H'} ≃ Gal(k / H') × \widehat{D}`, compatibility with
   `Π_{H'} → Π_H`, and index `[H' : H]`.
4. Sanity checks and joint witness statements over `F = H = ℚ`. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.2: Finite extensions of the coefficient field and Proposition IV.1.2.2.1 (pp. 380–381) -/

section ArithmeticGenericFibre

/-- Paper: Complete IV.1.2.2, p. 380. A compatible system of `n`-th roots `z^{1/n}` of the
parameter `z` in an algebraically closed field `Ω` over `k((z))`, fixing compatible geometric
points for `𝒳_H`, `𝒳_{H'}`, and `𝒳_k`. -/
structure CompatibleZRoots (k Ω : Type u) [Field k] [Field Ω]
    [Algebra (HorizontalField k) Ω] where
  root : ℕ+ → Ω
  root_one : root 1 = algebraMap (HorizontalField k) Ω (HorizontalField.ofPowerSeries k PowerSeries.X)
  root_pow : ∀ n r : ℕ+, (root (n * r)) ^ (r : ℕ) = root n

/-- Compatible systems of `n`-th roots `z^{1/n}` exist in any algebraically closed field `Ω` over
`k((z))` (by choosing successive roots along `n!`). -/
theorem exists_compatibleZRoots (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField k) Ω] :
    Nonempty (CompatibleZRoots k Ω) := by
  let z : Ω := algebraMap (HorizontalField k) Ω (HorizontalField.ofPowerSeries k PowerSeries.X)
  let b : ℕ → Ω := Nat.rec z (fun j x ↦
    (IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos j)).choose)
  have step (j : ℕ) : b (j + 1) ^ (j + 1) = b j :=
    (IsAlgClosed.exists_pow_nat_eq (b j) (Nat.succ_pos j)).choose_spec
  have compatible (i j : ℕ) (hij : i ≤ j) (n : ℕ) (hn : n ∣ i.factorial) :
      b j ^ (j.factorial / n) = b i ^ (i.factorial / n) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (hn.trans (Nat.factorial_dvd_factorial hij)),
        pow_mul, step, ih]
  refine ⟨⟨fun n ↦ b n ^ ((n : ℕ).factorial / (n : ℕ)), ?_, ?_⟩⟩
  · exact (compatible 0 1 (by decide) 1 (one_dvd _)).trans (pow_one z)
  · intro n r
    change (b ((n : ℕ) * (r : ℕ)) ^ (((n : ℕ) * (r : ℕ)).factorial /
      ((n : ℕ) * (r : ℕ)))) ^ (r : ℕ) = b n ^ ((n : ℕ).factorial / (n : ℕ))
    have hd := Nat.dvd_factorial (Nat.mul_pos n.pos r.pos) (le_refl ((n : ℕ) * (r : ℕ)))
    have he : (((n : ℕ) * (r : ℕ)).factorial / ((n : ℕ) * (r : ℕ))) * (r : ℕ) =
        ((n : ℕ) * (r : ℕ)).factorial / (n : ℕ) := by
      have hfactor : (n : ℕ) * ((((n : ℕ) * (r : ℕ)).factorial /
          ((n : ℕ) * (r : ℕ))) * (r : ℕ)) = ((n : ℕ) * (r : ℕ)).factorial := by
        rw [Nat.mul_left_comm, Nat.div_mul_cancel hd]
      exact (Nat.mul_div_cancel_left _ n.pos).symm.trans
        (congrArg (fun m : ℕ ↦ m / (n : ℕ)) hfactor)
    rw [← pow_mul, he]
    exact compatible n _ (Nat.le_mul_of_pos_right _ r.pos) n (Nat.dvd_factorial n.pos le_rfl)

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.1.2.2, eq. (IV.1.2.2.1) (`iv:genpi`), p. 380. The compatible geometric
fibre functor on `FEt(𝒳_K)` for any field `K` equipped with `F → K → H̄` and a fixed geometric
point `Ω` over `H̄((z))`. Its automorphism group `Aut (genericFiberFunctor F H K Ω)` is `Π_K`
(`Π_H`, `Π_{H'}`, or `Π_{\overline H}`). -/
@[expose] def genericFiberFunctor (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    EquivariantGenericCover F K ⥤ FintypeCat.{u} :=
  letI : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  { obj E := (CommAlgCat.FiniteEtale.fiber (HorizontalField K) Ω).obj (op E.alg)
    map u := (CommAlgCat.FiniteEtale.fiber (HorizontalField K) Ω).map
      (CommAlgCat.FiniteEtale.ofHom u.toAlgHom).op
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- Helper: natural isomorphism identifying the geometric fibre after base change
`FEt(𝒳_{K₁}) ⥤ FEt(𝒳_{K₂})` with the geometric fibre over `K₁`. -/
@[expose] def genericFiberBaseChangeIso (K₁ K₂ Ω : Type u) [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    [Algebra K₁ (AlgebraicClosure H)] [Algebra K₂ (AlgebraicClosure H)]
    [IsScalarTower K₁ K₂ (AlgebraicClosure H)]
    [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    genericFiberFunctor F H K₁ Ω ≅
      genericCoverBaseChange F K₁ K₂ ⋙ genericFiberFunctor F H K₂ Ω :=
  letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  letI : Algebra (HorizontalField K₁) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K₁ (AlgebraicClosure H)))).toAlgebra
  letI : Algebra (HorizontalField K₂) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K₂ (AlgebraicClosure H)))).toAlgebra
  haveI : IsScalarTower (HorizontalField K₁) (HorizontalField K₂) Ω :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change (algebraMap (HorizontalField (AlgebraicClosure H)) Ω)
          (HorizontalField.map (algebraMap K₁ (AlgebraicClosure H)) x) =
        (algebraMap (HorizontalField (AlgebraicClosure H)) Ω)
          (HorizontalField.map (algebraMap K₂ (AlgebraicClosure H))
            (HorizontalField.map (algebraMap K₁ K₂) x))
      congr 1
      apply (HorizontalField.toLaurentSeries (AlgebraicClosure H)).injective
      ext n
      change (algebraMap K₁ (AlgebraicClosure H))
          ((HorizontalField.toLaurentSeries K₁ x).coeff n) =
        (algebraMap K₂ (AlgebraicClosure H))
          ((algebraMap K₁ K₂) ((HorizontalField.toLaurentSeries K₁ x).coeff n))
      exact IsScalarTower.algebraMap_apply K₁ K₂ (AlgebraicClosure H) _
  NatIso.ofComponents
    (fun E ↦ FintypeCat.equivEquivIso
      (Algebra.TensorProduct.liftEquivRight (HorizontalField K₁) (HorizontalField K₂) E.alg.obj Ω))
    (fun {X Y} u ↦ by
      ext f
      apply AlgHom.ext
      intro e
      change (Algebra.TensorProduct.liftEquivRight (HorizontalField K₁) (HorizontalField K₂)
          Y.alg.obj Ω (f.comp u.toAlgHom)) e =
        ((Algebra.TensorProduct.liftEquivRight (HorizontalField K₁) (HorizontalField K₂)
          X.alg.obj Ω f).comp
          (Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
            u.toAlgHom)) e
      induction e using TensorProduct.inductionOn with
      | tmul r x =>
        simp [Algebra.TensorProduct.liftEquivRight, Algebra.TensorProduct.map_tmul]
        rfl
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy])

section

open scoped CategoryTheory.PreGaloisCategory

private theorem continuous_whisker_conjugate {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) (S : C ⥤ FintypeCat.{u}) (T : D ⥤ FintypeCat.{u}) (α : S ≅ P ⋙ T) :
    Continuous (fun γ : Aut T ↦ Aut.of (α ≪≫ Functor.isoWhiskerLeft P γ.asIso ≪≫ α.symm)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun E ↦ ?_)
  let conjugate (σ : Aut (T.obj (P.obj E))) : Aut (S.obj E) :=
    Aut.of (α.app E ≪≫ σ.asIso ≪≫ (α.app E).symm)
  have hc : Continuous conjugate := continuous_of_discreteTopology
  have he : Continuous (PreGaloisCategory.autEmbedding T) := continuous_induced_dom
  exact hc.comp ((continuous_apply (P.obj E)).comp he)

end

theorem genericPiMap_continuous (K₁ K₂ Ω : Type u) [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    [Algebra K₁ (AlgebraicClosure H)] [Algebra K₂ (AlgebraicClosure H)]
    [IsScalarTower K₁ K₂ (AlgebraicClosure H)]
    [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    let α := genericFiberBaseChangeIso F H K₁ K₂ Ω
    Continuous (fun γ : Aut (genericFiberFunctor F H K₂ Ω) ↦
      Aut.of (α ≪≫ Functor.isoWhiskerLeft (genericCoverBaseChange F K₁ K₂) γ.asIso ≪≫ α.symm)) := by
  exact continuous_whisker_conjugate (genericCoverBaseChange F K₁ K₂)
    (genericFiberFunctor F H K₁ Ω) (genericFiberFunctor F H K₂ Ω)
    (genericFiberBaseChangeIso F H K₁ K₂ Ω)

/-- Paper: Complete IV.1.2.2 & IV.1.2.4, pp. 380–382. The natural continuous homomorphism
`Π_{K₂} → Π_{K₁}` induced by base change of covers `FEt(𝒳_{K₁}) ⥤ FEt(𝒳_{K₂})`. -/
@[expose] def genericPiMap (K₁ K₂ Ω : Type u) [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    [Algebra K₁ (AlgebraicClosure H)] [Algebra K₂ (AlgebraicClosure H)]
    [IsScalarTower K₁ K₂ (AlgebraicClosure H)]
    [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Aut (genericFiberFunctor F H K₂ Ω) →ₜ* Aut (genericFiberFunctor F H K₁ Ω) where
  toFun γ :=
    let α := genericFiberBaseChangeIso F H K₁ K₂ Ω
    Aut.of (α ≪≫ Functor.isoWhiskerLeft (genericCoverBaseChange F K₁ K₂) γ.asIso ≪≫ α.symm)
  map_one' := by
    ext E x
    change ((genericFiberBaseChangeIso F H K₁ K₂ Ω).hom.app E ≫
      𝟙 _ ≫ (genericFiberBaseChangeIso F H K₁ K₂ Ω).inv.app E) x = x
    simp
  map_mul' γ₁ γ₂ := by
    ext E x
    change ((genericFiberBaseChangeIso F H K₁ K₂ Ω).hom.app E ≫
      ((γ₂.asIso.hom.app _ ≫ γ₁.asIso.hom.app _) ≫
        (genericFiberBaseChangeIso F H K₁ K₂ Ω).inv.app E)) x = _
    simp
  continuous_toFun := genericPiMap_continuous F H K₁ K₂ Ω

/-- The constant scalar quotient cover of `𝒳_K` attached to a finite-index normal subgroup `N` of
`D = Fˣ`: coordinate algebra `(Fˣ ⧸ N) → K((z))` with `a ∈ Fˣ` acting by `z ↦ a z` and shifting
sheets by `a`. -/
theorem scalarQuotientCover_finiteEtale (K : Type u) [Field K]
    (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
    Module.Finite (HorizontalField K) (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → HorizontalField K) ∧
    Algebra.Etale (HorizontalField K) (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → HorizontalField K) := by
  exact ⟨inferInstance, inferInstance⟩

/-- Paper: Complete IV.1.2.2–IV.1.2.3, pp. 380–382. The scalar quotient cover of `𝒳_K` attached
to `N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)`. -/
@[expose] def scalarQuotientCover (K : Type u) [Field K] [Algebra F K]
    (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) : EquivariantGenericCover F K :=
  haveI : Module.Finite (HorizontalField K) (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → HorizontalField K) :=
    (scalarQuotientCover_finiteEtale F K N).1
  haveI : Algebra.Etale (HorizontalField K) (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → HorizontalField K) :=
    (scalarQuotientCover_finiteEtale F K N).2
  { alg := CommAlgCat.FiniteEtale.of (HorizontalField K)
      (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → HorizontalField K)
    act := fun a ↦
      { toFun := fun f q ↦ zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
          (f (QuotientGroup.mk a * q))
        invFun := fun f q ↦ (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)).symm
          (f ((QuotientGroup.mk a)⁻¹ * q))
        left_inv := fun f ↦ funext fun q ↦ by
          simp [← mul_assoc]
        right_inv := fun f ↦ funext fun q ↦ by
          simp [← mul_assoc]
        map_mul' := fun f g ↦ funext fun q ↦ map_mul _ _ _
        map_add' := fun f g ↦ funext fun q ↦ map_add _ _ _ }
    act_algebraMap := fun a f ↦ funext fun q ↦ rfl
    act_one := fun f ↦ funext fun q ↦ by
      change zScaleEquiv (Units.map (algebraMap F K).toMonoidHom 1) (f (QuotientGroup.mk 1 * q)) = f q
      rw [map_one, QuotientGroup.mk_one, one_mul]
      apply (HorizontalField.toLaurentSeries K).injective
      ext n
      rw [zScaleEquiv_coeff]
      simp
    act_mul := fun a b f ↦ funext fun q ↦ by
      change zScaleEquiv (Units.map (algebraMap F K).toMonoidHom (a * b))
          (f (QuotientGroup.mk (a * b) * q)) =
        zScaleEquiv (Units.map (algebraMap F K).toMonoidHom b)
          (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
            (f (QuotientGroup.mk a * (QuotientGroup.mk b * q))))
      have hq : QuotientGroup.mk (s := N.toSubgroup) (a * b) * q =
          QuotientGroup.mk a * (QuotientGroup.mk b * q) := by
        rw [QuotientGroup.mk_mul, mul_assoc]
      rw [hq]
      apply (HorizontalField.toLaurentSeries K).injective
      ext n
      rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, map_mul, mul_zpow,
        Units.val_mul, mul_comm ((_ : Kˣ) : K), mul_assoc] }

section

private theorem scalar_eval_bijective (A B I : Type*) [Field A] [Field B] [Algebra A B]
    [Finite I] : Function.Bijective (fun i : I ↦ (Algebra.ofId A B).comp (Pi.evalAlgHom A _ i)) := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro i j h
    by_contra hij
    have he := DFunLike.congr_fun h (Function.update (0 : I → A) i 1)
    apply one_ne_zero (α := B)
    simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Function.update_self,
      Function.update_of_ne (Ne.symm hij), Pi.zero_apply, map_zero, map_one] using he
  · intro f
    let e (i : I) := Function.update (1 : I → A) i 0
    have he : ∏ i, e i = 0 := by
      funext j
      rw [Finset.prod_apply, Pi.zero_apply, Finset.prod_eq_zero (Finset.mem_univ j)]
      exact Function.update_self j 0 1
    have hf : ∏ i, f (e i) = 0 := by rw [← map_prod, he, map_zero]
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hf
    refine ⟨i, AlgHom.ext fun x ↦ ?_⟩
    let c := algebraMap A (I → A) (x i)
    have hx : e i * (x - c) = x - c := by
      funext j
      by_cases hj : j = i
      · subst j
        change e i i * (x i - x i) = x i - x i
        rw [sub_self, mul_zero]
      · change e i j * (x j - c j) = x j - c j
        simp only [e, Function.update_of_ne hj, Pi.one_apply, one_mul]
    have hx' := congrArg f hx
    rw [map_mul, hi, zero_mul, map_sub, f.commutes, eq_comm, sub_eq_zero] at hx'
    exact hx'.symm

private def scalarCoverReindex (K : Type u) [Field K] [Algebra F K]
    (M N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ))
    (f : ((GrpCat.of Fˣ) ⧸ M.toSubgroup) → ((GrpCat.of Fˣ) ⧸ N.toSubgroup))
    (hf : ∀ (a : Fˣ) q, f (QuotientGroup.mk a * q) = QuotientGroup.mk a * f q) :
    scalarQuotientCover F K M ⟶ scalarQuotientCover F K N where
  toAlgHom := AlgHom.pi fun q ↦ Pi.evalAlgHom (HorizontalField K) _ (f q)
  comm a x := funext fun q ↦ congrArg (fun t ↦
    zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) (x t)) (hf a q)

end

/-- Paper: Complete IV.1.2.2–IV.1.2.3, pp. 380–382. Existence and uniqueness of the canonical
continuous scalar projection `Π_K → \widehat{D}` determined on every finite scalar quotient cover
`scalarQuotientCover F K N` by evaluating at the base sheet `1 ∈ Fˣ ⧸ N`. -/
theorem existsUnique_genericPiToScalar (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∃! ρ : Aut (genericFiberFunctor F H K Ω) →ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ),
      ∀ (γ : Aut (genericFiberFunctor F H K Ω))
        (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)),
        let evalAt (q : (GrpCat.of Fˣ) ⧸ N.toSubgroup) :
            (scalarQuotientCover F K N).alg.obj →ₐ[HorizontalField K] Ω :=
          (Algebra.ofId (HorizontalField K) Ω).comp (Pi.evalAlgHom (HorizontalField K) _ q)
        γ.asIso.hom.app (scalarQuotientCover F K N) (evalAt 1) =
          evalAt ((ρ γ).val N) := by
  open scoped CategoryTheory.PreGaloisCategory in
  classical
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let T := genericFiberFunctor F H K Ω
  let Q (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let e (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
      Q N ≃ T.obj (scalarQuotientCover F K N) :=
    Equiv.ofBijective (fun p ↦ (Algebra.ofId (HorizontalField K) Ω).comp
      (Pi.evalAlgHom (HorizontalField K) _ p)) (scalar_eval_bijective _ _ _)
  let q (γ : Aut T) (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :=
    (e N).symm (γ • e N 1)
  have hq (γ : Aut T) (N) : e N (q γ N) = γ • e N 1 := (e N).apply_symm_apply _
  have reindex (γ : Aut T) (M N) (f : Q M → Q N)
      (hf : ∀ (a : Fˣ) p, f (QuotientGroup.mk a * p) = QuotientGroup.mk a * f p) :
      γ • e N (f 1) = e N (f (q γ M)) := by
    let v := scalarCoverReindex F K M N f hf
    have hv (p : Q M) : T.map v (e M p) = e N (f p) := rfl
    rw [← hv, PreGaloisCategory.mulAction_naturality T γ v (e M 1), ← hq γ M, hv]
  let ρ : Aut T →ₜ* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) :=
    { toFun := fun γ ↦ ⟨q γ, fun M N t ↦ by
        let f := QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) t.le
        have h := reindex γ M N f (fun a p ↦ by rw [map_mul]; rfl)
        rw [map_one, ← hq] at h
        exact (e N).injective h.symm⟩
      map_one' := by
        apply Subtype.ext (funext fun N ↦ (e N).injective ?_)
        exact (hq 1 N).trans (one_smul _ _)
      map_mul' := fun γ δ ↦ by
        apply Subtype.ext (funext fun N ↦ (e N).injective ?_)
        change e N (q (γ * δ) N) = e N (q γ N * q δ N)
        rw [hq, mul_smul, ← hq δ]
        simpa only [one_mul] using reindex γ N N (fun p ↦ p * q δ N) (fun _ _ ↦ mul_assoc _ _ _)
      continuous_toFun := by
        let _ : ∀ N, TopologicalSpace (Q N) := fun _ ↦ ⊥
        refine (continuous_pi fun N ↦ ?_).subtype_mk _
        exact (continuous_of_discreteTopology (f := (e N).symm)).comp
          (continuous_id.smul continuous_const) }
  refine ⟨ρ, fun γ N ↦ (hq γ N).symm, fun ρ' hρ' ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro γ
  apply Subtype.ext (funext fun N ↦ (e N).injective ?_)
  exact (hρ' γ N).symm.trans (hq γ N).symm

/-- Paper: Complete IV.1.2.2–IV.1.2.3, eqs. (IV.1.2.2.2), (IV.1.2.3.3), pp. 380–381. The
canonical continuous projection `Π_K → \widehat{D}` remembering the scalar action on sheets. -/
def genericPiToScalar (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Aut (genericFiberFunctor F H K Ω) →ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) :=
  (existsUnique_genericPiToScalar F H K Ω).exists.choose

/-- Characterization of `genericPiToScalar`: its `N`-th component in `\widehat{D}` records the
image of the identity sheet of `scalarQuotientCover F K N`. -/
theorem genericPiToScalar_spec (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : Aut (genericFiberFunctor F H K Ω))
    (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    let evalAt (q : (GrpCat.of Fˣ) ⧸ N.toSubgroup) :
        (scalarQuotientCover F K N).alg.obj →ₐ[HorizontalField K] Ω :=
      (Algebra.ofId (HorizontalField K) Ω).comp (Pi.evalAlgHom (HorizontalField K) _ q)
    γ.asIso.hom.app (scalarQuotientCover F K N) (evalAt 1) =
      evalAt ((genericPiToScalar F H K Ω γ).val N) :=
  (existsUnique_genericPiToScalar F H K Ω).exists.choose_spec γ N

/-- Paper: Complete IV.1.2.2, p. 380. The finite étale `K`-algebra `L` for a finite Galois
intermediate extension `L / K` inside `H̄`, equipped with trivial `D`-action and pulled back to
`𝒳_K`. -/
theorem coeffGaloisCover_finiteEtale (K : Type u) [Field K] [Algebra K (AlgebraicClosure H)]
    (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) :
    Module.Finite K L.toIntermediateField ∧ Algebra.Etale K L.toIntermediateField := by
  exact ⟨inferInstance, ⟨Algebra.FormallyEtale.of_isSeparable K L.toIntermediateField,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩

/-- The coefficient cover `L((z))` of `𝒳_K` attached to a finite Galois intermediate field `L / K`
inside `H̄` with trivial `D`-action. -/
@[expose] def coeffGaloisCover (K : Type u) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure H)]
    (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) : EquivariantGenericCover F K :=
  haveI : Module.Finite K L.toIntermediateField := (coeffGaloisCover_finiteEtale H K L).1
  haveI : Algebra.Etale K L.toIntermediateField := (coeffGaloisCover_finiteEtale H K L).2
  (genericPullback F K).obj
    { V := op (CommAlgCat.FiniteEtale.of K L.toIntermediateField)
      ρ := 1 }

section CoefficientProjection

open InfiniteGalois

private theorem ag_coeff {K k : Type u} [Field K] [Field k] (i : K →+* k) (x : K) :
    algebraMap k (HorizontalField k) (i x) = HorizontalField.map i (algebraMap K (HorizontalField K) x) := by
  apply (HorizontalField.toLaurentSeries k).injective
  change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C (i x)) =
    (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C x)).map i
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
  ext n
  by_cases h : n = 0
  · subst n; simp [HahnSeries.C_apply]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

private theorem ag_galois (K : Type u) [Field K] [Algebra K (AlgebraicClosure H)] :
    IsGalois K (AlgebraicClosure H) := by
  have : CharZero K := RingHom.charZero (algebraMap K (AlgebraicClosure H))
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure H) := Algebra.IsAlgebraic.trans ℚ H _
  have : IsAlgClosure K (AlgebraicClosure H) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) _⟩
  exact ⟨⟩

/-- Assemble the finite projections using the profinite limit with its discrete coordinates. -/
private theorem ag_limit {K k : Type u} {G : Type*} [Field K] [Field k] [Algebra K k] [IsGalois K k]
    [Group G] [TopologicalSpace G]
    (q : ∀ L : FiniteGaloisIntermediateField K k, G →ₜ* Gal(L/K))
    (h : ∀ (L M : FiniteGaloisIntermediateField K k) (i : L ≤ M) (g : G) (x : L),
      (q L g x).val = (q M g ⟨x.val, i x.property⟩).val) :
    ∃! π : G →ₜ* Gal(k/K), ∀ (g : G) (L : FiniteGaloisIntermediateField K k) (x : L),
      π g x.val = (q L g x).val := by
  let f : G →ₜ* ProfiniteGrp.limit.{u, u} (asProfiniteGaloisGroupFunctor K k) :=
    { toFun := fun g ↦ ⟨fun L ↦ q L.unop g, fun L M i ↦ by
        let _ : Algebra M.unop L.unop := RingHom.toAlgebra (Subsemiring.inclusion i.unop.le)
        have : IsScalarTower K M.unop L.unop := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        change (q L.unop g).restrictNormal M.unop = q M.unop g
        apply AlgEquiv.ext
        intro x
        apply Subtype.ext
        exact (congrArg (fun z : L.unop ↦ z.val)
          (AlgEquiv.restrictNormal_commutes (q L.unop g) M.unop x)).trans
            (h _ _ i.unop.le g x).symm⟩
      map_one' := Subtype.ext (funext fun L ↦ map_one (q L.unop))
      map_mul' := fun g g' ↦ Subtype.ext (funext fun L ↦ map_mul (q L.unop) g g')
      continuous_toFun := by
        refine (continuous_pi fun L ↦ ?_).subtype_mk _
        exact (continuous_of_discreteTopology (f := fun s : Gal(L.unop/K) ↦
          (show (asProfiniteGaloisGroupFunctor K k).obj L from s))).comp (q L.unop).continuous }
  let e := continuousMulEquivToLimit K k
  let π := e.symm.toContinuousMonoidHom.comp f
  have hp (g : G) (L : FiniteGaloisIntermediateField K k) (x : L) :
      π g x.val = (q L g x).val := by
    have he : e (π g) = f g := e.apply_symm_apply _
    have hg : (π g).restrictNormal L = q L g := congrArg (proj L) he
    exact (AlgEquiv.restrictNormal_commutes (π g) L x).symm.trans
      (congrArg (fun σ : Gal(L/K) ↦ (σ x).val) hg)
  refine ⟨π, hp, fun π' hp' ↦ ContinuousMonoidHom.ext fun g ↦ AlgEquiv.ext fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin K {x}
  have hx : x ∈ L.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin _ _ rfl
  exact (hp' g L ⟨x, hx⟩).trans (hp g L ⟨x, hx⟩).symm

/-- Identify a coefficient fibre with the finite Galois group. Factoring the embeddings
through the algebraic closure avoids any choice of a separate `L`-algebra structure on `Ω`. -/
private def ag_emb {K k Ω : Type u} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed k]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K k) :
    Gal(L/K) ≃ (HorizontalField K ⊗[K] L →ₐ[HorizontalField K] Ω) :=
  (Normal.algHomEquivAut K k L).symm.trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω k (fun _ ↦ IsAlgClosed.splits _)).trans
      (Algebra.TensorProduct.liftEquivRight _ _ _ _))

private theorem ag_emb_apply {K k Ω : Type u} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed k]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K k) (σ : Gal(L/K)) (x : L) :
    ag_emb (Ω := Ω) L σ (1 ⊗ₜ[K] x) = algebraMap k Ω (σ x).val := by
  rw [ag_emb, Equiv.trans_apply, Equiv.trans_apply, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end CoefficientProjection

/-- Paper: Complete IV.1.2.2, Proposition IV.1.2.2.1, p. 380. Existence and uniqueness of the
canonical continuous Galois projection `Π_K → Gal(H̄ / K)` determined on every finite Galois
coefficient cover `L((z))` by acting on the canonical inclusion `L ↪ H̄ ↪ Ω`. -/
theorem existsUnique_arithPiToGal (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    letI : Algebra (AlgebraicClosure H) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
    letI : Algebra K Ω :=
      ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
    haveI : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower K (HorizontalField K) Ω :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        change algebraMap (HorizontalField (AlgebraicClosure H)) Ω
            (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H))
              (algebraMap K (AlgebraicClosure H) x)) =
          algebraMap (HorizontalField (AlgebraicClosure H)) Ω
            (HorizontalField.map (algebraMap K (AlgebraicClosure H))
              (algebraMap K (HorizontalField K) x))
        congr 1
        apply (HorizontalField.toLaurentSeries (AlgebraicClosure H)).injective
        ext n
        cases n with
        | ofNat m =>
          change (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) x)))).coeff (m : ℤ) =
            algebraMap K (AlgebraicClosure H)
              ((HorizontalField.toLaurentSeries K
                (HorizontalField.ofPowerSeries K (PowerSeries.C x))).coeff (m : ℤ))
          rw [ofPowerSeries_coeff_nat, ofPowerSeries_coeff_nat]
          cases m with
          | zero => simp
          | succ m => simp
        | negSucc m =>
          have h1 : (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) x)))).coeff (Int.negSucc m) = 0 := by
            change (HahnSeries.embDomain Nat.castOrderEmbedding _).coeff (Int.negSucc m) = 0
            apply HahnSeries.embDomain_of_notMem_range
            intro ⟨k, hk⟩; cases hk
          have h2 : (HorizontalField.toLaurentSeries K
              (HorizontalField.ofPowerSeries K (PowerSeries.C x))).coeff (Int.negSucc m) = 0 := by
            change (HahnSeries.embDomain Nat.castOrderEmbedding _).coeff (Int.negSucc m) = 0
            apply HahnSeries.embDomain_of_notMem_range
            intro ⟨k, hk⟩; cases hk
          change (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) x)))).coeff (Int.negSucc m) =
            algebraMap K (AlgebraicClosure H)
              ((HorizontalField.toLaurentSeries K
                (HorizontalField.ofPowerSeries K (PowerSeries.C x))).coeff (Int.negSucc m))
          rw [h1, h2, map_zero]
    ∃! π : Aut (genericFiberFunctor F H K Ω) →ₜ* Gal(AlgebraicClosure H / K),
      ∀ (γ : Aut (genericFiberFunctor F H K Ω))
        (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)),
        let ι_L : (coeffGaloisCover F H K L).alg.obj →ₐ[HorizontalField K] Ω :=
          Algebra.TensorProduct.lift (Algebra.ofId (HorizontalField K) Ω)
            ((IsScalarTower.toAlgHom K (AlgebraicClosure H) Ω).comp L.toIntermediateField.val)
            (fun _ _ ↦ mul_comm _ _)
        let img : (coeffGaloisCover F H K L).alg.obj →ₐ[HorizontalField K] Ω :=
          γ.asIso.hom.app (coeffGaloisCover F H K L) ι_L
        ∀ x : L.toIntermediateField,
          img (1 ⊗ₜ[K] x) =
            algebraMap (AlgebraicClosure H) Ω (π γ (x : AlgebraicClosure H)) := by
  open scoped CategoryTheory.PreGaloisCategory in
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (AlgebraicClosure H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra K Ω :=
    ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω) (ag_coeff _ x)
  have : IsGalois K (AlgebraicClosure H) := ag_galois H K
  let T := genericFiberFunctor F H K Ω
  let e (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) :
      Gal(L/K) ≃ T.obj (coeffGaloisCover F H K L) := ag_emb L
  let q (L) (γ : Aut T) := (e L).symm (γ • e L 1)
  have hq (L) (γ : Aut T) : e L (q L γ) = γ • e L 1 := (e L).apply_symm_apply _
  let coverMap {L M : FiniteGaloisIntermediateField K (AlgebraicClosure H)}
      (f : L →ₐ[K] M) : coeffGaloisCover F H K M ⟶ coeffGaloisCover F H K L :=
    have : Algebra.Etale K L := (coeffGaloisCover_finiteEtale H K L).2
    have : Algebra.Etale K M := (coeffGaloisCover_finiteEtale H K M).2
    (genericPullback F K).map (X := ⟨op (CommAlgCat.FiniteEtale.of K M), 1⟩)
      (Y := ⟨op (CommAlgCat.FiniteEtale.of K L), 1⟩)
      ⟨(CommAlgCat.FiniteEtale.ofHom f).op, fun a ↦ by simp⟩

  have hn (L M : FiniteGaloisIntermediateField K (AlgebraicClosure H))
      (f : L →ₐ[K] M) (s : Gal(L/K)) (t : Gal(M/K)) (h : ∀ x, (s x).val = (t (f x)).val) :
      e L s = T.map (coverMap f) (e M t) := by
    apply (Algebra.TensorProduct.liftEquivRight K (HorizontalField K) L Ω).symm.injective
    apply AlgHom.ext
    intro x
    change ag_emb L s (1 ⊗ₜ[K] x) = ag_emb (Ω := Ω) M t (1 ⊗ₜ[K] f x)
    rw [ag_emb_apply, ag_emb_apply, h]
  let r (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) : Aut T →ₜ* Gal(L/K) :=
    { toFun := q L
      map_one' := (e L).injective ((hq L 1).trans (one_smul _ _))
      map_mul' := fun γ δ ↦ by
        apply (e L).injective
        let f := (q L δ).toAlgHom
        rw [hq, mul_smul, ← hq L δ, hn L L f (q L δ) 1 (fun _ ↦ rfl),
          PreGaloisCategory.mulAction_naturality, ← hq]
        exact (hn L L f _ _ (fun _ ↦ rfl)).symm
      continuous_toFun := (continuous_of_discreteTopology (f := (e L).symm)).comp
        (continuous_id.smul continuous_const) }
  have hr (L M : FiniteGaloisIntermediateField K (AlgebraicClosure H)) (i : L ≤ M)
      (γ : Aut T) (x : L) : (r L γ x).val = (r M γ ⟨x.val, i x.property⟩).val := by
    let f := IntermediateField.inclusion (show L.toIntermediateField ≤ M.toIntermediateField from i)
    have he : e L (q L γ) = T.map (coverMap f) (e M (q M γ)) := by
      rw [hq, hq, hn L M f 1 1 (fun _ ↦ rfl), PreGaloisCategory.mulAction_naturality]
    apply (algebraMap (AlgebraicClosure H) Ω).injective
    rw [← ag_emb_apply L (r L γ) x, ← ag_emb_apply M (r M γ) ⟨x.val, i x.property⟩]
    exact DFunLike.congr_fun (show ag_emb (Ω := Ω) L (q L γ) =
      (ag_emb M (q M γ)).comp (coverMap f).toAlgHom from he) (1 ⊗ₜ[K] x)
  obtain ⟨π, hπ, hu⟩ := ag_limit r hr
  have hv (γ : Aut T) (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) (x : L) :
      (show (coeffGaloisCover F H K L).alg.obj →ₐ[HorizontalField K] Ω from γ • e L 1)
        (1 ⊗ₜ[K] x) = algebraMap (AlgebraicClosure H) Ω (r L γ x).val := by
    rw [← hq]
    exact ag_emb_apply L _ _
  refine ⟨π, fun γ L x ↦ (hv γ L x).trans (congrArg _ (hπ γ L x).symm), fun π' hπ' ↦ ?_⟩
  exact hu π' fun γ L x ↦ (algebraMap (AlgebraicClosure H) Ω).injective
    ((hπ' γ L x).symm.trans (hv γ L x))

/-- Paper: Complete IV.1.2.2, Proposition IV.1.2.2.1, p. 380. The canonical continuous projection
`Π_K → Gal(H̄ / K)` recording the Galois action on coefficients. -/
def arithPiToGal (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Aut (genericFiberFunctor F H K Ω) →ₜ* Gal(AlgebraicClosure H / K) :=
  (existsUnique_arithPiToGal F H K Ω).exists.choose

/-- Characterization of `arithPiToGal`: on every finite Galois coefficient cover `L((z))`,
`γ ∈ Π_K` sends the canonical embedding `1 ⊗ x ↦ x` to `1 ⊗ x ↦ (arithPiToGal γ)(x)`. -/
theorem arithPiToGal_spec (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : Aut (genericFiberFunctor F H K Ω))
    (L : FiniteGaloisIntermediateField K (AlgebraicClosure H)) (x : L.toIntermediateField) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    letI : Algebra (AlgebraicClosure H) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
    letI : Algebra K Ω :=
      ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
    haveI : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower K (HorizontalField K) Ω :=
      IsScalarTower.of_algebraMap_eq fun y ↦ by
        change algebraMap (HorizontalField (AlgebraicClosure H)) Ω
            (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H))
              (algebraMap K (AlgebraicClosure H) y)) =
          algebraMap (HorizontalField (AlgebraicClosure H)) Ω
            (HorizontalField.map (algebraMap K (AlgebraicClosure H))
              (algebraMap K (HorizontalField K) y))
        congr 1
        apply (HorizontalField.toLaurentSeries (AlgebraicClosure H)).injective
        ext n
        cases n with
        | ofNat m =>
          change (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) y)))).coeff (m : ℤ) =
            algebraMap K (AlgebraicClosure H)
              ((HorizontalField.toLaurentSeries K
                (HorizontalField.ofPowerSeries K (PowerSeries.C y))).coeff (m : ℤ))
          rw [ofPowerSeries_coeff_nat, ofPowerSeries_coeff_nat]
          cases m with
          | zero => simp
          | succ m => simp
        | negSucc m =>
          have h1 : (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) y)))).coeff (Int.negSucc m) = 0 := by
            change (HahnSeries.embDomain Nat.castOrderEmbedding _).coeff (Int.negSucc m) = 0
            apply HahnSeries.embDomain_of_notMem_range
            intro ⟨k, hk⟩; cases hk
          have h2 : (HorizontalField.toLaurentSeries K
              (HorizontalField.ofPowerSeries K (PowerSeries.C y))).coeff (Int.negSucc m) = 0 := by
            change (HahnSeries.embDomain Nat.castOrderEmbedding _).coeff (Int.negSucc m) = 0
            apply HahnSeries.embDomain_of_notMem_range
            intro ⟨k, hk⟩; cases hk
          change (HorizontalField.toLaurentSeries (AlgebraicClosure H)
              (HorizontalField.ofPowerSeries (AlgebraicClosure H)
                (PowerSeries.C (algebraMap K (AlgebraicClosure H) y)))).coeff (Int.negSucc m) =
            algebraMap K (AlgebraicClosure H)
              ((HorizontalField.toLaurentSeries K
                (HorizontalField.ofPowerSeries K (PowerSeries.C y))).coeff (Int.negSucc m))
          rw [h1, h2, map_zero]
    let ι_L : (coeffGaloisCover F H K L).alg.obj →ₐ[HorizontalField K] Ω :=
      Algebra.TensorProduct.lift (Algebra.ofId (HorizontalField K) Ω)
        ((IsScalarTower.toAlgHom K (AlgebraicClosure H) Ω).comp L.toIntermediateField.val)
        (fun _ _ ↦ mul_comm _ _)
    let img : (coeffGaloisCover F H K L).alg.obj →ₐ[HorizontalField K] Ω :=
      γ.asIso.hom.app (coeffGaloisCover F H K L) ι_L
    img (1 ⊗ₜ[K] x) =
      algebraMap (AlgebraicClosure H) Ω (arithPiToGal F H K Ω γ (x : AlgebraicClosure H)) :=
  (existsUnique_arithPiToGal F H K Ω).exists.choose_spec γ L x

/-- The combined canonical continuous coordinate homomorphism
`Π_K → Gal(H̄ / K) × \widehat{D}` sending `γ ↦ (arithPiToGal γ, genericPiToScalar γ)`. -/
@[expose] def arithPiToProd (K Ω : Type u) [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Aut (genericFiberFunctor F H K Ω) →ₜ*
      Gal(AlgebraicClosure H / K) ×
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) :=
  (arithPiToGal F H K Ω).prod (genericPiToScalar F H K Ω)

/- The ramification calculation and the Euler derivation follow the proof of IV.1.1.4.1
in PerfectedDisc. Here the parameter is z itself, and F → K is arbitrary. -/
section ArithmeticDescent

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section AgConstants

variable {K : Type u} [Field K]

/-- The Euler operator `z d/dz` on Laurent series. -/
private def ag_euler (K : Type u) [Field K] : LaurentSeries K →ₗ[K] LaurentSeries K where
  toFun f := ⟨fun n ↦ (n : K) * f.coeff n, f.isPWO_support.mono fun n hn hf ↦ hn (by
    change (n : K) * f.coeff n = 0
    rw [hf, mul_zero])⟩
  map_add' f g := by ext n; exact mul_add _ _ _
  map_smul' r f := by ext n; exact mul_left_comm _ _ _

private theorem ag_euler_coeff (f : LaurentSeries K) (n : ℤ) :
    (ag_euler K f).coeff n = (n : K) * f.coeff n := rfl

private theorem ag_euler_mul (f g : LaurentSeries K) :
    ag_euler K (f * g) = f * ag_euler K g + ag_euler K f * g := by
  have hs : ∀ f : LaurentSeries K, (ag_euler K f).support ⊆ f.support := fun f n hn hf ↦ hn (by
    rw [ag_euler_coeff, hf, mul_zero])
  ext n
  rw [ag_euler_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (hs g),
    HahnSeries.coeff_mul_left' f.isPWO_support (hs f), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have h : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
  rw [ag_euler_coeff, ag_euler_coeff, ← h]
  push_cast
  ring

private theorem ag_euler_eq_zero [CharZero K] (f : LaurentSeries K) (hf : ag_euler K f = 0) :
    f = HahnSeries.C (f.coeff 0) := by
  ext n
  by_cases hn : n = 0
  · subst hn; rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    have h : (n : K) * f.coeff n = 0 := by
      rw [← ag_euler_coeff, hf, HahnSeries.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hn)

private theorem ag_derivation_integral [CharZero K] {T : Type*} [CommRing T] [Algebra K T]
    [IsReduced T] (D : Derivation K T T) (x : T) (hx : IsIntegral K x) : D x = 0 := by
  have hsep : (minpoly K x).Separable :=
    PerfectField.separable_iff_squarefree.mpr
      ((minpoly.isRadical K x).squarefree (minpoly.ne_zero hx))
  obtain ⟨a, b, hab⟩ := hsep
  have h := D.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero] at h
  have h1 := congrArg (Polynomial.aeval x) hab
  rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at h1
  calc D x = (1 : T) • D x := (one_smul _ _).symm
    _ = 0 := by rw [← h1, mul_smul, ← h, smul_zero]

private theorem ag_euler_C_mul (r : K) (f : LaurentSeries K) :
    ag_euler K (HahnSeries.C r * f) = HahnSeries.C r * ag_euler K f := by
  ext n
  rw [ag_euler_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, ag_euler_coeff]
  exact mul_left_comm _ _ _

/-- The Euler operator on `HorizontalField K`, linear for its own `K`-algebra structure. -/
private def ag_D (K : Type u) [Field K] : HorizontalField K →ₗ[K] HorizontalField K where
  toFun := ag_euler K
  map_add' := (ag_euler K).map_add
  map_smul' r f := by
    have h : ∀ f : LaurentSeries K,
        (r • (show HorizontalField K from f) : HorizontalField K) =
          (HahnSeries.C r * f : LaurentSeries K) := fun f ↦
      (Algebra.smul_def r (show HorizontalField K from f)).trans
        (congrArg (· * (show HorizontalField K from f))
          ((HorizontalField.algebraMap_eq K r).trans (HahnSeries.ofPowerSeries_C r)))
    exact (congrArg (ag_euler K) (h f)).trans
      ((ag_euler_C_mul r f).trans (h (ag_euler K f)).symm)

private theorem ag_D_mul (f g : HorizontalField K) :
    ag_D K (f * g) = f * ag_D K g + ag_D K f * g := ag_euler_mul f g

private theorem ag_D_eq_zero [CharZero K] (f : HorizontalField K) (hf : ag_D K f = 0) :
    ∃ k : K, algebraMap K (HorizontalField K) k = f :=
  ⟨(f : LaurentSeries K).coeff 0, by
    rw [HorizontalField.algebraMap_eq]
    exact (HahnSeries.ofPowerSeries_C _).trans (ag_euler_eq_zero f hf).symm⟩

private def ag_DR (K R : Type u) [Field K] [CommRing R] [Algebra K R] :
    Derivation K (HorizontalField K ⊗[K] R) (HorizontalField K ⊗[K] R) :=
  Derivation.mk' ((ag_D K).rTensor R) fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul f r =>
      induction y using TensorProduct.inductionOn with
      | tmul g s =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, ag_D_mul, TensorProduct.add_tmul, smul_eq_mul, smul_eq_mul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm s r, mul_comm g]
      | add y z hy hz =>
        rw [mul_add, map_add, hy, hz, map_add, smul_add, add_smul]; abel
    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, smul_add, add_smul]; abel

private theorem ag_constants [CharZero K] (R : Type u) [CommRing R] [Algebra K R]
    [Module.Finite K R] [Algebra.Etale K R] (x : HorizontalField K ⊗[K] R)
    (hx : IsIntegral K x) : ∃ r : R, (1 : HorizontalField K) ⊗ₜ[K] r = x := by
  have hred : IsReduced (HorizontalField K ⊗[K] R) :=
    Algebra.FormallyUnramified.isReduced_of_field (HorizontalField K) _
  have h0 : (ag_D K).rTensor R x = 0 := ag_derivation_integral (ag_DR K R) x hx
  let b := Module.finBasis K R
  obtain ⟨f, rfl⟩ : ∃ f : Fin _ → HorizontalField K, x = ∑ i, f i ⊗ₜ[K] b i := by
    clear hx h0
    induction x using TensorProduct.inductionOn with
    | tmul f r =>
      refine ⟨fun i ↦ b.repr r i • f, ?_⟩
      conv_lhs => rw [← b.sum_repr r, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨f', rfl⟩ := hy
      exact ⟨f + f', by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.add_tmul _ _ _).symm⟩
  rw [map_sum] at h0
  simp only [LinearMap.rTensor_tmul] at h0
  have hli := (b.baseChange (HorizontalField K)).linearIndependent
  have h1 : ∀ i, ag_D K (f i) = 0 := by
    refine Fintype.linearIndependent_iff.mp hli (fun i ↦ ag_D K (f i)) ?_
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  choose k hk using fun i ↦ ag_D_eq_zero (f i) (h1 i)
  refine ⟨∑ i, k i • b i, ?_⟩
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← hk i, Algebra.smul_def, mul_one]

end AgConstants

section AgDescent

variable {K : Type u} [Field K] [CharZero K]

private theorem ag_exists_derivation (A : Type u) [CommRing A] [Algebra K A]
    [Algebra (HorizontalField K) A] [IsScalarTower K (HorizontalField K) A]
    [Algebra.FormallyEtale (HorizontalField K) A] :
    ∃ D : Derivation K A A, ∀ f : HorizontalField K,
      D (algebraMap (HorizontalField K) A f) = algebraMap (HorizontalField K) A (ag_D K f) := by
  let D₀ : Derivation K (HorizontalField K) A :=
    Derivation.mk' ((IsScalarTower.toAlgHom K (HorizontalField K) A).toLinearMap ∘ₗ ag_D K)
      fun x y ↦ by
        change algebraMap _ A (ag_D K (x * y)) = x • algebraMap _ A (ag_D K y) +
          y • algebraMap _ A (ag_D K x)
        rw [ag_D_mul, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def,
          mul_comm (algebraMap _ A (ag_D K x))]
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (HorizontalField K) A
  let l : A ⊗[HorizontalField K] Ω[HorizontalField K⁄K] →ₗ[A] A :=
    (D₀.liftKaehlerDifferential).liftBaseChange A
  refine ⟨(l ∘ₗ e.symm.toLinearMap).compDer (KaehlerDifferential.D K A), fun f ↦ ?_⟩
  change l (e.symm (KaehlerDifferential.D K A (algebraMap _ A f))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  change (1 : A) • D₀.liftKaehlerDifferential (KaehlerDifferential.D K _ f) = _
  rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem ag_linearIndependent (A : Type u) [CommRing A] [Algebra K A]
    [Algebra (HorizontalField K) A] [IsScalarTower K (HorizontalField K) A]
    [Algebra.Etale (HorizontalField K) A] {ι : Type*} (v : ι → A)
    (hv : ∀ i, IsIntegral K (v i)) (hli : LinearIndependent K v) :
    LinearIndependent (HorizontalField K) v := by
  classical
  have hred : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field (HorizontalField K) _
  obtain ⟨D, hD⟩ := ag_exists_derivation (K := K) A
  have hDv : ∀ i, D (v i) = 0 := fun i ↦ ag_derivation_integral D _ (hv i)
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _ i hi; exact absurd hi (Finset.notMem_empty i)
  | insert j s hj ih =>
    intro g hg
    have hgj : g j = 0 := by
      by_contra hne
      -- normalise the coefficient of `j` to one
      have h1 : ∑ i ∈ s, ((g j)⁻¹ * g i) • v i + v j = 0 := by
        have h := congrArg ((g j)⁻¹ • ·) hg
        simp only [Finset.smul_sum, smul_zero] at h
        rw [Finset.sum_insert hj, smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        rw [add_comm, ← h]
        simp only [smul_smul]
      have h2 : ∑ i ∈ s, ag_D K ((g j)⁻¹ * g i) • v i = 0 := by
        have h := congrArg D h1
        rw [map_add, hDv, add_zero, map_sum, map_zero] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, hDv, smul_zero, zero_add, hD, smul_eq_mul,
          mul_comm]
      have h3 := ih _ h2
      have h4 : ∀ i ∈ s, ∃ k : K, algebraMap K (HorizontalField K) k = (g j)⁻¹ * g i :=
        fun i hi ↦ ag_D_eq_zero _ (h3 i hi)
      choose! k hk using h4
      have h5 : ∑ i ∈ insert j s, (if i = j then 1 else k i) • v i = 0 := by
        rw [Finset.sum_insert hj, ite_eq_left rfl, one_smul, add_comm, ← h1]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_right (fun h : i = j ↦ hj (h ▸ hi)), ← hk i hi, algebraMap_smul]
      have h6 := linearIndependent_iff'.mp hli _ _ h5 j (Finset.mem_insert_self j s)
      rw [ite_eq_left rfl] at h6
      exact one_ne_zero h6
    rw [Finset.sum_insert hj, hgj, zero_smul, zero_add] at hg
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hgj
    · exact ih g hg i hi

private theorem ag_descend (A : Type u) [CommRing A] [Algebra K A]
    [Algebra (HorizontalField K) A] [IsScalarTower K (HorizontalField K) A]
    [Module.Finite (HorizontalField K) A] [Algebra.Etale (HorizontalField K) A]
    (hspan : Submodule.span (HorizontalField K) {y : A | IsIntegral K y} = ⊤) :
    ∃ e : HorizontalField K ⊗[K] integralClosure K A ≃ₐ[HorizontalField K] A,
      (∀ f r, e (f ⊗ₜ[K] r) = algebraMap (HorizontalField K) A f * r.1) ∧
      Module.Finite K (integralClosure K A) ∧ Algebra.Etale K (integralClosure K A) := by
  let R := integralClosure K A
  let b := Module.Basis.ofVectorSpace K R
  have hv : LinearIndependent (HorizontalField K) (fun i ↦ (b i : A)) :=
    ag_linearIndependent A _ (fun i ↦ (b i).2)
      (b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex K R) := hv.finite_of_isNoetherian
  have hf : Module.Finite K R := Module.Finite.of_basis b
  let m : HorizontalField K ⊗[K] R →ₐ[HorizontalField K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId _ A) R.val (fun _ _ ↦ Commute.all _ _)
  have hm : ∀ f r, m (f ⊗ₜ[K] r) = algebraMap (HorizontalField K) A f * r.1 := fun f r ↦
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hinj : Function.Injective m := by
    cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex K R)
    rw [injective_iff_map_eq_zero]
    intro x hx
    let B := b.baseChange (HorizontalField K)
    have h1 : ∑ i, B.repr x i • (b i : A) = 0 := by
      rw [← hx]
      conv_rhs => rw [← B.sum_repr x, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Module.Basis.baseChange_apply, hm, map_one, one_mul]
    have h2 := Fintype.linearIndependent_iff.mp hv _ h1
    rw [← B.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h2 i, zero_smul]
  have hsurj : Function.Surjective m := by
    have : (⊤ : Submodule (HorizontalField K) A) ≤ LinearMap.range m.toLinearMap := by
      rw [← hspan, Submodule.span_le]
      intro y hy
      exact ⟨1 ⊗ₜ[K] ⟨y, hy⟩, (hm _ _).trans (by rw [map_one, one_mul])⟩
    exact fun y ↦ this (Submodule.mem_top (x := y))
  let e := AlgEquiv.ofBijective m ⟨hinj, hsurj⟩
  have he : Algebra.Etale (HorizontalField K) (HorizontalField K ⊗[K] R) :=
    Algebra.Etale.of_equiv e.symm
  have : Module.FaithfullyFlat K (HorizontalField K) := inferInstance
  exact ⟨e, hm, hf, Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat (HorizontalField K)⟩

end AgDescent

section AgFull

private theorem ag_one_tmul_injective (R : Type u) [CommRing R] [Algebra H R] :
    Function.Injective (fun r : R ↦ (1 : HorizontalField H) ⊗ₜ[H] r) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap H (HorizontalField H)).injective

private theorem ag_restrict (R₁ R₂ : Type u) [CommRing R₁] [Algebra H R₁] [CommRing R₂]
    [Algebra H R₂] [Module.Finite H R₁] [Algebra.Etale H R₁] [Module.Finite H R₂]
    (f : HorizontalField H ⊗[H] R₂ →ₐ[HorizontalField H] HorizontalField H ⊗[H] R₁) :
    ∃ w : R₂ →ₐ[H] R₁, ∀ r, (1 : HorizontalField H) ⊗ₜ[H] w r = f (1 ⊗ₜ[H] r) := by
  let i₁ : R₁ →ₐ[H] HorizontalField H ⊗[H] R₁ := Algebra.TensorProduct.includeRight
  let i₂ : R₂ →ₐ[H] HorizontalField H ⊗[H] R₂ := Algebra.TensorProduct.includeRight
  let t : R₂ →ₐ[H] HorizontalField H ⊗[H] R₁ := (f.restrictScalars H).comp i₂
  have ht : ∀ r, t r ∈ i₁.range := fun r ↦ by
    obtain ⟨s, hs⟩ := ag_constants R₁ (t r) ((Algebra.IsIntegral.isIntegral (R := H) r).map t)
    exact ⟨s, hs⟩
  let e := AlgEquiv.ofInjective i₁ (ag_one_tmul_injective R₁)
  refine ⟨(e.symm : i₁.range →ₐ[H] R₁).comp (t.codRestrict i₁.range ht), fun r ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (t.codRestrict i₁.range ht r))

end AgFull

section AgComponents

/-- The span statement may be checked on the residue fields of the finite reduced algebra. -/
private theorem ag_span_of_components {K : Type u} [Field K] (A : Type u) [CommRing A]
    [Algebra K A] [Algebra (HorizontalField K) A] [IsScalarTower K (HorizontalField K) A]
    [IsArtinianRing A] [IsReduced A]
    (h : ∀ m : MaximalSpectrum A,
      Submodule.span (HorizontalField K) {y : A ⧸ m.asIdeal | IsIntegral K y} = ⊤) :
    Submodule.span (HorizontalField K) {y : A | IsIntegral K y} = ⊤ := by
  classical
  cases nonempty_fintype (MaximalSpectrum A)
  let e : A ≃ₐ[HorizontalField K] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal :=
    (IsArtinianRing.equivPi A).restrictScalars (HorizontalField K)
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ m, e.symm (Pi.single m (e x m)) := by
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have key : ∀ z : A ⧸ m.asIdeal,
      z ∈ Submodule.span (HorizontalField K) {y : A ⧸ m.asIdeal | IsIntegral K y} →
      e.symm (Pi.single m z) ∈ Submodule.span (HorizontalField K) {y : A | IsIntegral K y} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      refine Submodule.subset_span ?_
      have h1 : IsIntegral K (Pi.single m y : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) := by
        obtain ⟨p, hp, hpy⟩ := hy
        refine ⟨Polynomial.X * p, Polynomial.monic_X.mul hp, ?_⟩
        rw [← Polynomial.aeval_def]
        funext j
        have h2 := (Polynomial.aeval_algHom_apply
          (Pi.evalAlgHom K (fun m : MaximalSpectrum A ↦ A ⧸ m.asIdeal) j)
          (Pi.single m y) (Polynomial.X * p)).symm
        refine h2.trans ?_
        rw [map_mul, Polynomial.aeval_X]
        change (Pi.single m y : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) j *
          Polynomial.aeval ((Pi.single m y : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) j) p = 0
        by_cases hj : j = m
        · subst hj
          rw [Pi.single_eq_same, Polynomial.aeval_def, hpy, mul_zero]
        · rw [Pi.single_eq_of_ne hj, zero_mul]
      exact h1.map (e.symm.toAlgHom.restrictScalars K)
    | zero => rw [Pi.single_zero, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [Pi.single_add, map_add]; exact add_mem hy hz
    | smul a y _ hy =>
      have h1 : (Pi.single m (a • y) : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) =
          a • Pi.single m y := Pi.single_smul _ _ _
      rw [h1, map_smul]
      exact Submodule.smul_mem _ a hy
  exact key _ (h m ▸ Submodule.mem_top)

open Pointwise in
/-- Each component of a `D`-equivariant cover is stable under a finite-index subgroup. -/
private theorem ag_stabilizer
    (E : EquivariantGenericCover F H) (m : MaximalSpectrum E.alg.obj) :
    ∃ D : Subgroup Fˣ, D.FiniteIndex ∧ ∀ a ∈ D, ∀ x, E.act a x ∈ m.asIdeal ↔ x ∈ m.asIdeal := by
  have : IsArtinianRing E.alg.obj := IsArtinianRing.of_finite (HorizontalField H) _
  let ρ : Fˣ →* RingAut E.alg.obj :=
    { toFun := E.act
      map_one' := RingEquiv.ext E.act_one
      map_mul' := fun a b ↦ RingEquiv.ext fun x ↦ by
        rw [mul_comm a b]; exact E.act_mul b a x }
  let S : Subgroup (RingAut E.alg.obj) := MulAction.stabilizer _ m.asIdeal
  have hfin : (MulAction.orbit (RingAut E.alg.obj) m.asIdeal).Finite := by
    refine (IsArtinianRing.setOfPred_isMaximal_finite E.alg.obj).subset ?_
    rintro _ ⟨s, rfl⟩
    have := m.isMaximal
    change (s • m.asIdeal).IsMaximal
    infer_instance
  have hS : S.FiniteIndex := ⟨by
    rw [MulAction.index_stabilizer]
    exact (Set.ncard_pos hfin).mpr ⟨_, MulAction.mem_orbit_self _⟩ |>.ne'⟩
  refine ⟨S.comap ρ, inferInstance, fun a ha x ↦ ?_⟩
  have h1 : ρ a • m.asIdeal = m.asIdeal := ha
  conv_lhs => rw [← h1]
  exact Ideal.smul_mem_pointwise_smul_iff (a := ρ a)

end AgComponents

section AgArithmetic

variable (k : Type*) [Field k] [NumberField k]

/-- A nilpotent modulo a rational prime pairs to zero under the trace modulo that prime. -/
private theorem ag_trace_of_pow_mem {p : ℕ} (hp : p.Prime) {e : ℕ} (w : 𝓞 k)
    (hw : (p : 𝓞 k) ∣ w ^ e) (y : 𝓞 k) : (p : ℤ) ∣ Algebra.trace ℤ (𝓞 k) (w * y) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let b := RingOfIntegers.basis k
  obtain ⟨z, hz⟩ := hw
  let ψ := Int.castRingHom (ZMod p)
  let L := Algebra.leftMulMatrix b
  have hnil : IsNilpotent (ψ.mapMatrix (L (w * y))) := by
    refine ⟨e, ?_⟩
    have h1 : (w * y) ^ e = algebraMap ℤ (𝓞 k) p * (z * y ^ e) := by
      rw [mul_pow, hz, mul_assoc, map_natCast]
    rw [← map_pow, ← map_pow, h1, map_mul, map_mul, AlgHom.commutes]
    have h2 : ψ.mapMatrix (algebraMap ℤ (Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 k))
        (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) ℤ) (p : ℤ)) = 0 := by
      rw [map_natCast, map_natCast]
      rw [← map_natCast (Matrix.scalar _), CharP.cast_eq_zero, map_zero]
    rw [h2, zero_mul]
  have h := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Algebra.trace_eq_matrix_trace b]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
  rw [← h]
  exact AddMonoidHom.map_trace ψ.toAddMonoidHom _

/-- Away from the discriminant, nondegeneracy of the trace pairing rules out nonzero
nilpotents modulo a rational prime. -/
private theorem ag_mem_of_pow_mem {p : ℕ} (hp : p.Prime) (hpN : ¬ (p : ℤ) ∣ NumberField.discr k)
    {e : ℕ} (w : 𝓞 k) (hw : (p : 𝓞 k) ∣ w ^ e) : (p : 𝓞 k) ∣ w := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let b := RingOfIntegers.basis k
  let T := Algebra.traceMatrix ℤ b
  have htr := ag_trace_of_pow_mem k hp w hw
  have hmul : (T.map (Int.castRingHom (ZMod p))).mulVec
      (fun i ↦ ((b.repr w i : ℤ) : ZMod p)) = 0 := by
    ext i
    have h1 : Algebra.trace ℤ (𝓞 k) (w * b i) = ∑ j, T i j * b.repr w j := by
      conv_lhs => rw [← b.sum_repr w, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      congr 1
      rw [mul_comm]
      rfl
    have h2 : ((Algebra.trace ℤ (𝓞 k) (w * b i) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (htr (b i))
    rw [h1] at h2
    push_cast at h2
    exact h2
  have hdet : (T.map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    have h1 : (T.map (Int.castRingHom (ZMod p))).det = ((NumberField.discr k : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det T).symm
    rw [h1]
    exact fun h ↦ hpN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hd : ∀ i, (p : ℤ) ∣ b.repr w i := fun i ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
  choose d hd using hd
  refine ⟨∑ i, d i • b i, ?_⟩
  conv_lhs => rw [← b.sum_repr w]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hd i, mul_smul, ← Int.cast_smul_eq_zsmul (𝓞 k) (p : ℤ), smul_eq_mul, Int.cast_natCast]

/-- A ratio of distinct rational primes, the first one unramified, is not a proper power. -/
private theorem ag_no_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpN : ¬ (p : ℤ) ∣ NumberField.discr k) {e : ℕ} (he : 2 ≤ e) (u : k)
    (hu : u ^ e * q = p) : False := by
  have hq0 : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hw : (u * q) ^ e = ((p * q ^ (e - 1) : ℕ) : k) := by
    obtain ⟨e, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    rw [mul_pow, pow_succ (q : k), ← mul_assoc, mul_right_comm, hu]
    push_cast
    rfl
  have hint : IsIntegral ℤ (u * q) :=
    IsIntegral.of_pow (n := e) (by omega) (hw ▸ isIntegral_natCast _)
  let w : 𝓞 k := ⟨u * q, hint⟩
  have hw' : w ^ e = ((p * q ^ (e - 1) : ℕ) : 𝓞 k) := by
    apply RingOfIntegers.ext
    push_cast
    exact hw.trans (by push_cast; rfl)
  obtain ⟨z, hz⟩ := ag_mem_of_pow_mem k hp hpN (e := e) w ⟨(q ^ (e - 1) : ℕ), by
    rw [hw']; push_cast; rfl⟩
  have h1 : (p : 𝓞 k) * (p ^ (e - 1) * z ^ e) = p * (q ^ (e - 1) : ℕ) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), ← mul_pow, ← hz, hw']
    push_cast; rfl
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2 := mul_left_cancel₀ hp0 h1
  have h3 : algebraMap ℤ (𝓞 k) p ∣ algebraMap ℤ (𝓞 k) (q ^ (e - 1) : ℕ) := by
    refine ⟨p ^ (e - 2) * z ^ e, ?_⟩
    have : e - 1 = (e - 2) + 1 := by omega
    rw [map_natCast, map_natCast, ← h2, this, pow_succ', mul_assoc]
  have h4 : (p : ℤ) ∣ (q ^ (e - 1) : ℕ) := by
    have h5 := map_dvd (Algebra.norm ℤ) h3
    rw [Algebra.norm_algebraMap, Algebra.norm_algebraMap] at h5
    have hd : Module.finrank ℤ (𝓞 k) ≠ 0 := (Module.finrank_pos (R := ℤ) (M := 𝓞 k)).ne'
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_pow_self _ hd).trans h5)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h4)))

/-- Pigeonhole: a finite-index subgroup of `Fˣ` contains a ratio of two distinct rational
primes, neither dividing a given nonzero integer. -/
private theorem ag_exists_ratio (F : Type*) [Field F] [CharZero F] (D : Subgroup Fˣ)
    [D.FiniteIndex] (N : ℤ) (hN : N ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ (p : ℤ) ∣ N ∧ ∃ a ∈ D, (a : F) * q = p := by
  let S : Set ℕ := {p | p.Prime ∧ N.natAbs < p}
  have hS : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro m
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max m N.natAbs + 1)
    exact ⟨p, ⟨hpp, by omega⟩, by omega⟩
  have : Infinite S := hS.to_subtype
  have hne : ∀ p : S, (p.1 : F) ≠ 0 := fun p ↦ Nat.cast_ne_zero.mpr p.2.1.ne_zero
  have : Finite (Fˣ ⧸ D) := D.finite_quotient_of_finiteIndex
  obtain ⟨q, p, hqp, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun p : S ↦ (QuotientGroup.mk (Units.mk0 (p.1 : F) (hne p)) : Fˣ ⧸ D))
  refine ⟨p.1, q.1, p.2.1, q.2.1, fun h ↦ hqp (Subtype.ext h.symm), fun h ↦ ?_,
    _, QuotientGroup.eq.mp h, ?_⟩
  · have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Int.natCast_dvd.mp h)
    exact absurd p.2.2 (not_lt.mpr h1)
  · change ((q.1 : F)⁻¹ * (p.1 : F)) * (q.1 : F) = p.1
    rw [mul_right_comm, inv_mul_cancel₀ (hne q), one_mul]

end AgArithmetic

section AgDvr

open IsLocalRing

/-- Lift each residue separately by its separable minimal polynomial over the constants. -/
private theorem ag_lift (H R : Type u) [Field H] [CharZero H] [CommRing R]
    [HenselianLocalRing R] [Algebra H R] [Module.Finite H (ResidueField R)]
    (x : ResidueField R) : ∃ y : R, IsIntegral H y ∧ residue R y = x := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := H) x)
  have hs : (minpoly H x).Separable := Algebra.IsSeparable.isSeparable H x
  have hlift : ∀ f : Polynomial R, f.Monic → ∀ a : ResidueField R,
      Polynomial.aeval a f = 0 → Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
      ∃ y : R, f.IsRoot y ∧ residue R y = a :=
    ((HenselianLocalRing.TFAE R).out 1 2).mp ‹HenselianLocalRing R›
  have hr : Polynomial.aeval x ((minpoly H x).map (algebraMap H R)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
  have hd : Polynomial.aeval x (Polynomial.derivative ((minpoly H x).map (algebraMap H R))) ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval H x)
  obtain ⟨y, hy, he⟩ := hlift _ (hm.map (algebraMap H R)) x hr hd
  refine ⟨y, ⟨minpoly H x, hm, ?_⟩, he⟩
  rw [← Polynomial.eval_map]
  exact hy

private theorem ag_residue_finite (H R : Type u) [Field H] [CommRing R] [IsLocalRing R]
    [Algebra (PowerSeries H) R] [IsLocalHom (algebraMap (PowerSeries H) R)]
    [Module.Finite (PowerSeries H) R] [Algebra H R] [IsScalarTower H (PowerSeries H) R] :
    Module.Finite H (ResidueField R) := by
  let f : R →ₛₗ[PowerSeries.constantCoeff (R := H)] ResidueField R :=
    { (residue R).toAddMonoidHom with
      map_smul' := fun a r ↦ by
        have h : a - algebraMap H (PowerSeries H) a.constantCoeff ∈
            maximalIdeal (PowerSeries H) := by
          rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
            map_sub, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C,
            Algebra.algebraMap_self_apply, sub_self]
        have he := (residue_eq_zero_iff _).mpr
          (map_nonunit (algebraMap (PowerSeries H) R) _ h)
        rw [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply] at he
        change residue R (a • r) = a.constantCoeff • residue R r
        rw [Algebra.smul_def, map_mul, he, Algebra.smul_def,
          IsScalarTower.algebraMap_apply H R (ResidueField R), ResidueField.algebraMap_eq] }
  exact Module.Finite.of_surjective f residue_surjective

/-- Once the base parameter generates the maximal ideal, the Hensel lifts span by Nakayama. -/
private theorem ag_nakayama (H A R : Type u) [Field H] [CharZero H]
    [CommRing A] [IsLocalRing A] [CommRing R] [HenselianLocalRing R]
    [Algebra H R] [Module.Finite H (ResidueField R)] [Algebra A R] [Module.Finite A R]
    (z : A) (hz : z ∈ maximalIdeal A) (hi : Irreducible (algebraMap A R z))
    [IsDomain R] [IsDiscreteValuationRing R] :
    Submodule.span A {y : R | IsIntegral H y} = ⊤ := by
  rw [eq_top_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (ringJacobson_eq_maximalIdeal A).ge
  intro x _
  obtain ⟨y, hy, he⟩ := ag_lift H R (residue R x)
  have h := (residue_eq_zero_iff (x - y)).mp (by rw [map_sub, he, sub_self])
  rw [hi.maximalIdeal_eq, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  exact Submodule.mem_sup.mpr ⟨y, Submodule.subset_span hy, z • w,
    Submodule.smul_mem_smul hz Submodule.mem_top, by rw [Algebra.smul_def, ← hw, add_sub_cancel]⟩

private theorem ag_inertia {F R : Type u} [Field F] [CommRing R] [IsLocalRing R]
    [NumberField (ResidueField R)] (D : Subgroup Fˣ) [D.FiniteIndex] (σ : D →* RingAut R) :
    ∃ I : Subgroup Fˣ, I.FiniteIndex ∧ ∀ a ∈ I, ∃ b : D, b.val = a ∧
      ∀ r : R, residue R (σ b r) = residue R r := by
  let ρ : D →* RingAut (ResidueField R) := ResidueField.mapAut.comp σ
  have : Finite (RingAut (ResidueField R)) :=
    Finite.of_injective (fun e : RingAut (ResidueField R) ↦ e.toRatAlgEquiv)
      (fun _ _ h ↦ RingEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  have := Subgroup.finiteIndex_ker ρ
  refine ⟨ρ.ker.map D.subtype, ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩, ?_⟩
  rintro a ⟨b, hb, rfl⟩
  refine ⟨b, rfl, fun r ↦ ?_⟩
  exact DFunLike.congr_fun (show ρ b = 1 from hb) (residue R r)

/-- Compare the leading coefficients of the parameter and its translate. Only the residue
of the unit factor is needed, so there is no need to extract roots of principal units. -/
private theorem ag_unramified {F R : Type u} [Field F] [CharZero F] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [NumberField (ResidueField R)]
    (D : Subgroup Fˣ) [D.FiniteIndex] (σ : D →* RingAut R)
    (z : R) (hz : z ≠ 0) (hn : ¬ IsUnit z)
    (hσ : ∀ (a : D) (p q : ℕ), (a.val : F) * q = p → σ a z * q = z * p) :
    Irreducible z := by
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, c, hc⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hs
  have he0 : e ≠ 0 := fun h ↦ hn (by rw [hc, h, pow_zero, mul_one]; exact c.isUnit)
  by_cases he : e = 1
  · rw [hc, he, pow_one, mul_comm]
    exact (show Associated s (s * ↑c) from ⟨c, rfl⟩).irreducible hs
  obtain ⟨I, hI, hfix⟩ := ag_inertia D σ
  obtain ⟨p, q, hp, hq, hpq, hN, a, ha, h⟩ :=
    ag_exists_ratio F I _ (NumberField.discr_ne_zero (ResidueField R))
  obtain ⟨b, rfl, hb⟩ := hfix a ha
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hs
    ((MulEquiv.irreducible_iff (σ b)).mpr hs)
  have h1 := hσ b p q h
  rw [hc, map_mul, map_pow, ← hw, mul_pow] at h1
  have h2 : σ b c * (↑w ^ e * q) = (c : R) * p := by
    apply mul_left_cancel₀ (pow_ne_zero e hs.ne_zero)
    convert h1 using 1 <;> ring
  have h3 := congrArg (residue R) h2
  rw [map_mul, hb, map_mul, map_pow, map_natCast, map_mul, map_natCast] at h3
  exact (ag_no_root _ hp hq hpq hN (e := e) (by omega) (residue R w)
    (mul_left_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr c.isUnit) h3)).elim

end AgDvr

section AgFields

open IsLocalRing

private theorem ag_restrict_action {A L G : Type u} [CommRing A] [Field L] [Algebra A L]
    [Group G] (σ : G →* RingAut L)
    (hσ : ∀ a, ∃ φ : A →+* A, ∀ x : A,
      σ a (algebraMap A L x) = algebraMap A L (φ x)) :
    ∃ τ : G →* RingAut (integralClosure A L), ∀ a x, (τ a x).val = σ a x.val := by
  let R := integralClosure A L
  have h (a : G) (x : R) : IsIntegral A (σ a x.val) := by
    obtain ⟨φ, hφ⟩ := hσ a
    exact IsIntegral.map_of_comp_eq φ (σ a).toRingHom (RingHom.ext fun t ↦ (hφ t).symm) x.2
  let f : G → R →+* R := fun a ↦
    { toFun := fun x ↦ ⟨σ a x.val, h a x⟩
      map_zero' := Subtype.ext (map_zero (σ a))
      map_one' := Subtype.ext (map_one (σ a))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (σ a) x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add (σ a) x.val y.val) }
  have h1 (x : R) : f 1 x = x := Subtype.ext (by
    change σ 1 x.val = x.val
    rw [map_one]; rfl)
  have hm (a b : G) (x : R) : f (a * b) x = f a (f b x) :=
    Subtype.ext (DFunLike.congr_fun (map_mul σ a b) x.val)
  let e : G → RingAut R := fun a ↦ RingEquiv.ofRingHom (f a) (f a⁻¹)
    (RingHom.ext fun x ↦ (hm a a⁻¹ x).symm.trans (by rw [mul_inv_cancel]; exact h1 x))
    (RingHom.ext fun x ↦ (hm a⁻¹ a x).symm.trans (by rw [inv_mul_cancel]; exact h1 x))
  exact ⟨⟨⟨e, RingEquiv.ext h1⟩, fun a b ↦ RingEquiv.ext (hm a b)⟩, fun _ _ ↦ rfl⟩

/-- Clear a base denominator to pass from a spanning statement in the integral closure
to a spanning statement in its fraction field. -/
private theorem ag_clear (H A K L : Type u) [Field H] [CommRing A] [IsDomain A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] [Module.Finite K L] [Algebra H L] [Algebra H (integralClosure A L)]
    [IsScalarTower H (integralClosure A L) L]
    (h : Submodule.span A {x : integralClosure A L | IsIntegral H x} = ⊤) :
    Submodule.span K {x : L | IsIntegral H x} = ⊤ := by
  let V := Submodule.span K {x : L | IsIntegral H x}
  have hall (y : integralClosure A L) : y.val ∈ V := by
    have hy : y ∈ Submodule.span A {x : integralClosure A L | IsIntegral H x} := h ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span (IsIntegral.map (IsScalarTower.toAlgHom H (integralClosure A L) L)
        (show IsIntegral H x from hx))
    | zero => exact V.zero_mem
    | add x y _ _ hx hy => exact V.add_mem hx hy
    | smul a x _ hx =>
      exact (V.restrictScalars A).smul_mem a hx
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha⟩ := (Algebra.IsIntegral.isIntegral (R := K) x).exists_multiple_integral_of_isLocalization A⁰ x
  have hx : (a.val • x) ∈ V := hall ⟨_, ha⟩
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (nonZeroDivisors.ne_zero a.property)
  rw [← algebraMap_smul K] at hx
  have h' := V.smul_mem (algebraMap A K a.val)⁻¹ hx
  rwa [inv_smul_smul₀ hn] at h'

/-- The integral closure is a finite Henselian DVR by separability and Stacks 092X. -/
private theorem ag_dvr (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Field K] [CharZero K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Module.Finite K L] :
    HenselianLocalRing (integralClosure A L) ∧ IsLocalHom (algebraMap A (integralClosure A L)) ∧
    IsDiscreteValuationRing (integralClosure A L) ∧ Module.Finite A (integralClosure A L) := by
  have : HenselianLocalRing A := .mk fun f hf a ha hd ↦
    (IsAdicComplete.henselianRing A _).is_henselian f hf a ha (hd.map (Ideal.Quotient.mk _))
  let R := integralClosure A L
  have hf : Module.Finite A R := IsIntegralClosure.finite A K L R
  obtain ⟨hl, hm, _⟩ := RingHom.exists_henselianLocalRing_of_isIntegral_of_isDomain
    (algebraMap A R) (fun x ↦ Algebra.IsIntegral.isIntegral x)
  have hi : Function.Injective (algebraMap A R) := by
    intro a b h
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h
  have hd : IsDedekindDomain R := integralClosure.isDedekindDomain A K L
  have hn : ¬ IsField R := fun h ↦ IsDiscreteValuationRing.not_isField A
    (isField_of_isIntegral_of_isField hi h)
  exact ⟨hl, hm, ((IsDiscreteValuationRing.TFAE R hn).out 1 3).mpr hd, hf⟩

private theorem ag_field_span {F H : Type u} [Field F] [CharZero F] [Field H] [NumberField H]
    (L : Type u) [Field L] [Algebra H L] [Algebra (HorizontalField H) L]
    [IsScalarTower H (HorizontalField H) L] [Module.Finite (HorizontalField H) L]
    (D : Subgroup Fˣ) [D.FiniteIndex] (σ : D →* RingAut L)
    (hσ : ∀ a, ∃ φ : PowerSeries H →+* PowerSeries H, ∀ x : PowerSeries H,
      σ a (algebraMap (HorizontalField H) L (HorizontalField.ofPowerSeries H x)) =
        algebraMap (HorizontalField H) L (HorizontalField.ofPowerSeries H (φ x)))
    (z : PowerSeries H) (hz : Irreducible z)
    (hs : ∀ (a : D) (p q : ℕ), (a.val : F) * q = p →
      let t := algebraMap (HorizontalField H) L (HorizontalField.ofPowerSeries H z)
      σ a t * q = t * p) :
    Submodule.span (HorizontalField H) {x : L | IsIntegral H x} = ⊤ := by
  let A := PowerSeries H
  let K := HorizontalField H
  let _ : Algebra A K := (inferInstance : Algebra (PowerSeries H) (LaurentSeries H))
  have : IsFractionRing A K := (inferInstance : IsFractionRing (PowerSeries H) (LaurentSeries H))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap H K).injective
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAdicComplete (maximalIdeal A) A := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  let R := integralClosure A L
  obtain ⟨hl, hm, hd, hf⟩ := ag_dvr A K L
  let _ : Algebra H R := ((algebraMap A R).comp (algebraMap H A)).toAlgebra
  have : IsScalarTower H A R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H R L := IsScalarTower.of_algebraMap_eq fun x ↦
    IsScalarTower.algebraMap_apply H K L x
  have : Module.Finite H (ResidueField R) := ag_residue_finite H R
  have : NumberField (ResidueField R) := NumberField.of_module_finite H _
  obtain ⟨τ, hτ⟩ := ag_restrict_action (A := A) σ hσ
  have hn : algebraMap A R z ≠ 0 := by
    intro h
    apply hz.ne_zero
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [map_zero, map_zero]
    exact congrArg Subtype.val h
  have hzm : z ∈ maximalIdeal A := hz.not_isUnit
  have hir := ag_unramified D τ _ hn (map_nonunit (algebraMap A R) z hzm)
    (fun a p q h ↦ Subtype.ext (by
      change (τ a (algebraMap A R z)).val * (q : L) = (algebraMap A R z).val * (p : L)
      rw [hτ]
      exact hs a p q h))
  exact ag_clear H A K L (ag_nakayama H A R z hzm hir)

end AgFields

section AgConclusion

private theorem scale_ofPowerSeries {K : Type u} [Field K] (a : Kˣ) (f : PowerSeries K) :
    zScaleEquiv a (HorizontalField.ofPowerSeries K f) =
      HorizontalField.ofPowerSeries K (f.rescale (a : K)) := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, HorizontalField.toLaurentSeries_ofPowerSeries,
    HorizontalField.toLaurentSeries_ofPowerSeries]
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n =>
    have hneg (p : PowerSeries K) :
        (HahnSeries.ofPowerSeries ℤ K p).coeff (Int.negSucc n) = 0 := by
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    rw [hneg, hneg, mul_zero]

private theorem ag_action_X (a : Fˣ)
    (p q : ℕ) (h : (a : F) * q = p) :
    zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a)
        (HorizontalField.ofPowerSeries H PowerSeries.X) * q =
      HorizontalField.ofPowerSeries H PowerSeries.X * p := by
  have h' := congrArg ((algebraMap H (HorizontalField H)).comp (algebraMap F H)) h
  rw [map_mul, map_natCast, map_natCast, RingHom.comp_apply] at h'
  rw [zScaleEquiv_X, Algebra.smul_def, mul_comm (algebraMap H _ _), mul_assoc]
  exact congrArg (_ * ·) h'

private theorem ag_component_action
    (E : EquivariantGenericCover F H) (m : MaximalSpectrum E.alg.obj)
    (D : Subgroup Fˣ) (hD : ∀ a ∈ D, ∀ x, E.act a x ∈ m.asIdeal ↔ x ∈ m.asIdeal) :
    ∃ σ : D →* RingAut (E.alg.obj ⧸ m.asIdeal), ∀ a f,
      σ a (algebraMap (HorizontalField H) _ f) =
        algebraMap (HorizontalField H) _ (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a.val) f) := by
  let I := m.asIdeal
  have h (a : D) : I = I.map (E.act a.val).toRingHom := by
    have hh : I.comap (E.act a.val).toRingHom = I := Ideal.ext (hD a.val a.property)
    exact (Ideal.map_comap_of_surjective (E.act a.val).toRingHom (E.act a.val).surjective I).symm.trans
      (congrArg (Ideal.map (E.act a.val).toRingHom) hh)
  let f (a : D) := Ideal.quotientEquiv I I (E.act a.val) (h a)
  let π := Ideal.Quotient.mk I
  let σ : D →* RingAut (E.alg.obj ⧸ I) :=
    { toFun := f
      map_one' := RingEquiv.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg π (E.act_one x)
      map_mul' := fun a b ↦ RingEquiv.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [mul_comm a b]
        exact congrArg π (E.act_mul b.val a.val x) }
  exact ⟨σ, fun a f ↦ congrArg π (E.act_algebraMap a.val f)⟩

private theorem ag_component_span
    (E : EquivariantGenericCover F H) (m : MaximalSpectrum E.alg.obj)
    [Algebra H (E.alg.obj ⧸ m.asIdeal)] [IsScalarTower H (HorizontalField H) (E.alg.obj ⧸ m.asIdeal)] :
    Submodule.span (HorizontalField H) {x : E.alg.obj ⧸ m.asIdeal | IsIntegral H x} = ⊤ := by
  obtain ⟨D, hf, hD⟩ := ag_stabilizer E m
  obtain ⟨σ, hσ⟩ := ag_component_action E m D hD
  let _ := Ideal.Quotient.field m.asIdeal
  have hx : Irreducible (PowerSeries.X : PowerSeries H) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr PowerSeries.maximalIdeal_eq_span_X
  refine ag_field_span _ D σ ?_ _ hx ?_
  · intro a
    refine ⟨PowerSeries.rescale (algebraMap F H a.val), fun x ↦ ?_⟩
    rw [hσ, scale_ofPowerSeries]
    rfl
  · intro a p q h t
    dsimp only [t]
    rw [hσ]
    simpa only [map_mul, map_natCast] using congrArg
      (algebraMap (HorizontalField H) (E.alg.obj ⧸ m.asIdeal)) (ag_action_X (H := H) a.val p q h)

end AgConclusion

private theorem ag_span (E : EquivariantGenericCover F H) [Algebra H E.alg.obj]
    [IsScalarTower H (HorizontalField H) E.alg.obj] :
    Submodule.span (HorizontalField H) {y : E.alg.obj | IsIntegral H y} = ⊤ := by
  have : IsArtinianRing E.alg.obj := IsArtinianRing.of_finite (HorizontalField H) _
  have : IsReduced E.alg.obj := Algebra.FormallyUnramified.isReduced_of_field (HorizontalField H) _
  exact ag_span_of_components (K := H) E.alg.obj (fun m ↦ ag_component_span E m)

end ArithmeticDescent

section ScalarKernel

/- In the kernel of the scalar projection, naturality holds even for an algebra map
that does not respect the actions. Record its finite orbit on a scalar quotient cover. -/
private theorem ag_finite_hom {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B]
    [Algebra.Etale k B] : Finite (A →ₐ[k] B) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k _
  have : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field k _
  let e := (IsArtinianRing.equivPi B).restrictScalars k
  let p (m : MaximalSpectrum B) := (Pi.evalAlgHom k _ m).comp e.toAlgHom
  have : ∀ m : MaximalSpectrum B, Finite (A →ₐ[k] B ⧸ m.asIdeal) := fun m ↦ by
    let _ := Ideal.Quotient.field m.asIdeal
    infer_instance
  exact Finite.of_injective (fun f : A →ₐ[k] B ↦ fun m ↦ (p m).comp f)
    fun _ _ h ↦ AlgHom.ext fun x ↦ e.injective (funext fun m ↦ AlgHom.congr_fun (congrFun h m) x)

variable {F : Type u} [Field F] {K : Type u} [Field K] [Algebra F K]

private def ag_conj (E C : EquivariantGenericCover F K) (a : Fˣ)
    (f : E.alg.obj →ₐ[HorizontalField K] C.alg.obj) : E.alg.obj →ₐ[HorizontalField K] C.alg.obj where
  toRingHom := (C.act a).symm.toRingHom.comp (f.toRingHom.comp (E.act a).toRingHom)
  commutes' x := (C.act a).symm_apply_eq.mpr <| by
    change f (E.act a (algebraMap _ _ x)) = C.act a (algebraMap _ _ x)
    rw [E.act_algebraMap, f.commutes, C.act_algebraMap]

private theorem ag_conj_mul (E C : EquivariantGenericCover F K) (a b : Fˣ)
    (f : E.alg.obj →ₐ[HorizontalField K] C.alg.obj) :
    ag_conj E C (a * b) f = ag_conj E C a (ag_conj E C b f) := by
  refine AlgHom.ext fun x ↦ (C.act (a * b)).symm_apply_eq.mpr ?_
  change f (E.act (a * b) x) = C.act (a * b)
    ((C.act a).symm ((C.act b).symm (f (E.act b (E.act a x)))))
  rw [E.act_mul, C.act_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private theorem ag_orbit (E C : EquivariantGenericCover F K)
    (f : E.alg.obj →ₐ[HorizontalField K] C.alg.obj) :
    ∃ (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ))
      (w : ((GrpCat.of Fˣ) ⧸ N.toSubgroup) → (E.alg.obj →ₐ[HorizontalField K] C.alg.obj)),
      w 1 = f ∧ ∀ a q x, C.act a (w (QuotientGroup.mk a * q) x) = w q (E.act a x) := by
  have : Finite (E.alg.obj →ₐ[HorizontalField K] C.alg.obj) := ag_finite_hom
  have h1 (g) : ag_conj E C 1 g = g := by
    refine AlgHom.ext fun x ↦ (C.act 1).symm_apply_eq.mpr ?_
    change g (E.act 1 x) = C.act 1 (g x)
    rw [E.act_one, C.act_one]
  let ρ : Fˣ →* Equiv.Perm (E.alg.obj →ₐ[HorizontalField K] C.alg.obj) :=
    { toFun := fun a ↦ ⟨ag_conj E C a, ag_conj E C a⁻¹,
        fun g ↦ by rw [← ag_conj_mul, inv_mul_cancel, h1],
        fun g ↦ by rw [← ag_conj_mul, mul_inv_cancel, h1]⟩
      map_one' := Equiv.ext h1
      map_mul' := fun a b ↦ Equiv.ext (ag_conj_mul E C a b) }
  let r := QuotientGroup.kerLift ρ
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker, fun q ↦ r q f, ?_, fun a q x ↦ ?_⟩
  · exact congrArg (fun s ↦ s f) (map_one r)
  · have hh (q : Fˣ ⧸ ρ.ker) : C.act a (r (QuotientGroup.mk a * q) f x) =
        r q f (E.act a x) := by
      rw [map_mul]
      exact (C.act a).apply_symm_apply _
    exact hh q

private def ag_sheets (C : EquivariantGenericCover F K)
    (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) : EquivariantGenericCover F K where
  alg := CommAlgCat.FiniteEtale.of (HorizontalField K) (((GrpCat.of Fˣ) ⧸ N.toSubgroup) → C.alg.obj)
  act a :=
    { toFun := fun f q ↦ C.act a (f (QuotientGroup.mk a * q))
      invFun := fun f q ↦ (C.act a).symm (f ((QuotientGroup.mk a)⁻¹ * q))
      left_inv := fun f ↦ funext fun q ↦ by simp [← mul_assoc]
      right_inv := fun f ↦ funext fun q ↦ by simp [← mul_assoc]
      map_mul' := fun f g ↦ funext fun q ↦ map_mul _ _ _
      map_add' := fun f g ↦ funext fun q ↦ map_add _ _ _ }
  act_algebraMap := fun a f ↦ funext fun _ ↦ C.act_algebraMap a f
  act_one f := funext fun q ↦ by
    change C.act 1 (f (QuotientGroup.mk 1 * q)) = f q
    rw [C.act_one, QuotientGroup.mk_one, one_mul]
  act_mul a b f := funext fun q ↦ by
    change C.act (a * b) (f (QuotientGroup.mk (a * b) * q)) =
      C.act b (C.act a (f (QuotientGroup.mk a * (QuotientGroup.mk b * q))))
    rw [C.act_mul, QuotientGroup.mk_mul, mul_assoc]

private theorem ag_pin {k A Ω Q : Type u} [Field k] [CommRing A] [Field Ω] [Algebra k Ω]
    [Algebra k A] (q : Q) (ψ : (Q → A) →ₐ[k] Ω) (φ : A →ₐ[k] Ω)
    (hc : ∀ x, ψ (fun _ ↦ x) = φ x)
    (hs : ∀ f : Q → k, ψ (fun i ↦ algebraMap k A (f i)) = algebraMap k Ω (f q)) :
    ψ = φ.comp (Pi.evalAlgHom _ _ q) := by
  classical
  let d : Q → k := fun i ↦ if i = q then 1 else 0
  let e : Q → A := fun i ↦ algebraMap k A (d i)
  have he : ψ e = 1 := (hs d).trans (by simp [d])
  refine AlgHom.ext fun x ↦ ?_
  have hx : e * x = e * (fun _ ↦ x q) := by
    funext i
    by_cases hi : i = q
    · subst i; rfl
    · simp [e, d, hi]
  have h := congrArg ψ hx
  rw [map_mul, map_mul, he, one_mul, one_mul, hc] at h
  exact h

open scoped CategoryTheory.PreGaloisCategory

/-- If the first sheet is fixed, project to each factor of the product with the sheet
cover. Its distinguished point is fixed, so the map indexed by that sheet preserves fixed points. -/
private theorem ag_kernel_naturality [NumberField F] [Algebra F H] [Algebra K (AlgebraicClosure H)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : Aut (genericFiberFunctor F H K Ω)) (hγ : genericPiToScalar F H K Ω γ = 1)
    (E C : EquivariantGenericCover F K) (f : E.alg.obj →ₐ[HorizontalField K] C.alg.obj) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∀ φ : C.alg.obj →ₐ[HorizontalField K] Ω, γ.asIso.hom.app C φ = φ →
      γ.asIso.hom.app E (φ.comp f) = φ.comp f := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  intro φ hφ
  obtain ⟨N, w, hw, hact⟩ := ag_orbit E C f
  let T := genericFiberFunctor F H K Ω
  let S := ag_sheets C N
  let p : S ⟶ C := ⟨AlgHom.pi fun _ ↦ AlgHom.id _ _, fun _ _ ↦ rfl⟩
  let r : S ⟶ scalarQuotientCover F K N :=
    ⟨AlgHom.pi fun q ↦ (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ q),
      fun a x ↦ funext fun q ↦ C.act_algebraMap a _⟩
  let v : S ⟶ E := ⟨AlgHom.pi w, fun a x ↦ funext fun q ↦ hact a q x⟩
  let ψ : T.obj S := φ.comp (Pi.evalAlgHom _ _ 1)
  have hp : T.map p (γ • ψ) = φ :=
    (PreGaloisCategory.mulAction_naturality T γ p ψ).symm.trans hφ
  have hr : T.map r (γ • ψ) = T.map r ψ := by
    rw [← PreGaloisCategory.mulAction_naturality]
    have hr' : T.map r ψ =
        (Algebra.ofId (HorizontalField K) Ω).comp (Pi.evalAlgHom (HorizontalField K) _ 1) :=
      AlgHom.ext fun x ↦ φ.commutes (x 1)
    rw [hr']
    have hs := genericPiToScalar_spec F H K Ω γ N
    rw [hγ] at hs
    exact hs
  have he : γ • ψ = ψ := by
    apply ag_pin (A := C.alg.obj) (k := HorizontalField K) (Ω := Ω)
      (Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup) 1 _ φ
    · exact fun x ↦ AlgHom.congr_fun hp x
    · exact fun x ↦ (AlgHom.congr_fun hr x).trans (φ.commutes (x 1))
  have hv : T.map v ψ = φ.comp f := by
    change φ.comp (w 1) = _
    rw [hw]
  exact (congrArg (γ • ·) hv.symm).trans
    ((PreGaloisCategory.mulAction_naturality T γ v ψ).trans ((congrArg (T.map v) he).trans hv))

end ScalarKernel

section ProductInjectivity

/-- A map from a finite coefficient algebra has image in a finite Galois extension.
Allow the ground field for that extension to have already been enlarged. -/
private theorem ag_bound {K₀ K k R : Type u} [Field K₀] [Field K] [Field k] [CommRing R]
    [Algebra K₀ K] [Algebra K k] [Algebra K₀ k] [IsScalarTower K₀ K k] [IsGalois K k]
    [Algebra K₀ R] [Module.Finite K₀ R] (f : R →ₐ[K₀] k) :
    ∃ (L : FiniteGaloisIntermediateField K k), ∀ x, f x ∈ L.toIntermediateField := by
  let b := Module.finBasis K₀ R
  let L := FiniteGaloisIntermediateField.adjoin K (Set.range fun i ↦ f (b i))
  refine ⟨L, fun x ↦ ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, f.commutes, IsScalarTower.algebraMap_apply K₀ K k]
  exact mul_mem (IntermediateField.algebraMap_mem _ _)
    (FiniteGaloisIntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

private theorem ag_factor {K k Ω R : Type u} [Field K] [Field k] [Field Ω] [CommRing R]
    [Algebra K k] [IsGalois K k] [IsAlgClosed k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω]
    [Algebra K R] [Module.Finite K R] (φ : R →ₐ[K] Ω) :
    ∃ (L : FiniteGaloisIntermediateField K k) (f : R →ₐ[K] L), ∀ x,
      algebraMap k Ω (f x).val = φ x := by
  let i := IsScalarTower.toAlgHom K k Ω
  have hmem (x : R) : φ x ∈ i.range := by
    have hi := (Algebra.IsIntegral.isIntegral (R := K) x).map φ
    have h := Polynomial.Splits.image_rootSet
      (IsAlgClosed.splits ((minpoly K (φ x)).map (algebraMap K k))) i
    have hr : φ x ∈ (minpoly K (φ x)).rootSet Ω :=
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)).mpr (minpoly.aeval _ _)
    rw [← h] at hr
    obtain ⟨y, _, hy⟩ := hr
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective i i.injective
  let χ := e.symm.toAlgHom.comp (φ.codRestrict _ hmem)
  obtain ⟨L, hL⟩ := ag_bound (K := K) χ
  refine ⟨L, χ.codRestrict L.toIntermediateField.toSubalgebra hL, fun x ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ x, hmem x⟩)

/-- Each geometric point factors through a finite Galois coefficient algebra. The two
coordinates suffice because the scalar kernel respects these factorizations. -/
private theorem ag_injective (K Ω : Type u) [Field K] [NumberField K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Injective (arithPiToProd F H K Ω) := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (AlgebraicClosure H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra K Ω :=
    ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω) (ag_coeff _ x)
  have : IsGalois K (AlgebraicClosure H) := ag_galois H K
  suffices ∀ γ, arithPiToProd F H K Ω γ = 1 → γ = 1 by
    intro γ δ h
    exact div_eq_one.mp (this (γ / δ) (by rw [map_div, div_eq_one]; exact h))
  intro γ hγ
  have hG : arithPiToGal F H K Ω γ = 1 := congrArg Prod.fst hγ
  have hD : genericPiToScalar F H K Ω γ = 1 := congrArg Prod.snd hγ
  ext E φ
  let _ : Algebra K E.alg.obj :=
    ((algebraMap (HorizontalField K) E.alg.obj).comp (algebraMap K (HorizontalField K))).toAlgebra
  have : IsScalarTower K (HorizontalField K) E.alg.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, _, hf, _⟩ := ag_descend E.alg.obj (ag_span E)
  let R := integralClosure K E.alg.obj
  let t := Algebra.TensorProduct.liftEquivRight K (HorizontalField K) R Ω
  let ψ : E.alg.obj →ₐ[HorizontalField K] Ω := φ
  obtain ⟨L, f, h⟩ := ag_factor (k := AlgebraicClosure H) (t.symm (ψ.comp e.toAlgHom))
  let C := coeffGaloisCover F H K L
  let ι : C.alg.obj →ₐ[HorizontalField K] Ω := ag_emb L 1
  have hι : γ.asIso.hom.app C ι = ι := by
    apply (Algebra.TensorProduct.liftEquivRight K (HorizontalField K) L Ω).symm.injective
    apply AlgHom.ext
    intro x
    have hs := arithPiToGal_spec F H K Ω γ L x
    rw [hG] at hs
    exact hs.trans (ag_emb_apply L 1 x).symm
  let w := Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K)) f
  have hw : ι.comp w = ψ.comp e.toAlgHom := by
    refine t.symm.injective (AlgHom.ext fun x ↦ ?_)
    exact (ag_emb_apply L 1 (f x)).trans (h x)
  have hw' : ι.comp (w.comp e.symm.toAlgHom) = ψ := by
    exact AlgHom.ext fun x ↦ (AlgHom.congr_fun hw (e.symm x)).trans
      (congrArg ψ (e.apply_symm_apply x))
  change γ.asIso.hom.app E ψ = ψ
  rw [← hw']
  exact ag_kernel_naturality H γ hD E C _ ι hι

end ProductInjectivity

section ProductSurjectivity

/-- Extend a substitution on the base to the algebraic elements of the geometric field.
This also works when the geometric field is transcendental over the base. -/
private theorem ag_extend {B Ω : Type u} [Field B] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] (s : B →+* B) :
    ∃ g : algebraicClosure B Ω →+* Ω, ∀ b,
      g (algebraMap B (algebraicClosure B Ω) b) = algebraMap B Ω (s b) := by
  suffices ∀ (L : Type u) [Field L] [Algebra B L] [Algebra.IsAlgebraic B L],
      ∃ g : L →+* Ω, ∀ b, g (algebraMap B L b) = algebraMap B Ω (s b) from
    this (algebraicClosure B Ω)
  intro L _ _ _
  let i := (algebraMap B Ω).comp s
  let _ := i.toAlgebra
  let g : L →ₐ[B] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.commutes⟩

variable (K Ω : Type u) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure H)]
  [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

local notation "B" => HorizontalField (AlgebraicClosure H)

/-- Compose on the right with the action on the cover, and on the left with a lift of
a substitution that cancels the induced action on the base. -/
private theorem ag_transport (a : Fˣ) (s : B →+* B)
    (hs : ∀ x, s (HorizontalField.map (algebraMap K (AlgebraicClosure H))
      (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) x)) =
        HorizontalField.map (algebraMap K (AlgebraicClosure H)) x) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∃ γ : Aut (genericFiberFunctor F H K Ω),
      ∀ (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω)
        (x : E.alg.obj) (b : B), φ (E.act a x) = algebraMap B Ω b →
        (show E.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app E φ) x =
          algebraMap B Ω (s b) := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ := (HorizontalField.map (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower (HorizontalField K) B Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure H) B).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap B Ω).injective
  obtain ⟨g, hg⟩ := ag_extend (Ω := Ω) s
  let T := genericFiberFunctor F H K Ω
  let t (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω) :
      E.alg.obj →+* algebraicClosure B Ω :=
    (φ.toRingHom.comp (E.act a).toRingHom).codRestrict _ fun x ↦
      mem_algebraicClosure_iff.mpr
        (((Algebra.IsIntegral.isIntegral (R := HorizontalField K) (E.act a x)).map φ).tower_top
          (A := B)).isAlgebraic
  have ht (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω)
      (x : E.alg.obj) (b : B) (h : φ (E.act a x) = algebraMap B Ω b) :
      g (t E φ x) = algebraMap B Ω (s b) :=
    (congrArg g (show t E φ x = algebraMap B _ b from Subtype.ext h)).trans (hg b)
  let u (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω) :
      E.alg.obj →ₐ[HorizontalField K] Ω :=
    { g.comp (t E φ) with
      commutes' := fun x ↦ (ht E φ _ _ (by
        rw [E.act_algebraMap, φ.commutes]
        rfl)).trans (congrArg (algebraMap B Ω) (hs x)) }
  have hi (E) : Function.Injective (u E) := by
    intro φ ψ h
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (E.act a).surjective x
    exact congrArg Subtype.val (g.injective (show g (t E φ y) = g (t E ψ y) from
      AlgHom.congr_fun h y))
  let e (E) : T.obj E ≃ T.obj E :=
    Equiv.ofBijective (u E) ⟨hi E, Finite.surjective_of_injective (hi E)⟩
  refine ⟨Aut.of (NatIso.ofComponents (fun E ↦ FintypeCat.equivEquivIso (e E)) ?_), ht⟩
  intro E C f
  refine FintypeCat.hom_ext _ _ fun φ ↦ AlgHom.ext fun x ↦ ?_
  exact congrArg g (Subtype.ext (congrArg (show E.alg.obj →ₐ[HorizontalField K] Ω from φ)
    (f.comm a x).symm))

private theorem scale_map_horizontalField {K L : Type u} [Field K] [Field L]
    (i : K →+* L) (a : Kˣ) (f : HorizontalField K) :
    zScaleEquiv (Units.map i.toMonoidHom a) (HorizontalField.map i f) =
      HorizontalField.map i (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries L).injective
  ext n
  rw [zScaleEquiv_coeff]
  change ((Units.map i.toMonoidHom a ^ n : Lˣ) : L) *
      i ((HorizontalField.toLaurentSeries K f).coeff n) =
    i ((HorizontalField.toLaurentSeries K (zScaleEquiv a f)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem zScaleEquiv_one_apply {K : Type u} [Field K] (f : HorizontalField K) :
    zScaleEquiv (1 : Kˣ) f = f := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]

open ProfiniteGrp.ProfiniteCompletion

private theorem ag_lift_substitution (a : Fˣ) (s : B →+* B)
    (hs : ∀ x, s (HorizontalField.map (algebraMap K (AlgebraicClosure H))
      (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) x)) =
        HorizontalField.map (algebraMap K (AlgebraicClosure H)) x) :
    ∃ γ : Aut (genericFiberFunctor F H K Ω),
      genericPiToScalar F H K Ω γ = etaFn (GrpCat.of Fˣ) a ∧
      (a = 1 → ∀ x, algebraMap (AlgebraicClosure H) B (arithPiToGal F H K Ω γ x) =
        s (algebraMap (AlgebraicClosure H) B x)) := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (AlgebraicClosure H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra K Ω :=
    ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω) (ag_coeff _ x)
  obtain ⟨γ, hγ⟩ := ag_transport F H K Ω a s hs
  refine ⟨γ, Subtype.ext (funext fun N ↦ ?_), ?_⟩
  · let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
    let ev (q : Q) : (Q → HorizontalField K) →ₐ[HorizontalField K] Ω :=
      (Algebra.ofId (HorizontalField K) Ω).comp (Pi.evalAlgHom _ _ q)
    apply (scalar_eval_bijective (HorizontalField K) Ω Q).1
    refine (genericPiToScalar_spec F H K Ω γ N).symm.trans (AlgHom.ext fun x ↦ ?_)
    let y := x (QuotientGroup.mk a * (1 : Q))
    let z := zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) y
    refine (hγ (scalarQuotientCover F K N) (ev 1) x
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)) z) rfl).trans ?_
    refine (congrArg (algebraMap B Ω) (hs y)).trans ?_
    change algebraMap (HorizontalField K) Ω (x (QuotientGroup.mk a * (1 : Q))) =
      algebraMap (HorizontalField K) Ω (x (QuotientGroup.mk a))
    rw [mul_one]
  · rintro rfl x
    have : IsGalois K (AlgebraicClosure H) := ag_galois H K
    let L := FiniteGaloisIntermediateField.adjoin K {x}
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
    let E := coeffGaloisCover F H K L
    let φ : E.alg.obj →ₐ[HorizontalField K] Ω := ag_emb L 1
    apply (algebraMap B Ω).injective
    refine (arithPiToGal_spec F H K Ω γ L y).symm.trans ?_
    apply hγ E φ (1 ⊗ₜ[K] y)
    refine (congrArg φ (E.act_one _)).trans ?_
    exact ag_emb_apply L 1 y

/-- Lift the entire Galois factor and a dense set of scalar coordinates. Compactness
then gives the whole product. -/
private theorem ag_surjective : Function.Surjective (arithPiToProd F H K Ω) := by
  have : IsGalois K (AlgebraicClosure H) := ag_galois H K
  let P := arithPiToProd F H K Ω
  have gal (σ : Gal(AlgebraicClosure H/K)) : ∃ γ, P γ = (σ, 1) := by
    let s := HorizontalField.map σ.toRingEquiv.toRingHom
    have hs (x) : s (HorizontalField.map (algebraMap K (AlgebraicClosure H))
        (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom 1) x)) =
          HorizontalField.map (algebraMap K (AlgebraicClosure H)) x := by
      rw [map_one, zScaleEquiv_one_apply]
      apply (HorizontalField.toLaurentSeries _).injective
      ext n
      exact σ.commutes _
    obtain ⟨γ, hd, hg⟩ := ag_lift_substitution F H K Ω 1 s hs
    refine ⟨γ, Prod.ext (AlgEquiv.ext fun x ↦ ?_) ?_⟩
    · exact (algebraMap (AlgebraicClosure H) B).injective
        ((hg rfl x).trans (ag_coeff σ.toRingEquiv.toRingHom x).symm)
    · exact hd.trans (Subtype.ext (funext fun N ↦ QuotientGroup.mk_one N.toSubgroup))
  have scalar (a : Fˣ) : ∃ γ, genericPiToScalar F H K Ω γ = etaFn (GrpCat.of Fˣ) a := by
    let i := algebraMap K (AlgebraicClosure H)
    let b := Units.map (algebraMap F K).toMonoidHom a
    let e := zScaleEquiv (Units.map i.toMonoidHom b)
    obtain ⟨γ, hd, _⟩ := ag_lift_substitution F H K Ω a e.symm.toRingEquiv.toRingHom (fun x ↦
      e.symm_apply_eq.mpr (scale_map_horizontalField i b x).symm)
    exact ⟨γ, hd⟩
  rintro ⟨σ, d⟩
  have hc : IsClosed {q | (σ, q) ∈ Set.range P} :=
    (isCompact_range P.continuous).isClosed.preimage (continuous_const.prodMk continuous_id)
  refine closure_minimal ?_ hc (denseRange (GrpCat.of Fˣ) d)
  rintro _ ⟨a, rfl⟩
  obtain ⟨γ, hγ⟩ := scalar a
  obtain ⟨δ, hδ⟩ := gal (σ / (P γ).1)
  refine ⟨δ * γ, ?_⟩
  rw [map_mul, hδ]
  exact Prod.ext (div_mul_cancel _ _) ((one_mul _).trans hγ)

end ProductSurjectivity

section ArithmeticProduct

private theorem ag_product (K Ω : Type u) [Field K] [NumberField K] [Algebra F K]
    [Algebra K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Bijective (arithPiToProd F H K Ω) ∧ IsHomeomorph (arithPiToProd F H K Ω) := by
  have : IsGalois K (AlgebraicClosure H) := ag_galois H K
  have h : Function.Bijective (arithPiToProd F H K Ω) :=
    ⟨ag_injective F H K Ω, ag_surjective F H K Ω⟩
  exact ⟨h, isHomeomorph_iff_continuous_bijective.mpr ⟨(arithPiToProd F H K Ω).continuous, h⟩⟩

end ArithmeticProduct

section PullbackComparison

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.1.2.2, p. 380. The diagonal tensor action on a pulled-back
coefficient algebra. -/
private theorem ag_tensor_tmul (F K : Type u) [Field F] [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a : Fˣ)
    (f : HorizontalField K) (r : P.V.unop.obj) :
    genericTensorAct F K P a (f ⊗ₜ[K] r) =
      zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f ⊗ₜ[K]
        ((P.ρ a).asHom.unop).hom.hom r :=
  genericTensorAct_tmul F K P a f r

private theorem ag_full :
    (genericPullback F H).Full where
  map_surjective {P₁ P₂} f := by
    obtain ⟨w, hw⟩ := ag_restrict P₁.V.unop.obj P₂.V.unop.obj f.toAlgHom
    refine ⟨⟨(CommAlgCat.FiniteEtale.ofHom w).op, fun a ↦ ?_⟩, ?_⟩
    · apply Quiver.Hom.unop_inj
      ext r
      apply ag_one_tmul_injective (H := H) P₁.V.unop.obj
      have h := f.comm a (1 ⊗ₜ[H] r)
      have h₂ : ((genericPullback F H).obj P₂).act a (1 ⊗ₜ[H] r) =
          1 ⊗ₜ[H] ((P₂.ρ a).asHom.unop).hom.hom r :=
        (ag_tensor_tmul F H P₂ a 1 r).trans (by rw [map_one])
      have h₁ : ((genericPullback F H).obj P₁).act a (1 ⊗ₜ[H] w r) =
          1 ⊗ₜ[H] ((P₁.ρ a).asHom.unop).hom.hom (w r) :=
        (ag_tensor_tmul F H P₁ a 1 (w r)).trans (by rw [map_one])
      exact h₁.symm.trans ((congrArg (((genericPullback F H).obj P₁).act a) (hw r)).trans
        (h.trans ((congrArg f.toAlgHom h₂).trans (hw _).symm)))
    · refine EquivariantGenericCover.Hom.ext (AlgHom.ext fun e ↦ ?_)
      induction e using TensorProduct.inductionOn with
      | tmul x r =>
        have h1 : (x ⊗ₜ[H] r : HorizontalField H ⊗[H] P₂.V.unop.obj) = x • (1 ⊗ₜ[H] r) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : f.toAlgHom (x ⊗ₜ[H] r) = x • f.toAlgHom (1 ⊗ₜ[H] r) := by
          rw [h1]; exact map_smul f.toAlgHom x _
        refine Eq.trans ?_ (h2.trans (congrArg (x • ·) (hw r).symm)).symm
        refine Eq.trans ?_ (TensorProduct.smul_tmul' x (1 : HorizontalField H) (w r)).symm
        rw [smul_eq_mul, mul_one]
        rfl
      | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add _ x y).symm)

private theorem ag_faithful :
    (genericPullback F H).Faithful where
  map_injective {P₁ P₂} u v h := by
    have h' : ∀ r : P₂.V.unop.obj, u.hom.unop.hom.hom r = v.hom.unop.hom.hom r := fun r ↦
      ag_one_tmul_injective (H := H) P₁.V.unop.obj
        (DFunLike.congr_fun (congrArg EquivariantGenericCover.Hom.toAlgHom h)
          ((1 : HorizontalField H) ⊗ₜ[H] r))
    apply Action.Hom.ext
    apply Quiver.Hom.unop_inj
    ext r
    exact h' r

private theorem ag_exists_iso
    (E : EquivariantGenericCover F H)
    (hspan : letI : Algebra H E.alg.obj :=
        ((algebraMap (HorizontalField H) E.alg.obj).comp
          (algebraMap H (HorizontalField H))).toAlgebra
      Submodule.span (HorizontalField H) {y : E.alg.obj | IsIntegral H y} = ⊤) :
    ∃ P, Nonempty ((genericPullback F H).obj P ≅ E) := by
  let _ : Algebra H E.alg.obj :=
    ((algebraMap (HorizontalField H) E.alg.obj).comp (algebraMap H (HorizontalField H))).toAlgebra
  have : IsScalarTower H (HorizontalField H) E.alg.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, he, hf, het⟩ := ag_descend (K := H) E.alg.obj hspan
  let R := integralClosure H E.alg.obj
  let σ : Fˣ → E.alg.obj →ₐ[H] E.alg.obj := fun a ↦
    { (E.act a).toRingHom with
      commutes' := fun k ↦ (E.act_algebraMap a _).trans
        (congrArg _ ((zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a)).commutes k)) }
  let α : Fˣ → R →ₐ[H] R := fun a ↦
    ((σ a).comp R.val).codRestrict R fun r ↦ r.2.map (σ a)
  let P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ :=
    { V := op (CommAlgCat.FiniteEtale.of H R)
      ρ :=
        { toFun := fun a ↦ End.of (CommAlgCat.FiniteEtale.ofHom (α a)).op
          map_one' := by
            have h : α 1 = AlgHom.id H R := AlgHom.ext fun r ↦ Subtype.ext (E.act_one r)
            exact congrArg (fun w ↦ End.of (CommAlgCat.FiniteEtale.ofHom w).op) h
          map_mul' := fun a b ↦ by
            have h : α (a * b) = (α b).comp (α a) :=
              AlgHom.ext fun r ↦ Subtype.ext (E.act_mul a b r)
            exact congrArg (fun w ↦ End.of (CommAlgCat.FiniteEtale.ofHom w).op) h } }
  have hcomm : ∀ (a : Fˣ) (x : HorizontalField H ⊗[H] R),
      E.act a (e x) = e (genericTensorAct F H P a x) := fun a x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul f r =>
      refine Eq.trans ?_ (congrArg e (ag_tensor_tmul F H P a f r)).symm
      refine Eq.trans ?_ (he _ _).symm
      rw [he, map_mul, E.act_algebraMap]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine ⟨P, ⟨⟨⟨e.symm.toAlgHom, fun a x ↦ ?_⟩, ⟨e.toAlgHom, hcomm⟩, ?_, ?_⟩⟩⟩
  · apply e.injective
    refine (hcomm a (e.symm x)).symm.trans ?_
    refine (congrArg (E.act a) (e.apply_symm_apply x)).trans (e.apply_symm_apply _).symm
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext fun x ↦ e.symm_apply_apply x)
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext fun x ↦ e.apply_symm_apply x)

private theorem ag_equivalence (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] : (genericPullback F H).IsEquivalence where
  faithful := ag_faithful
  full := ag_full
  essSurj := ⟨fun E ↦ by
    let _ : Algebra H E.alg.obj :=
      ((algebraMap (HorizontalField H) E.alg.obj).comp (algebraMap H (HorizontalField H))).toAlgebra
    have : IsScalarTower H (HorizontalField H) E.alg.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ag_exists_iso E (ag_span E)⟩

end PullbackComparison

section ProductBaseChange

/-- Paper: Complete IV.1.2.1–2, p. 380. The diagonal action on a base-changed cover. -/
private theorem ag_base_tmul (F : Type u) [Field F] {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a : Fˣ) (f : HorizontalField K₂) (e : E.alg.obj) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    genericBaseChangeAct F E a (f ⊗ₜ[HorizontalField K₁] e) =
      zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a) f ⊗ₜ[HorizontalField K₁]
        E.act a e :=
  genericBaseChangeAct_tmul F E a f e

variable {K : Type u} [Field K] [Algebra F K] [Algebra H K] [IsScalarTower F H K]

private theorem ag_change_morphism (E : EquivariantGenericCover F H) (C : EquivariantGenericCover F K)
    (u : E.alg.obj →+* C.alg.obj)
    (hu : ∀ x, u (algebraMap (HorizontalField H) _ x) =
      algebraMap (HorizontalField K) _ (HorizontalField.map (algebraMap H K) x))
    (ha : ∀ a x, C.act a (u x) = u (E.act a x)) :
    letI : Algebra (HorizontalField H) (HorizontalField K) :=
      (HorizontalField.map (algebraMap H K)).toAlgebra
    ∃ v : C ⟶ (genericCoverBaseChange F H K).obj E, ∀ x,
      v.toAlgHom (1 ⊗ₜ[HorizontalField H] x) = u x := by
  let _ := (HorizontalField.map (algebraMap H K)).toAlgebra
  let _ := ((algebraMap (HorizontalField K) C.alg.obj).comp
    (HorizontalField.map (algebraMap H K))).toAlgebra
  have : IsScalarTower (HorizontalField H) (HorizontalField K) C.alg.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let w : E.alg.obj →ₐ[HorizontalField H] C.alg.obj := { u with commutes' := hu }
  let f := Algebra.TensorProduct.liftEquivRight (HorizontalField H) (HorizontalField K)
    E.alg.obj C.alg.obj w
  have hf (r x) : f (r ⊗ₜ[HorizontalField H] x) = algebraMap (HorizontalField K) C.alg.obj r * u x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  refine ⟨⟨f, fun a x ↦ ?_⟩, fun x ↦ (hf 1 x).trans (by rw [map_one, one_mul])⟩
  change C.act a (f x) = f (genericBaseChangeAct F E a x)
  induction x using TensorProduct.inductionOn with
  | tmul r x => rw [ag_base_tmul, hf, hf, map_mul, C.act_algebraMap, ha]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [Algebra K (AlgebraicClosure H)] [IsScalarTower H K (AlgebraicClosure H)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

private theorem ag_iso_app_eq {X Y : FintypeCat.{u}} (i : X ≅ Y) {x : X} {y : Y}
    (h : x = i.inv y) : i.hom x = y := by
  rw [h, ← FintypeCat.comp_apply, i.inv_hom_id]
  rfl

/-- A compatible pair of points evaluates the transported automorphism on the original
algebra by evaluating the new automorphism on its image in the second cover. -/
private theorem ag_change_eval (γ : Aut (genericFiberFunctor F H K Ω))
    (E : EquivariantGenericCover F H) (C : EquivariantGenericCover F K)
    (u : E.alg.obj →+* C.alg.obj)
    (hu : ∀ x, u (algebraMap (HorizontalField H) _ x) =
      algebraMap (HorizontalField K) _ (HorizontalField.map (algebraMap H K) x))
    (ha : ∀ a x, C.act a (u x) = u (E.act a x)) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∀ (φ : E.alg.obj →ₐ[HorizontalField H] Ω) (ψ : C.alg.obj →ₐ[HorizontalField K] Ω),
      (∀ x, ψ (u x) = φ x) → ∀ x,
        (show E.alg.obj →ₐ[HorizontalField H] Ω from
          (genericPiMap F H H K Ω γ).asIso.hom.app E φ) x =
        (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (u x) := by
  let _ := (HorizontalField.map (algebraMap H K)).toAlgebra
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  intro φ ψ h x
  obtain ⟨v, hv⟩ := ag_change_morphism F H E C u hu ha
  let α := genericFiberBaseChangeIso F H H K Ω
  let T := genericFiberFunctor F H K Ω
  have hφ : α.hom.app E φ = T.map v ψ := by
    refine ag_iso_app_eq (α.app E) ?_
    exact AlgHom.ext fun y ↦ ((congrArg ψ (hv y)).trans (h y)).symm
  let D := (genericCoverBaseChange F H K).obj E
  change (show D.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app D (α.hom.app E φ))
    (1 ⊗ₜ[HorizontalField H] x) = _
  rw [hφ]
  have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality v) ψ
  exact (AlgHom.congr_fun hn (1 ⊗ₜ[HorizontalField H] x)).trans
    (congrArg (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (hv x))

private theorem ag_map_scale (a : Fˣ) (x : HorizontalField H) :
    zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
        (HorizontalField.map (algebraMap H K) x) =
      HorizontalField.map (algebraMap H K) (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) x) := by
  have h : Units.map (algebraMap F K).toMonoidHom a =
      Units.map (algebraMap H K).toMonoidHom (Units.map (algebraMap F H).toMonoidHom a) :=
    Units.ext (IsScalarTower.algebraMap_apply F H K _)
  rw [h, scale_map_horizontalField]

private theorem ag_map_scalar (γ : Aut (genericFiberFunctor F H K Ω)) :
    genericPiToScalar F H H Ω (genericPiMap F H H K Ω γ) = genericPiToScalar F H K Ω γ := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  apply Subtype.ext
  funext N
  let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let E := scalarQuotientCover F H N
  let C := scalarQuotientCover F K N
  let i := HorizontalField.map (algebraMap H K)
  let u : E.alg.obj →+* C.alg.obj :=
    RingHom.pi fun q : Q ↦ i.comp (Pi.evalRingHom _ q)
  let φ : E.alg.obj →ₐ[HorizontalField H] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : Q))
  let ψ : C.alg.obj →ₐ[HorizontalField K] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : Q))
  have hi (x) : algebraMap (HorizontalField K) Ω (i x) = algebraMap (HorizontalField H) Ω x := by
    apply congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω)
    apply (HorizontalField.toLaurentSeries _).injective
    ext n
    exact (IsScalarTower.algebraMap_apply H K (AlgebraicClosure H) _).symm
  have h := ag_change_eval F H γ E C u (fun _ ↦ rfl)
    (fun a x ↦ funext fun q ↦ ag_map_scale F H a (x (QuotientGroup.mk a * q))) φ ψ
    (fun x ↦ hi (x 1))
  apply (scalar_eval_bijective (HorizontalField H) Ω Q).1
  refine (genericPiToScalar_spec F H H Ω _ N).symm.trans (AlgHom.ext fun x ↦ ?_)
  exact (h x).trans ((AlgHom.congr_fun (genericPiToScalar_spec F H K Ω γ N) (u x)).trans
    (hi (x ((genericPiToScalar F H K Ω γ).val N))))

private theorem ag_coeff_act {J : Type u} [Field J] [Algebra F J] [Algebra J (AlgebraicClosure H)]
    (L : FiniteGaloisIntermediateField J (AlgebraicClosure H)) (a : Fˣ) (x : HorizontalField J)
    (y : L) :
    (coeffGaloisCover F H J L).act a (x ⊗ₜ[J] y) =
      zScaleEquiv (Units.map (algebraMap F J).toMonoidHom a) x ⊗ₜ[J] y := by
  have : Algebra.Etale J L := (coeffGaloisCover_finiteEtale H J L).2
  exact ag_tensor_tmul F J ⟨op (CommAlgCat.FiniteEtale.of J L), 1⟩ a x y

private theorem ag_coeff_eval {J : Type u} [Field J] [Algebra J (AlgebraicClosure H)]
    [Algebra (HorizontalField J) Ω] [Algebra J Ω] [Algebra (AlgebraicClosure H) Ω]
    [IsScalarTower J (AlgebraicClosure H) Ω] [IsScalarTower J (HorizontalField J) Ω]
    (L : FiniteGaloisIntermediateField J (AlgebraicClosure H)) (x : HorizontalField J) (y : L) :
    ag_emb (Ω := Ω) L 1 (x ⊗ₜ[J] y) = algebraMap (HorizontalField J) Ω x *
      algebraMap (AlgebraicClosure H) Ω y.val := by
  rw [ag_emb, Equiv.trans_apply, Equiv.trans_apply, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul]
  rfl

private theorem ag_map_gal (γ : Aut (genericFiberFunctor F H K Ω)) (x : AlgebraicClosure H) :
    arithPiToGal F H H Ω (genericPiMap F H H K Ω γ) x = arithPiToGal F H K Ω γ x := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (AlgebraicClosure H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra K Ω :=
    ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω) (ag_coeff _ x)
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra H Ω :=
    ((algebraMap (AlgebraicClosure H) Ω).comp (algebraMap H (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower H (AlgebraicClosure H) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω) (ag_coeff _ x)
  have : IsGalois H (AlgebraicClosure H) := ag_galois H H
  have : IsGalois K (AlgebraicClosure H) := ag_galois H K
  let L := FiniteGaloisIntermediateField.adjoin H {x}
  let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
  obtain ⟨M, hM⟩ := ag_bound (K := K) L.toIntermediateField.val
  let f : L →+* M := L.toIntermediateField.val.toRingHom.codRestrict M.toIntermediateField hM
  let E := coeffGaloisCover F H H L
  let C := coeffGaloisCover F H K M
  let i := HorizontalField.map (algebraMap H K)
  have hc : f.comp (algebraMap H L) = (algebraMap K M).comp (algebraMap H K) :=
    RingHom.ext fun z ↦ Subtype.ext (IsScalarTower.algebraMap_apply H K (AlgebraicClosure H) z)
  let u := Algebra.TensorProduct.mapRingHom (algebraMap H K) i f
    (RingHom.ext fun z ↦ (ag_coeff _ z).symm) hc
  have hu (r z) : u (r ⊗ₜ[H] z) = i r ⊗ₜ[K] f z :=
    Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ _ _
  have ha (a : Fˣ) (z : HorizontalField H ⊗[H] L) : C.act a (u z) = u (E.act a z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r z =>
      refine (congrArg (C.act a) (hu r z)).trans ((ag_coeff_act F H M a _ _).trans ?_)
      refine Eq.trans ?_ (congrArg u (ag_coeff_act F H L a r z)).symm
      exact (congrArg (fun b ↦ b ⊗ₜ[K] f z) (ag_map_scale F H a r)).trans (hu _ _).symm
    | add r z hr hz =>
      exact (congrArg (C.act a) (map_add u r z)).trans ((map_add (C.act a) _ _).trans
        ((congrArg₂ (· + ·) hr hz).trans ((map_add u _ _).symm.trans
          (congrArg u (map_add (E.act a) _ _).symm))))
  let φ := ag_emb (Ω := Ω) L 1
  let ψ := ag_emb (Ω := Ω) M 1
  have he (z : HorizontalField H ⊗[H] L) : ψ (u z) = φ z := by
    induction z using TensorProduct.inductionOn with
    | tmul r z =>
      rw [hu]
      refine (ag_coeff_eval H M (i r) (f z)).trans (Eq.trans ?_ (ag_coeff_eval H L r z).symm)
      congr 1
      apply congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω)
      apply (HorizontalField.toLaurentSeries _).injective
      ext n
      exact (IsScalarTower.algebraMap_apply H K (AlgebraicClosure H) _).symm
    | add r z hr hz => rw [map_add, map_add, hr, hz, map_add]
  have h := ag_change_eval F H γ E C u (fun r ↦
    (hu r 1).trans (by rw [map_one]; rfl)) ha φ ψ he (1 ⊗ₜ[H] y)
  apply (algebraMap (AlgebraicClosure H) Ω).injective
  refine (arithPiToGal_spec F H H Ω _ L y).symm.trans (h.trans ?_)
  refine Eq.trans ?_ (arithPiToGal_spec F H K Ω γ M (f y))
  exact congrArg (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ)
    ((hu 1 y).trans (by rw [map_one]))

end ProductBaseChange

/-- Paper: Complete Proposition IV.1.2.2.1 (`iv:arithpi`), p. 380 (categorical form). For every
finite extension `H'/H` in `k = H̄`, every `D`-equivariant finite étale cover of `T_{H'}` comes
uniquely from a finite étale `H'`-scheme with `D`-action (`genericPullback F H'` is an
equivalence).
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem arithGenericPullback_isEquivalence
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H'] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    (genericPullback F H').IsEquivalence := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : NumberField H' := NumberField.of_module_finite H _
  exact ag_equivalence F H'

/-- Paper: Complete Proposition IV.1.2.2.1 (`iv:arithpi`), eq. (IV.1.2.2.2) (`iv:arithprod`),
p. 380 ("The arithmetic generic fibre"). For every finite extension `H'/H` in `k = H̄` (including
`H` itself, via `⊥` or `H` directly), the canonical coordinate homomorphism
`arithPiToProd : Π_{H'} → Gal(k / H') × \widehat{D}` is a topological group isomorphism
(bijective and a homeomorphism).
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem arithGenericPi_isHomeomorph_and_bijective
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    Function.Bijective (arithPiToProd F H H' Ω) ∧
    IsHomeomorph (arithPiToProd F H H' Ω) := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : NumberField H' := NumberField.of_module_finite H _
  exact ag_product F H H' Ω

/-- Paper: Complete Proposition IV.1.2.2.1 (`iv:arithpi`), p. 380 (for `H` itself). The canonical
coordinate homomorphism `arithPiToProd : Π_H → Gal(k / H) × \widehat{D}` is a topological group
isomorphism.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem arithGenericPi_H_isHomeomorph_and_bijective (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Bijective (arithPiToProd F H H Ω) ∧
    IsHomeomorph (arithPiToProd F H H Ω) := by
  exact ag_product F H H Ω

/-- Paper: Complete Proposition IV.1.2.2.1 (`iv:arithpi`), p. 380. The natural homomorphism
`Π_{H'} → Π_H` is, under the canonical product coordinates `Gal(k / -) × \widehat{D}`, the
inclusion `Gal(k / H') ↪ Gal(k / H)` on the first factor and the identity on the second.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem arithGenericPi_map_to_H
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      Aut (genericFiberFunctor F H H' Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    arithPiToProd F H H Ω (genericPiMap F H H H' Ω γ) =
      (((IntermediateField.fixingSubgroupEquiv H').symm (arithPiToGal F H H' Ω γ) :
          Gal(AlgebraicClosure H / H)),
        genericPiToScalar F H H' Ω γ) := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Prod.ext (AlgEquiv.ext (ag_map_gal F H γ)) (ag_map_scalar F H γ)

/-- Paper: Complete Proposition IV.1.2.2.1 (`iv:arithpi`), p. 380. The image of `Π_{H'} → Π_H`
has index `[H' : H]`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem arithGenericPi_map_index
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (genericPiMap F H H H' Ω).toMonoidHom.range.index = Module.finrank H H' := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g := (genericPiMap F H H H' Ω).toMonoidHom
  let P := arithPiToProd F H H Ω
  let P' := arithPiToProd F H H' Ω
  let p := (MonoidHom.fst _ _).comp P.toMonoidHom
  have hP := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1
  have hp : Function.Surjective p := (Prod.fst_surjective (β := _)).comp hP.2
  have hrange : g.range = H'.fixingSubgroup.comap p := by
    ext x
    change (∃ γ, g γ = x) ↔ p x ∈ H'.fixingSubgroup
    constructor
    · rintro ⟨γ, rfl⟩
      change (P (g γ)).1 ∈ H'.fixingSubgroup
      have he : (P (g γ)).1 = (H'.fixingSubgroupEquiv.symm (P' γ).1).val :=
        congrArg Prod.fst (arithGenericPi_map_to_H F H H' Ω γ)
      rw [he]
      exact (H'.fixingSubgroupEquiv.symm (arithPiToGal F H H' Ω γ)).property
    · intro hx
      let y : H'.fixingSubgroup := ⟨p x, hx⟩
      obtain ⟨γ, hγ⟩ := (arithGenericPi_isHomeomorph_and_bijective F H H' Ω).1.2
        (H'.fixingSubgroupEquiv y, (P x).2)
      refine ⟨γ, hP.1 ?_⟩
      change P (genericPiMap F H H H' Ω γ) = P x
      rw [arithGenericPi_map_to_H F H H' Ω γ]
      change ((H'.fixingSubgroupEquiv.symm (P' γ).1).val, (P' γ).2) = P x
      rw [show P' γ = _ from hγ, MulEquiv.symm_apply_apply]
      rfl
  change g.range.index = _
  rw [hrange, Subgroup.index_comap_of_surjective _ hp]
  exact (IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure H) H').symm

end ArithmeticGenericFibre

section ArithmeticPaperSpecializations

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Proposition IV.1.2.2.1, pp. 380–381. Arithmetic equivariant covers descend to the coefficient field.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem arithGenericPullback_isEquivalence_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H'] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    (genericPullback F H').IsEquivalence := by
  exact arithGenericPullback_isEquivalence F H H'

/-- Paper: Complete Proposition IV.1.2.2.1, pp. 380–381. The canonical product coordinates give a topological group isomorphism.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem arithGenericPi_isHomeomorph_and_bijective_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    Function.Bijective (arithPiToProd F H H' Ω) ∧
    IsHomeomorph (arithPiToProd F H H' Ω) := by
  exact arithGenericPi_isHomeomorph_and_bijective F H H' Ω

/-- Paper: Complete Proposition IV.1.2.2.1, pp. 380–381. The product coordinates identify the arithmetic group over the Hilbert class field.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem arithGenericPi_H_isHomeomorph_and_bijective_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Bijective (arithPiToProd F H H Ω) ∧
    IsHomeomorph (arithPiToProd F H H Ω) := by
  exact arithGenericPi_H_isHomeomorph_and_bijective F H Ω

/-- Paper: Complete Proposition IV.1.2.2.1, pp. 380–381. The change of coefficients is Galois inclusion times the identity.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem arithGenericPi_map_to_H_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      Aut (genericFiberFunctor F H H' Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    arithPiToProd F H H Ω (genericPiMap F H H H' Ω γ) =
      (((IntermediateField.fixingSubgroupEquiv H').symm (arithPiToGal F H H' Ω γ) :
          Gal(AlgebraicClosure H / H)),
        genericPiToScalar F H H' Ω γ) := by
  exact arithGenericPi_map_to_H F H H' Ω γ

/-- Paper: Complete Proposition IV.1.2.2.1, pp. 380–381. The image of the change-of-coefficients map has index the field degree.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem arithGenericPi_map_index_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (genericPiMap F H H H' Ω).toMonoidHom.range.index = Module.finrank H H' := by
  exact arithGenericPi_map_index F H H' Ω

end ArithmeticPaperSpecializations

/-! ### Sanity checks and joint witness statements -/

section NonVacuityWitness

/-- Joint-hypothesis non-vacuity and sanity witness for §§IV.1.2.1–IV.1.2.2 over `F = H = ℚ`:
1. `zScaleEquiv` acts nontrivially on the parameter `z = PowerSeries.X` over `ℚ`:
   scaling by `2 ∈ ℚˣ` moves `z` (`zScaleEquiv 2 z ≠ z`);
2. `refinedPlusSubring ℚ = ℤ + z ℚ⟦z⟧` sits strictly between constants and `ℚ⟦z⟧`:
   `1/2 ∉ refinedPlusSubring ℚ` whereas `(1/2) · z ∈ refinedPlusSubring ℚ`;
3. `EquivariantGenericCover ℚ ℚ` contains both a trivial-action split rank-2 cover and a
   nontrivial-action split rank-2 cover (swapping sheets by the sign of `a ∈ ℚˣ`), witnessing
   non-collapse of the equivariant action;
4. `⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)` satisfies `FiniteDimensional ℚ ⊥` with
   `Module.finrank ℚ ⊥ = 1`, witnessing the hypotheses of Proposition IV.1.2.2.1. -/
theorem genericFibres_nonvacuous :
    let two : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
    let z : HorizontalField ℚ := HorizontalField.ofPowerSeries ℚ PowerSeries.X
    zScaleEquiv two z ≠ z ∧
    algebraMap ℚ (HorizontalField ℚ) (1 / 2 : ℚ) ∉ refinedPlusSubring ℚ ∧
    algebraMap ℚ (HorizontalField ℚ) (1 / 2 : ℚ) * z ∈ refinedPlusSubring ℚ ∧
    (∃ E₁ E₂ : EquivariantGenericCover ℚ ℚ,
      E₁.alg.obj = (Bool → HorizontalField ℚ) ∧
      E₂.alg.obj = (Bool → HorizontalField ℚ) ∧
      E₁ ≠ E₂) ∧
    FiniteDimensional ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∧
    Module.finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun f : HorizontalField ℚ ↦ (HorizontalField.toLaurentSeries ℚ f).coeff 1) h
    rw [zScaleEquiv_coeff] at hc
    have hX1 :
        (HorizontalField.toLaurentSeries ℚ
          (HorizontalField.ofPowerSeries ℚ PowerSeries.X)).coeff 1 = (1 : ℚ) := by
      simpa [PowerSeries.coeff_X] using ofPowerSeries_coeff_nat (K := ℚ) PowerSeries.X 1
    rw [hX1] at hc
    simp only [zpow_one, Units.val_mk0, mul_one] at hc
    norm_num at hc
  · intro hmem
    have h0 : (1 / 2 : ℚ) ∈ integralClosure ℤ ℚ := by
      have h2 := hmem.2
      change (HorizontalField.toLaurentSeries ℚ
        (HorizontalField.ofPowerSeries ℚ (PowerSeries.C (1 / 2 : ℚ)))).coeff 0 ∈
          integralClosure ℤ ℚ at h2
      rw [ofPowerSeries_coeff_zero (PowerSeries.C (1 / 2 : ℚ)), PowerSeries.coeff_zero_C] at h2
      exact h2
    rw [IsIntegrallyClosed.integralClosure_eq_bot] at h0
    rcases h0 with ⟨n, hn⟩
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      have : (n : ℚ) = 1 / 2 := hn
      linarith
    have h2z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  · refine ⟨?_, ?_⟩
    · refine ⟨PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X, trivial, ?_⟩
      change HorizontalField.ofPowerSeries ℚ (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) =
        HorizontalField.ofPowerSeries ℚ (PowerSeries.C (1 / 2 : ℚ)) *
          HorizontalField.ofPowerSeries ℚ PowerSeries.X
      rw [map_mul]
    · have hc0 :
          (HorizontalField.toLaurentSeries ℚ
            (algebraMap ℚ (HorizontalField ℚ) (1 / 2 : ℚ) *
              HorizontalField.ofPowerSeries ℚ PowerSeries.X)).coeff 0 = 0 := by
        change (HorizontalField.toLaurentSeries ℚ
          (HorizontalField.ofPowerSeries ℚ (PowerSeries.C (1 / 2 : ℚ)) *
            HorizontalField.ofPowerSeries ℚ PowerSeries.X)).coeff 0 = 0
        rw [← map_mul, ofPowerSeries_coeff_zero _, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, PowerSeries.constantCoeff_X, mul_zero]
      rw [hc0]
      exact Subalgebra.zero_mem _
  · let A := HorizontalField ℚ
    have hscale1 : ∀ w : A, zScaleEquiv (1 : ℚˣ) w = w := fun w ↦ by
      apply (HorizontalField.toLaurentSeries ℚ).injective
      ext n
      rw [zScaleEquiv_coeff]
      simp
    have hscalemul : ∀ (u v : ℚˣ) (w : A),
        zScaleEquiv (u * v) w = zScaleEquiv v (zScaleEquiv u w) := fun u v w ↦ by
      apply (HorizontalField.toLaurentSeries ℚ).injective
      ext n
      rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul,
        mul_comm ((u ^ n : ℚˣ) : ℚ), mul_assoc]
    let E₁ : EquivariantGenericCover ℚ ℚ :=
      { alg := CommAlgCat.FiniteEtale.of A (Bool → A)
        act := fun a ↦
          { toFun := fun f b ↦ zScaleEquiv a (f b)
            invFun := fun f b ↦ (zScaleEquiv a).symm (f b)
            left_inv := fun f ↦ funext fun b ↦ (zScaleEquiv a).symm_apply_apply (f b)
            right_inv := fun f ↦ funext fun b ↦ (zScaleEquiv a).apply_symm_apply (f b)
            map_mul' := fun f g ↦ funext fun b ↦ map_mul _ _ _
            map_add' := fun f g ↦ funext fun b ↦ map_add _ _ _ }
        act_algebraMap := fun a f ↦ funext fun _ ↦ rfl
        act_one := fun f ↦ funext fun b ↦ hscale1 (f b)
        act_mul := fun a b f ↦ funext fun i ↦ hscalemul a b (f i) }
    let flipBool (a : ℚˣ) (i : Bool) : Bool := if (0 : ℚ) < (a : ℚ) then i else !i
    have hflip_invol : ∀ (a : ℚˣ) (i : Bool), flipBool a (flipBool a i) = i := fun a i ↦ by
      dsimp only [flipBool]
      split_ifs <;> simp
    have hflip_one : ∀ i : Bool, flipBool 1 i = i := fun i ↦ by
      have h1 : (0 : ℚ) < ((1 : ℚˣ) : ℚ) := by norm_num
      simp only [flipBool, h1, ↓reduceIte]
    have hflip_mul : ∀ (a b : ℚˣ) (i : Bool), flipBool (a * b) i = flipBool a (flipBool b i) := by
      intro a b i
      dsimp only [flipBool]
      by_cases ha : (0 : ℚ) < (a : ℚ) <;> by_cases hb : (0 : ℚ) < (b : ℚ)
      · have hab : (0 : ℚ) < ((a * b : ℚˣ) : ℚ) := mul_pos ha hb
        simp only [ha, hb, hab, ↓reduceIte]
      · have hbn : (b : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
        have hab : ¬ (0 : ℚ) < ((a * b : ℚˣ) : ℚ) := not_lt.mpr (mul_neg_of_pos_of_neg ha hbn).le
        simp only [ha, hb, hab, ↓reduceIte]
      · have han : (a : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
        have hab : ¬ (0 : ℚ) < ((a * b : ℚˣ) : ℚ) := not_lt.mpr (mul_neg_of_neg_of_pos han hb).le
        simp only [ha, hb, hab, ↓reduceIte]
      · have han : (a : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero
        have hbn : (b : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp hb) b.ne_zero
        have hab : (0 : ℚ) < ((a * b : ℚˣ) : ℚ) := mul_pos_of_neg_of_neg han hbn
        simp only [ha, hb, hab, ↓reduceIte, Bool.not_not]
    let E₂ : EquivariantGenericCover ℚ ℚ :=
      { alg := CommAlgCat.FiniteEtale.of A (Bool → A)
        act := fun a ↦
          { toFun := fun f i ↦ zScaleEquiv a (f (flipBool a i))
            invFun := fun f i ↦ (zScaleEquiv a).symm (f (flipBool a i))
            left_inv := fun f ↦ funext fun i ↦ by
              dsimp only
              rw [hflip_invol]; exact (zScaleEquiv a).symm_apply_apply (f i)
            right_inv := fun f ↦ funext fun i ↦ by
              dsimp only
              rw [hflip_invol]; exact (zScaleEquiv a).apply_symm_apply (f i)
            map_mul' := fun f g ↦ funext fun i ↦ map_mul _ _ _
            map_add' := fun f g ↦ funext fun i ↦ map_add _ _ _ }
        act_algebraMap := fun a f ↦ funext fun _ ↦ rfl
        act_one := fun f ↦ funext fun i ↦ by
          change zScaleEquiv 1 (f (flipBool 1 i)) = f i
          rw [hflip_one, hscale1]
        act_mul := fun a b f ↦ funext fun i ↦ by
          change zScaleEquiv (a * b) (f (flipBool (a * b) i)) =
            zScaleEquiv b (zScaleEquiv a (f (flipBool a (flipBool b i))))
          rw [hflip_mul, hscalemul] }
    refine ⟨E₁, E₂, rfl, rfl, ?_⟩
    intro heq
    have hinv : ∀ E : EquivariantGenericCover ℚ ℚ, E = E₁ →
        ∀ e : E.alg.obj, e * e = e → E.act (-1) e = e := by
      rintro E rfl e he
      funext i
      have hi : e i * e i = e i := congrFun he i
      have h01 : e i = 0 ∨ e i = 1 := by
        have hsub : e i * (e i - 1) = 0 := by linear_combination hi
        rcases mul_eq_zero.mp hsub with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      change zScaleEquiv (-1) (e i) = e i
      rcases h01 with h0 | h1
      · rw [h0, map_zero]
      · rw [h1, map_one]
    let δ : Bool → A := fun i ↦ if i then 1 else 0
    have hδ_idem : δ * δ = δ := by
      funext i; cases i <;> simp [δ]
    have hfix : E₂.act (-1) δ = δ := hinv E₂ heq.symm δ hδ_idem
    have hval := congrFun hfix true
    have hneg : ¬ (0 : ℚ) < ((-1 : ℚˣ) : ℚ) := by norm_num
    change zScaleEquiv (-1) (δ (flipBool (-1) true)) = δ true at hval
    simp only [δ, flipBool, hneg, ↓reduceIte, Bool.not_true, Bool.false_eq_true, map_zero] at hval
    exact zero_ne_one hval
  · exact Module.finite_of_finrank_pos
      (by rw [IntermediateField.finrank_bot (F := ℚ) (E := AlgebraicClosure ℚ)]; exact one_pos)
  · exact IntermediateField.finrank_bot (F := ℚ) (E := AlgebraicClosure ℚ)

end NonVacuityWitness

end Masullo.PartIV.Chapter1
