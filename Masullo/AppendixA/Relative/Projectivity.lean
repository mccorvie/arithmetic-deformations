module

public import Masullo.AppendixA.Relative.GraphComplex
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Masullo.AppendixA.Relative.Projectivity_Imports

/-! Complete, Appendix A.

ADI v1, §7.3 "Relative cohomology over a base with étale coordinates", second part, pp. 91–92
(TeX lines 6584–6700): Theorem 7.3.6 (`thm:scholze-relative-construction`), Lemma 7.3.7
(`lem:i7-relative-boundaries`, display (7.3.4) `eq:i7-relative-layers`) and Proposition 7.3.8
(`prop:scholze-relative-projectivity`). Conventions are in the headers of `Sec7a` and `Sec7d`.

Conventions and deviations (whole file).
* The relative construction is a functor `K` to strict `E∞`-`B`-algebras (`ChainAlgebra`) with the
  properties of ADII Theorem 9.3.1 (`IsRelativeComplex`), the integral finite-precision comparisons
  after inverting `m!` compatible in `m` (`CompatiblePrec`), and an algebra-level reduction
  (`DeRhamAlgebra`): a natural strict model of the derived reduction modulo `h`, through a natural
  semilinear algebra map, whose identification with `Ω^•_{U/R}` respects unit and wedge products on
  cohomology.
* The sections at precision `hᵐ` are those of a nonnegative model `Knat` reduced termwise
  (`precModel`); `ComputesPrec` requires the termwise reductions to compute the derived ones.
* Relative derived sections `relCoh` (ADII §9.4) are not functorial in the coefficient complex
  upstream (they depend on a chosen resolution), so the maps of (7.3.4) are asserted to exist, with
  the exactness and the factorization of `h^{m−1}` of `LayerExact` (see `REPORT`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame RelFrame smoothAlgebras relDeRham relCoh relDeRhamCoh constIncl
  constAug IsRelativeComplex IsRelativeComplexModel ProperProjective QConnection)
open Masullo.ADII.Higher (ChainAlgebra)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars totalDerivedExtensionScalarsComp)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Loc(" R "," m ")" => Localization.Away ((Nat.factorial m : ℕ) : Am(R, m))
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Theorem 7.3.6: the relative construction -/

section Construction

/-- Paper: Complete Theorem A.7.3.6, p. 578. The precision ring `B_m[1/m!]` with the reduction map from `B`. -/
@[expose] def factPrecMap (R : Type) [CommRing R] (m : ℕ) : Ah(R) →+* Loc(R, m) :=
  (algebraMap Am(R, m) _).comp (Ideal.Quotient.mk _)

/-- Paper: Complete Theorem A.7.3.6, p. 578 ("compatible ... with reduction in `m`"). Base change of a
comparison `f_! X → (f ∘ i)_! Y` of derived extensions of scalars along a further map `u` with
`u ∘ f = g`: the comparison `g_! X → (g ∘ i)_! Y`, through the composition isomorphisms. -/
@[expose] def pullCmp {R B C T : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    (i : R →+* B) (f : B →+* C) (u : C →+* T) (g : B →+* T) (h : u.comp f = g)
    (X : DerivedCategory (ModuleCat.{0} B)) (Y : DerivedCategory (ModuleCat.{0} R))
    (e : (totalDerivedExtensionScalars.{0,0,0} f).functor.obj X ⟶
      (totalDerivedExtensionScalars.{0,0,0} (f.comp i)).functor.obj Y) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.obj X ⟶
      (totalDerivedExtensionScalars.{0,0,0} (g.comp i)).functor.obj Y := by
  subst g
  exact (totalDerivedExtensionScalarsComp.{0,0} f u).inv.app X ≫
    (totalDerivedExtensionScalars.{0,0,0} u).functor.map e ≫
    (totalDerivedExtensionScalarsComp.{0,0} (f.comp i) u).hom.app Y

/-- Paper: Complete Theorem A.7.3.6, p. 578 ("At precision `hᵐ`, after inverting `m!`, its underlying complex
identifies naturally with `Ω^•_{U/R} ⊗_R B_m[1/m!]`. These identifications are compatible with
restriction and with reduction in `m`"). Natural comparisons `e_m` at every precision (both sides
written as derived extensions of scalars to `B_m[1/m!]`), whose base changes to any common target of
`B_{m+1}[1/(m+1)!]` and `B_m[1/m!]` agree. -/
@[expose] def CompatiblePrec
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))) : Prop :=
  let X := K ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q
  let Y := relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R) ⋙
    DerivedCategory.Q
  ∃ e : ∀ m : ℕ, X ⋙ (totalDerivedExtensionScalars.{0,0,0} (factPrecMap R m)).functor ≅
      Y ⋙ (totalDerivedExtensionScalars.{0,0,0} ((factPrecMap R m).comp (constIncl R))).functor,
    ∀ (m : ℕ) (T : Type) [CommRing T] (u : Loc(R, m + 1) →+* T) (v : Loc(R, m) →+* T)
      (he : u.comp (factPrecMap R (m + 1)) = v.comp (factPrecMap R m)) E,
      pullCmp (constIncl R) _ u _ he (X.obj E) (Y.obj E) ((e (m + 1)).hom.app E) =
        pullCmp (constIncl R) _ v _ rfl (X.obj E) (Y.obj E) ((e m).hom.app E)

/-- Paper: Complete Theorem A.7.3.6, p. 578 ("with derived reduction modulo `h` the relative de Rham
algebra"). For a strict `E∞`-`R`-algebra `A` with an identification `c : A ≃ Ω^•_{U/R}` of underlying
complexes, `c` respects the algebra structures on cohomology: the class of the unit goes to the class
of `1`, and the class of an external product `x · y` (in the level `{1} ⊔ {1}`) is the image under
the renaming `{1} ↪ {1} ⊔ {1}` of a class going to `[ω ∧ η]` whenever `[x] ↦ [ω]` and `[y] ↦ [η]`. -/
@[expose] def RespectsProducts (E : (smoothAlgebras R).FullSubcategory)
    (A : ChainAlgebra (CommRingCat.of R))
    (c : DerivedCategory.Q.obj (A.level oneI) ≅ DerivedCategory.Q.obj
      ((KaehlerDifferential.deRhamComplex R E.obj).extend ComplexShape.embeddingUpNat)) : Prop :=
  let Ω := (KaehlerDifferential.deRhamComplex R E.obj).extend ComplexShape.embeddingUpNat
  let φ := fun j : ℤ ↦ (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j).inv.app _ ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{0} R) j).map c.hom ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j).hom.app Ω
  let form := fun (a : ℕ) (ω : ⋀[E.obj]^a (Ω[E.obj⁄R])) ↦
    (HomologicalComplex.extendXIso (KaehlerDifferential.deRhamComplex R E.obj)
      ComplexShape.embeddingUpNat (i := a) (i' := (a : ℤ)) rfl).inv.hom ω
  (∃ (z : (A.level oneI).homology 0) (w : Ω.homology 0),
    IsClassOf z (((A.rename (⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩ : emptyI ↪ oneI)).f 0).hom A.unit) ∧
    IsClassOf w (form 0 ⟨1, SetLike.GradedOne.one_mem⟩) ∧ (φ 0).hom z = w) ∧
  ∀ (a b : ℕ) (x : (A.level oneI).X a) (y : (A.level oneI).X b)
    (ω : ⋀[E.obj]^a (Ω[E.obj⁄R])) (η : ⋀[E.obj]^b (Ω[E.obj⁄R]))
    (cx : (A.level oneI).homology a) (cy : (A.level oneI).homology b),
    IsClassOf cx x → IsClassOf cy y →
    (∃ cω, IsClassOf cω (form a ω) ∧ (φ a).hom cx = cω) →
    (∃ cη, IsClassOf cη (form b η) ∧ (φ b).hom cy = cη) →
    ∃ (cz : (A.level oneI).homology ((a + b : ℕ) : ℤ)) (cxy : (A.level (FintypeCat.of (Fin 1 ⊕ Fin 1))).homology ((a + b : ℕ) : ℤ)),
      IsClassOf cxy (((A.level (FintypeCat.of (Fin 1 ⊕ Fin 1))).XIsoOfEq
        (Nat.cast_add a b).symm).hom (A.mul oneI oneI a b x y)) ∧
      (HomologicalComplex.homologyMap (A.rename (Function.Embedding.inl :
        Fin 1 ↪ Fin 1 ⊕ Fin 1)) ((a + b : ℕ) : ℤ)).hom cz = cxy ∧
      ∃ cωη, IsClassOf cωη (form (a + b) ⟨(ω : ExteriorAlgebra E.obj (Ω[E.obj⁄R])) * η,
        SetLike.GradedMul.mul_mem ω.2 η.2⟩) ∧ (φ ((a + b : ℕ) : ℤ)).hom cz = cωη

/-- Paper: Complete Theorem A.7.3.6, p. 578 ("with derived reduction modulo `h` the relative de Rham algebra
`Ω^•_{U/R}`"). The derived reduction of `K` modulo `h` is, as an algebra, the relative de Rham
algebra: there are a functor `Kred` to strict `E∞`-`R`-algebras and a natural `(B → R)`-semilinear
algebra map `ρ : K(U) → Kred(U)` whose adjoint `K(U) ⊗^L_B R → Kred(U)` is an isomorphism, and a
natural identification `Kred(U) ≃ Ω^•_{U/R}` respecting units and wedge products on cohomology. -/
@[expose] def DeRhamAlgebra
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))) : Prop :=
  let U := ModuleCat.restrictScalars.{0} (constAug R)
  let V := U.mapHomologicalComplex (.up ℤ)
  ∃ (Kred : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of R))
    (ρ : ∀ E (I : FintypeCat.{0}) (n : ℤ), ((K.obj E).level I).X n →+ ((Kred.obj E).level I).X n)
    (c : Kred ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R) ⋙
        DerivedCategory.Q),
    (∀ E, PreservesAlgebra (constAug R) (K.obj E) (Kred.obj E) (ρ E)) ∧
    (∀ {E E' : (smoothAlgebras R).FullSubcategory} (f : E ⟶ E') (I : FintypeCat.{0}) (n : ℤ) x,
      (((Kred.map f).app I).f n).hom (ρ E I n x) = ρ E' I n ((((K.map f).app I).f n).hom x)) ∧
    (∀ E, ∃ ρC : (K.obj E).level oneI ⟶ V.obj ((Kred.obj E).level oneI),
      (∀ n x, (ρC.f n).hom x = ρ E oneI n x) ∧
      IsIso (((totalDerivedExtensionScalars.{0,0,0} (constAug R)).adjunction.homEquiv _ _).symm
        (DerivedCategory.Q.map ρC ≫ U.mapDerivedCategoryFactors.inv.app _))) ∧
    ∀ E, RespectsProducts E (Kred.obj E) (c.app E)

/-- Paper: Complete Theorem A.7.3.6, p. 578, `thm:scholze-relative-construction`. The properties of the relative
construction for the base with étale coordinates `F`: a functor `K` from smooth `R`-algebras to
`E∞`-`B`-algebras (strict model) such that
1. (`IsRelativeComplex`, ADII Theorem 9.3.1) its derived reduction modulo `h` is `Ω^•_{U/R}`,
   naturally; in the étale coordinates `R[x] → U` its underlying complex is computed by the Jackson
   operators in the `x`-variables fixing `R`; rationally at precision `hᵐ` it is `Ω^•_{U/R} ⊗ B_m`;
2. (`CompatiblePrec`) at precision `hᵐ`, after inverting `m!`, its underlying complex identifies
   naturally with `Ω^•_{U/R} ⊗_R B_m[1/m!]`, compatibly with the reduction in `m`;
3. (`DeRhamAlgebra`) the reduction modulo `h` is the relative de Rham algebra.
Deviation: the rational comparison of clause 1 is the one of ADII and is not required to be the
rationalization of clause 2 (see `REPORT`, and manuscript finding 2 there). -/
@[expose] def IsRelConstruction (F : ZFrame d R)
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))) : Prop :=
  IsRelativeComplex F K ∧ CompatiblePrec K ∧ DeRhamAlgebra K

/-- Paper: Complete Theorem A.7.3.6, p. 578, with Lemmas 7.3.3 and 7.3.5 (p. 91: "At `m = 1` the comparison is
integral"; `1! = 1`). There is a relative construction for every base with étale coordinates. -/
theorem scholze_relative_construction (F : ZFrame d R) :
    ∃ K, IsRelConstruction F K := by
  sorry

/-- Paper: Complete Theorem A.7.3.6, p. 578. Non-vacuity of the coefficients: for `R = ℤ` and every `m ≥ 1`,
`B_m[1/m!] = (ℤ[h]/hᵐ)[1/m!]` is a nonzero ring. -/
theorem factPrec_nontrivial (m : ℕ) (_hm : 1 ≤ m) : Nontrivial Loc(ℤ, m) := by
  obtain ⟨e, he, _⟩ := relBase_powerSeries ℤ
  let g : Ah(ℤ) →+* ℚ := (Int.castRingHom ℚ).comp (PowerSeries.constantCoeff.comp e.toRingHom)
  have hh : g (algebraMap S Ah(ℤ) h) = 0 := by
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he,
      PowerSeries.constantCoeff_X, map_zero]
  have hg : ∀ a ∈ (hIdeal(Ah(ℤ))) ^ m, g a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp
      (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp _hm) ha)
    rw [map_mul, hh, mul_zero]
  let φ : Am(ℤ, m) →+* ℚ := Ideal.Quotient.lift _ g hg
  have hfac : IsUnit (φ ((Nat.factorial m : ℕ) : Am(ℤ, m))) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact (IsLocalization.Away.lift ((Nat.factorial m : ℕ) : Am(ℤ, m)) hfac :
    Loc(ℤ, m) →+* ℚ).domain_nontrivial

end Construction

/-! ### Lemma 7.3.7 and Proposition 7.3.8 -/

section Projectivity

/-- Paper: Complete Lemma A.7.3.7, p. 579 ("We write `C_m` for relative derived sections at precision `hᵐ`").
The termwise reductions modulo `hᵐ` of a nonnegative model compute the derived reductions: the
comparison map of the derived extension of scalars along `B → B_m` is an isomorphism. -/
@[expose] def ComputesPrec
    (Knat : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ) : Prop :=
  ∀ (m : ℕ) E, IsIso ((totalDerivedExtensionScalars.{0,0,0}
    (Ideal.Quotient.mk (hIdeal(Ah(R)) ^ m))).comparison.app
    ((Knat.obj E).extend ComplexShape.embeddingUpNat))

/-- Paper: Complete Lemma A.7.3.7, p. 579. The relative complex at precision `hᵐ`: the degreewise reduction
`Knat ⊗_B B_m` of a nonnegative model (the derived reduction under `ComputesPrec`). -/
@[expose] def precModel (Knat : (smoothAlgebras R).FullSubcategory ⥤
    CochainComplex (ModuleCat.{0} Ah(R)) ℕ) (m : ℕ) :
    (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Am(R, m)) ℕ :=
  Knat ⋙ (ModuleCat.extendScalars (Ideal.Quotient.mk (hIdeal(Ah(R)) ^ m))).mapHomologicalComplex _

/-- Paper: Complete Lemma A.7.3.7, p. 579, display (A.7.3.4). A short exact sequence `0 → A → M → N → 0`
(`top`, `step`) whose composite of the reduction `red : M → A` with `top` is `mult` (multiplication by
`h^{m−1}` on `M`, which factors through the reduction to `C_1` and the inclusion). -/
@[expose] def LayerExact {A M N : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N]
    (top : A →+ M) (step : M →+ N) (red : M →+ A) (mult : M →+ M) : Prop :=
  Function.Injective top ∧ Function.Surjective step ∧ top.range = step.ker ∧
    ∀ x, top (red x) = mult x

/-- Paper: Complete Lemma A.7.3.7, p. 579, display (A.7.3.4), `lem:i7-relative-boundaries`. For `X/R` proper smooth
with finite projective `Pⁱ = Hⁱ_dR(X/R)` and `C_m` the relative derived sections at precision `hᵐ`,
for `m > 1` (written `m + 2 → m + 1`) there is an exact sequence
`0 → Pⁱ → Hⁱ(C_m) → Hⁱ(C_{m−1}) → 0` (`LayerExact`) in which the first map is `R`-linear, the
second is semilinear over the reduction `B_m → B_{m−1}`, and multiplication by `h^{m−1}` on
`Hⁱ(C_m)` is the first map after a reduction `Hⁱ(C_m) → Pⁱ`.
Deviation: the maps are asserted to exist with these properties; that they are induced by the
triangle `C_1 → C_m → C_{m−1}` is not recorded, since `relCoh` is not functorial in the coefficient
complex upstream (see `REPORT`). -/
@[expose] def LayerSequences (Knat : (smoothAlgebras R).FullSubcategory ⥤
    CochainComplex (ModuleCat.{0} Ah(R)) ℕ) : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
    (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧ Module.Projective R (relDeRhamCoh f i)) →
    ∀ (i : ℤ) (m : ℕ),
      ∃ (top : relDeRhamCoh f i →+ relCoh f (precModel Knat (m + 2)) i)
        (step : relCoh f (precModel Knat (m + 2)) i →+ relCoh f (precModel Knat (m + 1)) i)
        (red : relCoh f (precModel Knat (m + 2)) i →+ relDeRhamCoh f i),
        LayerExact top step red (DistribSMul.toAddMonoidHom (relCoh f (precModel Knat (m + 2)) i)
          (Ideal.Quotient.mk (hIdeal(Ah(R)) ^ (m + 2)) (algebraMap S Ah(R) h ^ (m + 1)))) ∧
        (∀ (r : R) v, top (r • v) =
          Ideal.Quotient.mk (hIdeal(Ah(R)) ^ (m + 2)) (constIncl R r) • top v) ∧
        ∀ (a : Ah(R)) v, step (Ideal.Quotient.mk (hIdeal(Ah(R)) ^ (m + 2)) a • v) =
          Ideal.Quotient.mk (hIdeal(Ah(R)) ^ (m + 1)) a • step v

/-- Paper: Complete Lemma A.7.3.7 and Proposition A.7.3.8, p. 579, `prop:scholze-relative-projectivity`. For the
relative complex of Theorem 7.3.6 (with a nonnegative model `Knat` as in ADII Theorem 9.3.1 whose
termwise reductions compute the derived ones), for `X/R` proper smooth with every
`Pⁱ = Hⁱ_dR(X/R)` finite projective over `R`, the sequences (7.3.4) are exact (`LayerSequences`),
and `H_qⁱ(X/R)` is finite projective over `B` and reduces to `Pⁱ` (`ProperProjective`). -/
theorem scholze_relative_projectivity (F : ZFrame d R) :
    ∃ K Knat, IsRelConstruction F K ∧ IsRelativeComplexModel F K Knat ∧ ComputesPrec Knat ∧
      LayerSequences Knat ∧ ProperProjective Knat := by
  sorry

end Projectivity

end Masullo.ADI.Scholze
