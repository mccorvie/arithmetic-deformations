module

public import Masullo.AppendixA.Globalisation.FramedTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Masullo.AppendixA.Globalisation.SmoothApproximation_Imports

/-! Complete, Appendix A.

ADI v1, §5.10, pp. 79–80 (TeX lines 5548–5633): smooth approximation and inherited étale
coordinates, the concluding part of §5. Definition 5.10.1 (`def:i46-regular-morphism`) with the
Artin–Popescu theorem, Example 5.10.1 ("A finite free map without smooth approximation"),
Definition 5.10.2 (`def:i46-regular-algebra`), Lemma 5.10.3 (`lem:i46-smooth-finality`), Lemma
5.10.4 (`lem:i46-approx-fibre`), Definition 5.10.5 (`def:i46-inherited-colimit`) and Lemma 5.10.6
(`lem:i46-inherited-colimit`).

This module imports the whole chain `Sec5a`–`Sec5u` (including `Sec5s2` and `Sec5t2`), so it gives
all of ADI §5.

Conventions (whole file).
* `S = ℤ[q]`, `h = q − 1`, `Ŝ = ℤ[[h]]`; `S → A` is an `S`-algebra with `A : Type`.
* "The coherent diagram of all smooth affines provided by the site of smooth `S`-schemes at the end
  of the proof of Proposition 5.6.2" is recorded by a `CqSystem`: models of `𝒦_{Spec B}` for all
  smooth `S`-algebras `B` together with strictly functorial chain-level pullbacks
  `C_q(Spec B) → C_q(Spec B')`, required to be *admissible* (`Admissible`): they are the pullbacks
  `pb` of an actual sheaf pullback (`Action`, `Sec5u`) reducing modulo `h` to the ordinary de Rham
  pullbacks (`OrdinarySquares`), and the whole diagram over every index category of Definition
  5.10.2 reduces modulo `h` to the de Rham diagram of the special fibres (`AffineReduction`). Every
  §5.10 statement takes this evidence together with the system.
* Homotopy colimits are strict cocones realizing the colimit in the localized diagram category
  (`realizesColimit`, `Sec4m2`); the derived completion `LΛ_h` is characterized by derived
  `h`-completeness of the target and a quasi-isomorphism modulo `h` (Deviation: equivalent to the
  printed `R lim_m (M ⊗^L Ŝ/hᵐ)`, by Lemma 5.10.4's proof).
* Filtered colimits of rings are recorded elementwise (joint surjectivity and kernels killed at a
  later stage). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.10.1, the Artin–Popescu theorem and Example 5.10.1 -/

section Regularity

/-- Paper: Complete Definition A.5.10.1, p. 561, `def:i46-regular-morphism`, TeX 5551–5555. The homomorphism
`S → A` of noetherian rings is regular: `A` is noetherian, flat over `S`, and every fibre
`A ⊗_S κ(𝔭)` is geometrically regular (regular after base change to every finite extension of
`κ(𝔭)`). -/
@[expose] def IsRegularMap (A : Type) [CommRing A] [Algebra S A] : Prop :=
  IsNoetherianRing A ∧ Module.Flat S A ∧
    ∀ (𝔭 : Ideal S) [𝔭.IsPrime] (K : Type) [Field K] [Algebra 𝔭.ResidueField K]
      [FiniteDimensional 𝔭.ResidueField K],
      IsRegularRing (TensorProduct 𝔭.ResidueField K (TensorProduct S 𝔭.ResidueField A))

/-- Paper: Complete Definition A.5.10.1, p. 561 ("The Artin–Popescu theorem then expresses `A` as a filtered
colimit of smooth finitely presented `S`-algebras"). A regular homomorphism of noetherian rings
`S → A` makes `A` a filtered colimit of smooth (finitely presented) `S`-algebras.

This is an ordinary project theorem (not a literature assumption): it is to be derived from the
pinned StacksFrontier formalization of Popescu's theorem,
`Stacks.Smoothing.indSmooth_of_isRegularRingMap S A hreg`, after reassociating the fibre tensor
product in `IsRegularMap` and transporting the filtered colimit from the under category to
`CommAlgCat`. -/
theorem popescu (A : Type) [CommRing A] [Algebra S A] (_hA : IsRegularMap A) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
      (c : Cocone B), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ CommAlgCat.of S A) ∧
        ∀ j, Algebra.Smooth S (B.obj j) := by
  sorry

section

open Polynomial
open scoped TensorProduct

local notation "f₂" => (X ^ 2 - C h : Polynomial S)
local notation "pₕ" => (Ideal.span (singleton h) : Ideal S)

section

private theorem sec5_counter_root_sq :
    AdjoinRoot.root f₂ ^ 2 = algebraMap S (AdjoinRoot f₂) h := by
  have hz := AdjoinRoot.mk_self (f := f₂)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at hz

private def sec5_counter_ring_equiv : AdjoinRoot f₂ ≃+* S := by
  let eval : S →+* S := eval₂RingHom (Int.castRingHom S) (1 + X ^ 2)
  have hroot : eval₂ eval X f₂ = 0 := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval, Masullo.ADII.h, map_sub,
      coe_eval₂RingHom, eval₂_one, add_sub_cancel_left, sub_self]
  let g := AdjoinRoot.lift eval X hroot
  let k := eval₂RingHom (Int.castRingHom _) (AdjoinRoot.root f₂)
  have hgX : g (AdjoinRoot.of f₂ X) = 1 + X ^ 2 := by
    calc
      _ = eval X := AdjoinRoot.lift_of hroot
      _ = _ := eval₂_X _ _
  have hgz : g (AdjoinRoot.root f₂) = X := AdjoinRoot.lift_root hroot
  have hkX : k X = AdjoinRoot.root f₂ := eval₂_X _ _
  have hC (a : ℤ) : (C a : S) = (a : S) := by
    simpa only [Int.cast_id] using (C_eq_intCast (R := ℤ) a)
  refine RingEquiv.ofRingHom g k ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [hC, map_intCast]
    · rw [RingHom.comp_apply, hkX, hgz, RingHom.id_apply]
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [hC, map_intCast]
      · simp only [RingHom.comp_apply, RingHom.id_apply, hgX, map_add, map_one, map_pow, hkX]
        rw [sec5_counter_root_sq, AdjoinRoot.algebraMap_eq, ← (AdjoinRoot.of f₂).map_one,
          ← map_add, Masullo.ADII.h, ← add_sub_assoc, add_sub_cancel_left]
    · rw [RingHom.comp_apply, hgz, hkX, RingHom.id_apply]

private theorem sec5_counter_prime : Ideal.IsPrime pₕ := by
  simpa only [ker_evalRingHom, C_1, Masullo.ADII.h] using
    (RingHom.ker_isPrime (evalRingHom (1 : ℤ)))

attribute [local instance] sec5_counter_prime

/-- Evaluation at one identifies the quotient with ℤ, so its fraction field is ℚ. -/
private def sec5_counter_residue : Ideal.ResidueField pₕ ≃+* ℚ := by
  let e : (S ⧸ pₕ) ≃+* ℤ := (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let : Algebra (S ⧸ pₕ) ℚ := ((algebraMap ℤ ℚ).comp e.toRingHom).toAlgebra
  let : IsFractionRing (S ⧸ pₕ) ℚ := IsFractionRing.of_ringEquiv_left e fun _ ↦ rfl
  exact (IsLocalization.algEquiv (nonZeroDivisors (S ⧸ pₕ))
    (Ideal.ResidueField pₕ) ℚ).toRingEquiv

private def sec5_counter_fibre :
    (Ideal.ResidueField pₕ ⊗[S] AdjoinRoot f₂) ≃+* AdjoinRoot ((X : Polynomial ℚ) ^ 2) := by
  let K := Ideal.ResidueField pₕ
  let u := Algebra.TensorProduct.rid S K K
  have hh : algebraMap S K h = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.mem_span_singleton_self h)
  refine (AdjoinRoot.tensorAlgEquiv f₂ (Polynomial.map Algebra.TensorProduct.includeRight.toRingHom f₂)
    rfl).toRingEquiv.trans (AdjoinRoot.mapRingEquiv
      (u.toRingEquiv.trans sec5_counter_residue) _ _ ?_)
  apply Associated.of_eq
  rw [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  have hz : (u.toRingEquiv.trans sec5_counter_residue)
      (Algebra.TensorProduct.includeRight (R := S) (A := K) h) = 0 := by
    rw [RingEquiv.trans_apply]
    change sec5_counter_residue (u (1 ⊗ₜ[S] h)) = 0
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one, hh, map_zero]
  change X ^ 2 - C ((u.toRingEquiv.trans sec5_counter_residue)
    (Algebra.TensorProduct.includeRight (R := S) (A := K) h)) = _
  rw [hz, C_0, sub_zero]

local notation "D₂" => AdjoinRoot ((X : Polynomial ℚ) ^ 2)
local notation "z₂" => AdjoinRoot.root ((X : Polynomial ℚ) ^ 2)

private theorem sec5_dual_root_ne : (z₂ : D₂) ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 2) X_ne_zero
    (by simp only [natDegree_X, natDegree_X_pow]; decide)

private theorem sec5_dual_root_sq : (z₂ : D₂) ^ 2 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

private theorem sec5_dual_not_regular : ¬ IsRegularRing D₂ := by
  intro hr
  have : IsReduced D₂ := isReduced_ofLocalizationMaximal D₂ fun p _ ↦ by
    have := IsRegularLocalRing.isDomain (Localization.AtPrime p)
    infer_instance
  exact sec5_dual_root_ne (IsNilpotent.eq_zero ⟨2, sec5_dual_root_sq⟩)

/-- The generator and its quadratic relation lift to a stage, which then retracts onto the
quadratic algebra. The retraction persists on the fibre at (h). -/
private theorem sec5_counter_no_approximation
    {J : Type} [SmallCategory J] [IsFiltered J] (B : J ⥤ CommAlgCat.{0} S)
    (c : Cocone B) (hc : IsColimit c) (e : c.pt ≅ CommAlgCat.of S (AdjoinRoot f₂))
    (hB : ∀ j, Algebra.Smooth S (B.obj j)) : False := by
  let K := Ideal.ResidueField pₕ
  let τ : ∀ j, B.obj j →ₐ[S] AdjoinRoot f₂ := fun j ↦ (c.ι.app j ≫ e.hom).hom
  let F := forget (CommAlgCat.{0} S)
  have hc' := isColimitOfPreserves F hc
  obtain ⟨i, x₀, hx⟩ :=
    Types.jointly_surjective_of_isColimit hc' (e.inv (AdjoinRoot.root f₂))
  let x : B.obj i := x₀
  have hx' : τ i x = AdjoinRoot.root f₂ := by
    change e.hom (c.ι.app i x) = _
    rw [show c.ι.app i x = e.inv (AdjoinRoot.root f₂) from hx]
    exact ConcreteCategory.congr_hom e.inv_hom_id _
  have hr : (c.ι.app i) (x ^ 2) = (c.ι.app i) (algebraMap S (B.obj i) h) := by
    apply (CommAlgCat.algEquivOfIso e).injective
    change τ i (x ^ 2) = τ i (algebraMap S (B.obj i) h)
    rw [map_pow, hx', AlgHom.commutes, sec5_counter_root_sq]
  obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (F := B ⋙ F) hc' (x ^ 2) (algebraMap S (B.obj i) h)).mp hr
  let y := (B.map u).hom x
  have hy : y ^ 2 = algebraMap S (B.obj j) h := by
    change (B.map u).hom (x ^ 2) = (B.map u).hom (algebraMap S (B.obj i) h) at hu
    rwa [map_pow, AlgHom.commutes] at hu
  have hy' : τ j y = AdjoinRoot.root f₂ := by
    have hw := congrArg (fun a : B.obj i ⟶ c.pt ↦ a x) (c.w u)
    exact (congrArg e.hom hw).trans hx'
  let σ : AdjoinRoot f₂ →ₐ[S] B.obj j :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) y (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      exact hy)
  have hs : (τ j).comp σ = AlgHom.id S _ := AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply, hy'])
  let σK := Algebra.TensorProduct.map (AlgHom.id S K) σ
  let τK := Algebra.TensorProduct.map (AlgHom.id S K) (τ j)
  have hK : Function.Injective σK := by
    apply Function.LeftInverse.injective (g := τK)
    intro x
    have h : τK.comp σK = AlgHom.id S _ := by
      rw [← Algebra.TensorProduct.map_comp, hs, AlgHom.comp_id, Algebra.TensorProduct.map_id]
    exact DFunLike.congr_fun h x
  let : Algebra.Smooth S (B.obj j) := hB j
  have hred : IsReduced (K ⊗[S] B.obj j) := Masullo.isReduced_of_smooth_of_isNoetherianRing K _
  let eF := sec5_counter_fibre
  have hz : IsNilpotent (z₂ : D₂) := ⟨2, sec5_dual_root_sq⟩
  have hrK : IsNilpotent (σK (eF.symm z₂)) :=
    hz.map (σK.toRingHom.comp eF.symm.toRingHom)
  apply sec5_dual_root_ne
  apply eF.symm.injective
  apply hK
  rw [map_zero, map_zero]
  exact hrK.eq_zero

end

/-- Paper: Complete Example A.5.10.2, p. 561, display (A.5.10.1), TeX 5557–5564. For `A = S[z]/(z² − h)`, the
displayed ring isomorphism `A ≃ ℤ[z]` (`q ↦ 1 + z²`) holds, `A` is finite free over `S` and regular
as a ring, the ideal `(h)` of `S` is prime with fibre `A ⊗_S κ((h)) ≃ ℚ[z]/(z²)`, `S → A` is not
regular, and `A` admits no smooth approximation: it is not a filtered colimit of smooth
`S`-algebras (base change to `ℚ` would make `ℚ[z]/(z²)` a filtered colimit of reduced rings). -/
theorem noSmoothApproximation :
    let A := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C h : Polynomial S)
    let 𝔭 : Ideal S := Ideal.span {h}
    Nonempty (A ≃+* Polynomial ℤ) ∧
    (∃ _ : 𝔭.IsPrime, Nonempty (TensorProduct S 𝔭.ResidueField A ≃+*
      Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) ∧
    Module.Free S A ∧ Module.Finite S A ∧ IsRegularRing A ∧ ¬ IsRegularMap A ∧
      ¬ ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
        (c : Cocone B), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ CommAlgCat.of S A) ∧
          ∀ j, Algebra.Smooth S (B.obj j) := by
  dsimp only
  let : Ideal.IsPrime pₕ := sec5_counter_prime
  have hm : Polynomial.Monic f₂ := Polynomial.monic_X_pow_sub_C h (n := 2) (by decide)
  refine ⟨⟨sec5_counter_ring_equiv⟩, ⟨sec5_counter_prime, ⟨sec5_counter_fibre⟩⟩,
    hm.free_adjoinRoot, hm.finite_adjoinRoot, IsRegularRing.of_ringEquiv sec5_counter_ring_equiv.symm,
    ?_, ?_⟩
  · intro hA
    let K := Ideal.ResidueField pₕ
    let : IsRegularRing (K ⊗[K] (K ⊗[S] AdjoinRoot f₂)) := hA.2.2 pₕ K
    let e := (Algebra.TensorProduct.lid K (K ⊗[S] AdjoinRoot f₂)).toRingEquiv
    exact sec5_dual_not_regular (IsRegularRing.of_ringEquiv (e.trans sec5_counter_fibre))
  · rintro ⟨J, _, _, B, c, ⟨hc⟩, ⟨e⟩, hB⟩
    exact sec5_counter_no_approximation B c hc e hB

end

end Regularity

/-! ### Definition 5.10.2: the complex of a regular algebra -/

section RegularComplex

/-- Paper: Complete Definition A.5.10.3, p. 561, TeX 5568–5574 ("the coherent diagram of all smooth affines
provided by the site of smooth `S`-schemes at the end of the proof of Proposition 5.6.2"). Models
of `𝒦_{Spec B}` for all smooth `S`-algebras `B`, with strictly functorial chain-level pullbacks
`θ_φ : C_q(Spec B) → C_q(Spec B')` along `S`-algebra maps `φ : B → B'`. -/
structure CqSystem where
  /-- The models `𝒦_{Spec B}`. -/
  M : ∀ (B : CommAlgCat.{0} S), Algebra.Smooth S B →
    GlobalModel (Spec.map (CommRingCat.ofHom (algebraMap S B)))
  /-- The pullbacks on derived global sections. -/
  θ : ∀ {B B' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B) (hB' : Algebra.Smooth S B'),
    (B →ₐ[S] B') → (Cq (M B hB) ⟶ Cq (M B' hB'))
  /-- Pullback along the identity. -/
  map_id : ∀ (B : CommAlgCat.{0} S) (hB : Algebra.Smooth S B), θ hB hB (AlgHom.id S B) = 𝟙 _
  /-- Pullbacks compose. -/
  map_comp : ∀ {B B' B'' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B)
    (hB' : Algebra.Smooth S B') (hB'' : Algebra.Smooth S B'') (φ : B →ₐ[S] B')
    (ψ : B' →ₐ[S] B''), θ hB hB'' (ψ.comp φ) = θ hB hB' φ ≫ θ hB' hB'' ψ

/-- Paper: Complete Definition A.5.10.3, p. 561 ("the index category has objects `S`-maps `B → A` with such a
domain"). An object of the index category: a smooth `S`-algebra `B` with an `S`-map `B → A`. -/
structure SmoothPt (A : Type) [CommRing A] [Algebra S A] where
  /-- The smooth `S`-algebra. -/
  B : CommAlgCat.{0} S
  /-- `B` is smooth (and finitely presented) over `S`. -/
  smooth : Algebra.Smooth S B
  /-- The structure map to `A`. -/
  β : B →ₐ[S] A

/-- Paper: Complete Definition A.5.10.3, p. 561 ("arrows the `S`-maps over `A`"). -/
instance instCategorySmoothPtSec5 (A : Type) [CommRing A] [Algebra S A] :
    Category (SmoothPt A) where
  Hom b b' := {φ : b.B →ₐ[S] b'.B // b'.β.comp φ = b.β}
  id b := ⟨AlgHom.id S b.B, AlgHom.comp_id _⟩
  comp φ ψ := ⟨ψ.1.comp φ.1, by rw [← AlgHom.comp_assoc, ψ.2, φ.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete Definition A.5.10.3, p. 561. The coherent diagram `(B → A) ↦ L(B) = C_q(Spec B)`. -/
@[expose] def cqDiagram (T : CqSystem) (A : Type) [CommRing A] [Algebra S A] :
    SmoothPt A ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj b := Cq (T.M b.B b.smooth)
  map φ := T.θ _ _ φ.1
  map_id b := T.map_id b.B b.smooth
  map_comp φ ψ := T.map_comp _ _ _ φ.1 ψ.1

/-- Paper: Complete Definition A.5.10.3, p. 561, and Definition 5.9.1, p. 77. The pullbacks of a system are
those of an actual sheaf pullback `D` (`Action`, `Sec5u`): for every smooth `B` the model `T.M B` is
`D.M` on `Spec B → Spec S`, and `T.θ φ` is `pb D (Spec φ)` under these identifications. -/
@[expose] def FromAction (D : Action) (T : CqSystem) : Prop :=
  let s := fun B : CommAlgCat.{0} S ↦ Spec.map (CommRingCat.ofHom (algebraMap S B))
  ∃ (sm : ∀ B : CommAlgCat.{0} S, Algebra.Smooth S B → Smooth (s B))
    (e : ∀ (B : CommAlgCat.{0} S) (hB : Algebra.Smooth S B), T.M B hB = D.M (s B) (sm B hB)),
    ∀ {B B' : CommAlgCat.{0} S} (hB : Algebra.Smooth S B) (hB' : Algebra.Smooth S B')
      (φ : B →ₐ[S] B'),
      ∃ ha : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ s B = s B',
        T.θ hB hB' φ ≫ eqToHom (congrArg Cq (e B' hB')) =
          eqToHom (congrArg Cq (e B hB)) ≫
            pb D (Spec.map (CommRingCat.ofHom φ.toRingHom)) ha (sm B' hB') (sm B hB)

/-- Paper: Complete Lemma A.5.10.5, p. 561 ("`L(A) ⊗^L_Ŝ ℤ ≃ Ω^•_{(A/hA)/ℤ}`"), at the level of the diagram of
Definition 5.10.2. The whole diagram `(B → A) ↦ C_q(Spec B)` reduces modulo `h` to the strict de
Rham diagram `(B → A) ↦ Ω^•_{(B/hB)/ℤ}` with the ordinary de Rham pullbacks (`Reduces`). -/
@[expose] def AffineReduction (T : CqSystem) (A : Type) [CommRing A] [Algebra S A] : Prop :=
  let F := fun b : SmoothPt A ↦ CommRingCat.of (b.B ⧸ hIdeal b.B)
  ∃ (G : SmoothPt A ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (e : ∀ b, G.obj b ≅ dr (F b)),
    (∀ {b b' : SmoothPt A} (u : b ⟶ b'),
      G.map u ≫ (e b').hom =
        (e b).hom ≫ drMap (B := F b) (C := F b') (CommRingCat.ofHom (fibreHom u.1))) ∧
    Reduces (cqDiagram T A) G

/-- Paper: Complete Definitions A.5.9.1 and A.5.10.3, pp. 559, 561 ("the coherent diagram of all smooth affines
provided by the site of smooth `S`-schemes at the end of the proof of Proposition 5.6.2"). A system
is admissible: its pullbacks come from an actual sheaf pullback reducing modulo `h` to the ordinary
de Rham pullbacks (`OrdinarySquares`, `FromAction`), and its diagrams over the index categories of
Definition 5.10.2 reduce modulo `h` to the de Rham diagrams (`AffineReduction`). -/
@[expose] def Admissible (T : CqSystem) : Prop :=
  (∃ D : Action, OrdinarySquares D ∧ FromAction D T) ∧
    ∀ (A : Type) [CommRing A] [Algebra S A], AffineReduction T A

/-- Paper: Complete Definition A.5.10.3, p. 561, TeX 5567–5575. The site of smooth `S`-schemes of Proposition
5.6.2 provides an admissible coherent system of the complexes `C_q(Spec B)` (`Admissible`): the
pullbacks of the sheaf pullback, with the chart and fibre identifications of Theorem 5.8.21. -/
theorem exists_cqSystem : ∃ T : CqSystem, Admissible T := by
  sorry

/-- Paper: Complete Definition A.5.10.3, p. 561 ("`LΛ_h(M) = R lim_m (M ⊗^L_Ŝ Ŝ/(hᵐ))` denotes derived
completion"). A map `κ : Y → L` is the derived `h`-completion of `Y`: `L` is derived
`h`-complete and `κ` is a quasi-isomorphism modulo `h`. -/
@[expose] def IsDerivedCompletion {Y L : CochainComplex (ModuleCat.{0} Sh) ℤ} (κ : Y ⟶ L) : Prop :=
  IsHComplete L ∧ QuasiIso (derivedRedMap 1 κ)

/-- Paper: Complete Definition A.5.10.3, p. 561, display (A.5.10.2), TeX 5567–5575.
`L(A) = LΛ_h(hocolim_{(B → A)} L(B))`: `L` is the derived completion of the apex of a homotopy
colimit cocone of the coherent diagram `cqDiagram`. -/
@[expose] def IsRegularComplex (T : CqSystem) (A : Type) [CommRing A] [Algebra S A]
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) : Prop :=
  ∃ (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y) (κ : Y ⟶ L),
    realizesColimit c ∧ IsDerivedCompletion κ

/-- Paper: Complete Definition A.5.10.3, p. 561. For an admissible system and `S → A` regular the complex
`L(A)` exists. -/
theorem exists_regularComplex (T : CqSystem) (_hT : Admissible T) (A : Type) [CommRing A]
    [Algebra S A] (_hA : IsRegularMap A) : ∃ L, IsRegularComplex T A L := by
  sorry

end RegularComplex

/-! ### Lemmas 5.10.3 and 5.10.4: finality and the special fibre -/

section SmoothApproximation

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Lemma A.5.10.4, p. 561. A filtered system of `S`-algebras `B_j` with compatible maps
`τ_j : B_j → A` presents `A` as its colimit: every element of `A` comes from some `B_j`, and an
element of `B_j` dying in `A` dies at a later stage. -/
@[expose] def IsRingColimit {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (τ : ∀ j, B.obj j →ₐ[S] A) : Prop :=
  (∀ {j k} (u : j ⟶ k), (τ k).comp (B.map u).hom = τ j) ∧ (∀ a : A, ∃ j x, τ j x = a) ∧
    ∀ j (x : B.obj j), τ j x = 0 → ∃ (k : J) (u : j ⟶ k), (B.map u).hom x = 0

/-- Paper: Complete Lemma A.5.10.4, p. 561. The identities of the system are identities over `A`. -/
theorem approx_map_id {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (j : J) : (B.map (𝟙 j)).hom = AlgHom.id S (B.obj j) := by
  rw [B.map_id]
  rfl

/-- Paper: Complete Lemma A.5.10.4, p. 561. Composites of the system are composites over `A`. -/
theorem approx_map_comp {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S) {i j k : J}
    (u : i ⟶ j) (v : j ⟶ k) : (B.map (u ≫ v)).hom = (B.map v).hom.comp (B.map u).hom := by
  rw [B.map_comp]
  rfl

/-- Paper: Complete Lemma A.5.10.4, p. 561. The functor `j ↦ (B_j → A)` into the index category of
Definition 5.10.2, for a system of smooth `S`-algebras over `A`. -/
@[expose] def approxFunctor {J : Type} [SmallCategory J] (B : J ⥤ CommAlgCat.{0} S)
    (hB : ∀ j, Algebra.Smooth S (B.obj j)) (τ : ∀ j, B.obj j →ₐ[S] A)
    (hτ : ∀ {j k} (u : j ⟶ k), (τ k).comp (B.map u).hom = τ j) : J ⥤ SmoothPt A where
  obj j := ⟨B.obj j, hB j, τ j⟩
  map u := ⟨(B.map u).hom, hτ u⟩
  map_id j := Subtype.ext (approx_map_id B j)
  map_comp u v := Subtype.ext (approx_map_comp B u v)

end SmoothApproximation

section

/-- Finite presentation gives factorizations and eventual equality of factorizations. -/
private theorem sec5_final_approximation {A : Type} [CommRing A] [Algebra S A]
    {J : Type} [SmallCategory J] [IsFiltered J]
    (B : J ⥤ CommAlgCat.{0} S) (hB : ∀ j, Algebra.Smooth S (B.obj j))
    (τ : ∀ j, B.obj j →ₐ[S] A) (hτ : IsRingColimit B τ) :
    (approxFunctor B hB τ hτ.1).Final := by
  let F := B ⋙ forget₂ (CommAlgCat.{0} S) CommRingCat
  let α : (Functor.const J).obj (CommRingCat.of S) ⟶ F :=
    { app := fun j ↦ CommRingCat.ofHom (algebraMap S (B.obj j))
      naturality := fun i j u ↦ by
        rw [Functor.const_obj_map]
        erw [Category.id_comp]
        apply CommRingCat.hom_ext
        exact RingHom.ext fun x ↦ ((B.map u).hom.commutes x).symm }
  let c : Cocone F :=
    { pt := CommRingCat.of A
      ι :=
        { app := fun j ↦ CommRingCat.ofHom (τ j).toRingHom
          naturality := fun i j u ↦ by
            rw [Functor.const_obj_map]
            erw [Category.comp_id]
            apply CommRingCat.hom_ext
            exact congrArg AlgHom.toRingHom (hτ.1 u) } }
  have hc : IsColimit c := by
    apply isColimitOfReflects (forget CommRingCat)
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      obtain ⟨j, y, hy⟩ := hτ.2.1 x
      exact ⟨j, y, hy.symm⟩
    · intro j x y hxy
      have hzero : τ j (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      obtain ⟨k, u, hu⟩ := hτ.2.2 j (x - y) hzero
      exact ⟨k, u, sub_eq_zero.mp ((map_sub (B.map u).hom x y).symm.trans hu)⟩
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    let f := CommRingCat.ofHom (algebraMap S d.B)
    have hf : f.hom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
      (by let := d.smooth; infer_instance)
    obtain ⟨i, g, hg, hg'⟩ :=
      RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ F α f c hc hf
        (CommRingCat.ofHom d.β.toRingHom) (by
          intro j
          apply CommRingCat.hom_ext
          exact RingHom.ext fun x ↦ (d.β.commutes x).trans ((τ j).commutes x).symm)
    refine ⟨i, ⟨⟨{ __ := g.hom, commutes' := fun x ↦ ?_ }, ?_⟩⟩⟩
    · exact ConcreteCategory.congr_hom hg x
    · exact AlgHom.ext fun x ↦ (ConcreteCategory.congr_hom hg' x).symm
  · intro d j a b
    let f := CommRingCat.ofHom (algebraMap S d.B)
    let g := CommRingCat.ofHom a.val.toRingHom
    let k := CommRingCat.ofHom b.val.toRingHom
    let := d.smooth
    have hf : f.hom.EssFiniteType := (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType S d.B)).essFiniteType
    have hg : f ≫ g = α.app j := CommRingCat.hom_ext (RingHom.ext a.val.commutes)
    have hk : f ≫ k = α.app j := CommRingCat.hom_ext (RingHom.ext b.val.commutes)
    have he : g ≫ c.ι.app j = k ≫ c.ι.app j :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom (a.property.trans b.property.symm))
    obtain ⟨i, u, v, huv⟩ :=
      RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit _ F α f c hc hf g hg k hk he
    refine ⟨IsFiltered.coeq u v, u ≫ IsFiltered.coeqHom u v, Subtype.ext (AlgHom.ext fun x ↦ ?_)⟩
    have h := congrArg (fun m ↦ m ≫ F.map (IsFiltered.coeqHom u v)) huv
    erw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      ← IsFiltered.coeq_condition u v] at h
    exact ConcreteCategory.congr_hom h x
end

section

open Masullo.ADII.Higher.IAlgebra (derivedConst)

/-- Exact colimits preserve objectwise quasi-isomorphisms. -/
private theorem sec5_colim_quasiIso {R : Type} [CommRing R] {J : Type*} [Category* J]
    [HasColimitsOfShape J (ModuleCat.{0} R)] [HasExactColimitsOfShape J (ModuleCat.{0} R)]
    {X Y : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y)
    (hf : ∀ j, QuasiIso (f.app j)) : QuasiIso (colimMap f) := by
  apply (quasiIso_iff _).mpr
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) n
  let : PreservesColimitsOfShape J H :=
    Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ _
  have (j : J) : IsIso ((Functor.whiskerRight f H).app j) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hf j) n)
  have : IsIso (Functor.whiskerRight f H) := NatIso.isIso_of_isIso_app _
  have h : H.map (colimMap f) = (preservesColimitIso H X).hom ≫
      colimMap (Functor.whiskerRight f H) ≫ (preservesColimitIso H Y).inv := by
    apply (isColimitOfPreserves H (colimit.isColimit X)).hom_ext
    intro j
    change H.map (colimit.ι X j) ≫ H.map (colimMap f) = H.map (colimit.ι X j) ≫ _
    rw [← H.map_comp, ι_colimMap, H.map_comp, ι_preservesColimitIso_hom_assoc,
      ι_colimMap_assoc, Functor.whiskerRight_app, ← ι_preservesColimitIso_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change IsIso (H.map (colimMap f))
  rw [h]
  infer_instance

/-- The strict colimit of an exact shape represents coherent cocones after localization. -/
private theorem sec5_realizesColimit_iff {R : Type} [CommRing R] {J : Type*} [Category* J]
    [HasColimitsOfShape J (ModuleCat.{0} R)] [HasExactColimitsOfShape J (ModuleCat.{0} R)]
    {X : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} {Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (c : X ⟶ (Functor.const J).obj Y) :
    realizesColimit c ↔ IsIso ((qis R).Q.map (colimit.desc X (.mk Y c))) := by
  let W := qis R
  let D := diagramEquivalences W J
  let F' := derivedConst W J
  let fac : W.Q ⋙ F' = Functor.const J ⋙ D.Q := Localization.Construction.fac _ _
  let G : (J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ _ := colim
  have hG : D.IsInvertedBy (G ⋙ W.Q) :=
    fun _ _ f hf ↦ W.Q_inverts _ (sec5_colim_quasiIso f hf)
  let G' := Localization.Construction.lift (G ⋙ W.Q) hG
  let sqG : CatCommSq G D.Q W.Q G' := ⟨eqToIso (Localization.Construction.fac _ hG).symm⟩
  let sqF : CatCommSq (Functor.const J) W.Q D.Q F' := ⟨eqToIso fac.symm⟩
  let adj' := (colimConstAdj (J := J) (C := CochainComplex (ModuleCat.{0} R) ℤ)).localization
    D.Q D W.Q W G' F'
  let g := colimit.desc X (.mk Y c)
  let u : G'.obj (D.Q.obj X) ⟶ W.Q.obj Y := sqG.iso.inv.app X ≫ W.Q.map g
  have hcu : (colimConstAdj (J := J)).unit.app X ≫ (Functor.const J).map g = c := by
    apply NatTrans.ext
    funext j
    exact colimit.ι_desc (.mk Y c) j
  have key (T : CochainComplex (ModuleCat.{0} R) ℤ) (f : W.Q.obj Y ⟶ W.Q.obj T) :
      D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f =
        adj'.homEquiv (D.Q.obj X) (W.Q.obj T) (u ≫ f) := by
    have h1 : sqF.iso.hom.app Y = eqToHom (Functor.congr_obj fac Y).symm := eqToHom_app fac.symm Y
    have h2 := sqF.iso.hom.naturality g
    have h3 : sqG.iso.hom.app X ≫ u = W.Q.map g := Iso.hom_inv_id_app_assoc _ _ _
    have h4 : adj'.unit.app (D.Q.obj X) = D.Q.map ((colimConstAdj (J := J)).unit.app X) ≫
        sqF.iso.hom.app (G.obj X) ≫ F'.map (sqG.iso.hom.app X) :=
      Adjunction.localization_unit_app _ _ _ _ _ _ _ _
    rw [Adjunction.homEquiv_unit, h4, ← h1, ← hcu]
    simp only [Category.assoc, Functor.map_comp]
    congr 1
    rw [← Functor.map_comp_assoc, h3]
    exact (reassoc_of% h2) _
  have equiv (T : CochainComplex (ModuleCat.{0} R) ℤ) :
      Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
        D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f) ↔
      Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦ u ≫ f) := by
    rw [funext (key T)]
    exact (adj'.homEquiv _ _).bijective.of_comp_iff' _
  rw [show realizesColimit c ↔ ∀ T : CochainComplex (ModuleCat.{0} R) ℤ,
    Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦ u ≫ f) from forall_congr' equiv]
  constructor
  · intro test
    obtain ⟨s, hs⟩ := (test (G.obj X)).2 (sqG.iso.inv.app X)
    have hu : (W.Q.map g) ≫ s = 𝟙 _ := by
      apply (cancel_epi (sqG.iso.inv.app X)).mp
      change sqG.iso.inv.app X ≫ (W.Q.map g ≫ s) =
        sqG.iso.inv.app X ≫ 𝟙 (W.Q.obj (G.obj X))
      exact (Category.assoc _ _ _).symm.trans (hs.trans (Category.comp_id _).symm)
    have hv : s ≫ W.Q.map g = 𝟙 _ := (test Y).1 (by
      dsimp [u]
      rw [Category.comp_id, Category.assoc, ← Category.assoc (W.Q.map g), hu, Category.id_comp])
    exact ⟨⟨s, hu, hv⟩⟩
  · intro hg T
    have : IsIso u := IsIso.comp_isIso
    exact ⟨fun a b h ↦ (cancel_epi u).mp h, fun v ↦ ⟨inv u ≫ v, IsIso.hom_inv_id_assoc u v⟩⟩
end

section SmoothApproximation

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Lemma A.5.10.4, p. 561, `lem:i46-smooth-finality`, TeX 5576–5583. Let `S → A` be a regular
map of noetherian rings (the standing hypothesis of Definitions 5.10.1–5.10.2) and `T` an admissible
system. If `A = lim→_j B_j` is a filtered smooth approximation by finitely presented `S`-algebras,
the system `(B_j → A)_j` computes the derived colimit of Definition 5.10.2: a strict cocone of the
coherent diagram realizes its homotopy colimit iff its restriction along `j ↦ (B_j → A)` does. -/
theorem smoothFinality (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    {J : Type} [SmallCategory J] [IsFiltered J]
    (B : J ⥤ CommAlgCat.{0} S) (hB : ∀ j, Algebra.Smooth S (B.obj j)) (τ : ∀ j, B.obj j →ₐ[S] A)
    (hτ : IsRingColimit B τ) (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y) :
    realizesColimit c ↔ realizesColimit
      (Functor.whiskerLeft (approxFunctor B hB τ hτ.1) c :
        approxFunctor B hB τ hτ.1 ⋙ cqDiagram T A ⟶ (Functor.const J).obj Y) := by
  let F := approxFunctor B hB τ hτ.1
  have : F.Final := sec5_final_approximation B hB τ hτ
  let : HasColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    Functor.Final.hasColimitsOfShape_of_final F
  have : HasExactColimitsOfShape (SmoothPt A) (ModuleCat.{0} Sh) :=
    hasExactColimitsOfShape_of_final _ F
  rw [sec5_realizesColimit_iff, sec5_realizesColimit_iff]
  let e := Functor.Final.colimitIso F (cqDiagram T A)
  have he : colimit.desc (F ⋙ cqDiagram T A) (.mk Y (Functor.whiskerLeft F c)) =
      e.hom ≫ colimit.desc (cqDiagram T A) (.mk Y c) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc, Functor.Final.ι_colimitIso_hom_assoc, colimit.ι_desc]
    rfl
  rw [he, Functor.map_comp]
  exact (isIso_comp_left_iff _ _).symm

/-- Paper: Complete Lemma A.5.10.5, p. 561, `lem:i46-approx-fibre`, display (A.5.10.3), TeX 5585–5601. For
`S → A` regular and an admissible system, `L(A) ⊗^L_Ŝ ℤ ≃ Ω^•_{(A/hA)/ℤ}` (with the derived reduction represented by the
cofibre of `h` and the de Rham complex regarded over `Ŝ` through `q ↦ 1`). If `A` is smooth (and
finitely presented) over `S`, the construction recovers `C_q(Spec A)`. -/
theorem approxFibre (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (_hL : IsRegularComplex T A L) :
    Nonempty (DerivedCategory.Q.obj (derivedRed 1 L) ≅ DerivedCategory.Q.obj
      ((((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        (KaehlerDifferential.deRhamComplex ℤ (A ⧸ hIdeal A))).extend
          ComplexShape.embeddingUpNat)) ∧
      ∀ hs : Algebra.Smooth S A,
        Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (Cq (T.M (CommAlgCat.of S A) hs))) := by
  sorry

end SmoothApproximation

/-! ### Definition 5.10.5 and Lemma 5.10.6: inherited étale coordinates -/

section InheritedColimit

/-- Paper: Complete Definition A.5.10.6, p. 562, `def:i46-inherited-colimit`, first sentence, TeX 5603–5615. A
smooth `S`-algebra `B` with étale coordinates `t₁, …, t_d` (an affine chart), and a presentation of
`A = lim→_i B_i` by a filtered system of étale `B`-algebras with transition maps over `B`, each `B_i`
carrying the inherited coordinates (Definition 3.5.4). -/
structure InheritedPresentation (A : Type) [CommRing A] [Algebra S A] where
  /-- The base algebra `B` with its étale coordinates. -/
  base : AffineChart
  /-- The filtered index category. -/
  J : Type
  /-- The index category. -/
  [cat : SmallCategory J]
  /-- The index category is filtered. -/
  [filt : IsFiltered J]
  /-- The system `B_i` with its inherited coordinates. -/
  sys : J ⥤ AffineChart
  /-- The étale maps `B → B_i`. -/
  ι : ∀ i, base.ring →ₐ[S] (sys.obj i).ring
  /-- `B → B_i` is étale and the coordinates of `B_i` are inherited from `B`. -/
  inherited : ∀ i, EtaleSite.Inherited base (sys.obj i) (ι i)
  /-- Transition maps are over `B`. -/
  over : ∀ {i k} (u : i ⟶ k), AlgHom.comp (sys.map u) (ι i) = ι k
  /-- The maps `B_i → A`. -/
  τ : ∀ i, (sys.obj i).ring →ₐ[S] A
  /-- `A` is the colimit of the system. -/
  colim : (∀ {i k} (u : i ⟶ k), (τ k).comp (sys.map u) = τ i) ∧ (∀ a : A, ∃ i x, τ i x = a) ∧
    ∀ i (x : (sys.obj i).ring), τ i x = 0 → ∃ (k : J) (u : i ⟶ k),
      (show (sys.obj i).ring →ₐ[S] (sys.obj k).ring from sys.map u) x = 0

attribute [instance] InheritedPresentation.cat InheritedPresentation.filt

variable {A : Type} [CommRing A] [Algebra S A]

/-- Paper: Complete Definition A.5.10.6, p. 562. A strict diagram `Jd` of the completed Aomoto–Jackson
complexes `q-Ω^•_{B_i, t}` in the inherited coordinates, with the inherited restrictions as
transition maps: each transition acts coefficientwise by a completed algebra map extending
`B_i → B_k`, retaining the ordered tuple of exterior indices (as in
`EtaleSite.inherited_restriction`). -/
@[expose] def IsJacksonSystem (P : InheritedPresentation A)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  ∃ e : ∀ i, Jd.obj i ≅ (P.sys.obj i).chart.complex,
    ∀ {i k} (u : i ⟶ k), ∃ (v : (P.sys.obj i).dim = (P.sys.obj k).dim)
      (α : AdicCompletion (hIdeal (P.sys.obj i).ring) (P.sys.obj i).ring →ₐ[S]
        AdicCompletion (hIdeal (P.sys.obj k).ring) (P.sys.obj k).ring),
      (∀ x, α (algebraMap (P.sys.obj i).ring _ x) = algebraMap (P.sys.obj k).ring _
        ((show (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring from P.sys.map u) x)) ∧
      ∀ r x (I : Fin r ↪o Fin (P.sys.obj i).dim),
        ((e i).inv ≫ Jd.map u ≫ (e k).hom).f r x (I.trans (Fin.castOrderIso v).toOrderEmbedding) =
          α (x I)

/-- Paper: Complete Definition A.5.10.6, p. 562, display (A.5.10.4), TeX 5603–5615. `J_m(A) = lim→_i J_m(B_i)`,
with coefficient ring `A/hᵐA` and exterior symbols `dt_j`: for a colimit cocone `c` of the strict
system of Aomoto–Jackson complexes with apex `Jc`, `J_m(A)` is the reduction `Jc/hᵐ`.

Deviation: `lim→_i (J(B_i)/hᵐ)` is computed as `(lim→_i J(B_i))/hᵐ` (cokernels commute with
colimits), with `J_m(B_i) = J(B_i)/hᵐ` the reduction of the completed complex. -/
@[expose] def jacksonColimit (m : ℕ) (Jc : CochainComplex (ModuleCat.{0} S) ℕ) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  cokernel ((h ^ m) • 𝟙 Jc)

/-- Paper: Complete Definition A.5.10.3 and Lemma A.5.10.7, pp. 561, 562, TeX 5567–5575 and 5618–5633. The
diagram of Definition 5.10.2 restricted to an inherited presentation: the complexes
`C_q(Spec B_i)` with the pullbacks `θ` of the system along the transition maps, realized by a strict
diagram `F` termwise identified with them, are equivalent as a diagram (after forgetting to
`S`-modules) to the strict system `Jd` of Aomoto–Jackson complexes (`common`). -/
@[expose] def InheritedDiagram (T : CqSystem) (P : InheritedPresentation A)
    (hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  ∃ (F : P.J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (e : ∀ i, F.obj i ≅ Cq (T.M (P.sys.obj i).ring (hs i))),
    (∀ {i k} (u : i ⟶ k), F.map u ≫ (e k).hom = (e i).hom ≫ T.θ (hs i) (hs k) (P.sys.map u)) ∧
      common (F ⋙ restrictSh) (Jd ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

/-- Paper: Complete Lemma A.5.10.7, p. 562, `lem:i46-inherited-colimit`, proof, TeX 5618–5633 ("the inherited
restrictions are the pullbacks of the coherent diagram"). For an admissible system, `S → A` regular,
a presentation by smooth finitely presented `B_i` with inherited coordinates and a strict system
`Jd` of Aomoto–Jackson complexes with the inherited restrictions, the diagram of the system on the
`B_i` is equivalent to `Jd` (`InheritedDiagram`). -/
theorem inherited_diagram (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (P : InheritedPresentation A) (hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring)
    (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (_hJd : IsJacksonSystem P Jd) :
    InheritedDiagram T P hs Jd := by
  sorry

end InheritedColimit

section

open scoped Pointwise
local notation "Cₕ" R:arg => (AdicCompletion (hIdeal R) R)

/-- Maps of completed algebras are determined at each precision by their values on the ring. -/
private theorem sec5_completed_hom_ext {R R' : Type} [CommRing R] [CommRing R']
    [Algebra S R] [Algebra S R'] {f g : Cₕ R →ₐ[S] Cₕ R'}
    (he : ∀ x : R, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  let p := AdicCompletion.evalₐ (hIdeal R) n
  let q := AdicCompletion.evalₐ (hIdeal R') n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p x)
  have hzero : p (x - algebraMap R _ a) = 0 := by
    rw [map_sub, sub_eq_zero, ← ha]
    exact AdicCompletion.evalₐ_of _ _ _
  have hle : (hIdeal R) ^ n ≤ (hIdeal R) ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hb' : x - algebraMap R _ a ∈ (hIdeal R) ^ n • (⊤ : Submodule R (Cₕ R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (by exact Submodule.fg_span_singleton _),
      LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval _ _ hle]
    exact (congrArg (Ideal.Quotient.factor hle) hzero).trans (map_zero _)
  have hmem : x - algebraMap R _ a ∈ ((hIdeal R) ^ n).map (algebraMap R (Cₕ R)) := by
    change x - algebraMap R _ a ∈
      (((hIdeal R) ^ n).map (algebraMap R (Cₕ R))).restrictScalars R
    rw [← Ideal.smul_top_eq_map]
    exact hb'
  have hR : hIdeal R = Ideal.span {algebraMap S R h} := rfl
  have hpow : hIdeal R ^ n = Ideal.span {algebraMap S R (h ^ n)} := by
    rw [hR, Ideal.span_singleton_pow, map_pow]
  have hmap := congrArg (Ideal.map (algebraMap R (Cₕ R))) hpow
  rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply S R (Cₕ R)] at hmap
  rw [hmap, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hq : q (algebraMap S (Cₕ R') (h ^ n)) = 0 := by
    rw [IsScalarTower.algebraMap_apply S R' (Cₕ R'), AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have heval (k : Cₕ R →ₐ[S] Cₕ R') :
      q (k x) = q (k (algebraMap R _ a)) := by
    have hz : q (k (x - algebraMap R _ a)) = 0 := by
      rw [hb, map_mul, AlgHom.commutes, map_mul, hq, zero_mul]
    rwa [map_sub, map_sub, sub_eq_zero] at hz
  exact (heval f).trans ((congrArg q (he a)).trans (heval g).symm)
end

section

/-- Transitions over the common base are étale and preserve the inherited coordinates. -/
private theorem sec5_inherited_transition {A : Type} [CommRing A] [Algebra S A]
    (P : InheritedPresentation A) {i k : P.J} (u : i ⟶ k) :
    EtaleSite.Inherited (P.sys.obj i) (P.sys.obj k) (P.sys.map u) := by
  let f := (P.ι i).toRingHom
  let g := (show (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring from P.sys.map u).toRingHom
  have hgf : g.comp f = (P.ι k).toRingHom := congrArg AlgHom.toRingHom (P.over u)
  have hf : f.Etale := (P.inherited i).1
  have hft : f.FiniteType := by
    let : Algebra P.base.ring (P.sys.obj i).ring := f.toAlgebra
    have : Algebra.Etale P.base.ring (P.sys.obj i).ring := hf
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨RingHom.Etale.of_comp (RingHom.Etale.formallyUnramified f hf) hft
    (hgf.symm ▸ (P.inherited k).1), ?_⟩
  obtain ⟨vi, hi⟩ := (P.inherited i).2
  obtain ⟨vk, hk⟩ := (P.inherited k).2
  refine ⟨vi.symm.trans vk, fun j ↦ ?_⟩
  have hj := hi (Fin.cast vi.symm j)
  rw [show Fin.cast vi (Fin.cast vi.symm j) = j from Fin.ext rfl] at hj
  rw [← hj, ← AlgHom.comp_apply, P.over u, hk]
  congr 2

private theorem sec5_cast_indices {r a b c : ℕ} (e : a = b) (f : b = c) (g : a = c)
    (I : Fin r ↪o Fin a) :
    (I.trans (Fin.castOrderIso e).toOrderEmbedding).trans (Fin.castOrderIso f).toOrderEmbedding =
      I.trans (Fin.castOrderIso g).toOrderEmbedding := by
  subst b
  subst c
  exact DFunLike.ext _ _ fun _ ↦ rfl
end

section InheritedColimit

variable {A : Type} [CommRing A] [Algebra S A]

local notation "Cₕ" R:arg => (AdicCompletion (hIdeal R) R)

/-- Paper: Complete Definition A.5.10.6, p. 562, display (A.5.10.4), with Lemma 5.10.6, display (A.5.10.5). For `S → A`
regular and a presentation by smooth finitely presented `B_i` with inherited coordinates, a strict
system of Aomoto–Jackson complexes with the inherited restrictions exists, and it has a colimit. -/
theorem jacksonSystem_exists (_hA : IsRegularMap A) (P : InheritedPresentation A)
    (_hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring) :
    ∃ (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (c : Cocone Jd),
      IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) := by
  classical
  have hr (i k : P.J) (u : i ⟶ k) :
      ∃ (v : (P.sys.obj i).dim = (P.sys.obj k).dim)
        (ρ : (P.sys.obj i).chart.complex ⟶ (P.sys.obj k).chart.complex)
        (α : Cₕ (P.sys.obj i).ring →ₐ[S] Cₕ (P.sys.obj k).ring),
        (∀ x, α (algebraMap (P.sys.obj i).ring _ x) =
          algebraMap (P.sys.obj k).ring _ ((show _ →ₐ[S] _ from P.sys.map u) x)) ∧
        ∀ r x (I : Fin r ↪o Fin (P.sys.obj i).dim),
          (ρ.f r x) (I.trans (Fin.castOrderIso v).toOrderEmbedding) = α (x I) := by
    obtain ⟨hu, v, hv⟩ := sec5_inherited_transition P u
    obtain ⟨ρ, α, hα, hρ, _⟩ := EtaleSite.inherited_restriction (P.sys.map u) v hu hv
    exact ⟨v, ρ, α, hα, hρ⟩
  choose v ρ α hα hρ using hr
  have hid (i : P.J) : α i i (𝟙 i) = AlgHom.id S _ := by
    apply sec5_completed_hom_ext
    intro x
    rw [hα, AlgHom.id_apply]
    have hi := P.sys.map_id i
    change (P.sys.map (𝟙 i) : (P.sys.obj i).ring →ₐ[S] (P.sys.obj i).ring) = AlgHom.id S _ at hi
    rw [hi, AlgHom.id_apply]
  have hcomp {i j k : P.J} (u : i ⟶ j) (w : j ⟶ k) :
      α i k (u ≫ w) = (α j k w).comp (α i j u) := by
    apply sec5_completed_hom_ext
    intro x
    rw [hα, AlgHom.comp_apply, hα, hα]
    exact congrArg (fun f : (P.sys.obj i).ring →ₐ[S] (P.sys.obj k).ring ↦ algebraMap _ _ (f x))
      (P.sys.map_comp u w)
  let Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
    { obj := fun i ↦ (P.sys.obj i).chart.complex
      map := fun {i k} u ↦ ρ i k u
      map_id := fun i ↦ by
        ext r x : 3
        funext I
        have h := hρ i i (𝟙 i) r x I
        rw [show v i i (𝟙 i) = rfl from Subsingleton.elim _ _] at h
        have hI : I.trans (Fin.castOrderIso (rfl : (P.sys.obj i).dim = _)).toOrderEmbedding = I :=
          DFunLike.ext _ _ fun _ ↦ rfl
        simpa only [hI, hid, AlgHom.id_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
          LinearMap.id_apply] using h
      map_comp := fun {i j k} u w ↦ by
        ext r x : 3
        funext K
        let I := K.trans (Fin.castOrderIso (v i k (u ≫ w)).symm).toOrderEmbedding
        have hI : I.trans (Fin.castOrderIso (v i k (u ≫ w))).toOrderEmbedding = K :=
          DFunLike.ext _ _ fun a ↦ Fin.ext rfl
        rw [← hI, hρ, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, hcomp]
        rw [← sec5_cast_indices (v i j u) (v j k w) (v i k (u ≫ w)) I,
          hρ, hρ, AlgHom.comp_apply] }
  refine ⟨Jd, colimit.cocone Jd, ?_, ⟨colimit.isColimit Jd⟩⟩
  refine ⟨fun _ ↦ Iso.refl _, fun {i k} u ↦ ⟨v i k u, α i k u, hα i k u, ?_⟩⟩
  intro r x I
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id]
  erw [Category.id_comp]
  exact hρ i k u r x I

/-- Paper: Complete Lemma A.5.10.7, p. 562, display (A.5.10.5) ("`L(A) ≃ R lim_m J_m(A)`"). `L` is derived
`h`-complete and the tower of its derived reductions `m ↦ L/hᵐ` (as `S`-modules, with the actual
transition maps `Derived.step`) is isomorphic, in the localization of `ℕᵒᵖ`-towers at objectwise
quasi-isomorphisms, to the tower of compatible quotients `J_m(A) = Jc/hᵐ` of the colimit `Jc` (the
cokernels `π_n` of `hⁿ⁺¹` on `Jc`, with the natural quotient maps as transitions, forced by the cone
condition on `π`). -/
@[expose] def JacksonLimit (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (Jc : CochainComplex (ModuleCat.{0} S) ℕ) : Prop :=
  let T := restrictSh.obj L
  let Q := (diagramEquivalences (qis S) ℕᵒᵖ).Q
  let R := Functor.ofOpSequence (X := Derived.stage T) (Derived.step T)
  IsHComplete L ∧
    ∃ (D : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (π : (Functor.const ℕᵒᵖ).obj Jc ⟶ D),
      (∀ n : ℕ, ∃ w : ((h ^ (n + 1)) • 𝟙 Jc) ≫ π.app (op n) = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (π.app (op n)) w))) ∧
      Nonempty (Q.obj R ≅ Q.obj (D ⋙ ComplexShape.embeddingUpNat.extendFunctor _))

/-- Paper: Complete Lemma A.5.10.7, p. 562, `lem:i46-inherited-colimit`, display (A.5.10.5), TeX 5618–5633. Let
`S → A` be regular with a presentation as in Definition 5.10.5 by smooth finitely presented `B_i`,
`T` an admissible system and `L(A)` as in Definition 5.10.2. Then `L(A) ≃ R lim_m J_m(A)`
(`JacksonLimit`: `L(A)` is derived `h`-complete and its tower of derived reductions is the tower of
quotients `J_m(A)` with its natural transitions). Moreover the scalings are characterized by their
values on the `t_j` and reduction to the identity modulo `h`: for every `m ≥ 1` and `j` there is a
unique `S`-algebra endomorphism `γ` of `A/hᵐA` with `γ(t_j) = q t_j`, `γ(t_k) = t_k` for `k ≠ j`,
and `γ ≡ id` modulo `h`. -/
theorem inheritedCalculation (T : CqSystem) (_hA : IsRegularMap A) (_hT : Admissible T)
    (P : InheritedPresentation A)
    (_hs : ∀ i, Algebra.Smooth S (P.sys.obj i).ring) (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (_hL : IsRegularComplex T A L) (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
    (_hJd : IsJacksonSystem P Jd) (Jc : CochainComplex (ModuleCat.{0} S) ℕ)
    (c : Jd ⟶ (Functor.const P.J).obj Jc) (_hc : Nonempty (IsColimit (Cocone.mk Jc c))) :
    JacksonLimit L Jc ∧
      ∀ (m : ℕ+) (j : Fin P.base.dim),
        let t := fun (i : P.J) (k : Fin P.base.dim) ↦ Ideal.Quotient.mk (hIdeal A ^ (m : ℕ))
          (P.τ i (P.ι i (P.base.chart.map (MvPolynomial.X k))))
        ∃! γ : (A ⧸ hIdeal A ^ (m : ℕ)) →ₐ[S] (A ⧸ hIdeal A ^ (m : ℕ)),
          (∀ i k, γ (t i k) = if k = j then algebraMap S _ Polynomial.X * t i k else t i k) ∧
            ∀ a, γ a - a ∈ (hIdeal A).map (Ideal.Quotient.mk (hIdeal A ^ (m : ℕ))) := by
  sorry

end InheritedColimit

/-! ### Joint non-vacuity -/

section

open scoped TensorProduct

local notation "A₁" => MvPolynomial (Fin 1) S
local notation "ℒ" => (AffineChart.mk (CommAlgCat.of S A₁) 1 (Graph.identityChart 1))

private theorem sec5_line_regular : IsRegularMap A₁ := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro p hp K hK hA hfin
  let : Algebra S K := ((algebraMap p.ResidueField K).comp (algebraMap S p.ResidueField)).toAlgebra
  let : IsScalarTower S p.ResidueField K := .of_algebraMap_eq' rfl
  let e := (Algebra.TensorProduct.cancelBaseChange S p.ResidueField K K A₁).trans
    (MvPolynomial.algebraTensorAlgEquiv S K (σ := Fin 1))
  exact IsRegularRing.of_ringEquiv e.symm.toRingEquiv

private theorem sec5_line_cq_nonzero (T : CqSystem) (hs : Algebra.Smooth S A₁) :
    ¬ IsZero (DerivedCategory.Q.obj (Cq (T.M (CommAlgCat.of S A₁) hs))) := by
  let B := CommAlgCat.of S A₁
  let X := Spec (CommRingCat.of A₁)
  let f := Spec.map (CommRingCat.ofHom (algebraMap S A₁))
  let c : EtaleChartOver f :=
    { R := B, dim := 1, chart := Graph.identityChart 1, map := 𝟙 X,
      etale := inferInstance, over := Category.id_comp f }
  have hc : IsIso c.fibreTo := c.isPullback_fibreTo.isIso_snd_of_isIso
  let v := @asIso _ _ _ _ c.fibreTo hc
  let u : c.fibreObj ≅ topEtale (EtaleSite.thickening f 0) :=
    MorphismProperty.Over.isoMk v (Category.comp_id _)
  let M := T.M B hs
  let e := (DerivedCategory.Q.mapIso ((secFunctor Sh M.I).mapIso u.op)).trans
    (M.chartIso c)
  obtain ⟨_, _, _, _, hn, _⟩ := EtaleSite.affine_line_witness
  exact fun hzero ↦ hn (hzero.of_iso e.symm)

private theorem sec5_line_jackson_zero_degree :
    ¬ IsZero ((jacksonColimit 1 (AffineChart.chart ℒ).complex).X 0) := by
  let I : Fin 0 ↪o Fin 1 := Fin.castLEOrderEmb (Nat.zero_le 1)
  let q := AdicCompletion.evalOneₐ (hIdeal A₁)
  let C := (AffineChart.chart ℒ).complex
  let φ : C.X 0 ⟶ ModuleCat.of S (A₁ ⧸ hIdeal A₁) :=
    ModuleCat.ofHom (((q.restrictScalars S).toLinearMap).comp (LinearMap.proj I))
  let ev : A₁ →+* ℤ := (Polynomial.evalRingHom 1).comp (MvPolynomial.eval fun _ ↦ 0)
  have he : hIdeal A₁ ≤ RingHom.ker ev := by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      Masullo.ADII.h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self]
  have : Nontrivial (A₁ ⧸ hIdeal A₁) :=
    (Ideal.Quotient.lift _ ev (fun _ hx ↦ he hx)).domain_nontrivial
  have hφ : φ ≠ 0 := by
    intro e
    have h1 := congrArg (fun g : C.X 0 ⟶ ModuleCat.of S (A₁ ⧸ hIdeal A₁) ↦
      g (fun _ ↦ (1 : AdicCompletion (hIdeal A₁) A₁))) e
    change q 1 = 0 at h1
    exact one_ne_zero ((map_one q).symm.trans h1)
  have hw : (((h ^ 1) • 𝟙 C).f 0) ≫ φ = 0 := by
    apply ModuleCat.hom_ext
    ext1 x
    have h0 : algebraMap S (A₁ ⧸ hIdeal A₁) h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    change (q.restrictScalars S) ((h ^ 1) • x I) = 0
    rw [pow_one, map_smul, Algebra.smul_def, h0, zero_mul]
  intro hz
  let E := HomologicalComplex.eval (ModuleCat.{0} S) (.up ℕ) 0
  let e := PreservesCokernel.iso E ((h ^ 1) • 𝟙 C)
  have hz' : IsZero (cokernel (((h ^ 1) • 𝟙 C).f 0)) := hz.of_iso e.symm
  have hz'' := hz'.eq_of_src (cokernel.desc (((h ^ 1) • 𝟙 C).f 0) φ hw) 0
  exact hφ (by rw [← cokernel.π_desc _ _ hw, hz'', comp_zero])

private def sec5_line_presentation : InheritedPresentation A₁ where
  base := ℒ
  J := Discrete PUnit
  sys := (Functor.const _).obj ℒ
  ι := fun _ ↦ AlgHom.id S _
  inherited := fun _ ↦ ⟨RingHom.Etale.of_bijective Function.bijective_id, rfl, fun _ ↦ rfl⟩
  over := fun _ ↦ AlgHom.comp_id _
  τ := fun _ ↦ AlgHom.id S _
  colim := ⟨fun _ ↦ AlgHom.comp_id _, fun a ↦ ⟨⟨PUnit.unit⟩, a, rfl⟩,
    fun i _ hx ↦ ⟨i, 𝟙 i, hx⟩⟩

private theorem sec5_line_jackson_witness :
    let P := sec5_line_presentation
    ∃ (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ) (c : Cocone Jd),
      IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) ∧ ¬ IsZero ((jacksonColimit 1 c.pt).X 0) := by
  intro P
  let C := (AffineChart.chart ℒ).complex
  let Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ := (Functor.const _).obj C
  refine ⟨Jd, Cocone.mk C (𝟙 Jd), ?_, ?_, sec5_line_jackson_zero_degree⟩
  · refine ⟨fun _ ↦ Iso.refl C, fun {i k} u ↦ ⟨rfl, AlgHom.id S _, fun _ ↦ rfl, ?_⟩⟩
    intro r x I
    have hI : I.trans (Fin.castOrderIso (rfl : (1 : ℕ) = 1)).toOrderEmbedding = I :=
      DFunLike.ext _ _ fun _ ↦ rfl
    change (((𝟙 C ≫ 𝟙 C ≫ 𝟙 C).f r) x) _ = x I
    simp only [Category.id_comp, HomologicalComplex.id_f]
    change x (I.trans (Fin.castOrderIso (rfl : (1 : ℕ) = 1)).toOrderEmbedding) = x I
    exact congrArg (fun j ↦ x j) hI
  · have hu (j : P.J) : j = ⟨PUnit.unit⟩ := by
      rcases j with ⟨⟨⟩⟩
      rfl
    refine ⟨{ desc := fun s ↦ s.ι.app ⟨PUnit.unit⟩, fac := ?_, uniq := ?_ }⟩
    · intro s i
      rw [hu i]
      exact Category.id_comp _
    · intro s f hf
      exact (Category.id_comp f).symm.trans (hf ⟨PUnit.unit⟩)

end

section Witness

/-- Paper: Complete §A.5.10 (joint non-vacuity for Definitions 5.10.1–5.10.5 and Lemmas
5.10.3–5.10.6). For `A = S[x]` there is an admissible system `T`, and
* a filtered smooth approximation of `A` with a cocone realizing the homotopy colimit of the diagram
  of Definition 5.10.2 with nonzero apex (the hypotheses of `smoothFinality`, jointly);
* a presentation by smooth `B_i` with inherited coordinates in dimension one (e.g. the singleton
  identity diagram on `S[x]` with `t = x`, where `γ(x) = (1 + h) x ≠ x` modulo `h²`), a strict
  Aomoto–Jackson system with a colimit whose first quotient `J₁(A)` is nonzero in degree zero, and
  a nonzero complex `L(A)` (the hypotheses of `inheritedCalculation`, jointly). -/
theorem regularComplex_joint :
    let A := MvPolynomial (Fin 1) S
    ∃ T : CqSystem, Admissible T ∧
      (∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (B : J ⥤ CommAlgCat.{0} S)
        (τ : ∀ j, B.obj j →ₐ[S] A) (Y : CochainComplex (ModuleCat.{0} Sh) ℤ)
        (c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y),
        IsRegularMap A ∧ (∀ j, Algebra.Smooth S (B.obj j)) ∧ IsRingColimit B τ ∧
          realizesColimit c ∧ ¬ IsZero (DerivedCategory.Q.obj Y)) ∧
      ∃ (P : InheritedPresentation A) (Jd : P.J ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
        (c : Cocone Jd) (L : CochainComplex (ModuleCat.{0} Sh) ℤ),
        IsRegularMap A ∧ (∀ i, Algebra.Smooth S (P.sys.obj i).ring) ∧
        IsRegularComplex T A L ∧ IsJacksonSystem P Jd ∧ Nonempty (IsColimit c) ∧
        P.base.dim = 1 ∧ ¬ IsZero ((jacksonColimit 1 c.pt).X 0) ∧
        ¬ IsZero (DerivedCategory.Q.obj L) := by
  intro A
  obtain ⟨T, hT⟩ := exists_cqSystem
  let J := Discrete PUnit
  let B : J ⥤ CommAlgCat.{0} S := (Functor.const J).obj (CommAlgCat.of S A)
  let τ : ∀ j, B.obj j →ₐ[S] A := fun _ ↦ AlgHom.id S _
  have hs : Algebra.Smooth S A := inferInstance
  have hB (j : J) : Algebra.Smooth S (B.obj j) := hs
  have hA : IsRegularMap A := sec5_line_regular
  have hτ : IsRingColimit B τ :=
    ⟨fun _ ↦ AlgHom.comp_id _, fun a ↦ ⟨⟨PUnit.unit⟩, a, rfl⟩, fun i x hx ↦ ⟨i, 𝟙 i, hx⟩⟩
  let Y := Cq (T.M (CommAlgCat.of S A) hs)
  let c : cqDiagram T A ⟶ (Functor.const (SmoothPt A)).obj Y :=
    { app := fun d ↦ T.θ (B' := CommAlgCat.of S A) d.smooth hs d.β
      naturality := fun d d' u ↦ by
        rw [Functor.const_obj_map]
        erw [Category.comp_id]
        change T.θ d.smooth d'.smooth u.1 ≫ T.θ (B' := CommAlgCat.of S A) d'.smooth hs d'.β =
          T.θ (B' := CommAlgCat.of S A) d.smooth hs d.β
        rw [← T.map_comp, u.2] }
  have hY : ¬ IsZero (DerivedCategory.Q.obj Y) := sec5_line_cq_nonzero T hs
  have hcolim : realizesColimit c := by
    apply (smoothFinality T hA hT B hB τ hτ Y c).mpr
    rw [sec5_realizesColimit_iff]
    let F := approxFunctor B hB τ hτ.1 ⋙ cqDiagram T A
    let cv : Cocone F := Cocone.mk Y (Functor.whiskerLeft (approxFunctor B hB τ hτ.1) c)
    let j : J := ⟨PUnit.unit⟩
    have hcv : cv.ι.app j = 𝟙 Y := T.map_id _ hs
    have hc : IsColimit cv :=
      { desc := fun s ↦ s.ι.app j
        fac := fun s i ↦ by
          rw [show i = j from Subsingleton.elim _ _, hcv]
          exact Category.id_comp _
        uniq := fun s m e ↦ by
          have he := e j
          rw [hcv] at he
          exact (Category.id_comp _).symm.trans he }
    let e := (colimit.isColimit F).coconePointUniqueUpToIso hc
    exact inferInstanceAs (IsIso ((qis Sh).Q.map e.hom))
  have hcomplete : IsHComplete Y := (T.M (CommAlgCat.of S A) hs).global.2.1 _
  have hid : derivedRedMap 1 (𝟙 Y) = 𝟙 (derivedRed 1 Y) :=
    CochainComplex.mappingCone.map_id _
  have hL : IsRegularComplex T A Y :=
    ⟨Y, c, 𝟙 Y, hcolim, hcomplete, by rw [hid]; infer_instance⟩
  obtain ⟨Jd, d, hJd, hd, hn⟩ := sec5_line_jackson_witness
  exact ⟨T, hT, ⟨J, inferInstance, inferInstance, B, τ, Y, c, hA, hB, hτ, hcolim, hY⟩,
    sec5_line_presentation, Jd, d, Y, hA, fun _ ↦ hs, hL, hJd, hd, rfl, hn, hY⟩

end Witness

end Masullo.ADI.Globalization
