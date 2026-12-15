module

public import Masullo.AppendixA.PeriodComparison.TestPrisms
import Masullo.AppendixA.PeriodComparison.PrismNerve_Imports

/-! Complete, Appendix A.

ADI v1, §7.6.2 "The geometric base change in this case" (second part), p. 102 (TeX lines
7666–7717): Lemma 7.6.6 (`lem:i7-prism-lifts`), characterizing the cosimplicial prism nerve `E_B^•`
with the canonical mark induced by `R` and separating the arbitrary transversal oriented prism
helper from the two Definition 7.6.4 specializations `(D_p, (d))` and `(A_inf, (ξ̃))`.

Conventions are in the header of `Sec7h2`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem)
open Masullo.ADIV.PrimeComparison (RelativeMark)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)

/-! ### Lemma 7.6.6: the cosimplicial prism nerve `E_B^•` representing lifts of parameters -/

section PrismLifts

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`. A cosimplicial commutative `B`-algebra `E`
is the prism nerve `E_B^•` attached to étale coordinates `F : ZFrame r R` over `(B, (t))` when:
1. each `E.obj a` is isomorphic to `E_B^{a.len}` equipped with a bounded prism structure
   `M a : RelativeMark p (baseModRingAlg p B t R) (prismNerveAlg p B t R r a.len)` whose mark on
   `R` is the canonical map `prismNerveRingMap` modulo `t` ("with the point induced by `R`"),
   satisfying `δ(x_{i,k}) = x_{i,k+1}`, `δ(u_{i,j,l}) = u_{i,j,l+1}`, lift residue compatibility,
   and flatness at every `(pᵃ, tᵇ)`-precision;
2. every cosimplicial structure map `E.map θ` is a `δ`-map compatible with `mark` sending the
   `j`-th lift to the `θ(j)`-th lift;
3. for every test prism `(Q, Z)` over `R(B/t)`, `E_B^n` represents `(n + 1)`-tuples of lifts of
   `(x₁, …, x_r)` in `Q` (in particular `E_B^0` represents single lifts and `E_B^n` represents its
   `(n + 1)`-fold product). -/
@[expose] def IsPrismNerve (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} B)) : Prop :=
  ∃ (e : ∀ a : SimplexCategory, E.obj a ≅ prismNerveAlg p B t R r a.len)
    (M : ∀ a : SimplexCategory,
      RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
        (prismNerveAlg p B t R r a.len)),
    (∀ (a : SimplexCategory) (z : R),
      (M a).mark (baseModRingOfR p B t R z) =
        Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
          (prismNerveRingMap p B t R r a.len z)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (k : ℕ),
      prismVarX p B t R a.len F i (k + 1) = (M a).delta.delta (prismVarX p B t R a.len F i k)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (j : Fin a.len) (l : ℕ),
      prismVarU p B t R a.len i j (l + 1) =
        (M a).delta.delta (prismVarU p B t R a.len i j l)) ∧
    (∀ (a : SimplexCategory) (i : Fin r) (j : Fin (a.len + 1)),
      Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
          (prismLift p B t R a.len F i j) =
        (M a).mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) ∧
    (∀ (n a b : ℕ),
      let IB : Ideal B := Ideal.span {((p.val : ℕ) : B) ^ a, t ^ b}
      let IE : Ideal (prismNerveRing p B t R r n) := IB.map (prismNerveBaseMap p B t R r n)
      let _ : Algebra (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE) :=
        (Ideal.quotientMap IE (prismNerveBaseMap p B t R r n) Ideal.le_comap_map).toAlgebra
      Module.Flat (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE)) ∧
    (∀ {a b : SimplexCategory} (θ : a ⟶ b),
      let φ := (e a).inv ≫ E.map θ ≫ (e b).hom
      (∀ x, φ.hom ((M a).delta.delta x) = (M b).delta.delta (φ.hom x)) ∧
      (∀ (i : Fin r) (j : Fin (a.len + 1)),
        φ.hom (prismLift p B t R a.len F i j) =
          prismLift p B t R b.len F i (θ.toOrderHom j)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M b).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r b.len)))
              (φ.hom y))) ∧
    (∀ (a : SimplexCategory) (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin (a.len + 1) → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r a.len ⟶ Q,
        (∀ x, g.hom ((M a).delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R a.len F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
          (M a).mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)))

section

private theorem sec7h2b_isPrismNerve_unique (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (E₁ E₂ : CosimplicialObject (CommAlgCat.{0} B))
    (h₁ : IsPrismNerve p t F E₁) (h₂ : IsPrismNerve p t F E₂) :
    Nonempty (E₁ ≅ E₂) := by
  rcases h₁ with ⟨e₁, M₁, -, -, -, hlift₁, -, hmap₁, huniv₁⟩
  rcases h₂ with ⟨e₂, M₂, -, -, -, hlift₂, -, hmap₂, huniv₂⟩
  let g : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r a.len :=
    fun a ↦ (huniv₁ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).exists.choose
  have hg : ∀ a : SimplexCategory,
      (∀ x, (g a).hom ((M₁ a).delta.delta x) = (M₂ a).delta.delta ((g a).hom x)) ∧
      (∀ i j, (g a).hom (prismLift p B t R a.len F i j) = prismLift p B t R a.len F i j) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M₁ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M₂ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
              ((g a).hom y)) :=
    fun a ↦ (huniv₁ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).exists.choose_spec
  let h : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r a.len :=
    fun a ↦ (huniv₂ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).exists.choose
  have hh : ∀ a : SimplexCategory,
      (∀ x, (h a).hom ((M₂ a).delta.delta x) = (M₁ a).delta.delta ((h a).hom x)) ∧
      (∀ i j, (h a).hom (prismLift p B t R a.len F i j) = prismLift p B t R a.len F i j) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M₂ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M₁ a).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len)))
              ((h a).hom y)) :=
    fun a ↦ (huniv₂ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).exists.choose_spec
  have hgh : ∀ a : SimplexCategory, g a ≫ h a = 𝟙 (prismNerveAlg p B t R r a.len) := fun a ↦ by
    refine (huniv₁ a (prismNerveAlg p B t R r a.len) (M₁ a)
      (prismLift p B t R a.len F) (hlift₁ a)).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (h a).hom ((hg a).1 x)).trans ((hh a).1 ((g a).hom x))
      · exact (congrArg (h a).hom ((hg a).2.1 i j)).trans ((hh a).2.1 i j)
      · exact (hh a).2.2 x ((g a).hom y) ((hg a).2.2 x y hy)
    · exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
  have hhg : ∀ a : SimplexCategory, h a ≫ g a = 𝟙 (prismNerveAlg p B t R r a.len) := fun a ↦ by
    refine (huniv₂ a (prismNerveAlg p B t R r a.len) (M₂ a)
      (prismLift p B t R a.len F) (hlift₂ a)).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (g a).hom ((hh a).1 x)).trans ((hg a).1 ((h a).hom x))
      · exact (congrArg (g a).hom ((hh a).2.1 i j)).trans ((hg a).2.1 i j)
      · exact (hg a).2.2 x ((h a).hom y) ((hh a).2.2 x y hy)
    · exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
  let isoA : ∀ a : SimplexCategory, prismNerveAlg p B t R r a.len ≅ prismNerveAlg p B t R r a.len :=
    fun a ↦ ⟨g a, h a, hgh a, hhg a⟩
  refine ⟨NatIso.ofComponents (fun a ↦ e₁ a ≪≫ isoA a ≪≫ (e₂ a).symm) ?_⟩
  intro a b θ
  have hnat : ((e₁ a).inv ≫ E₁.map θ ≫ (e₁ b).hom) ≫ g b =
      g a ≫ ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom) := by
    refine (huniv₁ a (prismNerveAlg p B t R r b.len) (M₂ b)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift₂ b i (θ.toOrderHom j))).unique ?_ ?_
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg (g b).hom ((hmap₁ θ).1 x)).trans ((hg b).1 _)
      · exact (congrArg (g b).hom ((hmap₁ θ).2.1 i j)).trans ((hg b).2.1 i (θ.toOrderHom j))
      · exact (hg b).2.2 x _ ((hmap₁ θ).2.2 x y hy)
    · refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
      · exact (congrArg ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom).hom ((hg a).1 x)).trans ((hmap₂ θ).1 _)
      · exact (congrArg ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom).hom ((hg a).2.1 i j)).trans
          ((hmap₂ θ).2.1 i j)
      · exact (hmap₂ θ).2.2 x _ ((hg a).2.2 x y hy)
  calc
    E₁.map θ ≫ (e₁ b ≪≫ isoA b ≪≫ (e₂ b).symm).hom
        = (e₁ a).hom ≫ (((e₁ a).inv ≫ E₁.map θ ≫ (e₁ b).hom) ≫ g b) ≫ (e₂ b).inv := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, isoA]
    _ = (e₁ a).hom ≫ (g a ≫ ((e₂ a).inv ≫ E₂.map θ ≫ (e₂ b).hom)) ≫ (e₂ b).inv := by
          rw [hnat]
    _ = (e₁ a ≪≫ isoA a ≪≫ (e₂ a).symm).hom ≫ E₂.map θ := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
            isoA]

private theorem sec7h2b_exists_prismNerve_of_degreewise (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (M : ∀ n : ℕ, RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
      (prismNerveAlg p B t R r n))
    (hmark : ∀ (n : ℕ) (z : R),
      (M n).mark (baseModRingOfR p B t R z) =
        Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n)))
          (prismNerveRingMap p B t R r n z))
    (hX : ∀ (n : ℕ) (i : Fin r) (k : ℕ),
      prismVarX p B t R n F i (k + 1) = (M n).delta.delta (prismVarX p B t R n F i k))
    (hU : ∀ (n : ℕ) (i : Fin r) (j : Fin n) (l : ℕ),
      prismVarU p B t R n i j (l + 1) = (M n).delta.delta (prismVarU p B t R n i j l))
    (hlift : ∀ (n : ℕ) (i : Fin r) (j : Fin (n + 1)),
      Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n)))
          (prismLift p B t R n F i j) =
        (M n).mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))
    (hflat : ∀ (n a b : ℕ),
      let IB : Ideal B := Ideal.span {((p.val : ℕ) : B) ^ a, t ^ b}
      let IE : Ideal (prismNerveRing p B t R r n) := IB.map (prismNerveBaseMap p B t R r n)
      let _ : Algebra (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE) :=
        (Ideal.quotientMap IE (prismNerveBaseMap p B t R r n) Ideal.le_comap_map).toAlgebra
      Module.Flat (B ⧸ IB) (prismNerveRing p B t R r n ⧸ IE))
    (huniv : ∀ (n : ℕ) (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin (n + 1) → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r n ⟶ Q,
        (∀ x, g.hom ((M n).delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R n F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r n),
          (M n).mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r n))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y))) :
    ∃ E : CosimplicialObject (CommAlgCat.{0} B), IsPrismNerve p t F E := by
  let mapFn : ∀ {a b : SimplexCategory}, (a ⟶ b) →
      (prismNerveAlg p B t R r a.len ⟶ prismNerveAlg p B t R r b.len) :=
    fun {a b} θ ↦ (huniv a.len (prismNerveAlg p B t R r b.len) (M b.len)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift b.len i (θ.toOrderHom j))).exists.choose
  have hmapFn : ∀ {a b : SimplexCategory} (θ : a ⟶ b),
      (∀ x, (mapFn θ).hom ((M a.len).delta.delta x) = (M b.len).delta.delta ((mapFn θ).hom x)) ∧
      (∀ i j, (mapFn θ).hom (prismLift p B t R a.len F i j) =
        prismLift p B t R b.len F i (θ.toOrderHom j)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r a.len),
        (M a.len).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r a.len))) y →
          (M b.len).mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r b.len)))
              ((mapFn θ).hom y)) :=
    fun {a b} θ ↦ (huniv a.len (prismNerveAlg p B t R r b.len) (M b.len)
      (fun i j ↦ prismLift p B t R b.len F i (θ.toOrderHom j))
      (fun i j ↦ hlift b.len i (θ.toOrderHom j))).exists.choose_spec
  let E : CosimplicialObject (CommAlgCat.{0} B) :=
    { obj := fun a ↦ prismNerveAlg p B t R r a.len
      map := fun θ ↦ mapFn θ
      map_id := fun a ↦ by
        refine (huniv a.len (prismNerveAlg p B t R r a.len) (M a.len)
          (fun i j ↦ prismLift p B t R a.len F i ((𝟙 a : a ⟶ a).toOrderHom j))
          (fun i j ↦ hlift a.len i ((𝟙 a : a ⟶ a).toOrderHom j))).unique (hmapFn (𝟙 a)) ?_
        exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hy ↦ hy⟩
      map_comp := fun {a b c} θ η ↦ by
        refine (huniv a.len (prismNerveAlg p B t R r c.len) (M c.len)
          (fun i j ↦ prismLift p B t R c.len F i ((θ ≫ η).toOrderHom j))
          (fun i j ↦ hlift c.len i ((θ ≫ η).toOrderHom j))).unique (hmapFn (θ ≫ η)) ?_
        refine ⟨fun x ↦ ?_, fun i j ↦ ?_, fun x y hy ↦ ?_⟩
        · exact (congrArg (mapFn η).hom ((hmapFn θ).1 x)).trans ((hmapFn η).1 _)
        · exact (congrArg (mapFn η).hom ((hmapFn θ).2.1 i j)).trans
            ((hmapFn η).2.1 i (θ.toOrderHom j))
        · exact (hmapFn η).2.2 x _ ((hmapFn θ).2.2 x y hy) }
  refine ⟨E, fun a ↦ Iso.refl _, fun a ↦ M a.len, fun a z ↦ hmark a.len z,
    fun a i k ↦ hX a.len i k, fun a i j l ↦ hU a.len i j l, fun a i j ↦ hlift a.len i j,
    hflat, fun {a b} θ ↦ ?_, fun a Q Z v hv ↦ huniv a.len Q Z v hv⟩
  have hφ : (Iso.refl (E.obj a)).inv ≫ E.map θ ≫ (Iso.refl (E.obj b)).hom = mapFn θ := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id, E]
  rw [hφ]
  exact hmapFn θ

private theorem sec7h2b_covers_of_eq_mark0 (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    {R : Type} [CommRing R] {r : ℕ} (F : ZFrame r R)
    (M M0 : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
      (prismNerveAlg p B t R r 0))
    (huniv0 : ∀ (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q)
        (v : Fin r → Fin 1 → Q),
      (∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
          Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∃! g : prismNerveAlg p B t R r 0 ⟶ Q,
        (∀ x, g.hom (M.delta.delta x) = Z.delta.delta (g.hom x)) ∧
        (∀ i j, g.hom (prismLift p B t R 0 F i j) = v i j) ∧
        (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
          M.mark x =
              Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
            Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)))
    (hδ : ∀ x, M0.delta.delta x = M.delta.delta x)
    (hm : ∀ x, M0.mark x = M.mark x)
    (Q : CommAlgCat.{0} B)
    (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q) :
    ∃ g : prismNerveAlg p B t R r 0 ⟶ Q,
      (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
      (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
        M0.mark x =
            Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
          Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y)) := by
  let v : Fin r → Fin 1 → Q := fun i _ ↦
    (Ideal.Quotient.mk_surjective (Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))).choose
  have hv : ∀ i j, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (v i j) =
      Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))) :=
    fun i _ ↦
      (Ideal.Quotient.mk_surjective
        (Z.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i))))).choose_spec
  obtain ⟨g, ⟨hgδ, -, hgm⟩, -⟩ := huniv0 Q Z v hv
  exact ⟨g, fun x ↦ by rw [hδ x]; exact hgδ x, fun x y hy ↦ hgm x y ((hm x).symm.trans hy)⟩

end

/-- Auxiliary generalization of Lemma 7.6.6, p. 102, to an arbitrary transversal oriented base
prism `(B, (t))`: for a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism
nerve `E_B^•` exists, is unique up to cosimplicial isomorphism, and `E_B^0` (equipped with the
canonical mark induced by `R`) covers the terminal sheaf in the relative prismatic site. -/
theorem prism_lifts_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    (_hPB : PB.IsTransversal)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    (∃ E : CosimplicialObject (CommAlgCat.{0} B), IsPrismNerve p t F E) ∧
    (∀ E₁ E₂, IsPrismNerve p t F E₁ → IsPrismNerve p t F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R)
        (prismNerveAlg p B t R r 0)),
      (∀ i k, prismVarX p B t R 0 F i (k + 1) = M0.delta.delta (prismVarX p B t R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p B t R z) =
          Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0)))
            (prismNerveRingMap p B t R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0)))
          (prismLift p B t R 0 F i 0) =
        M0.mark (baseModRingOfR p B t R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} B)
        (Z : RelativeMark (T := B) (H := Ideal.span {t}) p (baseModRingAlg p B t R) Q),
        ∃ g : prismNerveAlg p B t R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p B t R) (y : prismNerveAlg p B t R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B (prismNerveAlg p B t R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap B Q)) (g.hom y))) := by
  sorry

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`, first Definition 7.6.4 base `(D_p, (d))`.
For a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism nerve `E_{D_p}^•`
exists, is unique up to cosimplicial isomorphism, and `E_{D_p}^0` (with the point induced by `R`)
covers the terminal sheaf in the relative prismatic site over `(D_p, (d))`. -/
theorem prism_lifts_Dp (p : Nat.Primes) [Fact p.val.Prime]
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    letI := deltaRingDp p
    let d := qDeRhamGen p
    (∃ E : CosimplicialObject (CommAlgCat.{0} Dp[p]), IsPrismNerve p d F E) ∧
    (∀ E₁ E₂, IsPrismNerve p d F E₁ → IsPrismNerve p d F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := Dp[p]) (H := Ideal.span {d}) p (baseModRingAlg p Dp[p] d R)
        (prismNerveAlg p Dp[p] d R r 0)),
      (∀ i k, prismVarX p Dp[p] d R 0 F i (k + 1) =
        M0.delta.delta (prismVarX p Dp[p] d R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p Dp[p] d R z) =
          Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0)))
            (prismNerveRingMap p Dp[p] d R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0)))
          (prismLift p Dp[p] d R 0 F i 0) =
        M0.mark (baseModRingOfR p Dp[p] d R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} Dp[p])
        (Z : RelativeMark (T := Dp[p]) (H := Ideal.span {d}) p (baseModRingAlg p Dp[p] d R) Q),
        ∃ g : prismNerveAlg p Dp[p] d R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p Dp[p] d R) (y : prismNerveAlg p Dp[p] d R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {d}).map
                  (algebraMap Dp[p] (prismNerveAlg p Dp[p] d R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {d}).map (algebraMap Dp[p] Q)) (g.hom y))) := by
  let _ : TauCeti.DeltaRing p.val Dp[p] := deltaRingDp p
  have ht : (qDeRhamPrism p).ideal = Ideal.span {qDeRhamGen p} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hT : (qDeRhamPrism p).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, ht]
    exact (qDeRhamPrism_spec p).2.2.2
  exact prism_lifts_aux p (qDeRhamPrism p) (qDeRhamGen p) ht hT _hR F

/-- Paper: Complete Lemma A.7.6.7, p. 593, `lem:i7-prism-lifts`, second Definition 7.6.4 base `(A_inf, (ξ̃))`.
For a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R`, the prism nerve
`E_{A_inf}^•` exists, is unique up to cosimplicial isomorphism, and `E_{A_inf}^0` (with the point
induced by `R`) covers the terminal sheaf in the relative prismatic site over `(A_inf, (ξ̃))`. -/
theorem prism_lifts_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R) :
    letI := deltaRingAinf p C
    let t := periodXiTilde p C ε hε
    let A := Ainf(p.val, C)
    (∃ E : CosimplicialObject (CommAlgCat.{0} A), IsPrismNerve p t F E) ∧
    (∀ E₁ E₂, IsPrismNerve p t F E₁ → IsPrismNerve p t F E₂ → Nonempty (E₁ ≅ E₂)) ∧
    (∀ (M0 : RelativeMark (T := A) (H := Ideal.span {t}) p (baseModRingAlg p A t R)
        (prismNerveAlg p A t R r 0)),
      (∀ i k, prismVarX p A t R 0 F i (k + 1) = M0.delta.delta (prismVarX p A t R 0 F i k)) →
      (∀ z : R, M0.mark (baseModRingOfR p A t R z) =
          Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0)))
            (prismNerveRingMap p A t R r 0 z)) →
      (∀ i, Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0)))
          (prismLift p A t R 0 F i 0) =
        M0.mark (baseModRingOfR p A t R (F.x (MvPolynomial.X i)))) →
      ∀ (Q : CommAlgCat.{0} A)
        (Z : RelativeMark (T := A) (H := Ideal.span {t}) p (baseModRingAlg p A t R) Q),
        ∃ g : prismNerveAlg p A t R r 0 ⟶ Q,
          (∀ x, g.hom (M0.delta.delta x) = Z.delta.delta (g.hom x)) ∧
          (∀ (x : baseModRing p A t R) (y : prismNerveAlg p A t R r 0),
            M0.mark x =
                Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A (prismNerveAlg p A t R r 0))) y →
              Z.mark x = Ideal.Quotient.mk ((Ideal.span {t}).map (algebraMap A Q)) (g.hom y))) := by
  let _ : TauCeti.DeltaRing p.val (Ainf(p.val, C)) := deltaRingAinf p C
  have ht : (periodPrismXiTilde p C ε hε).ideal = Ideal.span {periodXiTilde p C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have hT : (periodPrismXiTilde p C ε hε).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, ht]
    exact (periodPrisms_spec p C ε hε).2.2.2.2
  exact prism_lifts_aux p (periodPrismXiTilde p C ε hε) (periodXiTilde p C ε hε) ht hT _hR F

end PrismLifts

end Masullo.ADI.Scholze
