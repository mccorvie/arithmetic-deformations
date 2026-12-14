module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.K
public import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`, lines 7816–7827).

The first arrow of the completed framed comparison. Its effect on
coefficients and on exterior weights is unconditional. The Frobenius
square reduces to compatibility of the two lifts on the completed section.
-/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusK

open CategoryTheory Masullo.ADII.Affine PrimeAction MvPolynomial

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p,A)) A
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" =>
  Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "σ(" p ")" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (qPow (p : ℕ))) (ComplexShape.up ℕ)

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (p : Nat.Primes) (F : FramedPresentation d k R)

local notation "U" => (FramedPresentation.presentation F)
local notation "B" => (coefficient U)
local notation "T" => pc(p,B)
local notation "A" => pc(p,hat(R))
local notation "ι" => algebraMap B T
local notation "ιR" => algebraMap hat(R) A
local notation "H" => Functor.obj Hh (EtaleFrame.L (FramedPresentation.toEtaleFrame F))
local notation "Lp" => JacksonFrobenius.completedComplex p F
local notation "incl" => Fin.castLEOrderEmb (Nat.le_add_right d k)

/-- The comparison of Proposition I.3.2.3.1 after the two termwise completions. -/
@[expose] public def completedComparison : Lp ⟶ completedComplex p U :=
  (P(p)).map ((Hh).map F.comparison)

local notation "cmp" => completedComparison p F

/-- The p-adic extension of the coefficient map of equation (I.3.2.3.1). -/
public def padicSection : A →+* T :=
  (AdicCompletion.mapₐ F.sectionQ (I := ip(p,hat(R))) (I' := ip(p,F.presentation.coeff)) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)).toRingHom

/-- The extended map agrees with the specified section on the original coefficients. -/
public theorem padicSection_of (x : hat(R)) :
    padicSection p F (ιR x) = ι (F.sectionQ x) :=
  AdicCompletion.mapₐ_of F.sectionQ (I := ip(p,hat(R))) (I' := ip(p,F.presentation.coeff)) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _) x

/-- Any ring homomorphism extending the same section at p is the canonical one.
This permits using the degree-zero identity proved with another construction. -/
public theorem padicSection_unique (s : A →+* T)
    (hs : ∀ a : hat(R), s (ιR a) = ι (F.sectionQ a)) :
    s = padicSection p F := by
  apply RingHom.ext
  exact JacksonFrobenius.extAdd p hat(R) B (M := hat(R)) (N := B) s (padicSection p F)
    (map_add s) (map_add _) (fun a => (hs a).trans (padicSection_of p F a).symm)

private theorem comparison_of (n : ℕ) (a : F.L.X n) :
    (cmp).f n (AdicCompletion.of (ip(p,Sh)) ((H).X n) (JacksonFrobenius.inner F n a)) =
      AdicCompletion.of (ip(p,Sh)) (((Hh).obj F.presentation.K).X n)
        (inner U n (F.comparison.f n a)) := by
  let f := ((Hh).map F.comparison).f n
  change AdicCompletion.map (ip(p,Sh)) f.hom
    (AdicCompletion.of _ _ (JacksonFrobenius.inner F n a)) = _
  rw [AdicCompletion.map_of]
  exact congrArg (AdicCompletion.of (ip(p,Sh)) (((Hh).obj F.presentation.K).X n))
    (AdicCompletion.map_of Ih (F.comparison.f n).hom a)

private theorem ext_source (n : ℕ) (J : Fin n ↪o Fin (d+k)) (g : (Lp).X n → T)
    (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ a : F.L.X n, ι (F.comparison.f n a J) =
      g (AdicCompletion.of (ip(p,Sh)) ((H).X n) (JacksonFrobenius.inner F n a)))
    (x : (Lp).X n) : coeff p U n ((cmp).f n x) J = g x := by
  refine JacksonFrobenius.extAdd p Sh B (M := (H).X n) (N := B)
    (fun z => coeff p U n ((cmp).f n z) J) g ?_ hg ?_ x
  · intro a b
    have h : (cmp).f n (a + b) = (cmp).f n a + (cmp).f n b := map_add ((cmp).f n).hom a b
    exact (congrArg (fun z => coeff p U n z J) h).trans
      (congrFun (map_add (coeff p U n) ((cmp).f n a) ((cmp).f n b)) J)
  · intro a
    obtain ⟨y, rfl⟩ := (JacksonFrobenius.inner F n).surjective a
    exact (congrArg (fun z => coeff p U n z J) (comparison_of p F n y)).trans
      ((coeff_of p U n (F.comparison.f n y) J).trans (he y))

/-- The completed comparison on a wedge of distinguished variables is
the p-adic extension of the coefficient section. -/
public theorem comparison_coord (n : ℕ) (x : (Lp).X n) (I : Fin n ↪o Fin d) :
    coeff p U n ((cmp).f n x) (I.trans incl) =
      padicSection p F (JacksonFrobenius.coeff p F n x I) := by
  refine ext_source p F n (I.trans incl)
    (fun z => padicSection p F (JacksonFrobenius.coeff p F n z I)) ?_ ?_ x
  · intro a b
    rw [map_add, Pi.add_apply, map_add]
  · intro a
    let inc : F.presentation.coeff →+* T := ι
    exact (congrArg inc (F.comparison_coord n a I)).trans
      ((congrArg (padicSection p F) (JacksonFrobenius.coeff_of p F n a I)).trans
        (padicSection_of p F (a I))).symm

/-- Every wedge involving an auxiliary variable still has zero coefficient
after both completions. -/
public theorem comparison_aux (n : ℕ) (x : (Lp).X n) (J : Fin n ↪o Fin (d+k))
    (aux : ∃ i, d ≤ (J i).val) : coeff p U n ((cmp).f n x) J = 0 := by
  refine ext_source p F n J (fun _ => 0) (fun _ _ => (add_zero _).symm) ?_ x
  intro a
  let inc : F.presentation.coeff →+* T := ι
  exact (congrArg inc (F.comparison_aux n a J aux)).trans (map_zero inc)

private theorem section_coordinate (i : Fin d) :
    F.sectionQ (F.t i) = F.presentation.polynomial (X (incl i)) := by
  have h₁ : F.sectionMap (F.g (X i)) =
      algebraMap (MvPolynomial (Fin (d+k)) S) _ (X (Fin.castAdd k i)) :=
    F.exists_section.exists.choose_spec.1 i
  have h₂ : F.sectionQ (F.t i) = F.fromAdic (F.sectionMap (F.g (X i))) :=
    F.exists_sectionQ.exists.choose_spec (F.g (X i))
  rw [h₂, h₁]
  exact F.exists_fromAdic.exists.choose_spec.1 (X (Fin.castAdd k i))

private theorem padicSection_factor (i : Fin d) :
    padicSection p F (JacksonFrobenius.factor p F.toEtaleFrame i) =
      ι (F.presentation.polynomial (C (qInt p.val) * X (incl i) ^ (p.val - 1))) := by
  have he : F.sectionQ (algebraMap S hat(R) (qInt p.val) * F.t i ^ (p.val - 1)) =
      F.presentation.polynomial (C (qInt p.val) * X (incl i) ^ (p.val - 1)) := by
    rw [map_mul, map_pow, AlgHom.commutes, section_coordinate, map_mul, map_pow]
    rfl
  let inc : F.presentation.coeff →+* T := ι
  rw [JacksonFrobenius.factor, ← map_pow, ← map_mul, padicSection_of]
  exact congrArg inc he

/-- Paper: Proposition I.3.5.2.2, p. 101. The completed section sends the
framed exterior multiplier to the multiplier of the distinguished wedge in K. -/
public theorem padicSection_weight {n : ℕ} (I : Fin n ↪o Fin d) :
    padicSection p F (JacksonFrobenius.weight p F.toEtaleFrame I) =
      ∏ j, ι (F.presentation.polynomial
        (C (qInt p.val) * X ((I.trans incl) j) ^ (p.val - 1))) := by
  rw [JacksonFrobenius.weight, map_prod]
  exact Finset.prod_congr rfl fun j _ => padicSection_factor p F (I j)

private theorem comparison_component
    (hφ : ∀ a : A, toricPadicOperation U p (padicSection p F a) =
      padicSection p F (framedFrobenius p F.toEtaleFrame a))
    (n : ℕ) (x : (Lp).X n) :
    (cochain p U).f n ((cmp).f n x) = (cmp).f n (JacksonFrobenius.action p F n x) := by
  apply (coeff p U n).injective
  funext J
  refine (coeff_cochain p U n ((cmp).f n x) J).trans ?_
  by_cases hJ : ∀ i, (J i).val < d
  · let I : Fin n ↪o Fin d := OrderEmbedding.ofStrictMono (fun i => (J i).castLT (hJ i))
      (fun _ _ h => J.strictMono h)
    have he : I.trans incl = J := by ext i; rfl
    rw [← he, comparison_coord, comparison_coord, JacksonFrobenius.coeff_action,
      map_mul, padicSection_weight, hφ]
  · have aux : ∃ i, d ≤ (J i).val := by simpa only [not_forall, Nat.not_lt] using hJ
    rw [comparison_aux p F n x J aux, comparison_aux p F n _ J aux,
      map_zero, mul_zero]

private theorem compare_value
    (hφ : ∀ a : A, toricPadicOperation U p (padicSection p F a) =
      padicSection p F (framedFrobenius p F.toEtaleFrame a))
    (n : ℕ) (x : (Lp).X n) :
    (cochain p U).f n ((cmp).f n x) = (cmp).f n ((JacksonFrobenius.cochain p F).f n x) :=
  (comparison_component p F hφ n x).trans
    (congrArg ((cmp).f n) (JacksonFrobenius.cochain_apply p F n x).symm)

private theorem square {L K : CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : L ⟶ K) (s : L ⟶ (σ(p)).obj L) (t : K ⟶ (σ(p)).obj K)
    (h : ∀ n (x : L.X n), t.f n (f.f n x) = f.f n (s.f n x)) :
    f ≫ t = s ≫ (σ(p)).map f :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext (h n))

/-- Paper: Proposition I.3.5.2.2, p. 101. The first arrow in the completed
framed comparison intertwines the two weighted cochain maps as soon as
the p-adic coefficient section intertwines the degree-zero Frobenius lifts. -/
public theorem comparison
    (hφ : ∀ a : A, toricPadicOperation U p (padicSection p F a) =
      padicSection p F (framedFrobenius p F.toEtaleFrame a)) :
    cmp ≫ cochain p U = JacksonFrobenius.cochain p F ≫ (σ(p)).map cmp := by
  exact square p cmp (JacksonFrobenius.cochain p F) (cochain p U) (compare_value p F hφ)

end Masullo.ADII.Scholze.FrobeniusK
