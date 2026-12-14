module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius.Coefficients
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`, equation I.3.5.2.3).

The framed Frobenius on the completed Jackson complex. We use the same
iterated completions as in the framed comparison. The exterior multiplier
is determined one omitted index at a time by the difference identity. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory HomologicalComplex
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p, A)) A
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

namespace JacksonFrobenius

section Semilinear

variable {B : Type} [CommRing B] (K : CochainComplex (ModuleCat.{0} B) ℕ) (σ : B →+* B)
local notation "res" => ModuleCat.restrictScalars σ
local notation "extK" => HomologicalComplex.extend K ComplexShape.embeddingUpNat

/-- Bundle a semilinear graded endomorphism commuting with the differential
as a cochain morphism into restriction of scalars. -/
def ofSemilinear (u : ∀ n, K.X n → K.X n)
    (ha : ∀ n x y, u n (x + y) = u n x + u n y)
    (hs : ∀ n (s : B) x, u n (s • x) = σ s • u n x)
    (hd : ∀ n x, u (n+1) (K.d n (n+1) x) = K.d n (n+1) (u n x)) :
    K ⟶ ((res).mapHomologicalComplex (.up ℕ)).obj K :=
  CochainComplex.ofHom (fun n =>
    ModuleCat.ofHom (X := (K.X n : Type)) (Y := ((res).obj (K.X n) : Type))
      { toFun := u n, map_add' := ha n, map_smul' := hs n })
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => hd n x))

/-- Extension by zero of a semilinear morphism. -/
def extendSemilinear (f : K ⟶ ((res).mapHomologicalComplex (.up ℕ)).obj K) :
    extK ⟶ ((res).mapHomologicalComplex (.up ℤ)).obj extK :=
  extendMap f ComplexShape.embeddingUpNat ≫
    (mapHomologicalComplexExtendIso res K ComplexShape.embeddingUpNat).hom

/-- In nonnegative degrees extension by zero preserves the component maps. -/
theorem extendSemilinear_apply (f : K ⟶ ((res).mapHomologicalComplex (.up ℕ)).obj K)
    (n : ℕ) (x : K.X n) :
    (K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
      ((extendSemilinear K σ f).f (n : ℤ)
        ((K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x)) =
          f.f n x := by
  let e := ComplexShape.embeddingUpNat
  have h : e.f n = (n : ℤ) := rfl
  rw [extendSemilinear, extendMap_mapHomologicalComplexExtendIso_f res K f e h]
  let i := K.extendXIso e h
  change i.hom (i.inv (f.f n (i.hom (i.inv x)))) = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

end Semilinear

section Complex

/-- The completed Jackson complex of a framed presentation before extension by zero. -/
@[expose] def completedComplex {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (p : Nat.Primes) (P : FramedPresentation d k R) :
    CochainComplex (ModuleCat.{0} Sh) ℕ :=
  ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)

end Complex

section Coordinates

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (p : Nat.Primes) (P : FramedPresentation d k R)
local notation "T" => pc(p, hat(R))
local notation "ι" => algebraMap hat(R) T
local notation "W(" n ")" => (Fin n ↪o Fin d)
local notation "H" => Functor.obj Hh (EtaleFrame.L (FramedPresentation.toEtaleFrame P))
local notation "Lp" => completedComplex p P

/-- The inner completion does not change any of the finite families of
coefficients. We use this equivalence only additively under p-completion. -/
@[expose] def inner (n : ℕ) : (W(n) → hat(R)) ≃+ (H).X n :=
  (LinearEquiv.ofBijective (AdicCompletion.of Ih (P.L.X n))
    (P.etale_terms_complete n)).toAddEquiv

/-- Read the completed coefficients of any degree of the actual termwise
completed complex, indexed by increasing exterior symbols. -/
def coeff (n : ℕ) : (Lp).X n ≃+ (W(n) → T) := by
  classical
  let : Fintype W(n) := Fintype.ofFinite _
  exact (congrAdd p Sh hat(R) (inner P n).symm).trans
    (AdicCompletion.piEquivOfFintype (ip(p, hat(R))) (fun _ : W(n) => hat(R))).toAddEquiv

/-- The two completion units are coefficientwise in these coordinates. -/
theorem coeff_of (n : ℕ) (x : W(n) → hat(R)) (J : W(n)) :
    coeff p P n (AdicCompletion.of (ip(p, Sh)) ((H).X n) (inner P n x)) J = ι (x J) := by
  classical
  let : Fintype W(n) := Fintype.ofFinite _
  let e := AdicCompletion.piEquivOfFintype (ip(p, hat(R))) (fun _ : W(n) => hat(R))
  change e (congrAdd p Sh hat(R) (inner P n).symm (AdicCompletion.of _ _ (inner P n x))) J = _
  rw [congrAdd_of, AddEquiv.symm_apply_apply, AdicCompletion.piEquivOfFintype_apply]
  simp only [AdicCompletion.pi, LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply]
  rfl


/-- An additive identity on completed forms may be checked on the original
families of h-complete coefficients. -/
theorem ext_form (n : ℕ) (f g : (Lp).X n → T)
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ x, f (AdicCompletion.of (ip(p, Sh)) ((H).X n) (inner P n x)) =
      g (AdicCompletion.of (ip(p, Sh)) ((H).X n) (inner P n x))) (x : (Lp).X n) :
    f x = g x := by
  apply extAdd p Sh hat(R) (M := (H).X n) (N := hat(R)) f g hf hg _ x
  intro a
  obtain ⟨y, rfl⟩ := (inner P n).surjective a
  exact he y

/-- Scalar multiplication in the actual completed term is pointwise multiplication
by the image of the scalar in the coefficient ring. -/
theorem coeff_smul (n : ℕ) (s : Sh) (x : (Lp).X n) (J : W(n)) :
    coeff p P n (s • x) J = ι (scalar R s) * coeff p P n x J := by
  refine ext_form p P n (fun z => coeff p P n (s • z) J)
    (fun z => ι (scalar R s) * coeff p P n z J) ?_ ?_ ?_ x
  · intro a b
    rw [smul_add, map_add, Pi.add_apply]
  · intro a b
    rw [map_add, Pi.add_apply, mul_add]
  · intro a
    have he : s • inner P n a = inner P n (fun j => scalar R s * a j) :=
      scalar_smul R s a
    have hs := map_smul (AdicCompletion.of (ip(p, Sh)) ((H).X n)) s (inner P n a)
    erw [← hs, he, coeff_of, coeff_of, map_mul]

/-- Compatibility of the two completion units with the original differential. -/
theorem d_of (n : ℕ) (x : W(n) → hat(R)) :
    (Lp).d n (n+1) (AdicCompletion.of (ip(p, Sh)) ((H).X n) (inner P n x)) =
      AdicCompletion.of (ip(p, Sh)) ((H).X (n+1))
        (inner P (n+1) (jacksonDifferential P.partialOp n x)) := by
  have hd : P.L.d n (n+1) = ModuleCat.ofHom (jacksonDifferential P.partialOp n) :=
    CochainComplex.of_d (fun b => ModuleCat.of S (W(b) → hat(R)))
      (fun b => ModuleCat.ofHom (jacksonDifferential P.partialOp b)) n
  have h₁ : (H).d n (n+1) (inner P n x) =
      inner P (n+1) (jacksonDifferential P.partialOp n x) := by
    change AdicCompletion.map Ih (P.L.d n (n+1)).hom (AdicCompletion.of Ih (P.L.X n) x) = _
    erw [AdicCompletion.map_of, hd]
    rfl
  change AdicCompletion.map (ip(p, Sh)) ((H).d n (n+1)).hom
    (AdicCompletion.of _ _ (inner P n x)) = _
  rw [AdicCompletion.map_of, ← h₁]

/-- Paper: Proposition I.3.5.2.2, p. 101. The signed Jackson differential
on any element of the completed complex, in exterior coordinates. -/
theorem coeff_d (n : ℕ) (x : (Lp).X n) (J : W(n+1)) :
    coeff p P (n+1) ((Lp).d n (n+1) x) J =
      ∑ j : Fin (n+1), (-1 : ℤ)^j.val • derivative p P.toEtaleFrame (J j)
        (coeff p P n x (j.succAboveOrderEmb.trans J)) := by
  refine ext_form p P n (fun z => coeff p P (n+1) ((Lp).d n (n+1) z) J)
    (fun z => ∑ j : Fin (n+1), (-1 : ℤ)^j.val • derivative p P.toEtaleFrame (J j)
      (coeff p P n z (j.succAboveOrderEmb.trans J))) ?_ ?_ ?_ x
  · intro a b
    rw [map_add ((Lp).d n (n+1)).hom, map_add, Pi.add_apply]
  · intro a b
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro a
    rw [d_of, coeff_of]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, coeff_of, derivative_of]

/-- The degree-zero identification in the framed comparison puts its argument
in the coefficient of the empty exterior symbol. -/
theorem coeff_deg0 (x : T) (J : W(0)) :
    coeff p P 0 (framedDeg0ToCompleted p P.toEtaleFrame x) J = x := by
  refine extAdd p hat(R) hat(R) (M := hat(R)) (N := hat(R))
    (fun z => coeff p P 0 (framedDeg0ToCompleted p P.toEtaleFrame z) J) id
    (fun a b => ?_) (fun _ _ => rfl) (fun a => ?_) x
  · erw [map_add, map_add, Pi.add_apply]
  · exact coeff_of p P 0 (fun _ => a) J

/-- Paper: Proposition I.3.5.2.2, p. 101. Apply the framed lift on each
coefficient and multiply by the product attached to its exterior symbol. -/
def action (n : ℕ) (x : (Lp).X n) : (Lp).X n :=
  (coeff p P n).symm fun J =>
    weight p P.toEtaleFrame J * framedFrobenius p P.toEtaleFrame (coeff p P n x J)

/-- The coordinate formula for the degreewise action. -/
theorem coeff_action (n : ℕ) (x : (Lp).X n) (J : W(n)) :
    coeff p P n (action p P n x) J =
      weight p P.toEtaleFrame J * framedFrobenius p P.toEtaleFrame (coeff p P n x J) := by
  rw [action, AddEquiv.apply_symm_apply]

/-- The degreewise action is additive. -/
theorem action_add (n : ℕ) (x y : (Lp).X n) :
    action p P n (x + y) = action p P n x + action p P n y := by
  apply (coeff p P n).injective
  funext J
  rw [coeff_action, map_add, Pi.add_apply, map_add, mul_add, map_add, Pi.add_apply,
    coeff_action, coeff_action]

/-- The action is semilinear over the completed base. -/
theorem action_smul (n : ℕ) (s : Sh) (x : (Lp).X n) :
    action p P n (s • x) = qPow (p : ℕ) s • action p P n x := by
  apply (coeff p P n).injective
  funext J
  rw [coeff_action, coeff_smul, map_mul, frobenius_scalar, coeff_smul, coeff_action,
    mul_left_comm]

/-- Paper: Proposition I.3.5.2.2, p. 101. The signed sums commute with the
weighted action by the Jackson chain rule for each omitted variable. -/
theorem action_d (n : ℕ) (x : (Lp).X n) :
    action p P (n+1) ((Lp).d n (n+1) x) = (Lp).d n (n+1) (action p P n x) := by
  apply (coeff p P (n+1)).injective
  funext J
  rw [coeff_action, coeff_d, coeff_d, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, mul_smul_comm, coeff_action, derivative_omit]

/-- The empty product leaves exactly the framed lift on the specified
degree-zero copy of the completed ring. -/
theorem action_deg0 (x : T) :
    action p P 0 (framedDeg0ToCompleted p P.toEtaleFrame x) =
      framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x) := by
  apply (coeff p P 0).injective
  funext J
  erw [coeff_action, coeff_deg0, coeff_deg0, weight, Fin.prod_univ_zero, one_mul]

local notation "Rσ" => ModuleCat.restrictScalars (qPow (p : ℕ))

/-- Paper: Proposition I.3.5.2.2, p. 101. The cochain map in nonnegative degrees. -/
def cochain : Lp ⟶ ((Rσ).mapHomologicalComplex (.up ℕ)).obj Lp :=
  ofSemilinear Lp (qPow (p : ℕ)) (action p P) (action_add p P) (action_smul p P) (action_d p P)

/-- The cochain map is given by the weighted action in each degree. -/
theorem cochain_apply (n : ℕ) (x : (Lp).X n) :
    (cochain p P).f n x = action p P n x := by
  rfl

end Coordinates

end JacksonFrobenius

open JacksonFrobenius

section Extension

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
variable (p : Nat.Primes) (P : FramedPresentation d k R)
local notation "Lp" => completedComplex p P
local notation "Rσ" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "extLp" => HomologicalComplex.extend Lp ComplexShape.embeddingUpNat

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear Frobenius cochain map on
the p-completed framed Jackson complex extended to integer degrees. -/
def framedJacksonFrobenius :
    extLp ⟶ ((Rσ).mapHomologicalComplex (.up ℤ)).obj extLp :=
  extendSemilinear Lp (qPow (p : ℕ)) (cochain p P)

/-- Reading a nonnegative degree through the extension isomorphism gives
the original weighted action. -/
theorem framedJacksonFrobenius_apply (n : ℕ) (x : (Lp).X n) :
    ((Lp).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
      ((framedJacksonFrobenius p P).f (n : ℤ)
        (((Lp).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x)) =
          action p P n x := by
  exact (extendSemilinear_apply Lp (qPow (p : ℕ)) (cochain p P) n x).trans (cochain_apply p P n x)

/-- Paper: Proposition I.3.5.2.2, p. 101. In every degree and every increasing
exterior symbol, Frobenius applies the framed lift to the coefficient
and multiplies it by the product of the factors `[p]_q tᵢ^(p-1)`. -/
theorem framedJacksonFrobenius_coeff (n : ℕ) (x : (Lp).X n) (J : Fin n ↪o Fin d) :
    coeff p P n
      (((Lp).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
        ((framedJacksonFrobenius p P).f (n : ℤ)
          (((Lp).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))) J =
      (∏ j, factor p P.toEtaleFrame (J j)) *
        framedFrobenius p P.toEtaleFrame (coeff p P n x J) := by
  exact (congrArg (fun y => coeff p P n y J)
    (framedJacksonFrobenius_apply p P n x)).trans (coeff_action p P n x J)

/-- Paper: Proposition I.3.5.2.2, p. 101. The degree-zero formula for the
specific cochain map, with the comparison's prescribed completion unit. -/
theorem framedJacksonFrobenius_deg0 (x : pc(p, hat(R))) :
    ((Lp).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
      ((framedJacksonFrobenius p P).f (0 : ℤ)
        (((Lp).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
          (framedDeg0ToCompleted p P.toEtaleFrame x))) =
      framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x) := by
  exact (framedJacksonFrobenius_apply p P 0 _).trans (action_deg0 p P x)

end Extension

section Existence

open Masullo.ADII.Affine
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" A ")" => A ⧸ (hIdeal(A))

/-- Paper: Proposition I.3.5.2.2 (Conjecture 6.1), p. 101. The Jackson cochain map
and its degree-zero formula in the binders of `exists_frobenius_framed`.
The construction depends only on the framed presentation and the prime. -/
theorem exists_frobenius_framed_jackson (p : Nat.Primes) :
    ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
      (P : FramedPresentation d k R) (A : SmoothZ) (_φ : red(R) ≃+* A.obj),
      let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
      let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
      let extLp := Lp.extend ComplexShape.embeddingUpNat
      ∃ (ψ : extLp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extLp),
        (∀ x : AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R),
          (Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
            (ψ.f (0 : ℤ)
              ((Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                (framedDeg0ToCompleted p P.toEtaleFrame x))) =
            framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x)) := by
  intro d k R _ _ P A φ
  exact ⟨framedJacksonFrobenius p P, framedJacksonFrobenius_deg0 p P⟩

end Existence

end Masullo.ADII.Scholze
