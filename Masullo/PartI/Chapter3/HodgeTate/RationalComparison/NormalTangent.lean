module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalTangent.Conormal
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2938–2947, 3007–3038).
Complete, Theorem I.3.1.3.1, pp. 76–77 (1:eq:normal-algebra, lines 5638–5645,
1:eq:hab-cone and 1:eq:tangent-quotient, lines 5705–5730).

We take symmetric algebras of the conormal identification, changing scalars
by the canonical isomorphism of the coefficient rings. After composition
with the normal cone comparison this identifies the reduced fractional
chart with the coordinate ring of the tangent nerve, with all substitutions.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open TangentNerve (labelTangent label diagonal reindex select coordinate value symbol)
open _root_.Masullo.ADII.Affine
open scoped TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Symmetric

variable {B K M N : Type} [CommRing B] [CommRing K]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module K N]
local notation "S" => SymmetricAlgebra B M
local notation "U" => SymmetricAlgebra K N

private theorem symmetric_map (a : B →+* K) (f : M →ₛₗ[a] N) :
    ∃ F : S →+* U, (∀ b, F (algebraMap B S b) = algebraMap K U (a b)) ∧
      ∀ x, F (SymmetricAlgebra.ι B _ x) = SymmetricAlgebra.ι K _ (f x) := by
  let _ := ((algebraMap K U).comp a).toAlgebra
  let g : M →ₗ[B] U :=
    { toFun := fun x => SymmetricAlgebra.ι K _ (f x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by
        intro b x
        rw [map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
        rfl }
  exact ⟨(SymmetricAlgebra.lift g).toRingHom, fun b => (SymmetricAlgebra.lift g).commutes b,
    SymmetricAlgebra.lift_ι_apply g⟩

private theorem symmetric_equiv (e : B ≃+* K) (f : M ≃ₛₗ[(e : B →+* K)] N) :
    ∃ F : S ≃+* U, (∀ b, F (algebraMap B S b) = algebraMap K U (e b)) ∧
      ∀ x, F (SymmetricAlgebra.ι B _ x) = SymmetricAlgebra.ι K _ (f x) := by
  obtain ⟨F, hF, hι⟩ := symmetric_map (e : B →+* K) f.toLinearMap
  obtain ⟨G, hG, hκ⟩ := symmetric_map (e.symm : K →+* B) f.symm.toLinearMap
  have hl (z : S) : G (F z) = z := by
    induction z using SymmetricAlgebra.induction with
    | algebraMap c => rw [hF, hG, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply]
    | ι x => rw [hι, hκ, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  have hr (z : U) : F (G z) = z := by
    induction z using SymmetricAlgebra.induction with
    | algebraMap c => rw [hG, hF, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply]
    | ι x => rw [hκ, hι, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  exact ⟨RingEquiv.ofBijective F ⟨Function.LeftInverse.injective hl,
    Function.RightInverse.surjective hr⟩, hF, hι⟩

end Symmetric

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

variable (A : SmoothZ) (W : generatingSets A.obj)

section Coordinates

variable (L : Type) [CommRing L]
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "I[" n "]" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n))
local notation "B[" n "]" => (MvPolynomial (Fin (((n)+1)*Finset.card (Subtype.val W))) L ⧸ I[n])
local notation "N[" n "]" => SymmetricAlgebra B[n] (Ideal.Cotangent I[n])
local notation "T" => (labelTangent L A W)
local notation "E" => (Fin (Finset.card (Subtype.val W)) → K)
local notation "Q[" n "]" => ((Fin ((n)+1) → E) ⧸ diagonal T (n))
local notation "O[" n "]" => SymmetricAlgebra K (Module.Dual K Q[n])

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The normal cone
algebra is the coordinate ring of the quotient of ambient tuples by the
diagonal tangent space, in every degree. -/
def tangentEquiv (n : ℕ) : N[n] ≃+* O[n] :=
  (symmetric_equiv (coefficients A W L n).toRingEquiv (conormalEquiv A W L n)).choose

/-- On the base the comparison uses the specified presentation of the smooth algebra. -/
theorem tangentEquiv_base (n : ℕ) (b : B[n]) :
    tangentEquiv A W L n (algebraMap B[n] N[n] b) =
      algebraMap K O[n] (coefficients A W L n b) :=
  (symmetric_equiv (coefficients A W L n).toRingEquiv (conormalEquiv A W L n)).choose_spec.1 b

/-- Linear functions go to the covectors given by the conormal comparison. -/
theorem tangentEquiv_ι (n : ℕ) (x : I[n].Cotangent) :
    tangentEquiv A W L n (SymmetricAlgebra.ι B[n] _ x) =
      SymmetricAlgebra.ι K _ (conormalEquiv A W L n x) :=
  (symmetric_equiv (coefficients A W L n).toRingEquiv (conormalEquiv A W L n)).choose_spec.2 x

/-- The difference of the two indicated label velocities descends to the
quotient by simultaneous tangent translation. -/
def velocityDifference {n : ℕ} (p q : Fin (n+1)) (i : Fin W.val.card) : Module.Dual K Q[n] :=
  (diagonal T n).liftQ
    (((LinearMap.proj i : E →ₗ[K] K).comp (LinearMap.proj q)) -
      ((LinearMap.proj i : E →ₗ[K] K).comp (LinearMap.proj p))) (by
        rintro _ ⟨δ, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_self (T δ i)))

/-- The order of subtraction agrees with the later-minus-earlier edge convention. -/
theorem velocityDifference_mk {n : ℕ} (p q : Fin (n+1)) (i : Fin W.val.card)
    (y : Fin (n+1) → E) :
    velocityDifference A W L p q i ((diagonal T n).mkQ y) = y q i - y p i := by rfl

/-- On consecutive vertices this is the linear coordinate used by the
normalized tangent nerve. -/
theorem velocityDifference_coordinate {n : ℕ} (a : Fin n) (i : Fin W.val.card) :
    SymmetricAlgebra.ι K _ (velocityDifference A W L a.castSucc a.succ i) =
      coordinate T a (LinearMap.proj i) := by
  rw [TangentNerve.coordinate]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal T n).mkQ_surjective z
  rw [velocityDifference_mk, LinearMap.comp_apply, TangentNerve.difference_mk, TangentNerve.diff]
  rfl

end Coordinates

attribute [local instance] rootPrime
attribute [local instance high] Ring.toIntAlgebra

variable (m : ℕ) [NeZero m]

local notation "S" => _root_.Polynomial ℤ
local notation "F" => FractionRing S
local notation "V" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "t" => (algebraMap S V (cycl m))
local notation "s" => (algebraMap S F (cycl m))
local notation "L" => (CyclotomicField m ℚ)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "D" => (chart V A W s)
local notation "J[" n "]" => (Ideal.span {algebraMap V (PolynomialNerve.ring D n) t})
local notation "R[" n "]" => (PolynomialNerve.ring D n ⧸ J[n])
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])
local notation "I[" n "]" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n))
local notation "B[" n "]" => (MvPolynomial (Fin (((n)+1)*Finset.card (Subtype.val W))) L ⧸ I[n])
local notation "N[" n "]" => SymmetricAlgebra B[n] (Ideal.Cotangent I[n])
local notation "T" => (labelTangent L A W)
local notation "E" => (Fin (Finset.card (Subtype.val W)) → K)
local notation "Q[" n "]" => ((Fin ((n)+1) → E) ⧸ diagonal T (n))
local notation "O[" n "]" => SymmetricAlgebra K (Module.Dual K Q[n])
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)

variable {n l : ℕ}

/-- The square between the actual substitutions on the cone and pullback
on quotient tuples commutes on the entire coordinate algebra. -/
theorem tangentEquiv_normalSubst (α : Fin (n+1) → Fin (l+1)) (z : N[n]) :
    tangentEquiv A W L l (normalSubst A W m α z) =
      reindex T α (tangentEquiv A W L n z) := by
  induction z using SymmetricAlgebra.induction with
  | algebraMap c =>
    obtain ⟨b, rfl⟩ := (coefficients A W L n).symm.surjective c
    rw [normalSubst_coefficients, tangentEquiv_base, tangentEquiv_base,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgHom.commutes]
  | ι x =>
    rw [normalSubst_cotangent, tangentEquiv_ι, tangentEquiv_ι,
      conormalEquiv_reindex, reindex, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. In every degree the
fractional chart modulo the cyclotomic parameter has coordinate ring
`Sym_K ((E^(n+1)/ΔT)ᵛ)`, using the label embedding of the tangent module. -/
def stageTangentEquiv (n : ℕ) : R[n] ≃+* O[n] :=
  (stageEquiv A W m n).trans (tangentEquiv A W L n)

/-- Factorization through the normal cone in the same degree. -/
theorem stageTangentEquiv_apply (z : R[n]) :
    stageTangentEquiv A W m n z = tangentEquiv A W L n (stageEquiv A W m n z) := by rfl

/-- Pullback along any vertex map agrees with the original substitution of
blocks, reduced modulo the parameter. -/
theorem stageTangentEquiv_subst (α : Fin (n+1) → Fin (l+1)) (z : (D).ring n) :
    stageTangentEquiv A W m l (red[l] ((D).subst α z)) =
      reindex T α (stageTangentEquiv A W m n (red[n] z)) := by
  rw [stageTangentEquiv_apply, ← normalSubst_stageEquiv, tangentEquiv_normalSubst,
    stageTangentEquiv_apply]

/-- Every chart substitution preserves the ideal of the cyclotomic fibre. -/
theorem parameter_le_comap (α : Fin (n+1) → Fin (l+1)) :
    J[n] ≤ J[l].comap ((D).subst α).toRingHom := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  change (D).subst α (algebraMap V _ t) ∈ _
  rw [AlgHom.commutes]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Naturality on the reduced chart, including all changes of the initial vertex. -/
theorem stageTangentEquiv_reducedSubst (α : Fin (n+1) → Fin (l+1)) (z : R[n]) :
    stageTangentEquiv A W m l (Ideal.quotientMap J[l] ((D).subst α).toRingHom
      (parameter_le_comap A W m α) z) =
      reindex T α (stageTangentEquiv A W m n z) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact stageTangentEquiv_subst A W m α w

/-- The commutative square as an equality of ring homomorphisms. -/
theorem stageTangentEquiv_natural (α : Fin (n+1) → Fin (l+1)) :
    (stageTangentEquiv A W m l).toRingHom.comp
      (Ideal.quotientMap J[l] ((D).subst α).toRingHom (parameter_le_comap A W m α)) =
      (reindex T α).toRingHom.comp (stageTangentEquiv A W m n).toRingHom :=
  RingHom.ext (stageTangentEquiv_reducedSubst A W m α)

/-- A vertex label gives the same element of the smooth base at every vertex. -/
theorem stageTangentEquiv_label (p : Fin (n+1)) (i : Fin W.val.card) :
    stageTangentEquiv A W m n (red[n] ⟨X idx(p,i), (D).hasX n _⟩) =
      algebraMap K O[n] (label L A W i) := by
  rw [stageTangentEquiv_apply, stageEquiv_label, tangentEquiv_base, AlgEquiv.apply_symm_apply,
    label]

/-- The image of a divided integral relation is the linear function of its differential. -/
theorem stageTangentEquiv_divided (f : relations A W n) :
    stageTangentEquiv A W m n (red[n] ⟨divided s f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) =
      SymmetricAlgebra.ι K _ (conormalEquiv A W L n (I[n].toCotangent
        ⟨MvPolynomial.map (algebraMap ℤ L) f.val, Ideal.mem_map_of_mem _ f.property⟩)) := by
  rw [stageTangentEquiv_apply, stageEquiv_divided, equation, tangentEquiv_ι]

/-- Evaluation of the divided relation at an arbitrary tuple of velocities. -/
theorem value_stageTangentEquiv_divided (f : relations A W n) (y : Fin (n+1) → E) :
    value ((diagonal T n).mkQ y)
      (stageTangentEquiv A W m n (red[n] ⟨divided s f.val,
        Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩)) =
      ∑ i, coefficients A W L n (Ideal.Quotient.mk I[n]
        (pderiv i (MvPolynomial.map (algebraMap ℤ L) f.val))) *
        Function.uncurry y (finProdFinEquiv.symm i) := by
  rw [stageTangentEquiv_divided, TangentNerve.value_ι, conormalEquiv_apply]

/-- The edge on the normal cone is the linear function measuring the
displacement between the same two vertices in the tangent nerve. -/
theorem tangentEquiv_edge (p q : Fin (n+1)) (i : Fin W.val.card) :
    tangentEquiv A W L n (edge A W m p q i) =
      SymmetricAlgebra.ι K _ (velocityDifference A W L p q i) := by
  have h : X idx(q,i) - X idx(p,i) ∈ I[n] := by
    simpa only [map_sub, map_X] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℤ L))
      (difference_mem A W p q i)
  have he : edge A W m p q i = SymmetricAlgebra.ι B[n] _
      (I[n].toCotangent ⟨X idx(q,i) - X idx(p,i), h⟩) := by
    rw [edge, equation]
    apply congrArg (SymmetricAlgebra.ι B[n] _)
    apply congrArg I[n].toCotangent
    apply Subtype.ext
    exact (map_sub (MvPolynomial.map (algebraMap ℤ L)) _ _).trans
      (congrArg₂ (· - ·) (map_X _ _) (map_X _ _))
  rw [he, tangentEquiv_ι]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal T n).mkQ_surjective z
  rw [conormalEquiv_difference, velocityDifference_mk]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. A divided
difference reduces to the indicated velocity difference, for any endpoints. -/
theorem stageTangentEquiv_edge (p q : Fin (n+1)) (i : Fin W.val.card) :
    stageTangentEquiv A W m n (red[n] ⟨divided s (X idx(q,i) - X idx(p,i)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W p q i, rfl⟩)⟩) =
      SymmetricAlgebra.ι K _ (velocityDifference A W L p q i) := by
  rw [stageTangentEquiv_apply, stageEquiv_edge, tangentEquiv_edge]

/-- The successive divided differences give precisely the coordinates
used in the tangent nerve exterior comparison. -/
theorem stageTangentEquiv_coordinate (a : Fin n) (i : Fin W.val.card) :
    stageTangentEquiv A W m n (red[n] ⟨divided s (X idx(a.succ,i) - X idx(a.castSucc,i)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ i, rfl⟩)⟩) =
      coordinate T a (LinearMap.proj i) := by
  rw [stageTangentEquiv_edge, velocityDifference_coordinate]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Moving the
vertices takes a normal parameter to itself plus the differential on
their displacement. Taking the source in degree zero moves the initial vertex. -/
theorem tangentEquiv_translate (α β : Fin (n+1) → Fin (l+1)) (f : relations A W n) :
    reindex T β (tangentEquiv A W L n (equation A W L f)) =
      reindex T α (tangentEquiv A W L n (equation A W L f)) +
      ∑ i : Fin ((n+1)*W.val.card), algebraMap K O[l]
        (coefficients A W L n (Ideal.Quotient.mk I[n]
          (MvPolynomial.map (algebraMap ℤ L) (pderiv i f.val)))) *
        SymmetricAlgebra.ι K _ (velocityDifference A W L
          (α (finProdFinEquiv.symm i).1) (β (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2) := by
  rw [← tangentEquiv_normalSubst, normalSubst_translate A W m α β,
    map_add, map_sum, tangentEquiv_normalSubst]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, tangentEquiv_normalSubst, onBase, RingHom.comp_apply, tangentEquiv_base,
    AlgHom.commutes]
  exact congrArg (_ * ·) (tangentEquiv_edge A W m (α (finProdFinEquiv.symm i).1)
    (β (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)

section Scalars

/-- The scalar in the reduced chart determined by a residue class acts
through the cyclotomic field on the smooth base. -/
theorem stageTangentEquiv_scalar (n : ℕ) (c : L) :
    stageTangentEquiv A W m n (fibreScalar A W m n c) =
      algebraMap K O[n] (algebraMap L K c) := by
  obtain ⟨v, rfl⟩ := residue_surjective m c
  rw [fibreScalar_residue, stageTangentEquiv_apply, stageEquiv_scalar, onBase,
    RingHom.comp_apply, tangentEquiv_base]
  exact congrArg (algebraMap K O[n]) ((coefficients A W L n).commutes _)

/-- The smooth coefficient algebra acts through the base of the normal cone. -/
def stageBase (n : ℕ) : K →+* R[n] :=
  (stageEquiv A W m n).symm.toRingHom.comp
    ((algebraMap B[n] N[n]).comp (coefficients A W L n).symm.toRingEquiv.toRingHom)

/-- The same smooth coefficient map is used by all degrees. -/
theorem stageTangentEquiv_base (n : ℕ) (b : K) :
    stageTangentEquiv A W m n (stageBase A W m n b) = algebraMap K O[n] b := by
  rw [stageTangentEquiv_apply]
  change tangentEquiv A W L n (stageEquiv A W m n ((stageEquiv A W m n).symm
    (algebraMap B[n] N[n] ((coefficients A W L n).symm b)))) = _
  rw [RingEquiv.apply_symm_apply, tangentEquiv_base, AlgEquiv.apply_symm_apply]

/-- Compatibility of the smooth algebra action with the original residue field action. -/
theorem stageBase_scalar (n : ℕ) (c : L) :
    stageBase A W m n (algebraMap L K c) = fibreScalar A W m n c := by
  apply (stageTangentEquiv A W m n).injective
  rw [stageTangentEquiv_scalar, stageTangentEquiv_base]

/-- All substitutions on the reduced fractional chart fix smooth coefficients. -/
theorem stageBase_subst (α : Fin (n+1) → Fin (l+1)) (b : K) :
    Ideal.quotientMap J[l] ((D).subst α).toRingHom (parameter_le_comap A W m α)
      (stageBase A W m n b) = stageBase A W m l b := by
  apply (stageTangentEquiv A W m l).injective
  rw [stageTangentEquiv_reducedSubst, stageTangentEquiv_base,
    stageTangentEquiv_base, AlgHom.commutes]

/-- The comparison as an algebra isomorphism over the constant smooth base. -/
def stageTangentAlgEquiv (n : ℕ) :
    letI := (stageBase A W m n).toAlgebra
    R[n] ≃ₐ[K] O[n] := by
  letI := (stageBase A W m n).toAlgebra
  exact AlgEquiv.ofCommutes (stageTangentEquiv A W m n) (stageTangentEquiv_base A W m n)

/-- The underlying ring map agrees with the substitution-compatible comparison. -/
theorem stageTangentAlgEquiv_apply (z : R[n]) :
    stageTangentAlgEquiv A W m n z = stageTangentEquiv A W m n z := by rfl

/-- The smooth coefficient map sends each label to the ordinary
coordinate at any chosen vertex, independently of the conormal variables. -/
theorem stageBase_label (p : Fin (n+1)) (i : Fin W.val.card) :
    stageBase A W m n (label L A W i) = red[n] ⟨X idx(p,i), (D).hasX n _⟩ := by
  apply (stageTangentEquiv A W m n).injective
  rw [stageTangentEquiv_base, stageTangentEquiv_label]

/-- Substitution of blocks on the cyclotomic fibre as an algebra map
over the smooth base. -/
def reducedAlgSubst (α : Fin (n+1) → Fin (l+1)) :
    letI := (stageBase A W m n).toAlgebra
    letI := (stageBase A W m l).toAlgebra
    R[n] →ₐ[K] R[l] := by
  letI := (stageBase A W m n).toAlgebra
  letI := (stageBase A W m l).toAlgebra
  exact { toRingHom := Ideal.quotientMap J[l] ((D).subst α).toRingHom
            (parameter_le_comap A W m α)
          commutes' := stageBase_subst A W m α }

/-- The underlying ring map is the quotient map of the original substitution. -/
theorem reducedAlgSubst_apply (α : Fin (n+1) → Fin (l+1)) (z : R[n]) :
    reducedAlgSubst A W m α z =
      Ideal.quotientMap J[l] ((D).subst α).toRingHom (parameter_le_comap A W m α) z := by rfl

/-- Substitution on representatives followed by reduction computes the algebra map. -/
theorem reducedAlgSubst_mk (α : Fin (n+1) → Fin (l+1)) (z : (D).ring n) :
    reducedAlgSubst A W m α (red[n] z) = red[l] ((D).subst α z) := by rfl

/-- The naturality square over the constant smooth base, as an equality
of algebra maps for every function on the vertex sets. -/
theorem stageTangentAlgEquiv_natural (α : Fin (n+1) → Fin (l+1)) :
    let _ := (stageBase A W m n).toAlgebra
    let _ := (stageBase A W m l).toAlgebra
    (stageTangentAlgEquiv A W m l).toAlgHom.comp (reducedAlgSubst A W m α) =
      (reindex T α).comp (stageTangentAlgEquiv A W m n).toAlgHom := by
  intro _ _
  apply AlgHom.ext
  intro z
  exact stageTangentEquiv_reducedSubst A W m α z

end Scalars

section Cochains

/-- The signed coface sum on the actual reduced chart, with the signs
of the alternating coface complex. -/
def reducedCoboundary (n : ℕ) : R[n] →+ R[n+1] :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
    (Ideal.quotientMap J[n+1] ((D).subst i.succAbove).toRingHom
      (parameter_le_comap A W m i.succAbove)).toAddMonoidHom

private theorem signed_sum {R k U : Type} [CommRing R] [CommRing k] [CommRing U] [Algebra k U]
    (e : R ≃+* U) {d : ℕ} (f : Fin d → R) (g : Fin d → U)
    (h : ∀ i, e (f i) = g i) :
    e (∑ i, (-1 : ℤ) ^ i.val • f i) = ∑ i, (-1 : k) ^ i.val • g i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, h, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Algebra.smul_def, map_pow, map_neg, map_one]

/-- The comparison intertwines the signed coface sums before imposing
normalization, including the coface omitting vertex zero. -/
theorem stageTangentEquiv_coboundary (z : R[n]) :
    stageTangentEquiv A W m (n+1) (reducedCoboundary A W m n z) =
      TangentNerve.coboundary T n (stageTangentEquiv A W m n z) := by
  simp only [reducedCoboundary, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    TangentNerve.coboundary, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact signed_sum (k := K) (stageTangentEquiv A W m (n+1))
    (fun i : Fin (n+2) => Ideal.quotientMap J[n+1] ((D).subst i.succAbove).toRingHom
      (parameter_le_comap A W m i.succAbove) z)
    (fun i => reindex T i.succAbove (stageTangentEquiv A W m n z))
    (fun i => stageTangentEquiv_reducedSubst A W m i.succAbove z)

private theorem normalization_test {k U M : Type} [CommRing k] [Algebra ℚ k]
    [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M]
    [Module.Finite k M] [Module.Projective k M] {i : U →ₗ[k] M}
    (p : M →ₗ[k] U) (hp : p.comp i = LinearMap.id)
    (w : SymmetricAlgebra k (Module.Dual k ((Fin (n+2) → M) ⧸ diagonal i (n+1)))) :
    TangentNerve.Normalized i (n+1) w ↔
      ∀ j : Fin (n+1), reindex i j.predAbove w = 0 := by
  constructor
  · intro hw j
    let := TangentNerve.projective_quotient p hp n
    apply TangentNerve.value_ext
    intro z
    obtain ⟨y, rfl⟩ := (diagonal i n).mkQ_surjective z
    rw [TangentNerve.value_reindex, TangentNerve.select_mk, map_zero]
    exact hw _ j (by rw [Function.comp_apply, Function.comp_apply,
      Fin.predAbove_succ_self, Fin.predAbove_castSucc_self])
  · intro hw y j hj
    have he : (y ∘ j.castSucc.succAbove) ∘ j.predAbove = y := by
      funext a
      by_cases h : a = j.castSucc
      · subst a
        rw [Function.comp_apply, Function.comp_apply, Fin.predAbove_castSucc_self,
          Fin.succAbove_castSucc_self, hj]
      · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_predAbove h]
    have hv := congrArg (value ((diagonal i n).mkQ (y ∘ j.castSucc.succAbove))) (hw j)
    rw [TangentNerve.value_reindex, TangentNerve.select_mk, he, map_zero] at hv
    exact hv

private theorem equiv_zero {R U : Type} [CommRing R] [CommRing U] (e : R ≃+* U) (x : R) :
    e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective

/-- Normalization is exactly vanishing under the genuine codegeneracies
of the reduced chart. In degree zero both conditions are empty. -/
theorem stageTangentEquiv_normalized_iff (z : R[n+1]) :
    TangentNerve.Normalized T (n+1) (stageTangentEquiv A W m (n+1) z) ↔
      ∀ j : Fin (n+1), Ideal.quotientMap J[n] ((D).subst j.predAbove).toRingHom
        (parameter_le_comap A W m j.predAbove) z = 0 := by
  let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  obtain ⟨p, hp⟩ := TangentNerve.labelTangent_split L A W
  rw [normalization_test p hp]
  apply forall_congr'
  intro j
  rw [← stageTangentEquiv_reducedSubst, equiv_zero]

/-- Normalization for chart cochains, defined using only substitution of
two adjacent slots by the same slot. -/
@[expose] def ReducedNormalized : (r : ℕ) → R[r] → Prop
  | 0, _ => True
  | r+1, z => ∀ j : Fin (r+1), Ideal.quotientMap J[r] ((D).subst j.predAbove).toRingHom
      (parameter_le_comap A W m j.predAbove) z = 0

/-- Normalization is preserved and reflected in all degrees. -/
theorem stageTangentEquiv_normalized (z : R[n]) :
    TangentNerve.Normalized T n (stageTangentEquiv A W m n z) ↔ ReducedNormalized A W m n z := by
  cases n with
  | zero => exact ⟨fun _ => trivial, fun _ _ j => Fin.elim0 j⟩
  | succ r => exact stageTangentEquiv_normalized_iff A W m z

/-- The exact cycle condition on the chart for passage to the normalized
tangent complex. -/
theorem stageTangentEquiv_cycles (z : R[n]) :
    stageTangentEquiv A W m n z ∈ TangentNerve.functionCycles T n ↔
      ReducedNormalized A W m n z ∧ reducedCoboundary A W m n z = 0 := by
  rw [TangentNerve.mem_functionCycles, stageTangentEquiv_normalized,
    ← stageTangentEquiv_coboundary, equiv_zero]

/-- A positive-degree chart cycle represents a boundary precisely when
it has a normalized primitive for the actual alternating coface sum. -/
theorem stageTangentEquiv_boundaries (z : R[n+1])
    (hz : stageTangentEquiv A W m (n+1) z ∈ TangentNerve.functionCycles T (n+1)) :
    (⟨_, hz⟩ : TangentNerve.functionCycles T (n+1)) ∈ TangentNerve.functionBoundaries T (n+1) ↔
      ∃ x : R[n], ReducedNormalized A W m n x ∧ reducedCoboundary A W m n x = z := by
  let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  obtain ⟨p, hp⟩ := TangentNerve.labelTangent_split L A W
  rw [TangentNerve.functionBoundaries_succ p hp]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨x, rfl⟩ := (stageTangentEquiv A W m n).surjective w
    refine ⟨x, (stageTangentEquiv_normalized A W m x).mp hw, ?_⟩
    exact (stageTangentEquiv A W m (n+1)).injective
      ((stageTangentEquiv_coboundary A W m x).trans he)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (stageTangentEquiv_normalized A W m x).mpr hx,
      (stageTangentEquiv_coboundary A W m x).symm⟩

end Cochains

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The actual product
of an initial label and successive divided differences gives the normalized
symbol in the quotient nerve, hence the indicated exterior form. -/
theorem stageTangentEquiv_symbol (n : ℕ) (j : Fin (n+1) → Fin W.val.card) :
    let u (a : Fin n) : (D).ring n :=
      ⟨divided s (X idx(a.succ,j a.succ) - X idx(a.castSucc,j a.succ)),
        Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ (j a.succ), rfl⟩)⟩
    let z := red[n] (⟨X idx((0 : Fin (n+1)),j 0), (D).hasX n _⟩ * ∏ a, u a)
    stageTangentEquiv A W m n z =
      symbol T (label L A W (j 0)) (fun a : Fin n => LinearMap.proj (j a.succ)) ∧
    TangentNerve.RepresentsForm L A W n (stageTangentEquiv A W m n z)
      (labelForm L A W n j) := by
  intro u z
  suffices h : stageTangentEquiv A W m n z =
      symbol T (label L A W (j 0)) (fun a : Fin n => LinearMap.proj (j a.succ)) from
    ⟨h, by rw [h]; exact TangentNerve.labelComparison_symbol L A W n j⟩
  simp only [z, map_mul, map_prod, stageTangentEquiv_label, TangentNerve.symbol]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun a _ => stageTangentEquiv_coordinate A W m a (j a.succ)

end Masullo.ADII.Hab.PowerDescent.NormalCone
