module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent
public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Points
public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Integral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Flat.TorsionFree

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2979,
3007–3024). Complete, Theorems I.1.6.3.1, p. 44 (`1:thm:hab-independence`,
lines 3109–3141), and I.3.1.3.1, pp. 76–77 (`1:eq:hab-cone`, lines
5638–5645, 5705–5720).

We identify the special fibre of the chart used in `stageTranslation`
in all degrees. The two directions use evaluation along a universal
normal vector and division of equations. No power substitution is made.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open scoped TensorProduct

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "L[" m "]" => CyclotomicField m ℚ
local notation "t[" m "]" => (algebraMap S V[m] (cycl m))
local notation "s[" m "]" => (algebraMap S K (cycl m))

section Residue

variable (m : ℕ) [NeZero m]

/-- Specialization at the chosen primitive root, extended to the local ring. -/
def residue : V[m] →+* L[m] :=
  IsLocalization.lift (M := (RingHom.ker (evalZeta m)).primeCompl)
    (g := evalZeta m) (fun x => isUnit_iff_ne_zero.mpr x.property)

/-- On integral polynomials the local residue is the specified specialization. -/
theorem residue_algebraMap (x : S) : residue m (algebraMap S V[m] x) = evalZeta m x :=
  IsLocalization.lift_eq _ _

/-- The cyclotomic polynomial generates the kernel in the local ring. -/
theorem residue_ker : RingHom.ker (residue m) = Ideal.span {t[m]} := by
  have hz := zeta_isPrimitiveRoot m
  have h : (RingHom.ker (residue m)).under S = Ideal.span {cycl m} := by
    ext f
    change residue m (algebraMap S V[m] f) = 0 ↔ _
    rw [residue_algebraMap, Ideal.mem_span_singleton, cycl,
      Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos m)]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos m)) f
  rw [← IsLocalization.map_under (RingHom.ker (evalZeta m)).primeCompl V[m]
    (RingHom.ker (residue m)), h, Ideal.map_span, Set.image_singleton]

private theorem rat_in_range (c : ℚ) : ∃ y, residue m y = algebraMap ℚ L[m] c := by
  let u : (RingHom.ker (evalZeta m)).primeCompl :=
    ⟨(c.den : S), show evalZeta m (c.den : S) ≠ 0 by
      rw [map_natCast]; exact Nat.cast_ne_zero.mpr c.den_ne_zero⟩
  refine ⟨IsLocalization.mk' V[m] (c.num : S) u, ?_⟩
  have h := congrArg (residue m) (IsLocalization.mk'_spec V[m] (c.num : S) u)
  rw [map_mul, residue_algebraMap, residue_algebraMap, map_intCast] at h
  rw [eq_ratCast, Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr c.den_ne_zero)]
  simpa only [u, map_natCast] using h

/-- The residue is the full cyclotomic field, including rational constants. -/
theorem residue_surjective : Function.Surjective (residue m) := by
  have := cyclotomicField_isCyclotomicExtension m
  intro x
  have hx : x ∈ Algebra.adjoin ℚ ({zeta m} : Set L[m]) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (zeta_isPrimitiveRoot m)]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨algebraMap S _ Polynomial.X, ?_⟩
    rw [residue_algebraMap, evalZeta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  | algebraMap c => exact rat_in_range m c
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨_, map_add (residue m) u v⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨_, map_mul (residue m) u v⟩

end Residue

-- Use the same integral scalar map as the polymorphic conormal construction.
attribute [local instance high] Ring.toIntAlgebra

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "P[" W "," n "," R "]" => MvPolynomial (Fin ((n+1)*Finset.card (Subtype.val W))) R

variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]

local notation "I[" n "]" =>
  (Ideal.map (MvPolynomial.map (algebraMap ℤ L[m])) (relations A W n))
local notation "B[" n "]" => (P[W,n,L[m]] ⧸ I[n])
local notation "N[" n "]" => SymmetricAlgebra B[n] (Ideal.Cotangent I[n])
local notation "D" => (chart V[m] A W s[m])
local notation "J[" n "]" => (Ideal.span {algebraMap V[m] (PolynomialNerve.ring D n) t[m]})
local notation "Q[" n "]" => (PolynomialNerve.ring D n ⧸ J[n])
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)

private theorem exists_rootEquiv (n : ℕ) :
    ∃ E : Q[n] ≃+* N[n],
      (∀ v, E (red[n] (algebraMap V[m] _ v)) = onBase A W L[m] n (C (residue m v))) ∧
      (∀ i, E (red[n] ⟨X i, (D).hasX n i⟩) = onBase A W L[m] n (X i)) ∧
      ∀ f : relations A W n, E (red[n] ⟨divided s[m] f.val,
        Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) = equation A W L[m] f :=
  exists_chartEquiv A W (residue m) (residue_surjective m) t[m] (residue_ker m) s[m]
    (IsScalarTower.algebraMap_apply S V[m] K _)
    ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ))
    (IsFractionRing.injective V[m] K) n

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76, (I.3.1.3.8).
In all simplicial degrees, the actual chart reduced modulo `Φₘ` is the
symmetric algebra of the conormal over the cyclotomic field. -/
def stageEquiv (n : ℕ) : Q[n] ≃+* N[n] := (exists_rootEquiv A W m n).choose

/-- The map on scalars factors through the fixed cyclotomic point. -/
theorem stageEquiv_scalar (n : ℕ) (v : V[m]) :
    stageEquiv A W m n (red[n] (algebraMap V[m] _ v)) = onBase A W L[m] n (C (residue m v)) :=
  (exists_rootEquiv A W m n).choose_spec.1 v

/-- A coordinate descends to the base of the normal bundle. -/
theorem stageEquiv_X (n : ℕ) (i : Fin ((n+1)*W.val.card)) :
    stageEquiv A W m n (red[n] ⟨X i, (D).hasX n i⟩) = onBase A W L[m] n (X i) :=
  (exists_rootEquiv A W m n).choose_spec.2.1 i

/-- An integral equation divided by `Φₘ` becomes its degree-one class. -/
theorem stageEquiv_divided {n : ℕ} (f : relations A W n) :
    stageEquiv A W m n (red[n] ⟨divided s[m] f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) = equation A W L[m] f :=
  (exists_rootEquiv A W m n).choose_spec.2.2 f

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The coordinate
`Y_{p,i}` is the function `xᵢ`, independently of `p`. -/
theorem stageEquiv_label {n : ℕ} (p : Fin (n+1)) (i : Fin W.val.card) :
    stageEquiv A W m n (red[n] ⟨X idx(p,i), (D).hasX n _⟩) =
      algebraMap B[n] N[n] ((coefficients A W L[m] n).symm
        ((1 : L[m]) ⊗ₜ[ℤ] (W.val.equivFin.symm i).val)) := by
  rw [stageEquiv_X, ← coefficients_X A W L[m] p i, AlgEquiv.symm_apply_apply]
  rfl

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Evaluation of
the actual reduced fraction on an ambient vector gives `df(v)`. -/
theorem normalPoint_divided {n : ℕ} {T : Type} [CommRing T] [Algebra B[n] T]
    (v : Fin ((n+1)*W.val.card) → T) (f : relations A W n) :
    normalPoint I[n] v (stageEquiv A W m n (red[n] ⟨divided s[m] f.val,
      Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩)) =
      ∑ i, algebraMap B[n] T (Ideal.Quotient.mk I[n]
        (pderiv i (MvPolynomial.map (algebraMap ℤ L[m]) f.val))) * v i := by
  rw [stageEquiv_divided, equation, normalPoint_apply]
  rfl

section Naturality

variable {n l k : ℕ}

/-- The original substitution of blocks descends modulo the parameter. -/
def reducedSubst (α : Fin (n+1) → Fin (l+1)) : Q[n] →+* Q[l] :=
  Ideal.quotientMap J[l] ((D).subst α).toRingHom (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change (D).subst α (algebraMap V[m] _ t[m]) ∈ _
    rw [AlgHom.commutes]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- The map on the normal bundle algebras induced by any map of vertex
sets. The next formulas specify it on a generating set. -/
def normalSubst (α : Fin (n+1) → Fin (l+1)) : N[n] →+* N[l] :=
  (stageEquiv A W m l).toRingHom.comp
    ((reducedSubst A W m α).comp (stageEquiv A W m n).symm.toRingHom)

/-- The comparison commutes with the unreduced chart substitutions. -/
theorem normalSubst_stageEquiv (α : Fin (n+1) → Fin (l+1)) (z : (D).ring n) :
    normalSubst A W m α (stageEquiv A W m n (red[n] z)) =
      stageEquiv A W m l (red[l] ((D).subst α z)) := by
  change stageEquiv A W m l (reducedSubst A W m α
    ((stageEquiv A W m n).symm (stageEquiv A W m n (red[n] z)))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- Every substitution acts by relabelling on the whole base polynomial ring. -/
theorem normalSubst_onBase (α : Fin (n+1) → Fin (l+1)) (p : P[W,n,L[m]]) :
    normalSubst A W m α (onBase A W L[m] n p) =
      onBase A W L[m] l (rename (blockIndex α) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨v, rfl⟩ := residue_surjective m c
    rw [rename_C, ← stageEquiv_scalar, normalSubst_stageEquiv, AlgHom.commutes, stageEquiv_scalar]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X x i hx =>
    have h : (D).subst α ⟨X i, (D).hasX n i⟩ =
        ⟨X (blockIndex α i), (D).hasX l _⟩ := by
      apply Subtype.ext
      rw [PolynomialNerve.subst_val]
      exact rename_X _ _
    simp only [map_mul, hx, rename_X]
    rw [← stageEquiv_X, normalSubst_stageEquiv, h, stageEquiv_X]

/-- Once the two base rings are identified with the constant smooth
algebra, a simplex map acts as the identity on that algebra. -/
theorem normalSubst_coefficients (α : Fin (n+1) → Fin (l+1)) (x : L[m] ⊗[ℤ] A.obj) :
    normalSubst A W m α (algebraMap B[n] N[n] ((coefficients A W L[m] n).symm x)) =
      algebraMap B[l] N[l] ((coefficients A W L[m] l).symm x) := by
  let ev (j : ℕ) := (coefficients A W L[m] j).toAlgHom.comp (Ideal.Quotient.mkₐ L[m] I[j])
  have he : (ev l).comp (rename (blockIndex α)) = ev n := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [AlgHom.comp_apply, rename_X, blockIndex, Equiv.symm_apply_apply]
    exact (coefficients_X A W L[m] (α p) k).trans (coefficients_X A W L[m] p k).symm
  obtain ⟨q, rfl⟩ := (coefficients A W L[m] n).surjective x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [AlgEquiv.symm_apply_apply]
  refine (normalSubst_onBase A W m α f).trans ?_
  exact congrArg (algebraMap B[l] N[l]) ((coefficients A W L[m] l).eq_symm_apply.mpr
    (AlgHom.congr_fun he f))

/-- On conormal generators the map is induced by the very same renaming
of the integral equations. -/
theorem normalSubst_equation (α : Fin (n+1) → Fin (l+1)) (f : relations A W n) :
    normalSubst A W m α (equation A W L[m] f) =
      equation A W L[m] ⟨_, relations_map A W α f.property⟩ := by
  rw [← stageEquiv_divided, normalSubst_stageEquiv, ← stageEquiv_divided]
  apply congrArg (stageEquiv A W m l)
  apply congrArg red[l]
  apply Subtype.ext
  rw [PolynomialNerve.subst_val]
  change rename _ (divided _ f.val) = divided _ (rename _ f.val)
  rw [divided, divided, map_mul, rename_C, map_rename]

/-- Relabelling takes the entire base-changed ideal to the ideal in
the destination degree. -/
theorem relations_le_comap (α : Fin (n+1) → Fin (l+1)) :
    I[n] ≤ I[l].comap (rename (blockIndex α)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  change rename (blockIndex α) (MvPolynomial.map (algebraMap ℤ L[m]) f) ∈ I[l]
  rw [← map_rename]
  exact Ideal.mem_map_of_mem _ (relations_map A W α hf)

private theorem linear_smul {R : Type} [CommRing R] (I : Ideal R) (a : R) (x : I) :
    SymmetricAlgebra.ι (R ⧸ I) _ (I.toCotangent (a • x)) =
      algebraMap (R ⧸ I) (SymmetricAlgebra (R ⧸ I) I.Cotangent) (Ideal.Quotient.mk I a) *
        SymmetricAlgebra.ι (R ⧸ I) _ (I.toCotangent x) := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul (R ⧸ I) a, map_smul, Algebra.smul_def]
  rfl

local notation "lin[" n "]" => (SymmetricAlgebra.ι B[n] (Ideal.Cotangent I[n]))

/-- On the full conormal module, with arbitrary cyclotomic coefficients,
the simplex map is the induced map of ideals modulo their squares. -/
theorem normalSubst_cotangent (α : Fin (n+1) → Fin (l+1)) (x : I[n].Cotangent) :
    normalSubst A W m α (lin[n] x) =
      lin[l] (Ideal.mapCotangent I[n] I[l] (rename (blockIndex α)) (relations_le_comap A W m α) x) := by
  obtain ⟨⟨f, h⟩, rfl⟩ := I[n].toCotangent_surjective x
  let u := rename (R := L[m]) (blockIndex (e := W.val.card) α)
  let v : I[n] → I[l] := fun y => ⟨u y.val, relations_le_comap A W m α y.property⟩
  let F := normalSubst A W m α
  change F (lin[n] (I[n].toCotangent ⟨f, h⟩)) = lin[l] (I[l].toCotangent (v ⟨f, h⟩))
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    refine (normalSubst_equation A W m α ⟨p, hp⟩).trans ?_
    apply congrArg lin[l]
    apply congrArg I[l].toCotangent
    exact Subtype.ext (map_rename _ _ _)
  | zero =>
    have h0 : v 0 = 0 := Subtype.ext (map_zero u)
    change F (lin[n] (I[n].toCotangent 0)) = lin[l] (I[l].toCotangent (v 0))
    rw [h0, map_zero, map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb h k =>
    have hadd (x y) : v (x + y) = v x + v y := Subtype.ext (map_add u x.val y.val)
    change F (lin[n] (I[n].toCotangent (⟨a, ha⟩ + ⟨b, hb⟩))) =
      lin[l] (I[l].toCotangent (v (⟨a, ha⟩ + ⟨b, hb⟩)))
    simp only [hadd, map_add, h, k]
  | smul a b hb h =>
    have hv (y) : v (a • y) = u a • v y := Subtype.ext (map_mul u a y.val)
    have ha : F (algebraMap B[n] N[n] (Ideal.Quotient.mk _ a)) =
        algebraMap B[l] N[l] (Ideal.Quotient.mk _ (u a)) :=
      normalSubst_onBase A W m α a
    change F (lin[n] (I[n].toCotangent (a • (⟨b, hb⟩ : I[n])))) =
      lin[l] (I[l].toCotangent (v (a • (⟨b, hb⟩ : I[n]))))
    rw [hv, linear_smul, linear_smul, map_mul, ha, h]

private theorem stage_onto (z : N[n]) : ∃ y, stageEquiv A W m n (red[n] y) = z := by
  obtain ⟨x, rfl⟩ := (stageEquiv A W m n).surjective z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y, rfl⟩

/-- Identity on vertex sets acts as identity on the cone. -/
theorem normalSubst_id (n : ℕ) :
    normalSubst A W m (id : Fin (n+1) → _) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨y, rfl⟩ := stage_onto A W m z
  rw [normalSubst_stageEquiv, RingHom.id_apply]
  apply congrArg (stageEquiv A W m n)
  apply congrArg red[n]
  apply Subtype.ext
  have h : blockIndex (e := W.val.card) (id : Fin (n+1) → _) = id := by
    funext i
    simp only [blockIndex, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [PolynomialNerve.subst_val, h, rename_id_apply]

/-- Composition on vertex sets gives composition of the ring maps. -/
theorem normalSubst_comp (α : Fin (n+1) → Fin (l+1)) (β : Fin (l+1) → Fin (k+1)) :
    normalSubst A W m (β ∘ α) = (normalSubst A W m β).comp (normalSubst A W m α) := by
  apply RingHom.ext
  intro z
  obtain ⟨y, rfl⟩ := stage_onto A W m z
  rw [RingHom.comp_apply, normalSubst_stageEquiv, normalSubst_stageEquiv, normalSubst_stageEquiv]
  apply congrArg (stageEquiv A W m k)
  apply congrArg red[k]
  apply Subtype.ext
  have h : blockIndex (e := W.val.card) (β ∘ α) = blockIndex β ∘ blockIndex α := by
    funext i
    simp only [blockIndex, Function.comp_apply, Equiv.symm_apply_apply]
  rw [PolynomialNerve.subst_val, PolynomialNerve.subst_val, PolynomialNerve.subst_val,
    h, rename_rename]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The map of rings
between the two substituted normal parameters is translation by the
differential paired with the displacement of all the coordinates. -/
theorem normalSubst_translate (α β : Fin (n+1) → Fin (l+1)) (f : relations A W n) :
    normalSubst A W m β (equation A W L[m] f) =
      normalSubst A W m α (equation A W L[m] f) +
      ∑ i : Fin ((n+1)*W.val.card), normalSubst A W m α (onBase A W L[m] n
        (MvPolynomial.map (algebraMap ℤ L[m]) (pderiv i f.val))) *
        equation A W L[m] ⟨_, coordinate_difference A W α β i⟩ := by
  simp only [normalSubst_equation, normalSubst_onBase, ← map_rename]
  exact equation_translate A W L[m] α β f

end Naturality

section Scalars

/-- The canonical map from the cyclotomic field into the reduced chart.
It is defined by lifting scalars to the localization. -/
def fibreScalar (n : ℕ) : L[m] →+* Q[n] :=
  (residue m).liftOfSurjective (residue_surjective m)
    ⟨red[n].comp (algebraMap V[m] _), by
      rw [residue_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))⟩

/-- Lifting a residue scalar uses the given scalar action on the chart. -/
theorem fibreScalar_residue (n : ℕ) (v : V[m]) :
    fibreScalar A W m n (residue m v) = red[n] (algebraMap V[m] _ v) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

/-- The identification is an algebra isomorphism over the cyclotomic field. -/
def stageAlgEquiv (n : ℕ) :
    letI := (fibreScalar A W m n).toAlgebra
    letI := ((onBase A W L[m] n).comp C).toAlgebra
    Q[n] ≃ₐ[L[m]] N[n] := by
  letI := (fibreScalar A W m n).toAlgebra
  letI := ((onBase A W L[m] n).comp C).toAlgebra
  apply AlgEquiv.ofCommutes (stageEquiv A W m n)
  intro c
  obtain ⟨v, rfl⟩ := residue_surjective m c
  exact (congrArg (stageEquiv A W m n) (fibreScalar_residue A W m n v)).trans
    (stageEquiv_scalar A W m n v)

/-- The underlying map of the algebra equivalence is the computed ring map. -/
theorem stageAlgEquiv_apply (n : ℕ) (z : Q[n]) :
    stageAlgEquiv A W m n z = stageEquiv A W m n z := by rfl

end Scalars

section Translation

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The reduction of
`stageTranslation` presents the cone in degree `n` as a polynomial algebra
over the object cone, with one variable per label and successive edge. -/
def normalTranslation (n : ℕ) : MvPolynomial (Fin n × Fin W.val.card) N[0] ≃+* N[n] :=
  (reduce_translation t[m] (stageTranslation A W m n)
    (stageEquiv A W m 0) (stageEquiv A W m n)).choose

/-- The polynomial presentation agrees on every polynomial with applying
the original translation first and then passing to the normal bundle. -/
theorem normalTranslation_map (n : ℕ)
    (p : MvPolynomial (Fin n × Fin W.val.card) ((D).ring 0)) :
    normalTranslation A W m n
      (MvPolynomial.map ((stageEquiv A W m 0).toRingHom.comp red[0]) p) =
      stageEquiv A W m n (red[n] (stageTranslation A W m n p)) :=
  (reduce_translation t[m] (stageTranslation A W m n)
    (stageEquiv A W m 0) (stageEquiv A W m n)).choose_spec p

/-- The actual symbol from power descent is the initial label times
the successive translation variables in this polynomial presentation. -/
theorem normalTranslation_symbol (n : ℕ) (j : Fin (n+1) → Fin W.val.card) :
    normalTranslation A W m n
      (C (onBase A W L[m] 0 (X idx((0 : Fin (0+1)),j 0))) *
        ∏ i : Fin n, X (i,j i.succ)) =
      stageEquiv A W m n (red[n] (chartSymbol A W m n j)) := by
  rw [← stageTranslation_symbol, ← normalTranslation_map]
  apply congrArg (normalTranslation A W m n)
  simp only [map_mul, map_C, map_prod, RingHom.comp_apply, map_X]
  rw [← stageEquiv_X]
  rfl

local notation "initial(" n ")" => (fun _ : Fin (0+1) => (0 : Fin (n+1)))

private theorem translation_rules (n : ℕ) (s : K)
    (hs : s = algebraMap V[m] K t[m]) (ht : s ≠ 0) :
    let D' := chart V[m] A W s
    ∃ e : MvPolynomial (Fin n × Fin W.val.card) (D'.ring 0) ≃ₐ[V[m]] D'.ring n,
      (∀ z, e (C z) = D'.subst initial(n) z) ∧
      ∀ u, e (X u) = ⟨divided s (difference u), Algebra.subset_adjoin
        (Or.inr ⟨_, difference_mem A W u.1.castSucc u.1.succ u.2, rfl⟩)⟩ := by
  subst s
  intro D'
  refine ⟨translationEquiv A W _ ht n, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    rw [translationEquiv_apply, translation_C, PolynomialNerve.subst_val]
  · intro u
    rw [translationEquiv_apply]
    exact Subtype.ext (translation_X A W _ u)

/-- The normal coordinate of a displacement from vertex `p` to vertex `q`. -/
@[expose] def edge {n : ℕ} (p q : Fin (n+1)) (i : Fin W.val.card) : N[n] :=
  equation A W L[m] ⟨_, difference_mem A W p q i⟩

/-- The image of a single divided difference is the linear edge coordinate. -/
theorem stageEquiv_edge {n : ℕ} (p q : Fin (n+1)) (i : Fin W.val.card) :
    stageEquiv A W m n (red[n] ⟨divided s[m] (X idx(q,i) - X idx(p,i)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W p q i, rfl⟩)⟩) =
      edge A W m p q i :=
  stageEquiv_divided A W m ⟨_, difference_mem A W p q i⟩

/-- In the ambient tuple presentation the edge is the second velocity
minus the first. -/
theorem normalPoint_edge {n : ℕ} {T : Type} [CommRing T] [Algebra B[n] T]
    (v : Fin ((n+1)*W.val.card) → T) (p q : Fin (n+1)) (i : Fin W.val.card) :
    normalPoint I[n] v (edge A W m p q i) = v idx(q,i) - v idx(p,i) := by
  have h : X idx(q,i) - X idx(p,i) ∈ I[n] := by
    simpa only [map_sub, map_X] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℤ L[m]))
      (difference_mem A W p q i)
  refine Eq.trans ?_ (normalPoint_difference I[n] v _ _ h)
  apply congrArg (normalPoint I[n] v)
  apply congrArg (SymmetricAlgebra.ι B[n] _)
  apply congrArg I[n].toCotangent
  apply Subtype.ext
  change MvPolynomial.map _ (X idx(q,i) - X idx(p,i)) = _
  rw [map_sub, map_X, map_X]

/-- Under a simplex map both endpoints of a displacement are relabelled. -/
theorem normalSubst_edge {n l : ℕ} (α : Fin (n+1) → Fin (l+1)) (p q : Fin (n+1))
    (i : Fin W.val.card) :
    normalSubst A W m α (edge A W m p q i) = edge A W m (α p) (α q) i := by
  rw [edge, normalSubst_equation, edge]
  apply congrArg (equation A W L[m])
  apply Subtype.ext
  change rename (blockIndex α) (X idx(q,i) - X idx(p,i)) = X idx(α q,i) - X idx(α p,i)
  simp only [map_sub, rename_X, blockIndex, Equiv.symm_apply_apply]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. In normal coordinates
the explicit polynomial map from the initial vertex, sending each indeterminate
to its own linear edge coordinate, is bijective. -/
theorem edge_bijective (n : ℕ) :
    Function.Bijective (eval₂Hom (normalSubst A W m initial(n))
      (fun u : Fin n × Fin W.val.card => edge A W m u.1.castSucc u.1.succ u.2)) := by
  obtain ⟨e, hC, hX⟩ := translation_rules A W m n s[m]
    (IsScalarTower.algebraMap_apply S V[m] K _)
    ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ))
  obtain ⟨E, hE⟩ := reduce_translation t[m] e (stageEquiv A W m 0) (stageEquiv A W m n)
  let F := eval₂Hom (normalSubst A W m initial(n))
    (fun u : Fin n × Fin W.val.card => edge A W m u.1.castSucc u.1.succ u.2)
  have he : F = E.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨z, rfl⟩ := stage_onto A W m a
      have h := hE (C z)
      rw [map_C, hC] at h
      rw [show F = eval₂Hom _ _ from rfl, eval₂Hom_C, normalSubst_stageEquiv]
      exact h.symm
    · intro u
      have h := hE (X u)
      rw [map_X, hX] at h
      rw [show F = eval₂Hom _ _ from rfl, eval₂Hom_X']
      exact ((stageEquiv_edge A W m u.1.castSucc u.1.succ u.2).symm.trans h.symm)
  change Function.Bijective F
  rw [he]
  exact E.bijective

end Translation
end Masullo.ADII.Hab.PowerDescent.NormalCone
