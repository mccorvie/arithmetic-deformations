module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Operators

/-!
# Comparison of the cochain complexes on a fixed frame

ADII v1, equation (9.3.1), p. 27. Complete, equation (I.3.5.5.2), p. 108.
The direction here goes from relative forms to the relative Aomoto–Jackson complex.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory KaehlerDifferential
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h

namespace Precision
variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)
variable {B : Type} [CommRing B] (f : Ah(R) →+* B) (q : ℚ →+* B)
    (m : ℕ)
local notation "c" => RingHom.comp f (constIncl R)
local notation "V" => Functor.obj (ModuleCat.extendScalars c) (ModuleCat.of R E)
local notation "Y" => relCoeff R E
local notation "W" => Functor.obj (ModuleCat.extendScalars f) Y
local notation "J(" p ")" => (Fin p ↪o Fin e)
local notation "Ω₀(" p ")" => HomologicalComplex.X (deRhamComplex R E) p
local notation "Λ₀(" p ")" => ModuleCat.of Ah(R) (J(p) → Y)
local notation "EC(" a ")" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars a) (ComplexShape.up ℕ)

/-- The set of indices of an increasing exterior symbol. -/
@[expose] def indices {p : ℕ} (I : J(p)) : Finset (Fin e) := Finset.univ.image I

private theorem omitted {p : ℕ} (I : J(p + 1)) (j : Fin (p + 1)) :
    I j ∉ indices (j.succAboveOrderEmb.trans I) ∧
      indices I = insert (I j) (indices (j.succAboveOrderEmb.trans I)) := by
  constructor
  · intro hj
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hj
    exact j.succAbove_ne a (I.injective ha)
  · ext b
    constructor
    · intro hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      by_cases hk : k = j
      · exact Finset.mem_insert.mpr (.inl (congrArg I hk))
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hk
        exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _, congrArg I ha⟩))
    · intro hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨j.succAbove a, Finset.mem_univ _, rfl⟩

private def entries (s : Finset (Fin e)) (hf : f H(R) ^ m = 0) :
    ↥(V) ≃ₗ[B] ↥(W) :=
  (LinearEquiv.ofBijective (wedge L c q (f H(R)) m s)
    ((Module.End.isUnit_iff _).mp (wedge_isUnit L c q _ m hf s))).trans
      (constantsIso E f m hf).toLinearEquiv

/-- The degreewise comparison, in increasing exterior coordinates. -/
def degreeIso (hf : f H(R) ^ m = 0) (p : ℕ) :
    (ModuleCat.extendScalars c).obj Ω₀(p) ≅ (ModuleCat.extendScalars f).obj Λ₀(p) :=
  (ModuleCat.extendScalars c).mapIso
      ((L.formsBasis p).equivFun.restrictScalars R).toModuleIso ≪≫
    ((array c (ModuleCat.of R E) J(p)).trans
      ((LinearEquiv.piCongrRight (fun I : J(p) => entries L f q m (indices I) hf)).trans
        (array f Y J(p)).symm)).toModuleIso

/-- Compute the comparison on the coefficient of one exterior basis vector. -/
theorem degreeIso_gen (hf : f H(R) ^ m = 0) (p : ℕ) (ω : ⋀[E]^p (Ω[E⁄R])) (I : J(p)) :
    array f Y J(p) ((degreeIso L f q m hf p).hom (gen c Ω₀(p) ω)) I =
      (constantsIso E f m hf).hom (wedge L c q (f H(R)) m (indices I)
        (gen c (ModuleCat.of R E) ((L.formsBasis p).repr ω I))) := by
  let u := ((L.formsBasis p).equivFun.restrictScalars R).toModuleIso
  let w := LinearEquiv.piCongrRight (fun K : J(p) => entries L f q m (indices K) hf)
  change array f Y J(p) ((array f Y J(p)).symm
    (w (array c (ModuleCat.of R E) J(p) ((ModuleCat.extendScalars c).map u.hom
      (gen c Ω₀(p) ω))))) I = _
  rw [LinearEquiv.apply_symm_apply]
  erw [map_gen c u.hom ω, array_gen]
  rfl

private theorem rel_apply (p : ℕ) (x : J(p) → Y) (I : J(p + 1)) :
    (L.relDifferential p) x I = ∑ j : Fin (p + 1), (-1 : ℤ) ^ j.val •
      (L.relPartialBase (I j)) (x (j.succAboveOrderEmb.trans I)) := by
  have he : (L.relDifferential p).hom x I = ∑ j : Fin (p + 1), (((-1 : ℤ) ^ j.val) •
      ((L.relPartialBase (I j)).hom.comp (LinearMap.proj (R := Ah(R))
        (φ := fun _ => relCoeff R E) (j.succAboveOrderEmb.trans I)))) x :=
    LinearMap.sum_apply _ _ _
  exact he

private theorem rel_array (p : ℕ) (I : J(p + 1))
    (v : (ModuleCat.extendScalars f).obj Λ₀(p)) :
    array f Y J(p + 1) ((ModuleCat.extendScalars f).map (L.relDifferential p) v) I =
      ∑ j : Fin (p + 1), (-1 : ℤ) ^ j.val •
        (ModuleCat.extendScalars f).map (L.relPartialBase (I j))
          (array f Y J(p) v (j.succAboveOrderEmb.trans I)) := by
  induction v using gen_induction f Λ₀(p) with
  | ht b x =>
    simp only [map_smul, Pi.smul_apply]
    let a : J(p) → Y := x
    erw [map_gen f (L.relDifferential p) x, array_gen f Y a,
      array_gen f Y ((L.relDifferential p) x)]
    dsimp only
    erw [rel_apply L p a I, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, smul_comm, map_gen]
  | ha x y hx hy =>
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, hx, hy]

private theorem entry_step (hf : f H(R) ^ m = 0) (p : ℕ) (I : J(p + 1)) (j : Fin (p + 1))
    (x : E) :
    (ModuleCat.extendScalars f).map (L.relPartialBase (I j))
        ((constantsIso E f m hf).hom (wedge L c q (f H(R)) m
          (indices (j.succAboveOrderEmb.trans I)) (gen c (ModuleCat.of R E) x))) =
      (constantsIso E f m hf).hom (wedge L c q (f H(R)) m (indices I)
        (gen c (ModuleCat.of R E) (L.differentialBasis.coord (I j) (D R E x)))) := by
  obtain ⟨hi, he⟩ := omitted I j
  have hd := DFunLike.congr_fun (deriv_wedge L c q (f H(R)) m _ hi).eq
    (gen c (ModuleCat.of R E) x)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, extendEnd_gen] at hd
  rw [jackson_factor L q f, hd, he, wedge_insert L _ _ _ _ _ hi, mul_apply_eq_comp,
    ← ordinary_apply]
  rfl

private theorem chain_gen (hf : f H(R) ^ m = 0) (p : ℕ) (ω : ⋀[E]^p (Ω[E⁄R])) :
    (ModuleCat.extendScalars f).map (L.relDifferential p)
        ((degreeIso L f q m hf p).hom (gen c Ω₀(p) ω)) =
      (degreeIso L f q m hf (p + 1)).hom
        (gen c Ω₀(p + 1) (deRhamDifferential (A := R) p ω)) := by
  apply (array f Y J(p + 1)).injective
  funext I
  rw [rel_array, degreeIso_gen, deRhamDifferential_coord, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [degreeIso_gen, map_zsmul, map_zsmul, map_zsmul]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (entry_step L f q m hf p I j _)

private theorem rel_d (p : ℕ) : L.relComplex.d p (p + 1) = L.relDifferential p :=
  CochainComplex.of_d (fun n => ModuleCat.of Ah(R) (J(n) → Y)) L.relDifferential p

private theorem degree_comm (hf : f H(R) ^ m = 0) (p r : ℕ)
    (hpr : (ComplexShape.up ℕ).Rel p r) :
    (degreeIso L f q m hf p).hom ≫ ((EC(f)).obj L.relComplex).d p r =
      ((EC(c)).obj (deRhamComplex R E)).d p r ≫ (degreeIso L f q m hf r).hom := by
  obtain rfl : p + 1 = r := hpr
  change _ ≫ (ModuleCat.extendScalars f).map (L.relComplex.d p (p + 1)) =
    (ModuleCat.extendScalars c).map ((deRhamComplex R E).d p (p + 1)) ≫ _
  rw [rel_d, deRhamComplex_d]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (chain_gen L f q m hf p x).trans
    (congrArg (degreeIso L f q m hf (p + 1)).hom
      (map_gen c (ModuleCat.ofHom (deRhamDifferential (A := R) p)) x).symm)

/-- Paper: Complete equation (I.3.5.5.2), p. 108. Cochain comparison on a
fixed frame, for rational scalars killing `h^m`. -/
def cochainIso (hf : f H(R) ^ m = 0) :
    (EC(c)).obj (deRhamComplex R E) ≅ (EC(f)).obj L.relComplex :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso L f q m hf) (degree_comm L f q m hf)

/-- The components of the cochain map are the degreewise Taylor maps. -/
theorem cochainIso_f (hf : f H(R) ^ m = 0) (p : ℕ) :
    (cochainIso L f q m hf).hom.f p = (degreeIso L f q m hf p).hom := by rfl

end Precision

end Masullo.ADII.Scholze.RelFrame
