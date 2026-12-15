module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Reduction
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Termwise change of coefficients for normalized cochains

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1530–1533).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7946–7949).

The joint kernels of the codegeneracies split by the dual Dold–Kan projector.
An additive functor preserves this splitting. Flatness will be needed when
passing from derived extension of scalars to termwise extension.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PeriodNormalization

open CategoryTheory Limits AlgebraicTopology DoldKan Opposite
open scoped Simplicial

variable {R T : Type} [CommRing R] [CommRing T]

section Normalization

variable (X : CosimplicialObject (ModuleCat.{0} R))

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Normalized terms for a
cosimplicial module over any coefficient ring, including degree zero. -/
@[expose] def jointKernel : (n : ℕ) → Submodule R (X.obj ⦋n⦌)
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+1), LinearMap.ker (X.σ i).hom

/-- The embedding of the joint kernel into all cochains of that degree. -/
@[expose] def inclusion (n : ℕ) :
    ModuleCat.of R (jointKernel X n) ⟶ X.obj ⦋n⦌ :=
  ModuleCat.ofHom (jointKernel X n).subtype

private instance monoInclusion (n : ℕ) : Mono (inclusion X n) :=
  (ModuleCat.mono_iff_injective _).mpr (jointKernel X n).injective_subtype

private def projector (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    projector X n x ∈ jointKernel X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    have hz : projector X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom hz x

private theorem inclusion_projector (n : ℕ) :
    inclusion X n ≫ projector X n = inclusion X n := by
  have hv : DegeneraciesVanish (X := X.op) (n := n) (inclusion X n).op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : inclusion X (n+1) ≫ X.σ i = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hx := x.property
        simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hx
        exact hx i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n)
    (inclusion X n).op).mp hv
  have he := congrArg (· ≫ (inclusion X n).op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

private def projection (n : ℕ) : X.obj ⦋n⦌ ⟶ ModuleCat.of R (jointKernel X n) :=
  ModuleCat.ofHom ((projector X n).hom.codRestrict _ (projector_mem X n))

private theorem projection_inclusion (n : ℕ) :
    projection X n ≫ inclusion X n = projector X n := rfl

private theorem inclusion_projection (n : ℕ) :
    inclusion X n ≫ projection X n = 𝟙 _ := by
  rw [← cancel_mono (inclusion X n), Category.assoc, projection_inclusion,
    inclusion_projector, Category.id_comp]

private theorem projector_d (n : ℕ) :
    projector X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

/-- The alternating coface sum preserves the joint kernel. -/
theorem d_mem (n : ℕ) (x : jointKernel X n) :
    AlternatingCofaceMapComplex.objD X n x.val ∈ jointKernel X (n+1) := by
  have he : inclusion X n ≫ AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) =
      inclusion X n ≫ AlternatingCofaceMapComplex.objD X n := by
    rw [← projector_d, ← Category.assoc, inclusion_projector]
  exact (ConcreteCategory.congr_hom he x) ▸
    projector_mem X (n+1) (AlternatingCofaceMapComplex.objD X n x.val)

/-- The restriction of the alternating sum of cofaces, with first sign positive. -/
@[expose] def normalizedD (n : ℕ) :
    ModuleCat.of R (jointKernel X n) ⟶ ModuleCat.of R (jointKernel X (n+1)) :=
  ModuleCat.ofHom (((inclusion X n ≫ AlternatingCofaceMapComplex.objD X n).hom).codRestrict
    _ (d_mem X n))

private theorem normalizedD_inclusion (n : ℕ) :
    normalizedD X n ≫ inclusion X (n+1) =
      inclusion X n ≫ AlternatingCofaceMapComplex.objD X n := rfl

/-- Consecutive normalized differentials compose to zero. -/
theorem normalizedD_sq (n : ℕ) : normalizedD X n ≫ normalizedD X (n+1) = 0 := by
  rw [← cancel_mono (inclusion X (n+2)), Category.assoc, normalizedD_inclusion,
    ← Category.assoc, normalizedD_inclusion, Category.assoc,
    AlternatingCofaceMapComplex.d_squared, Limits.comp_zero, Limits.zero_comp]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Normalized cochains with
coefficients in modules, formed after changing the cosimplicial terms. -/
@[expose] def normalizedComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (jointKernel X n))
    (normalizedD X) (normalizedD_sq X)

private theorem complex_d (n : ℕ) :
    (normalizedComplex X).d n (n+1) = normalizedD X n :=
  CochainComplex.of_d _ (normalizedD X) n

end Normalization

section Functoriality

variable {X Y : CosimplicialObject (ModuleCat.{0} R)} (f : X ⟶ Y)

/-- Cosimplicial maps take joint kernels to joint kernels. -/
theorem map_mem (n : ℕ) (x : jointKernel X n) :
    f.app ⦋n⦌ x.val ∈ jointKernel Y n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro i
    refine (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ i)).symm x.val).trans ?_
    change f.app ⦋n⦌ ((X.σ i).hom x.val) = 0
    rw [hx i, map_zero]

/-- Degreewise restriction of a cosimplicial map. -/
@[expose] def mapTerm (n : ℕ) :
    ModuleCat.of R (jointKernel X n) ⟶ ModuleCat.of R (jointKernel Y n) :=
  ModuleCat.ofHom ((inclusion X n ≫ f.app ⦋n⦌).hom.codRestrict _ (map_mem f n))

private theorem mapTerm_inclusion (n : ℕ) :
    mapTerm f n ≫ inclusion Y n = inclusion X n ≫ f.app ⦋n⦌ := rfl

private theorem mapTerm_comm (n : ℕ) :
    mapTerm f n ≫ normalizedD Y n = normalizedD X n ≫ mapTerm f (n+1) := by
  have hd : f.app ⦋n⦌ ≫ AlternatingCofaceMapComplex.objD Y n =
      AlternatingCofaceMapComplex.objD X n ≫ f.app ⦋n+1⦌ := by
    have hc := (AlternatingCofaceMapComplex.map f).comm n (n+1)
    simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d] at hc
    exact hc
  rw [← cancel_mono (inclusion Y (n+1)), Category.assoc, normalizedD_inclusion,
    ← Category.assoc, mapTerm_inclusion, Category.assoc, hd, Category.assoc,
    mapTerm_inclusion, ← Category.assoc (normalizedD X n), normalizedD_inclusion, Category.assoc]

/-- The cochain map acts by restricting each component. -/
@[expose] def normalizedMap : normalizedComplex X ⟶ normalizedComplex Y :=
  CochainComplex.ofHom (mapTerm f) (fun n => by
    rw [complex_d, complex_d]
    exact (mapTerm_comm f n).symm)

/-- The two inclusions intertwine the normalized map and the original map. -/
theorem normalizedMap_inclusion (n : ℕ) :
    (normalizedMap f).f n ≫ inclusion Y n = inclusion X n ≫ f.app ⦋n⦌ := rfl

/-- Normalization of cosimplicial modules, functorial in the cosimplicial module. -/
@[expose] def moduleNormalization (R : Type) [CommRing R] :
    CosimplicialObject (ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj := normalizedComplex
  map := normalizedMap
  map_id X := by
    ext n : 1
    rfl
  map_comp {X Y Z} f g := by
    ext n : 1
    rfl

end Functoriality

section Change

variable (G : ModuleCat.{0} R ⥤ ModuleCat.{0} T) [G.Additive]
  (X : CosimplicialObject (ModuleCat.{0} R))

private theorem map_projector (n : ℕ) : G.map (projector X n) = projector (X ⋙ G) n :=
  (congrArg Quiver.Hom.unop (map_PInfty_f G.op X.op n)).symm

private theorem map_d (n : ℕ) :
    G.map (AlternatingCofaceMapComplex.objD X n) =
      AlternatingCofaceMapComplex.objD (X ⋙ G) n := by
  simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

-- These are two splittings of the same idempotent in the target module.
private def termIso (n : ℕ) :
    G.obj (ModuleCat.of R (jointKernel X n)) ≅ ModuleCat.of T (jointKernel (X ⋙ G) n) where
  hom := G.map (inclusion X n) ≫ projection (X ⋙ G) n
  inv := inclusion (X ⋙ G) n ≫ G.map (projection X n)
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (projection _ _), projection_inclusion, ← map_projector,
      ← G.map_comp, ← G.map_comp, ← Category.assoc, inclusion_projector, inclusion_projection,
      G.map_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (G.map (projection _ _)), ← G.map_comp,
      projection_inclusion, map_projector, ← Category.assoc, inclusion_projector,
      inclusion_projection]

private theorem termIso_inclusion (n : ℕ) :
    (termIso G X n).hom ≫ inclusion (X ⋙ G) n = G.map (inclusion X n) := by
  rw [termIso, Category.assoc, projection_inclusion, ← map_projector, ← G.map_comp,
    inclusion_projector]

private theorem termIso_comm (n : ℕ) :
    (termIso G X n).hom ≫ normalizedD (X ⋙ G) n =
      G.map (normalizedD X n) ≫ (termIso G X (n+1)).hom := by
  rw [← cancel_mono (inclusion (X ⋙ G) (n+1)), Category.assoc, normalizedD_inclusion,
    ← Category.assoc, termIso_inclusion, ← map_d, ← G.map_comp, ← normalizedD_inclusion,
    Category.assoc, termIso_inclusion, ← G.map_comp]

private def complexIso :
    (G.mapHomologicalComplex (.up ℕ)).obj (normalizedComplex X) ≅
      normalizedComplex (X ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (termIso G X) (by
    intro n m hnm
    obtain rfl : n+1 = m := hnm
    change _ ≫ (normalizedComplex (X ⋙ G)).d n (n+1) =
      G.map ((normalizedComplex X).d n (n+1)) ≫ _
    rw [complex_d, complex_d]
    exact termIso_comm G X n)

private theorem termIso_natural {Y : CosimplicialObject (ModuleCat.{0} R)} (f : X ⟶ Y) (n : ℕ) :
    G.map (mapTerm f n) ≫ (termIso G Y n).hom =
      (termIso G X n).hom ≫ mapTerm (Functor.whiskerRight f G) n := by
  rw [← cancel_mono (inclusion (Y ⋙ G) n), Category.assoc, termIso_inclusion, ← G.map_comp,
    mapTerm_inclusion, G.map_comp, Category.assoc, mapTerm_inclusion, ← Category.assoc,
    termIso_inclusion]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Applying an additive functor to
the normalized complex is naturally isomorphic to normalizing after
applying the functor in each simplex degree. -/
def moduleNormalizationIso :
    moduleNormalization R ⋙ G.mapHomologicalComplex (.up ℕ) ≅
      (Functor.whiskeringRight SimplexCategory _ _).obj G ⋙ moduleNormalization T :=
  NatIso.ofComponents (complexIso G) (by
    intro X Y f
    ext n : 1
    exact termIso_natural G X f n)

/-- On the ambient terms the comparison is just the image of the inclusion. -/
theorem moduleNormalizationIso_inclusion (n : ℕ) :
    ((moduleNormalizationIso G).hom.app X).f n ≫ inclusion (X ⋙ G) n =
      G.map (inclusion X n) :=
  termIso_inclusion G X n

end Change

section Affine

open _root_.Masullo.ADII.Affine

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "U" => Affine.Comparison.underlying
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

-- The source is the existing normalization of cosimplicial algebras in §7.
private def affineTermIso (n : ℕ) :
    (normalize D).X n ≅ ModuleCat.of Sh (jointKernel (D ⋙ U) n) :=
  (LinearEquiv.ofEq (normalizedTerm D n) (jointKernel (D ⋙ U) n) (by cases n <;> rfl)).toModuleIso

private theorem affineTermIso_comm (n : ℕ) :
    (affineTermIso D n).hom ≫ normalizedD (D ⋙ U) n =
      (normalize D).d n (n+1) ≫ (affineTermIso D (n+1)).hom := by
  have hd : (normalize D).d n (n+1) =
      ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1)) (differential D n) :=
    CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm D j))
      (fun j => ModuleCat.ofHom (differential D j)) n
  rw [hd, ← cancel_mono (inclusion (D ⋙ U) (n+1)), Category.assoc, normalizedD_inclusion]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul]
  rfl

private def affineComplexIso : normalize D ≅ normalizedComplex (D ⋙ U) :=
  HomologicalComplex.Hom.isoOfComponents (affineTermIso D) (by
    intro n m hnm
    obtain rfl : n+1 = m := hnm
    rw [complex_d]
    exact affineTermIso_comm D n)

private def affineIso : normalization ≅ (W) ⋙ moduleNormalization Sh :=
  NatIso.ofComponents affineComplexIso (by
    intro D E f
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact normalizeMap_apply_val f n x)

variable (G : ModuleCat.{0} Sh ⥤ ModuleCat.{0} T) [G.Additive]

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102, lines 7946–7949. On the
actual normalization functor of §7, change coefficients before normalizing
by first taking the underlying modules in each cosimplicial degree. -/
def affineNormalizationIso :
    normalization ⋙ G.mapHomologicalComplex (.up ℕ) ≅
      (W) ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj G ⋙ moduleNormalization T :=
  Functor.isoWhiskerRight affineIso (G.mapHomologicalComplex (.up ℕ)) ≪≫
    Functor.isoWhiskerLeft (W) (moduleNormalizationIso G)

/-- The comparison is the canonical map from the changed joint kernel to
the joint kernel of the changed maps. Its composite with inclusion is the
image of the original subtype map. -/
theorem affineNormalizationIso_inclusion (n : ℕ) :
    ((affineNormalizationIso G).hom.app D).f n ≫ inclusion ((D ⋙ U) ⋙ G) n =
      G.map (ModuleCat.ofHom (X := (normalize D).X n) (Y := (D ⋙ U).obj ⦋n⦌)
        (normalizedTerm D n).subtype) := by
  change (G.map (affineTermIso D n).hom ≫ (termIso G (D ⋙ U) n).hom) ≫ _ = _
  rw [Category.assoc, termIso_inclusion, ← G.map_comp]
  rfl

end Affine
end Masullo.ADII.Hab.PeriodNormalization
