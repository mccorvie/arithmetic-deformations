module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.Grp.Abelian
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Complete II.3.8.4.1, p. 211. Étale sections over products of two rings. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcProductSections
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u

section

private theorem pair_bijective {P X Y : AddCommGrpCat.{u+1}} (f : P ⟶ X) (g : P ⟶ Y)
    (h : IsLimit (BinaryFan.mk f g)) :
    Function.Bijective (fun x ↦ (f x, g x)) := by
  let h' := mapIsLimitOfPreservesOfIsLimit (forget AddCommGrpCat) f g h
  exact (h'.conePointUniqueUpToIso (Types.binaryProductLimit _ _)).toEquiv.bijective

variable (R S : Type u) [CommRing R] [CommRing S]

private noncomputable def productLimit :
    IsLimit (BinaryFan.mk (Scheme.Spec.map (CommRingCat.ofHom (RingHom.fst R S)).op).op
      (Scheme.Spec.map (CommRingCat.ofHom (RingHom.snd R S)).op).op) := by
  let c := BinaryCofan.mk (Spec.map (CommRingCat.ofHom (RingHom.fst R S)))
    (Spec.map (CommRingCat.ofHom (RingHom.snd R S)))
  have : IsIso ((coprodIsCoprod (Spec (CommRingCat.of R)) (Spec (CommRingCat.of S))).desc c) :=
    inferInstanceAs (IsIso (coprodSpec R S))
  exact BinaryCofan.IsColimit.op (IsColimit.ofPointIso (t := c) (coprodIsCoprod _ _))

end

variable (m : ℕ) (A : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1})
    (R S : Type u) [CommRing R] [CommRing S]

private noncomputable def sectionsLimit :
    IsLimit (BinaryFan.mk (A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.fst R S)).op).op)
      (A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.snd R S)).op).op)) := by
  have h := A.property.of_le Scheme.zariskiTopology_le_etaleTopology
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at h
  have : PreservesLimitsOfShape (Discrete WalkingPair) (A.obj ⋙ forget AddCommGrpCat) :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := A.obj ⋙ forget AddCommGrpCat) h
  apply isLimitOfReflectsOfMapIsLimit (forget AddCommGrpCat)
  exact mapIsLimitOfPreservesOfIsLimit (A.obj ⋙ forget AddCommGrpCat) _ _ (productLimit R S)

/-- Sections on the spectrum of a product ring are determined freely by the two restrictions. -/
public theorem bijective :
    Function.Bijective (fun x ↦
      (A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.fst R S)).op).op x,
       A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.snd R S)).op).op x)) :=
  pair_bijective _ _ (sectionsLimit A R S)

/-- The same two restrictions identify the subgroup killed by `m` with the product of
the corresponding subgroups. -/
public theorem torsion_bijective :
    Function.Bijective (fun x ↦
      ((TorsionTotal.torsion m _).map
        (A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.fst R S)).op).op) x,
       (TorsionTotal.torsion m _).map
        (A.obj.map (Scheme.Spec.map (CommRingCat.ofHom (RingHom.snd R S)).op).op) x)) := by
  exact pair_bijective _ _ (mapIsLimitOfPreservesOfIsLimit (TorsionTotal.torsion m _) _ _
    (sectionsLimit A R S))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcProductSections
