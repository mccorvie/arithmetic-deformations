module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.Relative.FramedComplex

/-! Complete, Part I, Chapter 3.

ADII, Theorem 10.5.1. Pullback on de Rham complexes after scalar extension. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.NaturalForms

open CategoryTheory Masullo.ADII.Affine Masullo.ADII.Scholze
open scoped TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory

variable (k : Type) [CommRing k]

private def smoothOver (A : SmoothZ) : (smoothAlgebras k).FullSubcategory :=
  ⟨CommAlgCat.of k (k ⊗[ℤ] A.obj), by
    have : Algebra.Smooth ℤ A.obj := A.property
    exact (inferInstanceAs (Algebra.Smooth k (k ⊗[ℤ] A.obj)))⟩

private def pull {A B : SmoothZ} (f : A ⟶ B) : smoothOver k A ⟶ smoothOver k B :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom))

private def changeBase : SmoothZ ⥤ (smoothAlgebras k).FullSubcategory where
  obj := smoothOver k
  map := pull k
  map_id A := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id k k)
      (𝟙 A : A ⟶ A).hom.hom.toIntAlgHom = AlgHom.id k (k ⊗[ℤ] A.obj)
    ext
    rfl
  map_comp {A B C} f g := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id k k) (f ≫ g).hom.hom.toIntAlgHom =
      (Algebra.TensorProduct.map (AlgHom.id k k) g.hom.hom.toIntAlgHom).comp
        (Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom)
    ext
    rfl

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The ordinary de Rham functor after
base change to the chosen ring. -/
private def forms : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ where
  obj := deRhamComplexOver k
  map f := (exists_relDeRhamMap (pull k f)).exists.choose
  map_id A := by
    apply (exists_relDeRhamMap (pull k (𝟙 A))).unique
      (exists_relDeRhamMap (pull k (𝟙 A))).exists.choose_spec
    rw [show pull k (𝟙 A) = 𝟙 _ from (changeBase k).map_id A]
    intro n b x
    rfl
  map_comp f g := by
    apply (exists_relDeRhamMap (pull k (f ≫ g))).unique
      (exists_relDeRhamMap (pull k (f ≫ g))).exists.choose_spec
    intro n b x
    have hf := (exists_relDeRhamMap (pull k f)).exists.choose_spec n b x
    have hg := (exists_relDeRhamMap (pull k g)).exists.choose_spec n
      ((pull k f).hom.hom b) (fun i => (pull k f).hom.hom (x i))
    rw [show pull k (f ≫ g) = pull k f ≫ pull k g from (changeBase k).map_comp f g]
    exact (congrArg (fun y => ((exists_relDeRhamMap (pull k g)).exists.choose).f n y) hf).trans hg

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Pullback on a coefficient times an elementary wedge. -/
private theorem forms_map {A B : SmoothZ} (f : A ⟶ B) (n : ℕ) (b : k ⊗[ℤ] A.obj)
    (x : Fin n → k ⊗[ℤ] A.obj) :
    let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
    ((forms k).map f).f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
      (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
    g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
      (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i))) := by
  exact (exists_relDeRhamMap (pull k f)).exists.choose_spec n b x

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The functor of forms with the specified
object identifications and elementary pullback formula. -/
theorem exists_D :
    ∃ (D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (ω : ∀ A, D.obj A ≅ deRhamComplexOver k A),
      ∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
          v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
            (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
            g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i))) := by
  refine ⟨forms k, fun _ => Iso.refl _, ?_⟩
  intro A B f g v n b x
  exact forms_map k f n b x

end Masullo.ADII.Hab.NaturalForms
