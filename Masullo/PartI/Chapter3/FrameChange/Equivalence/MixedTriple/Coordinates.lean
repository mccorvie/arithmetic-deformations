module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Scalars
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! ADII v1 (9.5.2), pp. 31–32. Test integrality by scalar coordinates
on a finite projective module. The coefficients are taken on the source
of specialization, so any endomorphism fixing a vector fixes them too.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct

variable {A B C L : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]

section Coordinates

variable (a : A →+* B) (M : ModuleCat.{0} A) (l : M →ₗ[A] A)

private def scalarMap : M ⟶ (restrictScalars a).obj (ModuleCat.of B B) :=
  ModuleCat.ofHom (X := M) (Y := (restrictScalars a).obj (ModuleCat.of B B))
    { toFun := fun x => a (l x)
      map_add' := fun x y => by rw [map_add, map_add]; rfl
      map_smul' := fun s x => by rw [map_smul, smul_eq_mul, map_mul]; rfl }

/-- The coefficient of an extended vector against a linear functional. -/
public def coordinate : (extendScalars a).obj M ⟶ ModuleCat.of B B :=
  ((extendRestrictScalarsAdj a).homEquiv M (ModuleCat.of B B)).symm (scalarMap a M l)

/-- Evaluation of a coefficient on a generator. -/
public theorem coordinate_gen (x : M) : coordinate a M l (gen a M x) = a (l x) :=
  congrArg (fun z => z x) (((extendRestrictScalarsAdj a).homEquiv M (ModuleCat.of B B)).apply_symm_apply
    (scalarMap a M l))

/-- Scalar extension carries each coefficient to its image in the target. -/
public theorem coordinate_change (f : B →+* C) {b : A →+* C} (ha : f.comp a = b)
    (x : (extendScalars a).obj M) :
    coordinate b M l (changeScalars f ha M x) = f (coordinate a M l x) := by
  let w : ModuleCat.of B B ⟶ (restrictScalars f).obj (ModuleCat.of C C) :=
    ModuleCat.ofHom (X := ModuleCat.of B B) (Y := (restrictScalars f).obj (ModuleCat.of C C))
      { toFun := fun y => f y
        map_add' := fun y z => map_add f y z
        map_smul' := fun s y => map_mul f s y }
  have he : push f ha M ≫ (restrictScalars f).map (coordinate b M l) = coordinate a M l ≫ w := by
    apply ExtendScalars.hom_ext
    intro v
    change coordinate b M l (push f ha M (gen a M v)) = f (coordinate a M l (gen a M v))
    rw [push_gen, coordinate_gen, coordinate_gen]
    exact (RingHom.congr_fun ha _).symm
  exact congrArg (fun k => k x) he

end Coordinates

section Ordinary

variable [Algebra A C] [Algebra A L] {M : Type} [AddCommGroup M] [Module A M]

private def coord (C : Type) [CommRing C] [Algebra A C] (l : M →ₗ[A] A) :
    C ⊗[A] M →ₗ[A] C :=
  (TensorProduct.rid A C).toLinearMap ∘ₗ l.lTensor C

private theorem coord_map (j : L →ₐ[A] C) (l : M →ₗ[A] A) (x : L ⊗[A] M) :
    coord C l (j.toLinearMap.rTensor M x) = j (coord L l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [coord, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem coord_pi {n : ℕ} (g : M →ₗ[A] Fin n → A) (i : Fin n) (x : C ⊗[A] M) :
    TensorProduct.rid A C ((TensorProduct.piRight A A C (fun _ : Fin n => A)
        (g.lTensor C x)) i) = coord C ((LinearMap.proj i) ∘ₗ g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, map_add, map_add, hx, hy]

private theorem coord_proj {n : ℕ} (i : Fin n) (x : C ⊗[A] (Fin n → A)) :
    TensorProduct.rid A C ((TensorProduct.piRight A A C (fun _ : Fin n => A) x) i) =
      coord C (LinearMap.proj i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add x y hx hy => rw [map_add, Pi.add_apply, map_add, map_add, hx, hy]

private theorem coord_ext {n : ℕ} {x y : C ⊗[A] (Fin n → A)}
    (h : ∀ i, coord C (LinearMap.proj i) x = coord C (LinearMap.proj i) y) : x = y := by
  apply (TensorProduct.piRight A A C (fun _ : Fin n => A)).injective
  funext i
  apply (TensorProduct.rid A C).injective
  rw [coord_proj, coord_proj, h]

private theorem integral_of_coords [Module.Finite A M] [Module.Projective A M]
    (j : L →ₐ[A] C) (x : C ⊗[A] M) (hx : ∀ l : M →ₗ[A] A, ∃ b, coord C l x = j b) :
    ∃ y : L ⊗[A] M, x = j.toLinearMap.rTensor M y := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  choose y hy using fun i : Fin n => hx ((LinearMap.proj i) ∘ₗ g)
  let z := (TensorProduct.piRight A A L (fun _ : Fin n => A)).symm
    (fun i => (TensorProduct.rid A L).symm (y i))
  have hz (i : Fin n) : coord L (LinearMap.proj i) z = y i := by
    rw [← coord_proj]
    unfold z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have he : g.lTensor C x = j.toLinearMap.rTensor (Fin n → A) z := by
    apply coord_ext
    intro i
    rw [coord_map, hz, ← hy]
    rw [← coord_proj, coord_pi]
  refine ⟨f.lTensor L z, ?_⟩
  have hcomm (t : L ⊗[A] (Fin n → A)) :
      j.toLinearMap.rTensor M (f.lTensor L t) =
      f.lTensor C (j.toLinearMap.rTensor (Fin n → A) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  rw [hcomm, ← he, ← LinearMap.lTensor_comp_apply, hfg, LinearMap.lTensor_id_apply]

private theorem coord_tensorIso (r : A →+* C) (hr : r = algebraMap A C)
    (M : ModuleCat.{0} A) (l : M →ₗ[A] A) (x : C ⊗[A] M) :
    coordinate r M l ((tensorIso r hr M).hom x) = coord C l x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    unfold coord
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul,
      tensorIso_gen, map_smul, coordinate_gen]
    change c * r (l v) = l v • c
    rw [Algebra.smul_def, hr, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A finite projective vector on the overlap comes from the integral
lattice iff the specialized scalar coefficients do. No basis is chosen. -/
public theorem lattice_iff (a : A →+* B) (M : ModuleCat.{0} A)
    [Module.Finite A M] [Module.Projective A M] (f : B →+* C)
    (r : A →+* C) (ha : f.comp a = r) (hr : r = algebraMap A C)
    (j : L →ₐ[A] C) (w : (extendScalars a).obj M) (x : C ⊗[A] M)
    (hw : changeScalars f ha M w = (tensorIso r hr M).hom x) :
    (∃ y : L ⊗[A] M, x = j.toLinearMap.rTensor M y) ↔
    ∀ l : M →ₗ[A] A, ∃ b, f (coordinate a M l w) = j b := by
  have hc (l : M →ₗ[A] A) : f (coordinate a M l w) = coord C l x := by
    rw [← coordinate_change a M l f ha, hw, coord_tensorIso]
  constructor
  · rintro ⟨y, rfl⟩ l
    exact ⟨_, (hc l).trans (coord_map j l y)⟩
  · exact fun h => integral_of_coords j x fun l => by rw [← hc l]; exact h l

end Ordinary
end Masullo.ADII.Scholze.MixedTriple
