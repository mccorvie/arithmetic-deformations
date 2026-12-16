module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCycles
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCochains
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericEdge
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.4.1. The integral map into generic total cochains
with precisely the source of the fixed-point comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory Limits HomologicalComplex₂ CochainComplex AlgebraicTopology
open Preadditive TauCeti PrimeComparison ArtinSchreier
attribute [local instance] AffineCris.cochainSigns
universe u

section
local notation "upN" => ComplexShape.up ℕ
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
local notation "row" => Functor.mapHomologicalComplex (single₀ V) upN

/-- Put a complex in the bottom row of a double complex and totalize. -/
public def bottom (G : CochainComplex V ℕ) : G ⟶ total ((row).obj G) upN := by
  let B : HomologicalComplex₂ V upN upN := (row).obj G
  refine CochainComplex.ofHom (fun n ↦ B.ιTotal upN n 0 n rfl) (fun n ↦ ?_)
  symm
  have hd : (B.X n).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (G.X n) 0 1
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel n (n+1) from rfl) 0 (n+1) rfl,
    B.d₂_eq upN n (show (upN).Rel 0 1 from rfl) (n+1) rfl, hd,
    zero_comp, smul_zero, add_zero, show ComplexShape.ε₁ upN upN upN (n,0) = 1 from rfl,
    one_smul]
  exact congrArg (· ≫ _) (single₀_map_f_zero (G.d n (n+1)))

/-- Totalizing the bottom row retains its cohomology. -/
public theorem bottom_quasiIso (G : CochainComplex V ℕ) : QuasiIso (bottom G) := by
  apply AffineCris.quasiIso_of_rowEdge G (𝟙 ((row).obj G)) (fun _ ↦ by
    rw [HomologicalComplex.id_f]
    infer_instance)
  intro n
  rw [HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp]
  rfl

/-- Totalize a natural map from a cosimplicial object in coefficient degree zero. -/
public def totalLift {F : CosimplicialObject V} {K : CosimplicialObject (CochainComplex V ℕ)}
    (f : F ⋙ single₀ V ⟶ K) :
    (alternatingCofaceMapComplex V).obj F ⟶ (Generic.totalCochains V).obj K :=
  bottom _ ≫ total.map
    (((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (single₀ V)).app F).hom ≫ (alternatingCofaceMapComplex _).map f) upN

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- On the perfected Čech terms the generic augmentation has exactly the same
source as the map into the completed fixed fibre. -/
public def toGeneric (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    constants p (Reflection.rings he D) ⟶ Generic.assembled he D :=
  HomologicalComplex.extendMap
    (totalLift (F := Generic.terms he D ⋙ Sharp.tilt p R e ⋙
        Sharp.functions (ULift.{u+1} (ZMod 0))) (K := Generic.diagram he D)
      (Functor.whiskerLeft (Generic.terms he D) (genericLift he))) ComplexShape.embeddingUpNat

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
