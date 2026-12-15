module

public import StacksFrontier.Homology.Perfect.Local
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import StacksFrontier.Homology.Perfect.Saturation
import StacksFrontier.Homology.Perfect.Characterizing

/-! Detection of perfectness and of isomorphisms at an augmentation. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars StacksDraft.Perfect
attribute [local instance] HasDerivedCategory.standard
universe u

variable {R S : Type u} [CommRing R] [CommRing S]
private theorem residue_factor (p : R →+* S) (hs : Function.Surjective p) [IsLocalHom p]
    (m : MaximalSpectrum R) :
    ∃ g : S →+* m.asIdeal.ResidueField, g.comp p = algebraMap R m.asIdeal.ResidueField := by
  have hk : RingHom.ker p ≤ RingHom.ker (algebraMap R m.asIdeal.ResidueField) := by
    rw [Ideal.ker_algebraMap_residueField]
    exact (RingHom.ker_le_jacobson_of_isLocalHom p).trans (Ring.jacobson_le_of_isMaximal m.asIdeal)
  exact ⟨_, RingHom.liftOfSurjective_comp p hs ⟨_, hk⟩⟩

private theorem fibre_bound (p : R →+* S) (hs : Function.Surjective p) [IsLocalHom p]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (a b : ℤ)
    (h : ∀ (m : MaximalSpectrum R) (g : S →+* m.asIdeal.ResidueField) (i : ℤ), i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((totalDerivedExtensionScalars.{u,u,0} g).functor.obj
          ((totalDerivedExtensionScalars.{u,u,0} p).functor.obj K)))) :
    IsPerfect K ∧ HasFlatRepresentative.{u,0} K a b := by
  have e := isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u,0} K hK a b
  suffices hh : ∀ m : MaximalSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u,0} m.asIdeal K i by
    obtain ⟨h₁, h₂, -⟩ := e.1.mpr (e.2.mpr hh)
    exact ⟨h₁, h₂⟩
  intro m i hi
  obtain ⟨g, hg⟩ := residue_factor p hs m
  apply (fibreCohomologyVanishes_iff_isZero_homology m.asIdeal K hK i).mpr
  rw [← hg]
  exact (h m g i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
    ((totalDerivedExtensionScalarsComp.{u,0} p g).symm.app K))

/-- A pseudo-coherent complex is perfect if its reduction along a
surjection reflecting units is perfect. Test the same bounds at each closed point. -/
public theorem perfect_of_reduction (p : R →+* S) (hs : Function.Surjective p) [IsLocalHom p]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (hp : IsPerfect ((totalDerivedExtensionScalars.{u,u,0} p).functor.obj K)) : IsPerfect K := by
  obtain ⟨P, a, b, ha, hb, _, hproj, ⟨e⟩⟩ := hp
  refine (fibre_bound p hs K hK a b ?_).1
  intro m g i hi
  let T := ModuleCat.extendScalars.{u,u,u} g
  let E := totalDerivedExtensionScalars.{u,u,0} g
  have : T.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj g).isLeftAdjoint
  have (j : ℤ) : Projective (P.X j) := by
    have := hproj j
    infer_instance
  have hc : IsIso (E.comparison.app P) := E.comparison_isIso_of_projective P b
  let L : CochainComplex (ModuleCat.{u} m.asIdeal.ResidueField) ℤ :=
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hz : IsZero (L.homology i) := by
    rcases hi with hi | hi
    · have : L.IsStrictlyGE a := inferInstance
      exact L.isZero_of_isGE a i hi
    · have : L.IsStrictlyLE b := inferInstance
      exact L.isZero_of_isLE b i hi
  let d := E.functor.mapIso e ≪≫ asIso (E.comparison.app P)
  exact hz.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso d ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app L)

private theorem zero_of_reduction (p : R →+* S) (hs : Function.Surjective p) [IsLocalHom p]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsPerfect K)
    (hz : IsZero ((totalDerivedExtensionScalars.{u,u,0} p).functor.obj K)) :
    IsZero K := by
  have hb := fibre_bound p hs K (isPseudoCoherent_of_isPerfect K hK) 1 0
    (fun _ g i _ => (DerivedCategory.homologyFunctor _ i).map_isZero
      ((totalDerivedExtensionScalars.{u,u,0} g).functor.map_isZero hz))
  obtain ⟨E, -, h₁, h₂, ⟨e⟩⟩ := hb.2
  apply isZero_of_homology_isZero
  intro i
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app E)
  rcases lt_or_ge i 1 with hi | hi
  · exact E.isZero_of_isGE 1 i hi
  · exact E.isZero_of_isLE 0 i (by omega)

/-- Derived Nakayama for a morphism of perfect complexes, including
non-Noetherian source rings. Apply the empty amplitude bound to its cone. -/
public theorem iso_of_reduction (p : R →+* S) (hs : Function.Surjective p) [IsLocalHom p]
    {K L : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K) (hL : IsPerfect L)
    (t : K ⟶ L) (ht : IsIso ((totalDerivedExtensionScalars.{u,u,0} p).functor.map t)) :
    IsIso t := by
  obtain ⟨M, g, h, hT⟩ := distinguished_cocone_triangle t
  have hM := (isPerfect_of_distinguished (Triangle.mk t g h) hT).1 hK hL
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  apply zero_of_reduction p hs M hM
  exact (Triangle.isZero₃_iff_isIso₁ _
    ((totalDerivedExtensionScalars.{u,u,0} p).functor.map_distinguished _ hT)).mpr ht

/-- Specialization of a lifted complex along the retraction of the lift. -/
public theorem retract_iso {B : Type u} [CommRing B] (p : B →+* S) (s : R →+* S) (q : S →+* R)
    (h : q.comp s = RingHom.id R) (M : DerivedCategory (ModuleCat.{u} B))
    (K : DerivedCategory (ModuleCat.{u} R))
    (e : (totalDerivedExtensionScalars.{u,u,0} p).functor.obj M ≅
      (totalDerivedExtensionScalars.{u,u,0} s).functor.obj K) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} (q.comp p)).functor.obj M ≅ K) := by
  have w := (totalDerivedExtensionScalarsComp.{u,0} s q).app K
  rw [h] at w
  exact ⟨(totalDerivedExtensionScalarsComp.{u,0} p q).symm.app M ≪≫
    (totalDerivedExtensionScalars.{u,u,0} q).functor.mapIso e ≪≫
    w ≪≫ (totalDerivedExtensionScalarsId.{u,0} R).symm.app K⟩

end Masullo.ADIV.RelativeDiagonal.Fibre
