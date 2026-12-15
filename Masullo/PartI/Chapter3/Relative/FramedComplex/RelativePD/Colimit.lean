module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Stages
public import Mathlib.Algebra.Category.Ring.Colimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
Complete, Proposition I.3.5.4.1, p. 106, and Theorem I.3.5.5.1, p. 107.
The degreewise colimit of the relative Habiro nerve is h-regular. Its
quotient is the filtered colimit of the factorially completed ordinary
envelopes, with transition maps given by PD substitution.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Limits Hab
open _root_.Masullo.ADII.Affine.ClassicalCech (complete completeMap)
local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
variable {a b c : SimplexCategory}

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. Multiplication
by h stays injective on the colimit, even without injectivity of transitions. -/
theorem nerve_regular (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    IsSMulRegular ((nerve F E).obj a) H := by
  intro x y he
  obtain ⟨V, x, rfl⟩ := exists_representative F a x
  obtain ⟨W, y, rfl⟩ := exists_representative F a y
  have hxy : (inclusion F V).app a (H • x) = (inclusion F W).app a (H • y) := by
    exact (map_smul ((inclusion F V).app a).hom H x).trans
      (he.trans (map_smul ((inclusion F W).app a).hom H y).symm)
  obtain ⟨Z, u, v, hz⟩ := (inclusion_eq_iff F V W a _ _).mp hxy
  refine (inclusion_eq_iff F V W a x y).mpr ⟨Z, u, v, stage_regular F Z a ?_⟩
  exact (map_smul (((stages F E).map u).app a).hom H x).symm.trans
    (hz.trans (map_smul (((stages F E).map v).app a).hom H y))

/-- Paper: Complete (I.3.5.4.2), p. 106. Ring map induced by applying
factorial completion to the ordinary PD substitution. -/
@[expose] def pdSubstitution (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    CommRingCat.of (complete (ordinary F V a).object) ⟶
      CommRingCat.of (complete (ordinary F W b).object) :=
  CommRingCat.ofHom (completeMap (ordinaryMap F f V W hw θ)).hom.toRingHom

/-- The identity substitution fixes every element of the completed PD envelope. -/
theorem pdSubstitution_id (V : generators F E) (a : SimplexCategory) :
    pdSubstitution F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V a z
  exact (stageSpecialize_natural F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) x).trans
    (congrArg (stageSpecialize F V a) (ConcreteCategory.congr_hom (envelopeMap_id F V a) x))

/-- Arbitrary simultaneous substitutions compose on the completed PD rings. -/
theorem pdSubstitution_comp (f : E ⟶ E') (g : E' ⟶ E'')
    (V : generators F E) (W : generators F E') (Z : generators F E'')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (hz : ∀ w ∈ W.val, g.hom.hom w ∈ Z.val) (θ : a ⟶ b) (φ : b ⟶ c) :
    pdSubstitution F f V W hw θ ≫ pdSubstitution F g W Z hz φ =
      pdSubstitution F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) (θ ≫ φ) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V a z
  change completeMap (ordinaryMap F g W Z hz φ)
      (completeMap (ordinaryMap F f V W hw θ) (stageSpecialize F V a x)) =
    completeMap (ordinaryMap F (f ≫ g) V Z _ (θ ≫ φ)) (stageSpecialize F V a x)
  rw [stageSpecialize_natural, stageSpecialize_natural]
  erw [stageSpecialize_natural F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) (θ ≫ φ)]
  exact congrArg (stageSpecialize F Z c)
    (ConcreteCategory.congr_hom (envelopeMap_comp F f g V W Z hw hz θ φ) x)

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The independent diagram
of ordinary PD rings in degree a, completed before taking the colimit. -/
@[expose] def pdStages (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    generators F E ⥤ CommRingCat.{0} where
  obj V := CommRingCat.of (complete (ordinary F V a).object)
  map {V W} u := pdSubstitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a)
  map_id V := pdSubstitution_id F V a
  map_comp {V W Z} u v := by
    simpa only [Category.comp_id] using (pdSubstitution_comp F (𝟙 E) (𝟙 E) V W Z
      (fun _ hx => leOfHom u hx) (fun _ hx => leOfHom v hx) (𝟙 a) (𝟙 a)).symm

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The map
from one ordinary PD completion to the filtered colimit. -/
@[expose] def pdInclusion (V : generators F E) (a : SimplexCategory) :
    CommRingCat.of (complete (ordinary F V a).object) ⟶ colimit (pdStages F E a) :=
  colimit.ι (pdStages F E a) V

section

private theorem pd_transition {V W : generators F E} (u : V ⟶ W) (a : SimplexCategory)
    (x : (toric F V a).habiroEnvelope) :
    (pdStages F E a).map u (stageSpecialize F V a x) =
      stageSpecialize F W a (((stages F E).map u).app a x) :=
  stageSpecialize_natural F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a) x

private theorem exists_nerveSpecialize (E : (smoothAlgebras R).FullSubcategory)
    (a : SimplexCategory) :
    ∃ u : (nerve F E).obj a →+* ↥(colimit (pdStages F E a)),
      ∀ (V : generators F E) (x : (toric F V a).habiroEnvelope),
        u ((inclusion F V).app a x) = pdInclusion F V a (stageSpecialize F V a x) := by
  let := generators_filtered F E
  let G := (CategoryTheory.evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a
  let U := forget₂ (CommAlgCat.{0} Habiro) CommRingCat
  let c := G.mapCocone (colimit.cocone (stages F E))
  let hc : IsColimit (U.mapCocone c) :=
    isColimitOfPreserves U (isColimitOfPreserves G (colimit.isColimit (stages F E)))
  let s : Cocone ((stages F E ⋙ G) ⋙ U) :=
    { pt := colimit (pdStages F E a)
      ι :=
        { app := fun V => CommRingCat.ofHom (stageSpecialize F V a) ≫ pdInclusion F V a
          naturality := by
            intro V W u
            erw [Functor.const_obj_map, Category.comp_id]
            apply CommRingCat.hom_ext
            apply RingHom.ext
            intro x
            change pdInclusion F W a (stageSpecialize F W a (((stages F E).map u).app a x)) = _
            refine (congrArg (pdInclusion F W a).hom (pd_transition F u a x).symm).trans ?_
            exact ConcreteCategory.congr_hom (colimit.w (pdStages F E a) u)
              (stageSpecialize F V a x) } }
  exact ⟨(hc.desc s).hom, fun V x => ConcreteCategory.congr_hom (hc.fac s V) x⟩

end

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. Specialization
from the relative nerve to the colimit of completed ordinary envelopes. -/
def nerveSpecialize (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    (nerve F E).obj a →+* ↥(colimit (pdStages F E a)) :=
  (exists_nerveSpecialize F E a).choose

/-- Specialization commutes with the inclusion of each finite generating set. -/
theorem nerveSpecialize_inclusion (V : generators F E) (a : SimplexCategory)
    (x : (toric F V a).habiroEnvelope) :
    nerveSpecialize F E a ((inclusion F V).app a x) =
      pdInclusion F V a (stageSpecialize F V a x) :=
  (exists_nerveSpecialize F E a).choose_spec V x

/-- Any element of the filtered colimit of ordinary completions lifts. -/
theorem nerveSpecialize_surjective (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    Function.Surjective (nerveSpecialize F E a) := by
  let := generators_filtered F E
  let hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit (pdStages F E a))
  intro z
  obtain ⟨V, y, rfl⟩ := Types.jointly_surjective _ hc z
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V a y
  exact ⟨_, nerveSpecialize_inclusion F V a x⟩

/-- The kernel in the actual filtered colimit consists of multiples of h. -/
theorem nerveSpecialize_ker (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    RingHom.ker (nerveSpecialize F E a) = fibreIdeal ((nerve F E).obj a) := by
  let := generators_filtered F E
  let hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit (pdStages F E a))
  apply le_antisymm
  · intro z hz
    obtain ⟨V, x, rfl⟩ := exists_representative F a z
    rw [RingHom.mem_ker, nerveSpecialize_inclusion] at hz
    have he : pdInclusion F V a (stageSpecialize F V a x) = pdInclusion F V a 0 :=
      hz.trans (map_zero (pdInclusion F V a).hom).symm
    obtain ⟨W, u, v, hu⟩ : ∃ (W : generators F E) (u v : V ⟶ W),
        (pdStages F E a).map u (stageSpecialize F V a x) = (pdStages F E a).map v 0 :=
      (Types.FilteredColimit.isColimit_eq_iff _ hc).mp he
    rw [pd_transition] at hu
    have hx : ((stages F E).map u).app a x ∈ RingHom.ker (stageSpecialize F W a) :=
      RingHom.mem_ker.mpr (hu.trans (map_zero ((pdStages F E a).map v).hom))
    rw [stageSpecialize_ker] at hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    erw [← transition_inclusion_apply F u, hy, fibreIdeal, Ideal.mem_span_singleton]
    exact ⟨(inclusion F W).app a y, (map_mul ((inclusion F W).app a).hom _ _).trans
      (congrArg (· * (inclusion F W).app a y) (((inclusion F W).app a).hom.commutes H))⟩
  · obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
    rw [fibreIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    have hV : algebraMap Habiro (toric F V a).habiroEnvelope H ∈
        RingHom.ker (stageSpecialize F V a) := by
      rw [stageSpecialize_ker]
      exact Ideal.mem_span_singleton_self _
    rw [← ((inclusion F V).app a).hom.commutes H]
    exact (nerveSpecialize_inclusion F V a _).trans
      ((congrArg (pdInclusion F V a).hom (RingHom.mem_ker.mp hV)).trans
        (map_zero (pdInclusion F V a).hom))

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The degreewise
special fibre of the relative nerve, as a ring isomorphism. -/
def nervePD (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    ((nerve F E).obj a ⧸ fibreIdeal ((nerve F E).obj a)) ≃+* ↥(colimit (pdStages F E a)) :=
  (Ideal.quotEquivOfEq (nerveSpecialize_ker F E a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (nerveSpecialize_surjective F E a))

/-- The isomorphism evaluates a residue by specialization of its representative. -/
theorem nervePD_mk (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (x : (nerve F E).obj a) :
    nervePD F E a (Ideal.Quotient.mk _ x) = nerveSpecialize F E a x := by rfl

end Masullo.ADII.Scholze.RelativeNerve
