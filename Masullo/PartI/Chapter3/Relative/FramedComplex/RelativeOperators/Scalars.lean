module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Section

/-! Complete, Corollary I.3.5.5.2, p. 109, and ADII v1, Corollary 9.3.2,
pp. 27–28. Scalar multiplication on the termwise Taylor completion comes
from the base nerve. No identification of its entire equalizer is required
to construct the action. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "evH(" A ")" => AdicCompletion.evalₐ (taylorIdeal A)
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "N(" E "," a ")" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "T(" E "," a ")" => Ht(N(E,a))

section

private theorem section_transition {V W : generators F (baseObject R)} (u : V ⟶ W)
    (a : SimplexCategory) (r : Ah(R)) :
    adicMap ((inclusion F V).app a) (stageSection F V a r) =
      adicMap ((inclusion F W).app a) (stageSection F W a r) := by
  have he := NatTrans.congr_app (transition_inclusion F u) a
  erw [← he, NatTrans.comp_app, adicMap_comp]
  exact congrArg (adicMap ((inclusion F W).app a))
    (stageSection_natural F V W (fun _ h => leOfHom u h) (𝟙 a) r)

private theorem exists_section (a : SimplexCategory) :
    ∃ s : Ah(R) →+* T(baseObject R,a), ∀ (V : generators F (baseObject R)) (r : Ah(R)),
      s r = adicMap ((inclusion F V).app a) (stageSection F V a r) := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  refine ⟨(adicMap ((inclusion F V).app a)).comp (stageSection F V a), fun W r => ?_⟩
  exact (section_transition F (IsFiltered.leftToMax V W) a r).trans
    (section_transition F (IsFiltered.rightToMax V W) a r).symm

end

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The base
section in each degree of the completed colimit for E = R. -/
def baseSection (a : SimplexCategory) : Ah(R) →+* T(baseObject R,a) :=
  (exists_section F a).choose

/-- Calculate the section in any finite base envelope. -/
theorem baseSection_apply (V : generators F (baseObject R)) (a : SimplexCategory) (r : Ah(R)) :
    baseSection F a r = adicMap ((inclusion F V).app a) (stageSection F V a r) :=
  (exists_section F a).choose_spec V r

/-- The images of a base scalar in all degrees agree. In particular
the degree-zero image belongs to the equalizer of the two cofaces. -/
theorem simplex_baseSection (θ : a ⟶ b) (r : Ah(R)) :
    adicMap ((nerve F (baseObject R)).map θ) (baseSection F a r) = baseSection F b r := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  erw [baseSection_apply F V a, baseSection_apply F V b, ← adicMap_comp,
    ← (inclusion F V).naturality θ, adicMap_comp]
  exact congrArg (adicMap ((inclusion F V).app b))
    (stageSection_natural F V V (fun _ h => h) θ r)

/-- The h-adic extension of the colimit derivative sends the common
base section to the section of the ordinary framed Jackson derivative. -/
theorem baseSection_partial (a : SimplexCategory) (i : Fin d) (r : Ah(R)) :
    adicPartial (nervePartial F (baseObject R) a i) (baseSection F a r) =
      baseSection F a (F.lift.partialOp i r) := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  rw [baseSection_apply F V, baseSection_apply F V]
  refine (adicMap_partial ((inclusion F V).app a) (stagePartial F V a i) _
    (fun x => (nervePartial_inclusion F V a i x).symm) _).symm.trans ?_
  exact congrArg (adicMap ((inclusion F V).app a)) (stageSection_partial F V a i r)

/-- Paper: Complete (I.3.5.5.4), p. 109. Act through the structural
arrow R → E of the relative nerve. -/
@[expose] def scalar (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    Ah(R) →+* T(E,a) :=
  (adicMap ((nerveMap F (fromBase E)).app a)).comp (baseSection F a)

/-- The structural map makes the action compatible with all simplex operators. -/
theorem simplex_scalar (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b) (r : Ah(R)) :
    adicMap ((nerve F E).map θ) (scalar F E a r) = scalar F E b r := by
  rw [scalar, scalar, RingHom.comp_apply, RingHom.comp_apply, ← adicMap_comp,
    ← (nerveMap F (fromBase E)).naturality θ, adicMap_comp, simplex_baseSection]

/-- Naturality of the action for every map of smooth algebras. -/
theorem nerveMap_scalar (f : E ⟶ E') (a : SimplexCategory) (r : Ah(R)) :
    adicMap ((nerveMap F f).app a) (scalar F E a r) = scalar F E' a r := by
  rw [scalar, scalar, RingHom.comp_apply, RingHom.comp_apply, ← adicMap_comp,
    ← NatTrans.comp_app, ← nerveMap_comp, fromBase_comp]

/-- The Taylor derivative restricts to the specified base derivative. -/
theorem scalar_partial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (r : Ah(R)) :
    adicPartial (nervePartial F E a i) (scalar F E a r) = scalar F E a (F.lift.partialOp i r) := by
  rw [scalar, RingHom.comp_apply, RingHom.comp_apply, ← adicMap_partial _
    _ _ (nerveMap_partial F (fromBase E) a i), baseSection_partial]

/-- The factor of the dilation is the image of h times the framed coordinate. -/
theorem scalar_factor (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) :
    scalar F E a (algebraMap S Ah(R) h * F.lift.t i) = unitH(N(E,a)) (nerveFactor F E a i) := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  have he : baseSection F a (algebraMap S Ah(R) h * F.lift.t i) =
      unitH(N(baseObject R,a)) (nerveFactor F (baseObject R) a i) := by
    rw [baseSection_apply F V, stageSection_factor]
    refine (adicMap_of ((inclusion F V).app a) _).trans ?_
    exact congrArg (unitH(N(baseObject R,a))) (nerveBase_of F V a _).symm
  rw [scalar, RingHom.comp_apply, he, adicMap_of]
  exact congrArg (unitH(N(E,a))) (nerveMap_nerveBase F (fromBase E) a _)

/-- Paper: Complete (I.3.5.5.4), p. 109. The actual Taylor operators satisfy
twisted Leibniz over the étale base on each individual cosimplicial term. -/
theorem taylor_leibniz (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (r : Ah(R)) (x : T(E,a)) :
    adicPartial (nervePartial F E a i) (scalar F E a r * x) =
      scalar F E a (F.lift.partialOp i r) * x +
        scalar F E a (F.lift.shift i r) * adicPartial (nervePartial F E a i) x := by
  have he : r + algebraMap S Ah(R) h * F.lift.t i * F.lift.partialOp i r = F.lift.shift i r := by
    rw [F.lift.partial_difference, add_sub_cancel]
  rw [adicPartial_mul _ _ (nervePartial_mul F E a i), scalar_partial, ← scalar_factor,
    ← map_mul, ← map_add, he]

end Masullo.ADII.Scholze.RelativeNerve
