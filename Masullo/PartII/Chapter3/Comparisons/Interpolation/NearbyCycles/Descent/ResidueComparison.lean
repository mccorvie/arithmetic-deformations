module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueIntegral

/-! Complete II.3.8.4.1. The integral sequence of lifted constants and
the completed Frobenius, with its termwise presentation on the residue. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory TauCeti Coherent Reflection PrimeComparison
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (p R e)

/-- The original operation on the diagram of tests, viewed on the site. -/
@[expose] public def testAction : laurentDiagram p R e ⟶ laurentDiagram p R e :=
  Functor.whiskerLeft (unopUnop _ ⋙ (tests p R).ι) (operation p R e)

/-- The integral comparison followed by one minus the completed action.
Neither exactness nor invertibility is imposed before reduction. -/
@[expose] public def integralSequence : ShortComplex ((𝒫)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  ShortComplex.mk (Functor.whiskerLeft (laurentDiagram p R e) (lift p.val))
    (𝟙 _ - Functor.whiskerRight (testAction p R e) (groups p.val)) (by
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
      apply NatTrans.ext
      funext X
      exact (lift_fixed p.val (laurentRing e X.unop.unop)
        ((testAction p R e).app X) (test_power p R e X.unop.unop)).symm)

/-- Both squares commute strictly before sheafification. -/
@[expose] public def reduceSequence : integralSequence p R e ⟶ presheafSequence p R e where
  τ₁ := Functor.whiskerLeft (laurentDiagram p R e) (reduceNat p)
  τ₂ := Functor.whiskerLeft (laurentDiagram p R e) (project p)
  τ₃ := Functor.whiskerLeft (laurentDiagram p R e) (project p)
  comm₁₂ := NatTrans.ext (funext fun X ↦
    NatTrans.congr_app (reduce_square p).symm (laurentRing e X.unop.unop))
  comm₂₃ := NatTrans.ext (funext fun X ↦ (project_difference p (laurentRing e X.unop.unop)
    ((testAction p R e).app X) (test_power p R e X.unop.unop)).symm)

section

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
  {S D : ShortComplex V}

/-- Each component of the specified arrow is reduction by regular
multiplication, and the target sequence is short exact. -/
public structure ExactReduction (m : ℕ) (f : S ⟶ D) : Prop where
  first : Presents m f.τ₁
  middle : Presents m f.τ₂
  last : Presents m f.τ₃
  exact : D.ShortExact

/-- An exact functor transports the entire comparison. -/
public theorem ExactReduction.map {m : ℕ} {f : S ⟶ D} (h : ExactReduction m f)
    (F : V ⥤ W) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] :
    ExactReduction m (F.mapShortComplex.map f) :=
  ⟨h.first.map F, h.middle.map F, h.last.map F, h.exact.map_of_exact F⟩

end

variable {p e} (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- On perfect tests the integral comparison reduces to the short
exact Artin–Schreier sequence after sheafification in the marked site. -/
public theorem exact_reduction (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    ExactReduction p.val ((presheafToSheaf (testTopology p B) _).mapShortComplex.map
      (reduceSequence p B e)) := by
  let L := presheafToSheaf (testTopology p B) AddCommGrpCat.{u+1}
  exact ⟨(reduce_constants p B e).map L, (reduce_groups p B e).map L,
    (reduce_groups p B e).map L, artin_schreier P he hp⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
