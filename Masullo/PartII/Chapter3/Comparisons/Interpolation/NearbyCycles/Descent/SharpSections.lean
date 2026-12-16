module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpNatural
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ConstantSections

/-! Complete II.3.8.4.1. Tilting locally constant sections as a
natural transformation of presheaves on perfect marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti CategoryTheory Coherent Reflection AlgebraicGeometry PrismTilt
universe u

/-- The actual presheaf of locally constant functions on affine schemes. -/
@[expose] public def functions (L : Type (u+1)) [AddCommGroup L] :
    CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  opOp _ ⋙ Scheme.Spec.op ⋙ locallyConstantMapsAb L

/-- Coefficient homomorphisms act by postcomposition. -/
@[expose] public def post {L N : Type (u+1)} [AddCommGroup L] [AddCommGroup N]
    (g : L →+ N) : functions L ⟶ functions N where
  app A := AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom g)
  naturality X Y f := by
    ext u
    rfl

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- A ring isomorphism on every test for arbitrary commutative coefficients. -/
@[expose] public def atTest (he : H = Ideal.span {e}) (L : Type (u+1)) [CommRing L] (X : 𝒫) :
    LocallyConstant (PrimeSpectrum ((tilt p R e).obj X)) L ≃+*
      LocallyConstant (PrimeSpectrum ((untilt p R).obj X)) L :=
  constantsEquiv (clopensOfMultiplicativeEquiv (test he X).idem (test he X).generic
    (test he X).idem_apply) L

/-- Compatibility with all maps of tests, without any transversality assumption. -/
@[expose] public def onTests (he : H = Ideal.span {e}) (L : Type (u+1)) [CommRing L] :
    tilt p R e ⋙ functions L ≅ untilt p R ⋙ functions L :=
  NatIso.ofComponents (fun X ↦ (atTest he L X).toAddEquiv.toAddCommGrpIso) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro u
    exact (constants_natural _ _ _ _ (test he X).idem_apply (test he Y).idem_apply
      ((tilt p R e).map f).hom ((untilt p R).map f).hom (test_natural he f) u).symm)

/-- Each change of coefficient rings commutes with the whole diagram. -/
public theorem onTests_natural (he : H = Ideal.span {e}) {L N : Type (u+1)}
    [CommRing L] [CommRing N] (g : L →+* N) :
    Functor.whiskerLeft (tilt p R e) (post g.toAddMonoidHom) ≫
        (onTests (p := p) (R := R) he N).hom =
      (onTests he L).hom ≫ Functor.whiskerLeft (untilt p R) (post g.toAddMonoidHom) := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro f
  exact constantsEquiv_map (clopensOfMultiplicativeEquiv (test he X).idem (test he X).generic
    (test he X).idem_apply) g f

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
