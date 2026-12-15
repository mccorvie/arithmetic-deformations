module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Tests
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Values

/-! Naturality of the specified affine reduction along substitutions of lists. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
open AffineCharts

private theorem envelope_hom_ext {A : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : A →+* B} {L : Ideal B} {hL : A.ideal.map g ≤ L}
    (E : DividedPowerEnvelope A g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

variable {T U : Cris S} {a b : SimplexCategory} {n : ℕ+}
variable (l : @ListTest B C S ρ T a n) (r : @ListTest B C S ρ U b n)

/-- Substituting a list commutes with the evaluation of the envelope. -/
theorem ListTest.subst (θ : a ⟶ b) (f : T ⟶ U)
    (hx : ∀ i v, r.x (θ.toOrderHom i) v = f.hom (l.x i v)) :
    r.k.toRingHom.comp (substPD C θ) = f.hom.toRingHom.comp l.k.toRingHom := by
  apply envelope_hom_ext _ U.B
    (r.k.isDPMorphism.comp _ (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.1)
    (f.pd.comp _ l.k.isDPMorphism)
  apply MvPolynomial.ringHom_ext
  · intro z
    have hs := RingHom.congr_fun l.good.1 z
    have ht := RingHom.congr_fun r.good.1 z
    have he := RingHom.congr_fun (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.2
      (MvPolynomial.C z)
    rw [← (C.pdEnvelope a.len).algebraMap_comp] at hs
    rw [← (C.pdEnvelope b.len).algebraMap_comp] at ht
    exact (congrArg r.k.toRingHom (he.trans (congrArg (C.pdEnvelope b.len).algebraMap.toRingHom
      (MvPolynomial.rename_C _ _)))).trans (ht.trans
        ((congrArg f.hom hs).trans (f.hom.commutes z)).symm)
  · rintro ⟨i,v⟩
    exact (congrArg r.k.toRingHom (subst_X (C := C) θ i v)).trans (hx i v)

/-- Section-ring maps of a test can be compared on envelope elements. -/
theorem section_ext {R : Type u} [CommRing R]
    {f g : (site (ix C a n)).sections →+* R}
    (h : ∀ y : C.envelope a.len B.normalization, f ((Scheme.ΓSpecIso _).inv
      (Ideal.Quotient.mk (C.precisionIdeal a.len B.normalization 1 n) y)) =
      g ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ y))) : f = g := by
  let A := CommRingCat.of (C.coefficient a.len B.normalization 1 n)
  refine RingHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso A).hom x)
  have he : (Scheme.ΓSpecIso A).inv (Ideal.Quotient.mk _ y) = x :=
    (congrArg (Scheme.ΓSpecIso A).inv hy).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).hom_inv_id x)
  exact (congrArg f he.symm).trans ((h y).trans (congrArg g he))

private def ListTest.raw (l : @ListTest B C S ρ T a n) :
    Test (B := B) (C := C) ρ T := ⟨a, 1, n, l.k, l.good⟩

private theorem ListTest.raw_scalar (l : @ListTest B C S ρ T a n) :
    l.test.scalar = l.raw.value.comp (Scheme.ΓSpecIso _).hom.hom := by
  apply section_ext (B := B) (C := C) (a := a) (n := n) (R := T.B)
  intro y
  let A := CommRingCat.of (C.coefficient a.len B.normalization 1 n)
  exact (l.scalar y).trans (congrArg l.raw.value
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id (Ideal.Quotient.mk _ y)).symm)

/-- The substitution on the factorial diagram. -/
@[expose] def move (C : DiagonalChart B.toBase) (n : ℕ+) (θ : a ⟶ b) :
    ix C a n ⟶ ix C b n := ((𝟙 _, θ), 𝟙 _)

private theorem square (θ : a ⟶ b) (f : T ⟶ U)
    (hx : ∀ i v, r.x (θ.toOrderHom i) v = f.hom (l.x i v)) :
    r.test.scalar.comp (((PrismaticOpen.crystalRings B.toBase B.normalization).map
      (siteMap (move C n θ)).op).hom) = f.hom.toRingHom.comp l.test.scalar := by
  let p := DiagonalChart.coefficientMap B.normalization C.refines_refl θ
    (le_rfl : (1 : ℕ+) ≤ 1) (le_rfl : n ≤ n)
  rw [r.raw_scalar, l.raw_scalar]
  apply (spec_square (CommRingCat.ofHom p) (f.hom.toRingHom.comp l.raw.value) r.raw.value).mpr
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun x => ?_
  exact (congrArg r.k.toRingHom (RingHom.congr_fun
    (DiagonalChart.reduction_natural B.normalization C.refines_refl θ) x).symm).trans
      (RingHom.congr_fun (l.subst r θ f hx) _)

section Evaluation
variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R] {E : Crystal S} {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)}

private def testIso (d : AffineReduction (C := C) (S := S) F ρ E) (s : FibreTest B C S ρ) :
    (extendScalars s.scalar).obj (F.obj.obj (op s.site)) ≅ E.value s.tuple.thick :=
  (values d).val s

private theorem test_nat (d : AffineReduction (C := C) (S := S) F ρ E) (s t : FibreTest B C S ρ)
    (p : t.site ⟶ s.site) (q : s.tuple.thick ⟶ t.tuple.thick)
    (h : t.scalar.comp ((PrismaticOpen.crystalRings B.toBase B.normalization).map p.op).hom =
      q.hom.toRingHom.comp s.scalar) (x : F.obj.obj (op s.site)) :
    ((extendRestrictScalarsAdj t.scalar).homEquiv _ _ ((values d).val t).hom) (F.obj.map p.op x) =
      E.obj.map q.op.op (((extendRestrictScalarsAdj s.scalar).homEquiv _ _ ((values d).val s).hom) x) :=
  (values d).property s t p q h x

/-- The isomorphism supplied by an arbitrary affine reduction at this test. -/
def ListTest.eval (l : @ListTest B C S ρ T a n) (d : AffineReduction (C := C) (S := S) F ρ E) :
    (extendScalars (R := (site (ix C a n)).sections) (S := T.B) l.test.scalar).obj
      (F.obj.obj (op (site (ix C a n)))) ≅ E.value T :=
  testIso d l.test

/-- Affine evaluation intertwines the two changes of list and thickening. -/
theorem ListTest.natural (d : AffineReduction (C := C) (S := S) F ρ E) (θ : a ⟶ b) (f : T ⟶ U)
    (hx : ∀ i v, r.x (θ.toOrderHom i) v = f.hom (l.x i v)) (x : F.obj.obj (op (site (ix C a n)))) :
    onGen (R := (site (ix C b n)).sections) (S := U.B) r.test.scalar (r.eval d)
        (F.obj.map (siteMap (move C n θ)).op x) =
      E.obj.map f.op.op (onGen (R := (site (ix C a n)).sections) (S := T.B)
        l.test.scalar (l.eval d) x) :=
  test_nat d l.test r.test (siteMap (move C n θ)) f (square l r θ f hx) x

end Evaluation
end Masullo.ADIV.FibreConnection
