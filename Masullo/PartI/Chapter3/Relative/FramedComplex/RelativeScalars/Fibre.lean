module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Derived
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Complete, Proposition I.3.5.4.1, p. 106,
and Theorem I.3.5.5.1, pp. 107–108. The special fibre uses the quotient
of the original filtered nerve. Evaluation of Taylor expansions at order
one gives the reduction map, including the action of the constant base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "J(" B ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier B) H}
local notation "D(" E "," a ")" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "hA" => algebraMap S (A) h

/-- Reduction of a Habiro algebra at q = 1. -/
@[expose] def habiroFibre : CommAlgCat.{0} Habiro ⥤ CommAlgCat.{0} Habiro where
  obj B := CommAlgCat.of Habiro (B ⧸ J(B))
  map f := CommAlgCat.ofHom (Ideal.quotientMapₐ _ f.hom (map_ideal f))
  map_id B := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Evaluation takes values in the quotient of the unexpanded algebra. -/
@[expose] def residue : completeAlgebra ⟶ habiroFibre where
  app B := CommAlgCat.ofHom ((AdicCompletion.evalOneₐ J(B)).restrictScalars Habiro)
  naturality B C f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change AdicCompletion J(B) B at x
    change AdicCompletion.evalOneₐ J(C) (AdicCompletion.mapₐ f.hom (map_ideal f) x) =
      Ideal.quotientMap J(C) f.hom.toRingHom (map_ideal f) (AdicCompletion.evalOneₐ J(B) x)
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J(B) 1 x)
    rw [AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hp.symm]
    change _ = Ideal.Quotient.mk J(C) (f.hom p)
    apply AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one
    rw [AdicCompletion.evalₐ_mapₐ, ← hp, Ideal.quotientMap_mk]
    rfl

theorem residue_expand (B : CommAlgCat.{0} Habiro) (x : B) :
    residue.app B (expand.app B x) = Ideal.Quotient.mk J(B) x :=
  AdicCompletion.evalOneₐ_of _ _

/-- The R-scalar comes from the constant lift in the base diagram. -/
@[expose] def specialScalars (E : Sm) (a : SimplexCategory) :
    R →+* habiroFibre.obj D(E,a) :=
  (residue.app D(E,a)).hom.toRingHom.comp ((scalars F E a).comp (constIncl R))

theorem specialScalars_simplex (E : Sm) {a b : SimplexCategory} (g : a ⟶ b) (r : R) :
    habiroFibre.map ((nerve F E).map g) (specialScalars F E a r) = specialScalars F E b r :=
  (ConcreteCategory.congr_hom (residue.naturality ((nerve F E).map g)).symm
    (scalars F E a (constIncl R r))).trans
      (congrArg (residue.app D(E,b)) (scalars_simplex F E g (constIncl R r)))

theorem specialScalars_natural {E E' : Sm} (f : E ⟶ E') (a : SimplexCategory) (r : R) :
    habiroFibre.map ((nerveMap F f).app a) (specialScalars F E a r) = specialScalars F E' a r :=
  (ConcreteCategory.congr_hom (residue.naturality ((nerveMap F f).app a)).symm
    (scalars F E a (constIncl R r))).trans
      (congrArg (residue.app D(E',a)) (scalars_natural F f a (constIncl R r)))

/-- Paper: Complete (I.3.5.4.2)–(I.3.5.4.3), p. 106. The termwise
quotient of the original filtered nerve by h, as a cosimplicial R-algebra. -/
@[expose] def specialNerve : Sm ⥤ CosimplicialObject (CommAlgCat.{0} R) :=
  overDiagram (nerveFunctor F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj habiroFibre)
    (specialScalars F) (fun E {_ _} g => specialScalars_simplex F E g)
    (fun {_ _} f => specialScalars_natural F f)

theorem specialNerve_simplex (E : Sm) {a b : SimplexCategory} (g : a ⟶ b)
    (x : D(E,a)) :
    ((specialNerve F).obj E).map g (Ideal.Quotient.mk J(D(E,a)) x) =
      Ideal.Quotient.mk J(D(E,b)) ((nerve F E).map g x) := rfl

theorem specialNerve_map {E E' : Sm} (f : E ⟶ E') (a : SimplexCategory) (x : D(E,a)) :
    ((specialNerve F).map f).app a (Ideal.Quotient.mk J(D(E,a)) x) =
      Ideal.Quotient.mk J(D(E',a)) ((nerveMap F f).app a x) := rfl

/-- The map of coefficient rings on the special fibre. -/
@[expose] def specializeAt (E : Sm) (a : SimplexCategory) :
    ((relativeNerve F).obj E).obj a →+* ((specialNerve F).obj E).obj a :=
  (residue.app D(E,a)).hom.toRingHom

/-- The original coefficients specialize by the literal quotient map. -/
theorem specializeAt_expand (E : Sm) (a : SimplexCategory) (x : D(E,a)) :
    specializeAt F E a (expand.app D(E,a) x) = Ideal.Quotient.mk J(D(E,a)) x :=
  residue_expand _ x

theorem specializeAt_surjective (E : Sm) (a : SimplexCategory) :
    Function.Surjective (specializeAt F E a) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (show D(E,a) ⧸ J(D(E,a)) from y)
  exact ⟨expand.app D(E,a) x, (specializeAt_expand F E a x).trans hx⟩

/-- The evaluation kernel consists of the multiples of h for the actual
completed constant action. -/
theorem specializeAt_eq_zero (E : Sm) (a : SimplexCategory)
    (x : ((relativeNerve F).obj E).obj a) :
    specializeAt F E a x = 0 ↔ ∃ y : ((relativeNerve F).obj E).obj a, hA • y = x := by
  let B := D(E,a)
  let z : AdicCompletion J(B) B := x
  change (AdicCompletion.evalOneₐ J(B)).toRingHom z = 0 ↔ _
  rw [← RingHom.mem_ker, completeAlgebra_ker, Ideal.mem_span_singleton]
  apply exists_congr
  intro y
  rw [eq_comm]
  exact iff_of_eq (congrArg (· = z) ((Algebra.smul_def H y).symm.trans
    (relativeNerve_h_smul F E a y).symm))

/-- Coefficient reduction is linear over the specific augmentation. -/
theorem specializeAt_scalars (E : Sm) (a : SimplexCategory) (r : A) :
    specializeAt F E a (scalars F E a r) = specialScalars F E a (constAug R r) := by
  have hv : r - constIncl R (constAug R r) ∈ Ideal.span {hA} := by
    rw [← ker_constAug, RingHom.mem_ker, map_sub, constAug_constIncl, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hv
  let B := ((relativeNerve F).obj E).obj a
  change specializeAt F E a (algebraMap (A) B r) =
    specializeAt F E a (algebraMap (A) B (constIncl R (constAug R r)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hy, map_mul, specializeAt_eq_zero]
  exact ⟨algebraMap (A) B y, Algebra.smul_def _ _⟩

/-- The scalar action on the quotient agrees with the full completed
common block on the initial nerve. -/
theorem specialScalars_base (E : Sm) (a : SimplexCategory) (p : (baseSystem d).limit) :
    specialScalars F E a (constAug R (baseTaylor F p)) =
      Ideal.Quotient.mk J(D(E,a)) (nerveBase F E a p) := by
  rw [← specializeAt_scalars, scalars_base, specializeAt_expand]

/-- In particular the framed coordinates of R act through the single
polynomial block common to all factors. -/
theorem specialNerve_coord (E : Sm) (a : SimplexCategory) (i : Fin d) :
    algebraMap R (((specialNerve F).obj E).obj a) (F.x (MvPolynomial.X i)) =
      Ideal.Quotient.mk J(D(E,a)) (nerveCoefficient F E a (MvPolynomial.X (.inl i))) := by
  have he : baseTaylor F ((baseSystem d).of (MvPolynomial.X i)) =
      constIncl R (F.x (MvPolynomial.X i)) := by
    rw [baseTaylor_of]
    exact congrArg (algebraMap (RQ) (A)) (F.lift_g_X i)
  rw [nerveCoefficient_base, ← specialScalars_base, he, constAug_constIncl]
  rfl

/-- The Habiro action on the original quotient agrees with the restriction
of the R-action via the augmented Taylor map. -/
theorem specialScalars_ground (E : Sm) (a : SimplexCategory) (r : Habiro) :
    specialScalars F E a (constAug R (ground R r)) =
      algebraMap Habiro (habiroFibre.obj D(E,a)) r := by
  rw [← specializeAt_scalars, scalars_ground]
  exact (residue.app D(E,a)).hom.commutes r

/-- Recover the diagram of literal Habiro quotients from the special fibre. -/
def specialNerveIso :
    specialNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
      (restrictAlgebras ((constAug R).comp (ground R))) ≅
    nerveFunctor F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj habiroFibre :=
  NatIso.ofComponents (fun E => NatIso.ofComponents
    (fun a => CommAlgCat.isoMk (AlgEquiv.ofCommutes (R := Habiro)
      (A₁ := (restrictAlgebras ((constAug R).comp (ground R))).obj
        (((specialNerve F).obj E).obj a))
      (A₂ := habiroFibre.obj D(E,a)) (RingEquiv.refl _)
      (specialScalars_ground F E a))) (by intros; rfl)) (by intros; ext a : 1; rfl)

theorem specialNerveIso_hom_apply (E : Sm) (a : SimplexCategory)
    (x : ((specialNerve F).obj E).obj a) :
    ((specialNerveIso F).hom.app E).app a x = x := by rfl

/-- Reduction is a natural map of cosimplicial algebras over R⟦h⟧. -/
def specialization : relativeNerve F ⟶
    specialNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
      (restrictAlgebras (constAug R)) where
  app E :=
    { app := fun a => overMap (scalars F E a) ((specialScalars F E a).comp (constAug R))
        (residue.app D(E,a)) (specializeAt_scalars F E a)
      naturality := fun _ _ g => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom (residue.naturality ((nerve F E).map g)) x) }
  naturality _ _ f := NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (residue.naturality ((nerveMap F f).app a)) x))

theorem specialization_apply (E : Sm) (a : SimplexCategory)
    (x : ((relativeNerve F).obj E).obj a) :
    ((specialization F).app E).app a x = specializeAt F E a x := by rfl

/-- The modules of the termwise special fibre. -/
@[expose] def specialModules : Sm ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  specialNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (algebraModules R)

end Masullo.ADII.Scholze.RelativeTotal
