module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSite
public import Masullo.ArithmeticDeformations.II.Sec7g_SiteTest
import Masullo.ArithmeticDeformations.II.Sec7h_CechAffine

/-!
# Affine hypercovers as tests on the smooth affine site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956,
especially 947 and 955). The scheme of a small chart is the spectrum of
its representing ring. We keep the index sets of the given hypercover,
identify the realizations of the chosen charts with the original summands,
and compare the resulting projections with the affine augmentation.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "Sm" => smoothRings.FullSubcategory
local notation "SpecF" => (smoothRings.ι.op ⋙ Scheme.Spec)

section Counit

/-- A natural ring endomorphism fixes the variable of ℤ[X] because it
fixes all its integer evaluations. Evaluation in any smooth ring then
shows that the endomorphism fixes every element. -/
private theorem smoothEnd_id (α : 𝟭 Sm ⟶ 𝟭 Sm) (A : Sm) : α.app A = 𝟙 A := by
  let L : Sm := ⟨CommRingCat.of (Polynomial ℤ),
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ Unit)⟩
  have he (B : Sm) (f : L ⟶ B) :
      f.hom.hom ((α.app L).hom.hom (Polynomial.X : Polynomial ℤ)) =
        (α.app B).hom.hom (f.hom.hom (Polynomial.X : Polynomial ℤ)) :=
    congrArg (fun g : L ⟶ B => g.hom.hom (Polynomial.X : Polynomial ℤ)) (α.naturality f).symm
  have hx : (α.app L).hom.hom (Polynomial.X : Polynomial ℤ) = (Polynomial.X : Polynomial ℤ) := by
    apply Polynomial.funext
    intro z
    let O : Sm := ⟨CommRingCat.of ℤ, inferInstanceAs (Algebra.Smooth ℤ ℤ)⟩
    have hz : (α.app O).hom.hom = RingHom.id ℤ :=
      Subsingleton.elim (α := ℤ →+* ℤ) _ _
    have h := he O (ObjectProperty.homMk (CommRingCat.ofHom (Polynomial.evalRingHom z)))
    rw [hz] at h
    exact h
  apply ObjectProperty.hom_ext
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  have h := he A (ObjectProperty.homMk (CommRingCat.ofHom (Polynomial.aeval x).toRingHom))
  rw [hx] at h
  change (Polynomial.aeval x) (Polynomial.X : Polynomial ℤ) =
    (α.app A).hom.hom ((Polynomial.aeval x) (Polynomial.X : Polynomial ℤ)) at h
  rw [Polynomial.aeval_X] at h
  exact h.symm

/-- Full faithfulness of the spectrum functor transfers rigidity to the
diagram of smooth affine schemes. -/
private theorem specEnd_id (α : (SpecF) ⟶ (SpecF)) (X : Smᵒᵖ) : α.app X = 𝟙 _ := by
  let W := (Functor.whiskeringRight Smᵒᵖ Smᵒᵖ Scheme.{0}).obj (SpecF)
  let β : 𝟭 Smᵒᵖ ⟶ 𝟭 Smᵒᵖ := W.preimage α
  have h : (SpecF).map (β.app X) = α.app X :=
    NatTrans.congr_app (W.map_preimage (X := 𝟭 _) (Y := 𝟭 _) α) X
  have hβ : β.app X = 𝟙 _ := Quiver.Hom.unop_inj (smoothEnd_id (NatTrans.unop β) X.unop)
  rw [← h, hβ]
  exact (SpecF).map_id X

/-- The chart identification on schemes is the spectrum of the counit.
The two natural identifications agree by rigidity of the spectrum functor. -/
theorem specIso_hom_eq_counit (A : Sm) :
    (specIso A).hom = (SpecF).map (equiv.counit.app (op A)) := by
  let e := Functor.isoWhiskerRight equiv.counitIso (SpecF)
  exact (Iso.inv_comp_eq_id (e.app (op A))).mp (specEnd_id (e.inv ≫ factorIso.hom) (op A))

end Counit

/-- Send each component of a formal coproduct to its chosen small chart,
retaining the index functions of all maps of families. -/
@[expose] def chartFamilies : FormalCoproduct.{0} Smᵒᵖ ⥤ FormalCoproduct.{0} C where
  obj X := ⟨X.I, fun i => equiv.inverse.obj (X.obj i)⟩
  map g := ⟨g.f, fun i => equiv.inverse.map (g.φ i)⟩
  map_id X := by
    refine FormalCoproduct.hom_ext rfl fun i => ?_
    exact (Category.comp_id _).trans (equiv.inverse.map_id (X.obj i))
  map_comp g h := by
    refine FormalCoproduct.hom_ext rfl fun i => ?_
    exact (Category.comp_id _).trans (equiv.inverse.map_comp (g.φ i) (h.φ (g.f i)))

variable {A : C} (V : AffineHypercover (U.obj A))

/-- Paper: Theorem 7.3.1, p. 16. The augmented simplicial family on small
charts attached to an affine étale hypercover of the realized base. -/
@[expose] def test : SiteTest A where
  U := V.U ⋙ chartFamilies
  π a i := U.preimage ((specIso ((V.U.obj (op a)).obj i).unop).hom ≫
    Sigma.ι (fun j => (SpecF).obj ((V.U.obj (op a)).obj j)) i ≫ V.augmentation.app (op a))
  comm {a b} θ i := by
    have h : realizeFamily.map (V.U.map θ.op) ≫ V.augmentation.app (op a) =
        V.augmentation.app (op b) :=
      (V.augmentation.naturality θ.op).trans (Category.comp_id _)
    apply U.map_injective
    rw [U.map_comp, U.map_preimage, U.map_preimage]
    erw [specIso_hom_naturality_assoc ((V.U.map θ.op).φ i).unop,
      ← Category.assoc ((SpecF).map ((V.U.map θ.op).φ i)), ← ι_realizeFamily,
      Category.assoc, h]
    rfl

/-- The image of each projection is the given augmentation restricted
to its summand, precomposed with the identification of its small chart. -/
theorem test_π_spec (a : SimplexCategory) (i : (V.U.obj (op a)).I) :
    U.map ((test V).π a i) = (specIso ((V.U.obj (op a)).obj i).unop).hom ≫
      Sigma.ι (fun j => (SpecF).obj ((V.U.obj (op a)).obj j)) i ≫ V.augmentation.app (op a) :=
  U.map_preimage _

/-- Under the equivalence, the projection is the component ring map
in the opposite category, preceded by the counit. -/
theorem test_π_equiv (a : SimplexCategory) (i : (V.U.obj (op a)).I) :
    equiv.functor.map ((test V).π a i) = equiv.counit.app ((V.U.obj (op a)).obj i) ≫
      (componentMap (equiv.functor.obj A).unop (V.augmentation.app (op a)) i).op := by
  apply (SpecF).map_injective
  refine (test_π_spec V a i).trans (Eq.trans ?_ ((SpecF).map_comp _ _).symm)
  exact congrArg₂ (· ≫ ·) (specIso_hom_eq_counit _)
    (componentMap_spec (A := (equiv.functor.obj A).unop) (V.augmentation.app (op a)) i).symm

/-- In the direction used by coefficient functors the counit identifies
the ring map of the small projection with the original component map. -/
theorem test_π_componentMap (a : SimplexCategory) (i : (V.U.obj (op a)).I) :
    equiv.leftOp.functor.map ((test V).π a i).op ≫
      equiv.leftOp.counitIso.hom.app ((V.U.obj (op a)).obj i).unop =
        componentMap (equiv.functor.obj A).unop (V.augmentation.app (op a)) i := by
  rw [Equivalence.leftOp_counitIso_hom_app]
  apply Quiver.Hom.op_inj
  exact (congrArg (equiv.counitInv.app ((V.U.obj (op a)).obj i) ≫ ·)
    (test_π_equiv V a i)).trans (equiv.counitIso_inv_hom_id_app_assoc _ _)

/-- For any coefficients with products, projecting the affine augmentation
and transporting along the inverse counit gives restriction along the test. -/
theorem augmentFamilies_test_π {D : Type*} [Category* D] [HasProducts.{0} D] (F : Sm ⥤ D)
    (a : SimplexCategory) (i : (V.U.obj (op a)).I) :
    (augmentFamilies F (equiv.functor.obj A).unop V).app a ≫
      Pi.π (fun j => F.obj ((V.U.obj (op a)).obj j).unop) i ≫
      F.map (equiv.leftOp.counitIso.inv.app ((V.U.obj (op a)).obj i).unop) =
        (equiv.leftOp.functor ⋙ F).map ((test V).π a i).op := by
  have h := (Iso.eq_comp_inv (equiv.leftOp.counitIso.app ((V.U.obj (op a)).obj i).unop)).mpr
    (test_π_componentMap V a i)
  erw [← Category.assoc, augmentFamilies_π, ← F.map_comp]
  exact congrArg F.map h.symm

/-- Paper: Theorem 7.3.1, p. 16. Every étale covering sieve on a smooth
affine chart admits a refining test from an affine étale hypercover. -/
theorem exists_test_refines {S : Sieve A} (hS : S ∈ etaleTopology A) :
    ∃ V : AffineHypercover (U.obj A), (test V).Refines S := by
  obtain ⟨I, B, f, _, he, hsub, hcov⟩ := exists_finite_etale_refinement hS
  let E : AffineEtaleCover (equiv.functor.obj A).unop I :=
    { B := fun i => (equiv.functor.obj (B i)).unop
      f := fun i => U.map (f i)
      etale := he
      cover := (ofArrows_mem_etaleTopology_iff f he).mp hcov }
  refine ⟨E.hypercover, ?_⟩
  intro i
  -- The unique vertex gives a factorization through a member of the sieve.
  let j := E.indexEquiv ⦋0⦌ i 0
  let R := ((E.hypercover.U.obj (op ⦋0⦌)).obj i).unop
  let g : equiv.inverse.obj (op R) ⟶ B j :=
    U.preimage ((specIso R).hom ≫ E.projection i 0)
  have h : (test (A := A) E.hypercover).π ⦋0⦌ i = g ≫ f j := by
    apply U.map_injective
    have hg : U.map g = (specIso R).hom ≫ E.projection i 0 := U.map_preimage _
    erw [test_π_spec (A := A) E.hypercover ⦋0⦌ i, U.map_comp, hg,
      Category.assoc, E.projection_f i 0]
    rfl
  rw [h]
  exact S.downward_closed (hsub _ (Sieve.ofArrows_mk B f j)) g

end Masullo.ADII.Descent.SmallCharts
