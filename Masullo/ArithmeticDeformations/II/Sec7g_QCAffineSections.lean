module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentAffine

/-!
# Quasi-coherent sections on the small étale site of an affine scheme

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 951).
For each module `M` over `A` we restrict the fpqc sheaf of pullback sections of
`tilde M` to the small étale site of `Spec A`. The affine comparison identifies
its restriction maps with base change on the coefficient of a tensor. This
applies separately to the terms used in the proof of hyperdescent.

The cohomology uses `Sheaf.H'.{0}` explicitly, so that the Ext groups live
in the morphism universe of the site, as in the StacksFrontier vanishing theorem.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct
open scoped ChangeOfRings
open Stacks.Sites Stacks.AlgebraicGeometry.SectionsColimit

variable {A B C : CommRingCat.{0}} (M : ModuleCat.{0} A)

/-- Paper: Theorem 7.3.1, p. 16. The small étale abelian sheaf associated to
the quasi-coherent module `tilde M` on `Spec A`. -/
@[expose] def qcEtaleSheaf : Sheaf (Spec A).smallEtaleTopology AddCommGrpCat.{0} :=
  ((Scheme.Etale.forget (Spec A)).sheafPushforwardContinuous AddCommGrpCat.{0}
    (Spec A).smallEtaleTopology (Scheme.fpqcTopology.over (Spec A))).obj
    (fpqcOverAssociatedSheaf (Spec A) (tilde M))

/-- Paper: Theorem 7.3.1, p. 16. All positive cohomology groups of the
associated sheaf vanish on every étale object with affine total space. -/
theorem isZero_qcEtaleSheaf_H' (U : (Spec A).Etale) [hU : IsAffine U.left]
    (p : ℕ) (hp : 0 < p) : IsZero (Sheaf.H'.{0} (qcEtaleSheaf M) p U) :=
  isZero_sheafCohomology_succ_smallEtaleAffine (Spec A) (tilde M) U hU p hp

variable {f : A ⟶ B} {k : A ⟶ C}

/-- The object of the small étale site given by an étale ring map `f : A ⟶ B`. -/
@[expose] def qcEtaleSpec (hf : f.hom.Etale) : (Spec A).Etale :=
  letI : Etale (Spec.map f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hf
  Scheme.Etale.mk (Spec.map f)

/-- Paper: Theorem 7.3.1, p. 16. Affine vanishing for the object given by `Spec f`. -/
theorem isZero_qcEtaleSheaf_H'_spec (hf : f.hom.Etale) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H'.{0} (qcEtaleSheaf M) p (qcEtaleSpec hf)) :=
  isZero_qcEtaleSheaf_H' M (qcEtaleSpec hf) (hU := inferInstanceAs (IsAffine (Spec B))) p hp

/-- The morphism `Spec C ⟶ Spec B` over `Spec A` associated to a commuting
triangle of ring maps. Only the two structure maps need étaleness hypotheses. -/
@[expose] def qcEtaleSpecMap (hf : f.hom.Etale) (hk : k.hom.Etale)
    (g : B ⟶ C) (h : f ≫ g = k) : qcEtaleSpec hk ⟶ qcEtaleSpec hf :=
  MorphismProperty.Over.homMk (Spec.map g) (spec_map_comp_eq f g k h)

/-- Paper: Theorem 7.3.1, p. 16. Sections over `Spec B` are the additive group
of `B ⊗[A] M`, with the algebra structure induced by the given map `f`. The
comparison is obtained by taking global sections of the affine pullback of `tilde M`. -/
def qcEtaleSectionsIso (hf : f.hom.Etale) :
    letI := f.hom.toAlgebra
    (qcEtaleSheaf M).obj.obj (op (qcEtaleSpec hf)) ≅ AddCommGrpCat.of (B ⊗[A] M) :=
  letI := f.hom.toAlgebra
  (forget₂ (ModuleCat B) AddCommGrpCat).mapIso (tildeSectionsPullbackIso f M)

section

private theorem inv_tmul {N : ModuleCat.{0} B} (f : A ⟶ B)
    (e : N ≅ (ModuleCat.extendScalars f.hom).obj M) (b : B) (m : M) (x : N)
    (hx : e.hom x = (1 : B) ⊗ₜ[A, f.hom] m) :
    e.inv (b ⊗ₜ[A, f.hom] m) = b • x := by
  have hu : e.inv ((1 : B) ⊗ₜ[A, f.hom] m) = x :=
    (congrArg (fun y => e.inv y) hx.symm).trans (ConcreteCategory.congr_hom e.hom_inv_id x)
  have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
    (congrArg (fun y : B => y ⊗ₜ[A, f.hom] m) (mul_one b))
  exact (congrArg (fun y => e.inv y) ht.symm).trans
    ((e.inv.hom.map_smul b ((1 : B) ⊗ₜ[A, f.hom] m)).trans (congrArg (fun y => b • y) hu))

private theorem restrict_smul_pullback {S : Scheme.{0}} (F : S.Modules)
    {X Y : Over S} (g : X ⟶ Y) (r : Γ(Y.left, ⊤)) (s : Γ(F, ⊤)) :
    pullbackSectionsMap F g (r • sectionsPullbackMap Y.hom F s) =
      g.left.appTop r • sectionsPullbackMap X.hom F s := by
  rw [pullbackSectionsMap_smul, pullbackSectionsMap_sectionsPullbackMap]

end

/-- Multiply the pullback of the section represented by `m` by the function
`r` on the étale object `U`. -/
@[expose] def qcEtaleSection (U : (Spec A).Etale) (r : Γ(U.left, ⊤)) (m : M) :
    (qcEtaleSheaf M).obj.obj (op U) :=
  r • sectionsPullbackMap U.hom (tilde M) (tilde.toOpen M ⊤ m)

/-- Under restriction the coefficient pulls back and the section from the base
restricts to the same section pulled back to the new object. -/
theorem qcEtaleSection_map {U V : (Spec A).Etale} (g : V ⟶ U)
    (r : Γ(U.left, ⊤)) (m : M) :
    (qcEtaleSheaf M).obj.map g.op (qcEtaleSection M U r m) =
      qcEtaleSection M V (g.left.appTop r) m :=
  restrict_smul_pullback (tilde M) ((Scheme.Etale.forget (Spec A)).map g) r
    (tilde.toOpen M ⊤ m)

/-- The geometric section corresponding to `b ⊗ m` is the pullback of `m`
multiplied by the function represented by `b`. -/
theorem qcEtaleSectionsIso_inv_tmul (hf : f.hom.Etale) (b : B) (m : M) :
    letI := f.hom.toAlgebra
    (qcEtaleSectionsIso M hf).inv (b ⊗ₜ[A] m) =
      qcEtaleSection M (qcEtaleSpec hf) ((Scheme.ΓSpecIso B).inv b) m :=
  inv_tmul M f (tildeSectionsPullbackIso f M) b m
    (specSectionsMap f ((tilde.functor A).obj M) (tilde.adjunction.unit.app M m))
    (tildeSectionsPullbackIso_specSectionsMap f M m)

/-- Paper: Theorem 7.3.1, p. 16. Along `Spec g` over `Spec A`, restriction
carries the section represented by `b ⊗ m` to the one represented by `g b ⊗ m`. -/
theorem qcEtaleSectionsIso_map_tmul (hf : f.hom.Etale) (hk : k.hom.Etale)
    (g : B ⟶ C) (h : f ≫ g = k) (b : B) (m : M) :
    letI := f.hom.toAlgebra
    letI := k.hom.toAlgebra
    (qcEtaleSheaf M).obj.map (qcEtaleSpecMap hf hk g h).op
      ((qcEtaleSectionsIso M hf).inv (b ⊗ₜ[A] m)) =
        (qcEtaleSectionsIso M hk).inv (g b ⊗ₜ[A] m) := by
  rw [qcEtaleSectionsIso_inv_tmul, qcEtaleSectionsIso_inv_tmul]
  refine (qcEtaleSection_map M (qcEtaleSpecMap hf hk g h) ((Scheme.ΓSpecIso B).inv b) m).trans ?_
  exact congrArg (fun r => qcEtaleSection M (qcEtaleSpec hk) r m)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) b).symm

/-- The additive map `g ⊗ id` for a triangle of algebras under `A`. -/
@[expose] def qcEtaleTensorMap (g : B ⟶ C) (h : f ≫ g = k) :
    letI := f.hom.toAlgebra
    letI := k.hom.toAlgebra
    AddCommGrpCat.of (B ⊗[A] M) ⟶ AddCommGrpCat.of (C ⊗[A] M) :=
  let u : Under.mk f ⟶ Under.mk k := Under.homMk g h
  AddCommGrpCat.ofHom
    (TensorProduct.map (CommRingCat.toAlgHom u).toLinearMap
      (LinearMap.id (R := A) (M := M))).toAddMonoidHom

/-- Base change along the triangle acts on the first tensor factor. -/
theorem qcEtaleTensorMap_tmul (g : B ⟶ C) (h : f ≫ g = k) (b : B) (m : M) :
    letI := f.hom.toAlgebra
    letI := k.hom.toAlgebra
    qcEtaleTensorMap M g h (b ⊗ₜ[A] m) = g b ⊗ₜ[A] m := rfl

section

private theorem tensor_hom_ext {U : Under A} {D : AddCommGrpCat.{0}}
    {i j : AddCommGrpCat.of (U ⊗[A] M) ⟶ D}
    (h : ∀ (b : U) (m : M), i (b ⊗ₜ[A] m) = j (b ⊗ₜ[A] m)) : i = j := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m => exact h b m
  | add x y hx hy => rw [map_add, map_add, hx, hy]

-- Prove the implication for arbitrary additive groups before inserting the sheaf values.
private theorem tensor_naturality (g : B ⟶ C) (h : f ≫ g = k) {D E : AddCommGrpCat.{0}}
    (i : (letI := f.hom.toAlgebra; AddCommGrpCat.of (B ⊗[A] M)) ⟶ D)
    (j : (letI := k.hom.toAlgebra; AddCommGrpCat.of (C ⊗[A] M)) ⟶ E)
    (r : D ⟶ E)
    (w : letI := f.hom.toAlgebra
         letI := k.hom.toAlgebra
         ∀ (b : B) (m : M), r (i (b ⊗ₜ[A] m)) = j (g b ⊗ₜ[A] m)) :
    i ≫ r = qcEtaleTensorMap M g h ≫ j := by
  refine tensor_hom_ext M (U := Under.mk f) fun b m => ?_
  exact (w b m).trans (congrArg (fun y => j y) (qcEtaleTensorMap_tmul M g h b m).symm)

end

/-- The maps from the tensor products to sections commute with restriction. -/
theorem qcEtaleSectionsIso_inv_naturality (hf : f.hom.Etale) (hk : k.hom.Etale)
    (g : B ⟶ C) (h : f ≫ g = k) :
    (qcEtaleSectionsIso M hf).inv ≫ (qcEtaleSheaf M).obj.map (qcEtaleSpecMap hf hk g h).op =
      qcEtaleTensorMap M g h ≫ (qcEtaleSectionsIso M hk).inv :=
  tensor_naturality M g h (D := (qcEtaleSheaf M).obj.obj (op (qcEtaleSpec hf)))
    (E := (qcEtaleSheaf M).obj.obj (op (qcEtaleSpec hk)))
    (qcEtaleSectionsIso M hf).inv (qcEtaleSectionsIso M hk).inv
    ((qcEtaleSheaf M).obj.map (qcEtaleSpecMap hf hk g h).op)
    (qcEtaleSectionsIso_map_tmul M hf hk g h)

/-- Paper: Theorem 7.3.1, p. 16. The canonical section isomorphisms
intertwine restriction and `g ⊗ id` for every triangle over `A`. -/
theorem qcEtaleSectionsIso_naturality (hf : f.hom.Etale) (hk : k.hom.Etale)
    (g : B ⟶ C) (h : f ≫ g = k) :
    (qcEtaleSheaf M).obj.map (qcEtaleSpecMap hf hk g h).op ≫ (qcEtaleSectionsIso M hk).hom =
      (qcEtaleSectionsIso M hf).hom ≫ qcEtaleTensorMap M g h := by
  rw [← cancel_epi (qcEtaleSectionsIso M hf).inv, Iso.inv_hom_id_assoc,
    ← Category.assoc, qcEtaleSectionsIso_inv_naturality M hf hk g h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Naturality on the category of étale algebras -/

/-- The étale algebras among the rings under `A`. -/
@[expose] def etaleAlgebras (A : CommRingCat.{0}) : ObjectProperty (Under A) :=
  fun U => U.hom.hom.Etale

/-- Taking spectra of étale algebras, with arrows reversed for evaluation
of a presheaf on the small étale site. -/
@[expose] def qcEtaleSpecFunctor (A : CommRingCat.{0}) :
    (etaleAlgebras A).FullSubcategory ⥤ (Spec A).Etaleᵒᵖ where
  obj U := op (qcEtaleSpec (f := U.obj.hom) U.property)
  map {U V} g := (qcEtaleSpecMap (f := U.obj.hom) (k := V.obj.hom)
    U.property V.property g.hom.right (Under.w g.hom)).op
  map_id U := Quiver.Hom.unop_inj <|
    MorphismProperty.Over.Hom.ext (Spec.map_id U.obj.right)
  map_comp g h := Quiver.Hom.unop_inj <|
    MorphismProperty.Over.Hom.ext (Spec.map_comp g.hom.right h.hom.right)

/-- The additive group of `B ⊗[A] M`, functorial in the algebra `B` under `A`. -/
@[expose] def qcTensorFunctor : Under A ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (U ⊗[A] M)
  map g := qcEtaleTensorMap M g.right (Under.w g)
  map_id U := by exact tensor_hom_ext M (U := U) fun _ _ => rfl
  map_comp {U V W} g h := by exact tensor_hom_ext M (U := U) fun _ _ => rfl

/-- Paper: Theorem 7.3.1, p. 16. The restriction of the associated sheaf
to spectra of étale algebras is naturally isomorphic to the tensor product functor. -/
def qcEtaleSectionsNatIso :
    qcEtaleSpecFunctor A ⋙ (qcEtaleSheaf M).obj ≅
      (etaleAlgebras A).ι ⋙ qcTensorFunctor M :=
  NatIso.ofComponents (fun U => qcEtaleSectionsIso M (f := U.obj.hom) U.property)
    (fun {U V} g => qcEtaleSectionsIso_naturality M (f := U.obj.hom) (k := V.obj.hom)
      U.property V.property g.hom.right (Under.w g.hom))

/-- The comparison on a diagram uses the canonical affine isomorphism at each object. -/
theorem qcEtaleSectionsNatIso_app (U : (etaleAlgebras A).FullSubcategory) :
    (qcEtaleSectionsNatIso M).app U = qcEtaleSectionsIso M (f := U.obj.hom) U.property := by
  rfl

/-! ### Algebras with a given scalar action -/

section Algebra

-- The action on the underlying ring in `Under A` is given by multiplication.
-- It agrees with the supplied action by `Algebra.smul_def`.
private def tensorAlgebraIso (R : Type) [CommRing R] [Algebra A R] :
    AddCommGrpCat.of ((CommRingCat.mkUnder A R) ⊗[A] M) ≅ AddCommGrpCat.of (R ⊗[A] M) :=
  let e : (CommRingCat.mkUnder A R) ≃ₗ[A] R :=
    { AddEquiv.refl R with
      map_smul' a x := (Algebra.smul_def (R := A) (A := R) a x).symm }
  (TensorProduct.congr e (LinearEquiv.refl A (M : Type))).toAddEquiv.toAddCommGrpIso

variable {R T : Type} [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]

/-- Affine sections with a pre-existing algebra structure on `R`.
The comparison uses the given scalar action in the tensor product. -/
def qcEtaleSectionsIsoOfAlgebra (hf : (algebraMap A R).Etale) :
    (qcEtaleSheaf M).obj.obj
      (op (qcEtaleSpec (f := CommRingCat.ofHom (algebraMap A R)) hf)) ≅
      AddCommGrpCat.of (R ⊗[A] M) :=
  qcEtaleSectionsIso M (f := CommRingCat.ofHom (algebraMap A R)) hf ≪≫ tensorAlgebraIso M R

/-- The comparison with the given algebra structure has the same geometric
normalization on pure tensors. -/
theorem qcEtaleSectionsIsoOfAlgebra_inv_tmul (hf : (algebraMap A R).Etale) (r : R) (m : M) :
    (qcEtaleSectionsIsoOfAlgebra M hf).inv (r ⊗ₜ[A] m) =
      qcEtaleSection M (qcEtaleSpec (f := CommRingCat.ofHom (algebraMap A R)) hf)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) m :=
  qcEtaleSectionsIso_inv_tmul M (f := CommRingCat.ofHom (algebraMap A R)) hf r m

/-- The small étale morphism induced by a homomorphism of étale `A`-algebras. -/
@[expose] def qcEtaleSpecMapOfAlgHom (hf : (algebraMap A R).Etale)
    (hk : (algebraMap A T).Etale) (g : R →ₐ[A] T) :
    qcEtaleSpec (f := CommRingCat.ofHom (algebraMap A T)) hk ⟶
      qcEtaleSpec (f := CommRingCat.ofHom (algebraMap A R)) hf :=
  qcEtaleSpecMap (f := CommRingCat.ofHom (algebraMap A R))
    (k := CommRingCat.ofHom (algebraMap A T)) hf hk (CommRingCat.ofHom g.toRingHom)
    (Under.w (g.toUnder (R := A)))

private theorem tensorAlgebraIso_naturality (g : R →ₐ[A] T) :
    qcEtaleTensorMap M (f := CommRingCat.ofHom (algebraMap A R))
      (k := CommRingCat.ofHom (algebraMap A T)) (CommRingCat.ofHom g.toRingHom)
      (Under.w (g.toUnder (R := A))) ≫ (tensorAlgebraIso M T).hom =
    (tensorAlgebraIso M R).hom ≫ AddCommGrpCat.ofHom
      (TensorProduct.map g.toLinearMap (LinearMap.id (R := A) (M := M))).toAddMonoidHom :=
  tensor_hom_ext M (U := CommRingCat.mkUnder A R) fun _ _ => rfl

private theorem trans_naturality {D E X Y Z W : AddCommGrpCat.{0}}
    (e : D ≅ X) (f : E ≅ Y) (i : X ≅ Z) (j : Y ≅ W)
    (a : D ⟶ E) (b : X ⟶ Y) (c : Z ⟶ W)
    (ha : a ≫ f.hom = e.hom ≫ b) (hb : b ≫ j.hom = i.hom ≫ c) :
    a ≫ (f ≪≫ j).hom = (e ≪≫ i).hom ≫ c := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ha, Category.assoc, hb, Category.assoc]

/-- With the given algebra structures, restriction corresponds to
`TensorProduct.map g.toLinearMap LinearMap.id`. -/
theorem qcEtaleSectionsIsoOfAlgebra_naturality (hf : (algebraMap A R).Etale)
    (hk : (algebraMap A T).Etale) (g : R →ₐ[A] T) :
    (qcEtaleSheaf M).obj.map (qcEtaleSpecMapOfAlgHom hf hk g).op ≫
        (qcEtaleSectionsIsoOfAlgebra M hk).hom =
      (qcEtaleSectionsIsoOfAlgebra M hf).hom ≫ AddCommGrpCat.ofHom
        (TensorProduct.map g.toLinearMap (LinearMap.id (R := A) (M := M))).toAddMonoidHom :=
  trans_naturality (qcEtaleSectionsIso M (f := CommRingCat.ofHom (algebraMap A R)) hf)
    (qcEtaleSectionsIso M (f := CommRingCat.ofHom (algebraMap A T)) hk)
    (tensorAlgebraIso M R) (tensorAlgebraIso M T)
    ((qcEtaleSheaf M).obj.map (qcEtaleSpecMapOfAlgHom hf hk g).op) _ _
    (qcEtaleSectionsIso_naturality M (f := CommRingCat.ofHom (algebraMap A R))
      (k := CommRingCat.ofHom (algebraMap A T)) hf hk (CommRingCat.ofHom g.toRingHom)
      (Under.w (g.toUnder (R := A))))
    (tensorAlgebraIso_naturality M g)

/-- Restriction along `Spec g`, expressed in the two tensor product coordinates. -/
@[expose] def qcEtaleRestrictionOfAlgHom (hf : (algebraMap A R).Etale)
    (hk : (algebraMap A T).Etale) (g : R →ₐ[A] T) :
    AddCommGrpCat.of (R ⊗[A] M) ⟶ AddCommGrpCat.of (T ⊗[A] M) :=
  (qcEtaleSectionsIsoOfAlgebra M hf).inv ≫
    (qcEtaleSheaf M).obj.map (qcEtaleSpecMapOfAlgHom hf hk g).op ≫
      (qcEtaleSectionsIsoOfAlgebra M hk).hom

/-- The restriction in tensor product coordinates is `g ⊗ id`. -/
theorem qcEtaleRestrictionOfAlgHom_eq (hf : (algebraMap A R).Etale)
    (hk : (algebraMap A T).Etale) (g : R →ₐ[A] T) :
    qcEtaleRestrictionOfAlgHom M hf hk g = AddCommGrpCat.ofHom
      (TensorProduct.map g.toLinearMap (LinearMap.id (R := A) (M := M))).toAddMonoidHom := by
  rw [qcEtaleRestrictionOfAlgHom, qcEtaleSectionsIsoOfAlgebra_naturality, Iso.inv_hom_id_assoc]

/-- Paper: Theorem 7.3.1, p. 16. Restriction along an algebra homomorphism
acts on the coefficient of a pure tensor for the given algebra structures. -/
theorem qcEtaleRestrictionOfAlgHom_tmul (hf : (algebraMap A R).Etale)
    (hk : (algebraMap A T).Etale) (g : R →ₐ[A] T) (r : R) (m : M) :
    qcEtaleRestrictionOfAlgHom M hf hk g (r ⊗ₜ[A] m) = g r ⊗ₜ[A] m := by
  rw [qcEtaleRestrictionOfAlgHom_eq]
  rfl

end Algebra

end Masullo.ADII.Descent
