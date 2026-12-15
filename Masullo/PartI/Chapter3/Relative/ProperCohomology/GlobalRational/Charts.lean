module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Cover

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. A finite diagram of actual
affine opens, viewed as étale charts, for a proper scheme over an affine
base. Complete, Theorem I.3.5.5.1, pp. 107–108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits Opposite AlgebraicGeometry

variable (X : Scheme.{0})

/-- Forget the affineness witness, keeping the restriction direction. -/
@[expose] def affineInclusion : (↥X.affineOpens)ᵒᵖ ⥤ X.Opensᵒᵖ where
  obj U := op U.unop.val
  map f := (homOfLE (show _ ≤ _ from f.unop.le)).op

/-- Each affine open as an affine étale chart. On inclusions use the
actual restriction homomorphism of the structure sheaf. -/
@[expose] def affineCharts : ↥X.affineOpens ⥤ X.AffineEtale where
  obj U :=
    let h : IsAffineOpen U.val := U.property
    have : IsOpenImmersion h.fromSpec := h.isOpenImmersion_fromSpec
    Scheme.AffineEtale.mk h.fromSpec
  map {U V} f :=
    let a : U.val ⟶ V.val := homOfLE f.le
    MorphismProperty.CostructuredArrow.homMk (X.presheaf.map a.op).op trivial
      (IsAffineOpen.map_fromSpec V.property U.property a.op)
  map_id U := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Quiver.Hom.op (X.presheaf.map_id (op U.val))
  map_comp {U V W} f g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    let a : U.val ⟶ V.val := homOfLE f.le
    let b : V.val ⟶ W.val := homOfLE g.le
    exact congrArg Quiver.Hom.op (X.presheaf.map_comp b.op a.op)

private def asAffine {I : Type} [SmallCategory I]
    (F : I ⥤ X.Opensᵒᵖ) (h : ∀ i, IsAffineOpen (F.obj i).unop) :
    I ⥤ (↥X.affineOpens)ᵒᵖ where
  obj i := op ⟨(F.obj i).unop, h i⟩
  map f := (homOfLE (show _ ≤ _ from (F.map f).unop.le)).op

private lemma finite_affines [CompactSpace X] :
    ∃ (n : ℕ) (U : Fin (n+1) → X.Opens), (∀ k, IsAffineOpen (U k)) ∧ ⨆ k, U k = ⊤ := by
  let V := X.affineCover.finiteSubcover
  let _ := Fintype.ofFinite V.I₀
  let e := (Fintype.equivFin V.I₀).symm
  let U : Fin (Fintype.card V.I₀ + 1) → X.Opens :=
    Fin.cases ⊥ (fun i => (V.f (e i)).opensRange)
  refine ⟨_, U, ?_, top_unique ?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact isAffineOpen_bot X
    | succ i => exact isAffineOpen_opensRange (V.f (e i))
  · rw [← V.iSup_opensRange]
    apply iSup_le
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    exact le_iSup U k.succ

variable {X} {R : Type} [CommRing R]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Properness over the affine base gives
a finite diagram of affine opens which computes the value at the whole
scheme of every integral section complex exact on open pairs. The empty
scheme is included by adjoining the empty affine open to the cover. -/
theorem proper_diagram (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    ∃ (n : ℕ) (F : cube n (Discrete Unit) ⥤ (↥X.affineOpens)ᵒᵖ),
      Computes ((Functor.const (Discrete Unit)).obj (op (⊤ : X.Opens))) n
        (F ⋙ affineInclusion X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨n, U, hu, hU⟩ := finite_affines X
  have h (u v : X.Opens) (a : IsAffineOpen u) (b : IsAffineOpen v) : IsAffineOpen (u ⊓ v) :=
    (isAffineHom_diagonal_iff (f := f)).mp inferInstance ⊤ (isAffineOpen_top _)
      u (by simp) v (by simp) a b
  let C := Functor.const (Discrete Unit) (C := X.Opensᵒᵖ)
  obtain ⟨F, hF, hcomp⟩ := finite_cover IsAffineOpen h (C.obj (op ⊤)) n
    (fun k => C.obj (op (U k))) (fun k _ => hu k) (fun _ => hU)
  have he : asAffine X F hF ⋙ affineInclusion X = F :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨n, asAffine X F hF, he.symm ▸ hcomp⟩

end Masullo.ADII.Scholze.Projectivity.GlobalRational
