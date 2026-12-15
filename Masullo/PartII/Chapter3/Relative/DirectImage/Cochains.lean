module

public import Masullo.PartII.Chapter3.Relative.DirectImage.Fibre
public import Masullo.PartII.Chapter3.Relative.DirectImage.Augmentation

/-! Complete, Part II, Chapter 3.

ADIV v1, (4.2.2). Coordinate independence and restriction to a fixed base order. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.Fibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

section Cochains
variable {B J : Type u} [CommRing B] [Category.{u} J] {D E : J ⥤ CommAlgCat.{u} B}

/-- A natural family of linear equivalences identifies the simplicial replacements,
including the last face, where one has to transport the coefficient. -/
private theorem cochains_iso (L : LimitCochains D) (M : LimitCochains E)
    (e : ∀ i, D.obj i ≃ₗ[B] E.obj i)
    (he : ∀ {i j} (t : i ⟶ j) x, e j (D.map t x) = E.map t (e i x)) :
    Nonempty (DerivedCategory.Q.obj L.complex ≅ DerivedCategory.Q.obj M.complex) := by
  let S (n : ℕ) : L.complex.X (n : ℤ) ≃ₗ[B] M.complex.X (n : ℤ) :=
    (L.evaluate n).trans ((LinearEquiv.piCongrRight
      (fun σ : Fin (n+1) ⥤ J => e (σ.obj (Fin.last n)))).trans (M.evaluate n).symm)
  have hS (n : ℕ) (x : L.complex.X (n : ℤ)) (σ : Fin (n+1) ⥤ J) :
      M.evaluate n (S n x) σ = e _ (L.evaluate n x σ) :=
    congrFun ((M.evaluate n).apply_symm_apply _) σ
  have hd (n : ℕ) (x : L.complex.X (n : ℤ)) :
      S (n+1) (L.complex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) x) =
        M.complex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) (S n x) := by
    apply (M.evaluate (n+1)).injective
    funext σ
    rw [M.differential n (S n x) σ, hS, L.differential n x σ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [map_zsmul, hS, he]
    rfl
  let w (m : ℤ) : L.complex.X m ≅ M.complex.X m :=
    match m with
    | .ofNat n => (S n).toModuleIso
    | .negSucc n => (L.negative _ (Int.negSucc_lt_zero n)).iso (M.negative _ (Int.negSucc_lt_zero n))
  refine ⟨DerivedCategory.Q.mapIso (HomologicalComplex.Hom.isoOfComponents w ?_)⟩
  rintro (n | n) m hm
  · obtain rfl : m = ((n + 1 : ℕ) : ℤ) := by
      simp only [ComplexShape.up_Rel, Int.ofNat_eq_natCast] at hm
      omega
    ext x
    exact (hd n x).symm
  · exact (L.negative _ (Int.negSucc_lt_zero n)).eq_of_src _ _

/-- Nonnegative cochains, indexed by the natural numbers as in GB. -/
@[expose] public def positive (L : LimitCochains D) : CochainComplex (ModuleCat.{u} B) ℕ :=
  L.complex.restriction ComplexShape.embeddingUpNat

/-- Extending by zero recovers the original cochain model. -/
public theorem positive_iso (L : LimitCochains D) :
    Nonempty (DerivedCategory.Q.obj ((positive L).extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj L.complex) := by
  let K := positive L
  let w (m : ℤ) : (K.extend ComplexShape.embeddingUpNat).X m ≅ L.complex.X m :=
    match m with
    | .ofNat n => K.extendXIso _ (i := n) rfl
    | .negSucc n => (K.isZero_extend_X _ _ (by
        intro i hi
        change (i : ℤ) = Int.negSucc n at hi
        omega)).iso (L.negative _ (Int.negSucc_lt_zero n))
  refine ⟨DerivedCategory.Q.mapIso (HomologicalComplex.Hom.isoOfComponents w ?_)⟩
  rintro (n | n) m hm
  · obtain rfl : m = ((n + 1 : ℕ) : ℤ) := by
      simp only [ComplexShape.up_Rel, Int.ofNat_eq_natCast] at hm
      omega
    rw [HomologicalComplex.extend_d_eq (positive L) ComplexShape.embeddingUpNat
      (i := n) (j := n+1) (i' := Int.ofNat n) (j' := (↑(n+1) : ℤ)) rfl rfl,
      Category.assoc, Category.assoc]
    dsimp only [w]
    erw [Iso.inv_hom_id, Category.comp_id]
    rfl
  · exact ((L.negative _ (Int.negSucc_lt_zero n)).of_iso (w _)).eq_of_src _ _

private theorem by_coordinates (L : LimitCochains D) (M : LimitCochains E)
    {T : J → Type u} [∀ i, CommRing (T i)]
    (c : ∀ i, B →+* T i)
    (d : ∀ i, D.obj i ≃+* T i) (e : ∀ i, E.obj i ≃+* T i)
    (hd : ∀ i y, d i (algebraMap _ _ y) = c i y)
    (he : ∀ i y, e i (algebraMap _ _ y) = c i y)
    (hk : ∀ {i j} (t : i ⟶ j),
      (d j).toRingHom.comp ((D.map t).hom.toRingHom.comp (d i).symm.toRingHom) =
      (e j).toRingHom.comp ((E.map t).hom.toRingHom.comp (e i).symm.toRingHom)) :
    Nonempty (DerivedCategory.Q.obj L.complex ≅ DerivedCategory.Q.obj M.complex) := by
  let w (i : J) : D.obj i ≃ₐ[B] E.obj i :=
    AlgEquiv.ofCommutes ((d i).trans (e i).symm) fun x =>
      (e i).symm_apply_eq.mpr ((hd i x).trans (he i x).symm)
  apply cochains_iso L M (fun i => (w i).toLinearEquiv)
  intro i j t x
  apply (e j).injective
  change e j ((e j).symm (d j (D.map t x))) = e j (E.map t ((e i).symm (d i x)))
  rw [RingEquiv.apply_symm_apply]
  have h := RingHom.congr_fun (hk t) (d i x)
  change d j (D.map t ((d i).symm (d i x))) = _ at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h

private theorem scalar_natural {T : J → Type u} [∀ i, CommRing (T i)]
    (c : ∀ i, B →+* T i) (d : ∀ i, D.obj i ≃+* T i)
    (hd : ∀ i y, d i (algebraMap _ _ y) = c i y)
    {i j} (t : i ⟶ j) (y : B) :
    (d j).toRingHom.comp ((D.map t).hom.toRingHom.comp (d i).symm.toRingHom) (c i y) =
      c j y := by
  change d j ((D.map t).hom ((d i).symm (c i y))) = _
  rw [← hd, RingEquiv.symm_apply_apply, AlgHom.commutes, hd]

private def descend {S : Type u} [CommRing S] (W : J ⥤ CommAlgCat.{u} B)
    (p : B →+* S) (hp : Function.Surjective p)
    (c : ∀ i, S →+* W.obj i) (hc : ∀ i x, c i (p x) = algebraMap _ (W.obj i) x) :
    J ⥤ CommAlgCat.{u} S := by
  have hm {i j : J} (t : i ⟶ j) (r : S) :
      (W.map t).hom.toRingHom (c i r) = c j r := by
    obtain ⟨x, rfl⟩ := hp r
    exact (congrArg (W.map t).hom (hc i x)).trans
      (((W.map t).hom.commutes x).trans (hc j x).symm)
  let (i : J) : Algebra S (W.obj i) := (c i).toAlgebra
  let obj (i : J) := CommAlgCat.of S (W.obj i)
  let arr {i j : J} (t : i ⟶ j) : obj i ⟶ obj j :=
    CommAlgCat.ofHom { (W.map t).hom.toRingHom with commutes' := hm t }
  exact
    { obj := obj
      map := arr
      map_id := fun i => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom (W.map_id i) x)
      map_comp := fun s t => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom (W.map_comp s t) x) }

end Cochains


section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
variable (C : DiagonalChart g) (a : SimplexCategory)
local notation "Tests" => (ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory
local notation "J" => (Tests) × (ℕ+ × ℕ+)ᵒᵈ
local notation "Q " i:arg => tr (CompatibleTarget.object (finiteRelativeEnvelope C a (Prod.fst i)
  (Prod.fst (Prod.snd i)))) (Prod.snd (Prod.snd i))
local notation "P " i:arg => parameters C a i

/-- Any realization by PD ring coordinates computes the same complex as the
chosen diagram. Commutation with the arrows follows from their uniqueness. -/
private theorem comparison {Z E : J ⥤ CommAlgCat.{u} (C.completedPD a.len)}
    (d : ∀ i, Z.obj i ≃+* Q i)
    (hd : ∀ i x, d i (algebraMap _ _ x) = scalar C a i x)
    (hk : ∀ {i j : J} (t : i ⟶ j),
        let k := (d j).toRingHom.comp ((Z.map t).hom.toRingHom.comp (d i).symm.toRingHom)
        (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
        ∀ z, k ((P i) (MvPolynomial.X z)) = (P j) (MvPolynomial.X (positions C t z)))
    (e : ∀ i, E.obj i ≃+* Q i)
    (hs : ∀ i x, e i (algebraMap _ _ x) = scalar C a i x)
    (ht : ∀ {i j : J} (t : i ⟶ j),
        let k := (e j).toRingHom.comp ((E.map t).hom.toRingHom.comp (e i).symm.toRingHom)
        (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
        ∀ z, k ((P i) (MvPolynomial.X z)) = (P j) (MvPolynomial.X (positions C t z)))
    (M : LimitCochains E) :
    Nonempty (DerivedCategory.Q.obj (limitCochains_exists (Z)).some.complex ≅
      DerivedCategory.Q.obj M.complex) := by
  refine by_coordinates (limitCochains_exists (Z)).some M
    (T := fun i => (Q i)) (scalar (f := f) C a) d e hd hs ?_
  intro i j t
  exact (arrow C a t).unique
    ⟨(hk t).1, scalar_natural (D := (Z)) (T := fun i => (Q i)) (scalar C a) d hd t, (hk t).2⟩
    ⟨(ht t).1, scalar_natural (D := E) (T := fun i => (Q i)) (scalar C a) e hs t, (ht t).2⟩

local notation "K" => (Tests) × (ℕ+)ᵒᵈ

private def atOrder (n : ℕ+) : K ⥤ J where
  obj i := (i.1, n, i.2)
  map t := ⟨t.1, homOfLE ⟨le_rfl, leOfHom t.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. Keep all fibre simplices and all fibre
orders, but regard the terms at base order n as algebras over Dₙ. -/
public def orderDiagram {Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len)}
    (e : ∀ i, Z.obj i ≃+* Q i)
    (he : ∀ i x, e i (algebraMap _ _ x) = scalar C a i x)
    (n : ℕ+) : K ⥤ CommAlgCat.{u} (factorialPDBase C a n) := by
  let ι := atOrder (f := f) C n
  let W := ι ⋙ (Z)
  let c (i : K) : factorialPDBase C a n →+* W.obj i :=
    (e (ι.obj i)).symm.toRingHom.comp ((P (ι.obj i)).comp (MvPolynomial.C (R := factorialPDBase C a (ι.obj i).2.1)))
  have hc (i : K) (x : C.completedPD a.len) :
      c i (projection C a n x) = algebraMap _ (W.obj i) x :=
    (e (ι.obj i)).symm_apply_eq.mpr
      (he (ι.obj i) x).symm
  refine descend W (projection C a n) ?_ c hc
  intro r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨(pdSystem (C.pdEnvelope a.len).object.dividedPowers).of x, rfl⟩

/-- The scalar and arrow identities in a coordinate presentation. -/
@[expose] public def Coordinates (Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len))
    (e : ∀ i, Z.obj i ≃+* Q i) : Prop :=
  (∀ i x, e i (algebraMap _ _ x) = scalar C a i x) ∧
  ∀ {i j : J} (t : i ⟶ j),
    let k := (e j).toRingHom.comp ((Z.map t).hom.toRingHom.comp (e i).symm.toRingHom)
    (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
    ∀ z, k ((P i) (MvPolynomial.X z)) = (P j) (MvPolynomial.X (positions C t z))

/-- One choice of the diagram with its coordinates. -/
public def model :
    Σ Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len),
      { e : ∀ i, Z.obj i ≃+* Q i // Coordinates (f := f) C a Z e } := by
  apply Classical.choice
  obtain ⟨Z, e, h⟩ := resolution (f := f) C a
  exact ⟨⟨Z, e, h⟩⟩

/-- The chosen diagram of Dₙ-algebras at order n. -/
@[expose] public def order (n : ℕ+) : K ⥤ CommAlgCat.{u} (factorialPDBase C a n) :=
  let M := model (f := f) C a
  orderDiagram (f := f) C a (Z := M.1) M.2.val M.2.property.1 n

/-- Coordinate presentation with separate binders for the position and
the generator, as in the definition of a PD resolution. -/
@[expose] public def Presented (Z : J ⥤ CommAlgCat.{u} (C.completedPD a.len)) : Prop :=
  ∃ e : ∀ i, Z.obj i ≃+* Q i,
    (∀ i x, e i (algebraMap _ _ x) = scalar C a i x) ∧
    ∀ {i j : J} (t : i ⟶ j),
      let k := (e j).toRingHom.comp ((Z.map t).hom.toRingHom.comp (e i).symm.toRingHom)
      (Q i).dividedPowers.IsDPMorphism (Q j).dividedPowers k ∧
      ∀ (p : Fin (i.1.2.len + 1)) (z : i.1.1.obj.V),
        k ((P i) (MvPolynomial.X (p, z))) = (P j) (MvPolynomial.X (positions C t (p, z)))

/-- The chosen totalization computes the derived limit of any presentation.
In particular the quantifier over PD resolutions is inhabited. -/
public theorem transport (L : DerivedCategory (ModuleCat.{u} (C.completedPD a.len)))
    (h : Nonempty (L ≅ DerivedCategory.Q.obj
      (limitCochains_exists (model (f := f) C a).1).some.complex)) :
    (∃ D, Presented (f := f) C a D) ∧
    ∀ D, Presented (f := f) C a D → ∀ M : LimitCochains D,
      Nonempty (L ≅ DerivedCategory.Q.obj M.complex) := by
  let M := model (f := f) C a
  constructor
  · exact ⟨M.1, M.2.val, M.2.property.1, fun {_ _} t =>
      ⟨(M.2.property.2 t).1, fun p z => (M.2.property.2 t).2 (p, z)⟩⟩
  · rintro D ⟨e, hs, ht⟩ K₀
    obtain ⟨w⟩ := h
    obtain ⟨v⟩ := comparison (f := f) C a
      (Z := M.1) (E := D) M.2.val M.2.property.1 M.2.property.2 e hs
      (fun {_ _} t => ⟨(ht t).1, fun z => (ht t).2 z.1 z.2⟩) K₀
    exact ⟨w ≪≫ v⟩

end Diagram
end Masullo.ADIV.RelativeDiagonal.Fibre
