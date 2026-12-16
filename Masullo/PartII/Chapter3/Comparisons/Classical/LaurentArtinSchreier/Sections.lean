module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections

/-!
# Étale sections on the characteristic-p affines

ADIV v1, Theorem 5.5.1 and Example 5.5.1, pp. 32–33.
Complete, II.3.8.4.1–2, p. 211 (`2:eq:p-etale-affine`, `2:eg:p-et-point`).

The cosimplicial rings give a **simplicial** scheme. Use the sections
of the two additive sheaves of the Artin–Schreier resolution as a strict
model, with pullback of functions for every simplex operator. In one
column we compare with derived sections on the small étale site. For
the total complex we take alternating cochains of each of the same two
rows and then the shifted cone. This avoids totalizing a diagram in a
triangulated category or choosing lifts between injective resolutions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open AlgebraicGeometry CategoryTheory CochainComplex FiniteFixed Opposite
open Stacks.ArtinSchreier

attribute [local instance] HasDerivedCategory.standard
universe u

section Fibres

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
    {P S : J ⥤ CochainComplex C ℤ} (φ : P ⟶ P) (ψ : S ⟶ S)

private def fibresHom (a : P ⟶ S) (h : φ ≫ a = a ≫ ψ) : fibres P φ ⟶ fibres S ψ where
  app j := fibreMap (φ.app j) (ψ.app j) (a.app j) (NatTrans.congr_app h j)
  naturality i j f :=
    fibre_square (φ.naturality f).symm (NatTrans.congr_app h j) (NatTrans.congr_app h i)
      (ψ.naturality f).symm (a.naturality f)

private theorem fibresHom_comp (a : P ⟶ S) (b : S ⟶ P)
    (ha : φ ≫ a = a ≫ ψ) (hb : ψ ≫ b = b ≫ φ) (hab : a ≫ b = 𝟙 P) :
    fibresHom φ ψ a ha ≫ fibresHom ψ φ b hb = 𝟙 _ := by
  refine NatTrans.ext (funext fun j => ?_)
  change fibreMap _ _ (a.app j) (NatTrans.congr_app ha j) ≫
    fibreMap _ _ (b.app j) (NatTrans.congr_app hb j) = 𝟙 _
  rw [← fibreMap_comp, ← fibreMap_id (φ.app j)]
  congr 1
  exact NatTrans.congr_app hab j

private def fibresIso (a : P ≅ S) (h : φ ≫ a.hom = a.hom ≫ ψ) :
    fibres P φ ≅ fibres S ψ :=
  have h' : ψ ≫ a.inv = a.inv ≫ φ := by
    rw [Iso.comp_inv_eq, Category.assoc, h, a.inv_hom_id_assoc]
  ⟨fibresHom φ ψ a.hom h, fibresHom ψ φ a.inv h',
    fibresHom_comp _ _ _ _ _ _ a.hom_inv_id, fibresHom_comp _ _ _ _ _ _ a.inv_hom_id⟩

end Fibres

variable (p : Nat.Primes)

/-- The simplicial affine scheme with rings of coordinates Xᵃ/p. -/
@[expose] def reducedAffine (X : CosimplicialObject CommRingCat.{u}) :
    SimplicialObject Scheme.{u} :=
  ((reduced p).obj X).op ⋙ Scheme.Spec

/-- Global functions on the reduced affine with their pullbacks. -/
@[expose] def functions : CommRingCat.{u} ⥤ CommRingCat.{u} :=
  modPrime p ⋙ Scheme.Spec.rightOp ⋙ Scheme.Γ

/-- The cosimplicial functions are obtained from the simplicial scheme
by the contravariant global sections functor. -/
theorem functions_eq (X : CosimplicialObject CommRingCat.{u}) :
    X ⋙ functions p = (reducedAffine p X).rightOp ⋙ Scheme.Γ := rfl

/-- The prime vanishes also on global functions. -/
theorem prime_zero_functions (R : CommRingCat.{u}) : (p.val : (functions p).obj R) = 0 := by
  let f := (Scheme.ΓSpecIso ((modPrime p).obj R)).inv.hom
  exact (map_natCast f p.val).symm.trans ((congrArg f (prime_zero p R)).trans (map_zero f))

/-- Absolute Frobenius on global functions, including pullback compatibility. -/
@[expose] def sectionFrobenius : functions.{u} p ⟶ functions p where
  app R :=
    let F : ∀ (S : CommRingCat.{u}), (p.val : S) = 0 → (S ⟶ S) :=
      fun S h => CommRingCat.ofHom (frobeniusRingHom S p.property h)
    F _ (prime_zero_functions p R)
  naturality R S f := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (map_pow ((functions p).map f).hom x p.val).symm

/-- The affine identification of the quotient rings with global functions. -/
def functionsIso : modPrime.{u} p ≅ functions p :=
  Functor.isoWhiskerLeft (modPrime p) Scheme.SpecΓIdentity.symm

/-- The affine identification is equivariant for the two power maps. -/
theorem functionsIso_comm :
    absoluteFrobenius.{u} p ≫ (functionsIso p).hom =
      (functionsIso p).hom ≫ sectionFrobenius p := by
  refine NatTrans.ext (funext fun R => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  exact map_pow ((functionsIso p).hom.app R).hom x p.val

section Columns

/-- Additive group of a ring, in degree zero. -/
@[expose] def singleGroup : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
    CochainComplex.singleFunctor _ 0

/-- The functorial two-term complex of sections on each affine, before
raising the coefficient universe. Its maps are induced by pullback on
both copies of the global functions. -/
@[expose] def sectionColumn :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  fibres (functions p ⋙ singleGroup) (Functor.whiskerRight (sectionFrobenius p) singleGroup)

variable (R : CommRingCat.{u})

local notation "Y" => Spec (Functor.obj (modPrime p) R)

/-- On the identity étale object the lifted arrow between the two
groups of functions is the negative of the Artin–Schreier sheaf map.
Thus we use 1 − F with the sign of the paper. -/
theorem section_differential :
    let V := Stacks.ArtinSchreier.additiveCoefficients.{u,u+1}
    𝟙 (V.obj ((functions p).obj R)) - V.map ((sectionFrobenius p).app R) =
      -((artinSchreierMap.{u,u+1} Y p.property (prime_zero_functions p R)).hom.app
        (op (Scheme.Etale.mk (𝟙 Y)))) := by
  intro V
  ext x
  apply ULift.ext
  let a : (functions p).obj R := x.down
  exact (neg_sub (a ^ p.val) a).symm

private def columnIso :
    fibres (modPrime.{u} p ⋙ singleGroup)
      (Functor.whiskerRight (absoluteFrobenius p) singleGroup) ≅ sectionColumn p := by
  let H := (Functor.whiskeringRight CommRingCat.{u} _ _).obj singleGroup.{u}
  exact fibresIso (H.map (absoluteFrobenius p)) (H.map (sectionFrobenius p))
    (H.mapIso (functionsIso p)) (by
      rw [Functor.mapIso_hom, ← Functor.map_comp, functionsIso_comm, Functor.map_comp])

/-- The individual columns compute genuine derived sections of the
constant mod-p sheaf on the small étale site. The comparison uses
the affine Artin–Schreier calculation with the specified universe lift. -/
def sectionColumnIso :
    EtaleCoefficients.value Y p.val ≅ FiniteFixed.lift.{u}.obj ((sectionColumn p).obj R) := by
  let I := EtaleCoefficients.coefficientResolution Y p.val
  let t := EtaleCoefficients.identityTerminal Y
  let e := affineUliftIso ((modPrime p).obj R) p.property (prime_zero p R) I _ t
  have h : (CochainComplex.singleFunctor _ 0).map
      (oneSubFrobenius ((modPrime p).obj R) p.property (prime_zero p R)) =
      𝟙 _ - singleGroup.map ((absoluteFrobenius p).app R) := by
    rw [oneSubFrobenius, Functor.map_sub, CategoryTheory.Functor.map_id]
    rfl
  rw [h] at e
  exact (EtaleCoefficients.modelIso I t).symm ≪≫ e ≪≫
    FiniteFixed.lift.{u}.mapIso ((columnIso p).app R)

end Columns

section Total

/-- Form the two horizontal alternating cochain complexes from the same
functions and pullbacks as in `sectionColumn`. -/
@[expose] def rows :
    (CommRingCat.{u} ⥤ CommRingCat.{u}) ⥤
      CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  Functor.whiskeringRight SimplexCategory _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj cochains

/-- Total complex of the étale sections in the Artin–Schreier resolution
on the simplicial affine scheme. The two rows are placed in vertical
degrees zero and one using the shifted cone convention. -/
@[expose] def sectionTotal :
    CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  fibres (rows.obj (functions p)) (rows.map (sectionFrobenius p))

/-- The comparison to the complex of sections is a natural chain
isomorphism. It uses Γ(Spec A) ≅ A on both rows. -/
def alternatingFibreIso : alternatingFibre.{u} p ≅ sectionTotal p :=
  fibresIso (rows.map (absoluteFrobenius p)) (rows.map (sectionFrobenius p))
    (rows.mapIso (functionsIso p)) (by
      rw [Functor.mapIso_hom, ← Functor.map_comp, functionsIso_comm, Functor.map_comp])

/-- The columns of this strict model compute the small étale sections
in each simplicial degree. No choices of cochain lifts for maps of
simplices enter the cosimplicial diagram on the right. -/
def degreeSectionsIso (X : CosimplicialObject CommRingCat.{u}) (a : SimplexCategory) :
    EtaleCoefficients.value ((reducedAffine p X).obj (op a)) p.val ≅
      (X ⋙ sectionColumn p ⋙ FiniteFixed.lift.{u}).obj a :=
  sectionColumnIso p (X.obj a)

end Total

end Masullo.ADIV.PrimeComparison.ArtinSchreier
