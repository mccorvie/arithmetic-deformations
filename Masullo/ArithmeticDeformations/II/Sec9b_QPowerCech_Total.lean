module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Edges
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Scalars
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Completion

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7850.
Realize the corrected maps on the actual signed affine total. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "res(" b ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (qPow b)) (ComplexShape.up ℕ)
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

private theorem d_inclusion (K : HomologicalComplex₂ (ModuleCat.{0} S) π π)
    (a n m : ℕ) (hm : a+n = m) (hh : a+1+n = m+1) (hv : a+(n+1) = m+1)
    (x : (K.X a).X n) :
    (K.total π).d m (m+1) (K.ιTotal π a n m hm x) =
      (ComplexShape.ε₁ π π π (a,n) : ℤ) • K.ιTotal π (a+1) n (m+1) hh ((K.d a (a+1)).f n x) +
      (ComplexShape.ε₂ π π π (a,n) : ℤ) • K.ιTotal π a (n+1) (m+1) hv ((K.X a).d n (n+1) x) := by
  have he : K.ιTotal π a n m hm ≫ (K.total π).d m (m+1) =
      ComplexShape.ε₁ π π π (a,n) • ((K.d a (a+1)).f n ≫ K.ιTotal π (a+1) n (m+1) hh) +
      ComplexShape.ε₂ π π π (a,n) • ((K.X a).d n (n+1) ≫ K.ιTotal π a (n+1) (m+1) hv) := by
    rw [HomologicalComplex₂.total_d, Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
      K.d₁_eq π (show (π).Rel a (a+1) from rfl) n (m+1) hh,
      K.d₂_eq π a (show (π).Rel n (n+1) from rfl) (m+1) hv]
  exact ConcreteCategory.congr_hom he x

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (b : ℤ) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
local notation "V" => ModuleCat.restrictScalars (RingHom.comp (qPow b) (algebraMap S Sh))
local notation "C" => U.affineTotal
local notation "T(" m ")" => Functor.obj V (Functor.obj hCompletion (HomologicalComplex.X C m))

private theorem ofColumns_d (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ)
    (d : ∀ a, X a ⟶ X (a+1)) (sq : ∀ a, d a ≫ d (a+1) = 0) (a : ℕ) :
    (ofColumns X d sq).d a (a+1) = d a := CochainComplex.of_d X d a

private theorem d_ι (a n m : ℕ) (hm : a+n = m) (hh : a+1+n = m+1) (hv : a+(n+1) = m+1)
    (x : (U.column a).X n) :
    (C).d m (m+1) (U.bicomplex.ιTotal π a n m hm x) =
      (ComplexShape.ε₁ π π π (a,n) : ℤ) •
        U.bicomplex.ιTotal π (a+1) n (m+1) hh ((U.columnStep a).f n x) +
      (ComplexShape.ε₂ π π π (a,n) : ℤ) •
        U.bicomplex.ιTotal π a (n+1) (m+1) hv ((U.column a).d n (n+1) x) := by
  have he : U.bicomplex.d a (a+1) = U.columnStep a :=
    ofColumns_d U.column U.columnStep U.columnStep_sq a
  have hd := d_inclusion U.bicomplex a n m hm hh hv x
  rw [he] at hd
  exact hd

private def summand (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n m : ℕ) (hm : a+n = m) : (U.column a).X n ⟶ T(m) :=
  let L : (U.column a).X n ⟶ (C).X m := U.bicomplex.ιTotal π a n m hm
  let g := (AdicCompletion.of Ih ((C).X m)).toAddMonoidHom.comp
    (L.hom.toAddMonoidHom.comp (columnAction U b A φ h₀ hb hu a n))
  ModuleCat.ofHom (X := ((U.column a).X n : Type))
    (Y := ((V).obj (hCompletion.obj ((C).X m)) : Type))
    { toFun := g
      map_add' := map_add g
      map_smul' := columnAction_smul U b A φ h₀ hb hu a n L }

private def descendTotal (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (m : ℕ) : (C).X m ⟶ T(m) :=
  U.bicomplex.totalDesc (c₁₂ := π) (fun a n hm => summand U b A φ h₀ hb hu a n m hm)

private theorem descendTotal_ι (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n m : ℕ) (hm : a+n = m) (x : (U.column a).X n) :
    descendTotal U b A φ h₀ hb hu m (U.bicomplex.ιTotal π a n m hm x) =
      AdicCompletion.of Ih ((C).X m)
        (U.bicomplex.ιTotal π a n m hm (columnAction U b A φ h₀ hb hu a n x)) :=
  ConcreteCategory.congr_hom (U.bicomplex.ι_totalDesc (c₁₂ := π)
    (fun u v h => summand U b A φ h₀ hb hu u v m h) a n hm) x

private theorem descendTotal_d (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (m : ℕ) :
    descendTotal U b A φ h₀ hb hu m ≫ (V).map (hCompletion.map ((C).d m (m+1))) =
      (C).d m (m+1) ≫ descendTotal U b A φ h₀ hb hu (m+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a n hm
  have eq : a+n = m := hm
  have hh : a+1+n = m+1 := by omega
  have hv : a+(n+1) = m+1 := by omega
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change AdicCompletion.map Ih ((C).d m (m+1)).hom
      (descendTotal U b A φ h₀ hb hu m (U.bicomplex.ιTotal π a n m hm x)) =
    descendTotal U b A φ h₀ hb hu (m+1) ((C).d m (m+1) (U.bicomplex.ιTotal π a n m hm x))
  erw [descendTotal_ι U b A φ h₀ hb hu a n m eq x, AdicCompletion.map_of, d_ι U a n m eq hh hv x]
  change AdicCompletion.of Ih ((C).X (m+1))
    ((C).d m (m+1) (U.bicomplex.ιTotal π a n m hm (columnAction U b A φ h₀ hb hu a n x))) = _
  erw [d_ι U a n m eq hh hv, map_add, map_zsmul, map_zsmul,
    map_add, map_zsmul, map_zsmul, descendTotal_ι, descendTotal_ι,
    columnAction_horizontal, columnAction_vertical]
  rfl

private theorem total_complete (m : ℕ) :
    Function.Bijective (AdicCompletion.of Ih ((C).X m)) :=
  U.termwise_h_complete _ (Or.inr (Or.inl rfl)) m

private theorem complete_comm {M N : ModuleCat.{0} S} (d : M ⟶ N)
    (hm : Function.Bijective (AdicCompletion.of Ih M))
    (hn : Function.Bijective (AdicCompletion.of Ih N))
    (f : M ⟶ (V).obj (hCompletion.obj M)) (g : N ⟶ (V).obj (hCompletion.obj N))
    (he : f ≫ (V).map (hCompletion.map d) = d ≫ g) :
    hCompletion.map d ≫ completeMap b N hn g =
      completeMap b M hm f ≫ (ModuleCat.restrictScalars (qPow b)).map (hCompletion.map d) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hm.surjective y
  change completeMap b N hn g (AdicCompletion.map Ih d.hom (AdicCompletion.of Ih M x)) =
    AdicCompletion.map Ih d.hom (completeMap b M hm f (AdicCompletion.of Ih M x))
  refine (congrArg (completeMap b N hn g) (AdicCompletion.map_of Ih d.hom x)).trans ?_
  refine (completeMap_of b N hn g (d x)).trans ?_
  refine (ConcreteCategory.congr_hom he x).symm.trans ?_
  exact congrArg (AdicCompletion.map Ih d.hom) (completeMap_of b M hm f x).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear operator on the completed
affine total, including the horizontal and vertical signs of (I.1.7.1.3). -/
def totalAction (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff)) :
    (Hh).obj C ⟶ res(b).obj ((Hh).obj C) :=
  CochainComplex.ofHom
    (fun m => completeMap b ((C).X m) (total_complete U m) (descendTotal U b A φ h₀ hb hu m))
    (fun m => complete_comm b ((C).d m (m+1)) (total_complete U m) (total_complete U (m+1))
      _ _ (descendTotal_d U b A φ h₀ hb hu m))

/-- On each summand of the total this operator is the product of the
correction factors on the starred indices after substitution. -/
theorem totalAction_columns (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff)) :
    ActsOnColumns U b A φ h₀ hb hu (totalAction U b A φ h₀ hb hu) := by
  intro a n m hm x
  exact (completeMap_of b ((C).X m) (total_complete U m) (descendTotal U b A φ h₀ hb hu m)
    (U.bicomplex.ιTotal π a n m hm x)).trans (descendTotal_ι U b A φ h₀ hb hu a n m hm x)

end Masullo.ADII.Scholze.QPowerCech
