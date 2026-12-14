module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Columns
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Derived

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7850.
The formula on summands implies the two incoming squares for the total. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "res(" b ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (qPow b)) (ComplexShape.up ℕ)
attribute [local instance] affineTensorSigns

private theorem map_of {C D : CochainComplex (ModuleCat.{0} S) ℕ} (f : C ⟶ D) (m : ℕ) (x : C.X m) :
    ((Hh).map f).f m (AdicCompletion.of Ih (C.X m) x) =
      AdicCompletion.of Ih (D.X m) (f.f m x) :=
  AdicCompletion.map_of Ih (f.f m).hom x

section Edges

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (b : ℤ) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

/-- Paper: Proposition I.3.5.2.2, p. 101. The prescribed action on each summand
of the completed affine total, indexed by horizontal and exterior degrees. -/
@[expose] def ActsOnColumns (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (t : (Hh).obj U.affineTotal ⟶ res(b).obj ((Hh).obj U.affineTotal)) : Prop :=
  ∀ (a n m : ℕ) (hm : a + n = m) (x : (U.column a).X n),
    t.f m (AdicCompletion.of Ih (U.affineTotal.X m)
      (U.bicomplex.ιTotal (.up ℕ) a n m hm x)) =
    AdicCompletion.of Ih (U.affineTotal.X m) (U.bicomplex.ιTotal (.up ℕ) a n m hm
      (columnAction U b A φ h₀ hb hu a n x))

private theorem iota_of (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (t : (Hh).obj U.affineTotal ⟶ res(b).obj ((Hh).obj U.affineTotal))
    (ht : ActsOnColumns U b A φ h₀ hb hu t) (a : ℕ) (x : normalizedCoeff U.cech a) :
    t.f a (AdicCompletion.of Ih (U.affineTotal.X a) (U.iota.f a x)) =
      AdicCompletion.of Ih (U.affineTotal.X a) (U.iota.f a (onCoeff U A φ b h₀ hb a x)) := by
  rw [U.iota_apply a x, U.iota_apply a (onCoeff U A φ b h₀ hb a x)]
  refine (ht a 0 a (Nat.add_zero a)
    (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩)).trans ?_
  apply congrArg (AdicCompletion.of Ih (U.affineTotal.X a))
  apply congrArg (U.bicomplex.ιTotal (.up ℕ) a 0 a (Nat.add_zero a))
  funext J
  apply Subtype.ext
  refine (columnAction_val U b A φ h₀ hb hu a 0
    (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩) J).trans ?_
  exact star_includeOld U b A φ h₀ hb hu a J x

/-- Paper: Proposition I.3.5.2.2, p. 101. The old augmentation intertwines
the finite Čech operator with any realization of the formula on the total. -/
theorem iota_square (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (t : (Hh).obj U.affineTotal ⟶ res(b).obj ((Hh).obj U.affineTotal))
    (ht : ActsOnColumns U b A φ h₀ hb hu t) :
    (Hh).map U.iota ≫ t = cechAction U A φ b h₀ hb ≫ res(b).map ((Hh).map U.iota) := by
  apply HomologicalComplex.hom_ext
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (U.termwise_h_complete (normalizedCochains U.cech) (Or.inl rfl) a).surjective y
  let z := AdicCompletion.of Ih ((normalizedCochains U.cech).X a) x
  change t.f a (((Hh).map U.iota).f a z) =
    ((Hh).map U.iota).f a ((cechAction U A φ b h₀ hb).f a z)
  refine (congrArg (t.f a) (map_of U.iota a x)).trans ?_
  refine (iota_of U b A φ h₀ hb hu t ht a x).trans ?_
  symm
  exact (congrArg (((Hh).map U.iota).f a) (cechAction_of U A φ b h₀ hb a x)).trans
    (map_of U.iota a (onCoeff U A φ b h₀ hb a x))

end Edges

section Frame

variable (A : SmoothZ) {d k : ℕ} (b : ℤ)
local notation "B" => S ⊗[ℤ] A.obj

private theorem eta_of (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    (P : FramedPresentation d k B)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (t : (Hh).obj P.presentation.affineTotal ⟶ res(b).obj ((Hh).obj P.presentation.affineTotal))
    (ht : ActsOnColumns P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb) t)
    (n : ℕ) (x : P.L.X n) :
    t.f n (AdicCompletion.of Ih (P.presentation.affineTotal.X n)
      (P.presentation.eta.f n (P.comparison.f n x))) =
    AdicCompletion.of Ih (P.presentation.affineTotal.X n)
      (P.presentation.eta.f n (P.comparison.f n
        (fun I => JacksonAction.onSymbol A b hb P.toEtaleFrame I (x I)))) := by
  rw [P.presentation.eta_apply, P.presentation.eta_apply]
  refine (ht 0 n n (Nat.zero_add n)
    (fun I => ⟨P.presentation.includeStar (P.comparison.f n x I), Submodule.mem_top⟩)).trans ?_
  apply congrArg (AdicCompletion.of Ih (P.presentation.affineTotal.X n))
  apply congrArg (P.presentation.bicomplex.ιTotal (.up ℕ) 0 n n (Nat.zero_add n))
  funext J
  apply Subtype.ext
  refine (columnAction_val P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb) 0 n
    (fun I => ⟨P.presentation.includeStar (P.comparison.f n x I), Submodule.mem_top⟩) J).trans ?_
  exact (star_includeStar P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb)
    J (P.comparison.f n x J)).trans (congrArg P.presentation.includeStar
      (comparison_apply A b P hb hc (toric P.presentation A (fiberEquiv A) b h₀ hb) x J))

/-- Paper: Proposition I.3.5.2.2, p. 101. The other incoming square, for the
composite L → K → Tot, with the coefficients of the étale section. -/
theorem eta_square (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    (P : FramedPresentation d k B)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (t : (Hh).obj P.presentation.affineTotal ⟶ res(b).obj ((Hh).obj P.presentation.affineTotal))
    (ht : ActsOnColumns P.presentation b A (fiberEquiv A) h₀ hb (unit A b P hb) t) :
    ((Hh).map P.comparison ≫ (Hh).map P.presentation.eta) ≫ t =
      JacksonAction.cochain A b hb P hc ≫
        res(b).map ((Hh).map P.comparison ≫ (Hh).map P.presentation.eta) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (P.etale_terms_complete n).surjective y
  let z := AdicCompletion.of Ih (P.L.X n) x
  change t.f n (((Hh).map P.presentation.eta).f n (((Hh).map P.comparison).f n z)) =
    ((Hh).map P.presentation.eta).f n
      (((Hh).map P.comparison).f n ((JacksonAction.cochain A b hb P hc).f n z))
  have hm (w : P.L.X n) :
      ((Hh).map P.presentation.eta).f n
        (((Hh).map P.comparison).f n (AdicCompletion.of Ih (P.L.X n) w)) =
        AdicCompletion.of Ih (P.presentation.affineTotal.X n)
          (P.presentation.eta.f n (P.comparison.f n w)) :=
    (congrArg (((Hh).map P.presentation.eta).f n) (map_of P.comparison n w)).trans
      (map_of P.presentation.eta n (P.comparison.f n w))
  refine (congrArg (t.f n) (hm x)).trans ((eta_of A b h₀ hb P hc t ht n x).trans ?_)
  symm
  refine Eq.trans ?_ (hm (fun I => JacksonAction.onSymbol A b hb P.toEtaleFrame I (x I)))
  apply congrArg (((Hh).map P.presentation.eta).f n)
  apply congrArg (((Hh).map P.comparison).f n)
  exact (JacksonAction.cochain_apply A b hb P hc n z).trans (JacksonAction.action_of A b hb P n x)

end Frame

end Masullo.ADII.Scholze.QPowerCech
