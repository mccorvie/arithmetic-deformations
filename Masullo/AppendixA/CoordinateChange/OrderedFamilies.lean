module

public import Masullo.AppendixA.CoordinateChange.LiftGraphExamples
import Masullo.AppendixA.CoordinateChange.OrderedFamilies_Imports

/-! Complete, Appendix A.

ADI v1, §3.4.3. The common complex for a possibly infinite ordered family of frames. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory Limits
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Proposition A.3.4.3, p. 486. One ordered family of framed presentations over
the same nonzero smooth algebra, with a common auxiliary chart and fixed polynomial
lifts of its parameters. Pair selectors will be chosen once for the whole family. -/
structure FrameFamily (ι : Type) where
  ring : CommAlgCat.{0} S
  nonzero : Nontrivial ring
  dim : ι → ℕ
  frame : ∀ i, Chart S ring (dim i)
  vertex : ∀ i, FramedPresentation (frame i)
  size : ℕ
  auxiliary : Chart S ring size
  lift : ∀ i, Fin size → P[(vertex i).vars]
  lifts : ∀ i j, (vertex i).data.ε (lift i j) = auxiliary.map (MvPolynomial.X j)

namespace FrameFamily
variable {ι : Type} [LinearOrder ι] (A : FrameFamily ι)
local notation "Faces" => {E : Finset ι // E.Nonempty}

/-- Paper: Complete Proposition A.3.4.3, p. 486. A nonempty finite face has one more element
than the predecessor of its cardinality. -/
theorem card_pred (E : Faces) : E.val.card = (E.val.card-1)+1 :=
  (Nat.sub_add_cancel E.2.card_pos).symm

/-- Paper: Complete Proposition A.3.4.3, p. 486. Increasing enumeration of the selected family. -/
@[expose] def enumerate (E : Faces) := E.val.orderIsoOfFin (card_pred E)

/-- Paper: Complete Definition A.3.3.16, p. 479. Identity transition maps on the fixed algebra
are étale. -/
theorem id_etale : (AlgHom.id S A.ring).toRingHom.Etale :=
  RingHom.Etale.of_bijective (f := (AlgHom.id S A.ring).toRingHom) Function.bijective_id

/-- Paper: Complete Proposition A.3.4.3, p. 486. A finite subset gives precisely the constant
flag on the indicated presentations, with their original auxiliary lifts. -/
@[expose] def flag (E : Faces) : PresentationFlag (E.val.card-1) where
  rings := (Functor.const _).obj A.ring
  etale _ := A.id_etale
  nonzero _ := A.nonzero
  vertex i := (A.vertex (enumerate E i).val).toPolynomialPresentation
  regular i := (A.vertex (enumerate E i).val).regular
  dim := A.size
  aux := A.auxiliary
  lift i := A.lift (enumerate E i).val
  lift_spec i := A.lifts (enumerate E i).val

/-- Paper: Complete Proposition A.3.4.3, p. 486. The full face for this enumeration, with all
the chosen vertex equations, consecutive differences and pair selectors. -/
@[expose] def face (E : Faces) (s : (A.flag E).Selectors) :=
  (A.flag E).face s Finset.univ ⟨0,Finset.mem_univ _⟩

/-- Paper: Complete Proposition A.3.4.3, p. 486. Slot of an original variable in the full face. -/
@[expose] def varSlot (E : Faces) (i : Fin ((E.val.card-1)+1)) (j : Fin (A.vertex (enumerate E i).val).vars) :=
  (A.flag E).faceIndex Finset.univ (Sum.inl ⟨⟨i,Finset.mem_univ _⟩,j⟩)

/-- Paper: Complete Proposition A.3.4.3, p. 486. Slot of the selector variable for i<j. -/
@[expose] def pairSlot (E : Faces) {i j : Fin ((E.val.card-1)+1)} (hij : i<j) :=
  (A.flag E).faceIndex Finset.univ (Sum.inr ⟨(⟨i,Finset.mem_univ _⟩,⟨j,Finset.mem_univ _⟩),hij⟩)

/-- Paper: Complete Proposition A.3.4.3, p. 486. The actual face diagram over all finite nonempty
subsets, with fixed pair polynomials. Arrows retain the original variable and pair
labels before completion. The quasi-isomorphisms from the charts into its colimit
identify all the coordinate transports. -/
theorem common_complex [Nonempty ι] :
    let hat := ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    ∃ (sel : ∀ {i j : ι}, i < j → P[(A.vertex i).vars + (A.vertex j).vars])
      (s : ∀ E, (A.flag E).Selectors)
      (D : Faces ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (e : ∀ E, D.obj E ≅ (A.face E (s E)).complex),
      (∀ E i j (hij : i<j) (h' : (enumerate E i).val < (enumerate E j).val), (s E).value hij = sel h') ∧
      (∀ (E G : Faces) (a : E ⟶ G), QuasiIso (D.map a) ∧
        ∃ v, (A.face E (s E)).IsInclusion (A.face G (s G)) v ((e E).inv ≫ D.map a ≫ (e G).hom) ∧
          (∀ i k j l, (enumerate E i).val = (enumerate G k).val → j.val = l.val →
            v (A.varSlot E i j) = A.varSlot G k l) ∧
          ∀ i j k l (hij : i<j) (hkl : k<l), (enumerate E i).val = (enumerate G k).val →
            (enumerate E j).val = (enumerate G l).val → v (A.pairSlot E hij) = A.pairSlot G hkl) ∧
      let sing := fun i : ι ↦ (⟨{i},Finset.singleton_nonempty i⟩ : Faces)
      ∃ u : ∀ i, (A.vertex i).complex ⟶ D.obj (sing i),
        (∀ i, ∃ v, (A.vertex i).toPolynomialPresentation.IsInclusion (A.face (sing i) (s (sing i))) v
          (u i ≫ (e (sing i)).hom)) ∧
        let η := fun i ↦ hat.map ((A.vertex i).j ≫ u i) ≫ colimit.ι (D ⋙ hat) (sing i)
        (∀ i, QuasiIso (η i)) ∧
        ∀ i j, AffineChart.change (A.frame i) (A.frame j) ≫ Q.map (η j) = Q.map (η i) := by sorry

/-- Paper: Complete Proposition A.3.3.21, p. 482. In any common face, including the chosen
pair and triple, the original block arrows are quasi-isomorphisms. Cancelling the
second composite gives exactly the pair comparison through that face. -/
theorem comparison_in_face (E : Faces) (s : (A.flag E).Selectors) :
    let V := fun i ↦ A.vertex (enumerate E i).val
    ∃ u : ∀ i, (V i).complex ⟶ (A.face E s).complex,
      (∀ i, (V i).toPolynomialPresentation.IsInclusion (A.face E s) (A.varSlot E i) (u i) ∧ QuasiIso (u i)) ∧
      ∀ i j, AffineChart.change (A.frame (enumerate E i).val) (A.frame (enumerate E j).val) ≫
        overHat.map ((V j).j ≫ u j) = overHat.map ((V i).j ≫ u i) := by sorry

section translated
/-- Translation of the line by a natural number. -/
private noncomputable def tfTr (c : P[1]) : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + c)

private theorem tfTr_comp (n : ℕ) :
    (tfTr (n : P[1])).comp (tfTr (-(n : P[1]))) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp only [tfTr, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_neg, map_natCast,
    AlgHom.id_apply, Fin.zero_eta, Fin.isValue]
  ring

private theorem tfTr_comp' (n : ℕ) :
    (tfTr (-(n : P[1]))).comp (tfTr (n : P[1])) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  simp only [tfTr, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_natCast,
    AlgHom.id_apply, Fin.zero_eta, Fin.isValue]
  ring

private theorem tfTr_bijective (n : ℕ) : Function.Bijective (tfTr (n : P[1])) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨tfTr (-(n : P[1])), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun f : P[1] →ₐ[S] P[1] ↦ f x) (tfTr_comp' n)
  · exact congrArg (fun f : P[1] →ₐ[S] P[1] ↦ f x) (tfTr_comp n)

/-- The translated chart X ↦ X + n on the line. -/
private noncomputable def tfChart (n : ℕ) : Chart S (CommAlgCat.of S P[1]) 1 where
  tower := inferInstance
  flatBase := inferInstance
  smooth := inferInstanceAs (Algebra.Smooth S P[1])
  map := tfTr (n : P[1])
  etale := RingHom.Etale.of_bijective (tfTr_bijective n)

private theorem tfNontrivial : Nontrivial (CommAlgCat.of S P[1]) :=
  inferInstanceAs (Nontrivial P[1])

private noncomputable def tfVertex (n : ℕ) : FramedPresentation (tfChart n) :=
  haveI := tfNontrivial
  (FramedPresentation.exists_of_chart (tfChart n)).choose

private theorem tfVertex_coord (n : ℕ) :
    (tfVertex n).data.ε (MvPolynomial.X ((tfVertex n).coord 0)) = MvPolynomial.X 0 + (n : P[1]) := by
  have h := congrArg (fun f ↦ f (MvPolynomial.X 0)) (tfVertex n).extendsChart
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at h
  rw [h]
  exact MvPolynomial.aeval_X _ _

private noncomputable def tfFamily : FrameFamily (Fin 3) where
  ring := CommAlgCat.of S P[1]
  nonzero := tfNontrivial
  dim _ := 1
  frame i := tfChart i.val
  vertex i := tfVertex i.val
  size := 1
  auxiliary := tfChart 0
  lift i _ := MvPolynomial.X ((tfVertex i.val).coord 0) - (i.val : P[(tfVertex i.val).vars])
  lifts i j := by
    rw [map_sub, map_natCast, tfVertex_coord]
    change _ = tfTr ((0 : ℕ) : P[1]) (MvPolynomial.X j)
    simp only [tfTr, MvPolynomial.aeval_X, Nat.cast_zero, add_zero]
    ring
end translated

/-- Paper: Complete Example A.3.3.22, p. 482. The three translated charts form one family and
produce a triple face with distinct vertex and selector variables. -/
theorem translated_family_witness :
    ∃ (A : FrameFamily (Fin 3)) (e : A.ring ≃ₐ[S] P[1]),
      (∀ i, ∃ j, e ((A.frame i).map (MvPolynomial.X j)) = MvPolynomial.X 0 + (i.val : P[1])) ∧
      let E : {E : Finset (Fin 3) // E.Nonempty} := ⟨Finset.univ,⟨0,Finset.mem_univ _⟩⟩
      ∃ (s : (A.flag E).Selectors) (i j : Fin ((E.val.card-1)+1)) (hij : i<j)
        (k : Fin (A.vertex (enumerate E i).val).vars),
        A.varSlot E i k ≠ A.pairSlot E hij ∧ (A.face E s).data.RegularEquations := by
  refine ⟨tfFamily, AlgEquiv.refl, fun i ↦ ⟨⟨0, Nat.one_pos⟩, MvPolynomial.aeval_X _ _⟩, ?_⟩
  intro E
  have hc : 1 < (E.val.card - 1) + 1 := by
    simp only [E, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨s⟩ := (tfFamily.flag E).exists_selectors
  refine ⟨s, ⟨0, by omega⟩, ⟨1, hc⟩, Fin.mk_lt_mk.mpr Nat.zero_lt_one,
    (tfFamily.vertex _).coord ⟨0, Nat.one_pos⟩,
    fun hv ↦ Sum.inl_ne_inr ((PresentationFlag.faceIndex _ _).injective hv), ?_⟩
  have hspec := ((tfFamily.flag E).exists_face s Finset.univ ⟨0, Finset.mem_univ _⟩).choose_spec.2.1
  have key := (tfFamily.flag E).equations_regular s Finset.univ ⟨0, Finset.mem_univ _⟩
  rw [← hspec] at key
  exact key

end FrameFamily
end Masullo.ADI
