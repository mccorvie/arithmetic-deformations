module

public import Masullo.PartI.Chapter3.CompletedCrystals.TaylorTransport
public import Masullo.PartI.Chapter3.CompletedCrystals.DescentLifting
public import Masullo.PartI.Chapter3.CompletedCrystals.GluingAndClassical
import Masullo.PartI.Chapter3.CompletedCrystals.LabelledFramedComparison_Imports

/-! Comparing the labelled and framed descent functors in Theorem 8.3.1. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Descent Masullo.ADII.Affine
local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
local notation "SmSch" => smoothSchemes.FullSubcategory

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. A framed affine open in a smooth scheme, with
the frame on its actual coordinate ring. -/
structure FramedOpen (Y : SmSch) where
  U : Y.obj.affineOpens
  dim : ℕ
  coord : MvPolynomial (Fin dim) ℤ →+* Γ(Y.obj, U.val)
  etale : coord.Etale

namespace FramedOpen
variable {Y : SmSch} (O : FramedOpen Y)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The framed ring of this open. -/
@[expose] def frame : Frame := ⟨⟨_, smooth_open Y O.U⟩, O.dim, O.coord, O.etale⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Fix one list on this open and vary all
simplex and precision indices. -/
@[expose] def indices (V : generatingSets Γ(Y.obj, O.U.val)) : Shapeᵒᵖ ⥤ Index Y where
  obj t := ⟨O.U, V, t.unop.1, t.unop.2.1.unop, t.unop.2.2.unop⟩
  map {t u} f := ⟨le_rfl, Index.labels_id ⟨O.U, V, t.unop.1, t.unop.2.1.unop, t.unop.2.2.unop⟩,
    f.unop.1, leOfHom f.unop.2.1.unop, leOfHom f.unop.2.2.unop⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The ring substitution from the polynomial
frame into a list containing all parameters. Its restriction to the polynomial
envelope specifies the comparison even on the primewise divided fractions. -/
def fromPolynomial (V : generatingSets Γ(Y.obj, O.U.val))
    (coords : ∀ i, O.coord (MvPolynomial.X i) ∈ V.val) (t : Shape) :
    (Frame.polynomialStage O.dim t).Substitution ((O.indices V).obj (op t)).stage where
  base := ObjectProperty.homMk (CommRingCat.ofHom O.coord)
  labels x hx := by
    change x ∈ Finset.univ.image (MvPolynomial.X (σ := Fin O.dim) (R := ℤ)) at hx
    obtain ⟨i, _, rfl⟩ := (Finset.mem_image (β := MvPolynomial (Fin O.dim) ℤ)).mp hx
    exact coords i
  θ := 𝟙 _
  parameterLE := le_rfl
  factorialLE := le_rfl

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Extension from the framed nerve to each
labelled nerve containing the coordinates is compatible with the common site
equivalence. Its ring maps extend the polynomial substitutions and induce the
identity on the residues of all étale endpoints. The same braided equivalence
`e` also reduces at h = 0 to the classical crystal–connection equivalence
(Theorem 8.3.1, p. 19, in the pinned form `ReducesClassically`). This holds
for every integral classical situation on `Y` and the canonical
identification `Y ≅ Spec Γ(Y, U)`, i.e. the one inducing the restriction
`Γ(Y, U) → Γ(Y, ⊤)` on global sections.
Deviation: the classical clause links this `e` to `Q` of
`classical_specialization` (Neon Review 164, MF-1). -/
theorem comparison_on_lists (hU : O.U.val = ⊤) (D : Frame.Diagonal O.frame) :
    ∃ (T : Frame.TaylorComparison D) (S : Frame.TensorStructure O.frame),
      letI := S.monoidal; letI := S.symmetric
      ∃ (e : (finiteCartesian (Site.chartRings Y)).FullSubcategory ≌ O.frame.Connection)
        (_ : e.functor.Braided), (∀ (V : generatingSets Γ(Y.obj, O.U.val))
        (coords : ∀ i, O.coord (MvPolynomial.X i) ∈ V.val),
        ∃ (η : Frame.nerveRings D ⟶ (O.indices V).op ⋙ Site.chartRings Y) (P : Lifting.Extension η),
          P.push.IsEquivalence ∧
          (∀ (t : Shape) (z : (Frame.polynomialStage O.dim t).ring),
            η.app (op (op t)) (D.polynomial.app t z) = (O.fromPolynomial V coords t).map z) ∧
          (∀ (t : Shape) (j : Fin (t.1.len+1)) (z : PowerSeries O.frame.R.obj),
            ((O.indices V).obj (op t)).stage.augmentation (η.app (op (op t)) (D.endpoint t j z)) =
              PowerSeries.constantCoeff z) ∧
          Nonempty (e.functor ⋙ T.equiv.functor ⋙ P.push ≅ restrictCrystal (O.indices V) (Site.chartRings Y))) ∧
        ∀ (hY : Y.obj ≅ Spec O.frame.R.obj),
          (∀ r : O.frame.R.obj, (Scheme.Γ.map hY.hom.op).hom ((Scheme.ΓSpecIso O.frame.R.obj).inv.hom r) =
            (Y.obj.presheaf.map (homOfLE hU.ge).op).hom r) →
          ∀ (H : GlobalCris.Situation.{0}),
            H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)) →
          ∀ (eH : H.X ≅ Y.obj),
            ∃ (hs : Smooth H.f) (C : ClassicalComparison Y H eH) (R : Frame.Reduction O.frame),
              letI := hs
              ReducesClassically O.frame Y hY H eH C R e.functor :=
  by sorry

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The fixed-list descent data determine the
crystal even when the chosen generating set omits the framed parameters. -/
theorem single_list (hU : O.U.val = ⊤) (V : generatingSets Γ(Y.obj, O.U.val)) :
    (restrictCrystal (O.indices V) (Site.chartRings Y)).IsEquivalence := by sorry

section LineWitness

private def lw_line : SmSch := ⟨Spec (CommRingCat.of (Polynomial ℤ)), by
  have h2 : specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) := specZIsTerminal.hom_ext _ _
  change Smooth (specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))))
  rw [h2]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr
    ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
      inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩⟩

private def lw_top : lw_line.obj.affineOpens :=
  ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Polynomial ℤ)))⟩

private def lw_gamma : Γ(lw_line.obj, lw_top.val) ≃+* Polynomial ℤ :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).commRingCatIsoToRingEquiv

private def lw_coordEquiv : MvPolynomial (Fin 1) ℤ ≃+* Γ(lw_line.obj, lw_top.val) :=
  (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.trans lw_gamma.symm

private def lw_open : FramedOpen lw_line :=
  ⟨lw_top, 1, lw_coordEquiv.toRingHom, RingHom.Etale.of_bijective lw_coordEquiv.bijective⟩

private theorem lw_gen : Algebra.adjoin ℤ ((({lw_coordEquiv (MvPolynomial.X 0)} :
    Finset Γ(lw_line.obj, lw_top.val))) : Set Γ(lw_line.obj, lw_top.val)) = ⊤ := by
  let c := lw_coordEquiv (MvPolynomial.X 0)
  have hs : (({c} : Finset Γ(lw_line.obj, lw_top.val)) : Set Γ(lw_line.obj, lw_top.val)) =
      Set.range (fun _ : Fin 1 => c) := by
    rw [Finset.coe_singleton, Set.range_const]
  have hf : (MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 => c)).toRingHom = lw_coordEquiv.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int
      ((MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 => c)).toRingHom.comp MvPolynomial.C)
      (lw_coordEquiv.toRingHom.comp MvPolynomial.C)) r)
      (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact MvPolynomial.aeval_X _ _)
  rw [hs, Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro y
  obtain ⟨p, rfl⟩ := lw_coordEquiv.surjective y
  exact ⟨p, RingHom.congr_fun hf p⟩

end LineWitness

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. On the integral line the coordinate label
has nonconstant residue and the fixed-list restriction is an equivalence. -/
theorem list_line_witness : ∃ (Y : SmSch) (O : FramedOpen Y) (i : Fin O.dim)
    (V : generatingSets Γ(Y.obj, O.U.val)) (a : O.frame.R.obj ≃+* Polynomial ℤ),
    O.U.val = ⊤ ∧ O.dim = 1 ∧ a (O.coord (MvPolynomial.X i)) = Polynomial.X ∧
    (∀ j, O.coord (MvPolynomial.X j) ∈ V.val) ∧ Nonempty (Frame.Diagonal O.frame) ∧
    (restrictCrystal (O.indices V) (Site.chartRings Y)).IsEquivalence := by
  refine ⟨lw_line, lw_open, (0 : Fin 1), ⟨_, lw_gen⟩, lw_gamma, rfl, rfl, ?_, ?_,
    Frame.exists_diagonal _, single_list _ rfl _⟩
  · change lw_gamma (lw_gamma.symm (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) (MvPolynomial.X 0))) = _
    rw [RingEquiv.apply_symm_apply, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
  · intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    exact Finset.mem_singleton_self _

end FramedOpen
end Masullo.ADII.Site
