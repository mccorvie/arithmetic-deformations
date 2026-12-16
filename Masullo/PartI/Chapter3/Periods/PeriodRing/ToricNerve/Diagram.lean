module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Labels
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison

/-! Complete I.3.5.3.1, p. 102. The actual block presentations for
the Čech–Alexander nerve, including maps of the special fibres that
preserve the labelling only modulo h. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- A finite toric presentation equipped with a finite equation list. -/
structure Chart where
  vars : ℕ
  R : Type
  [ring : CommRing R]
  [base : Algebra S R]
  pres : ToricPresentation vars R
  equations : Equations pres

attribute [instance] Chart.ring Chart.base

private theorem hom_ext {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (he : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have hh : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g
      rfl

private theorem pm_comp {e k l : ℕ} {R R' R'' : Type}
    [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] [CommRing R''] [Algebra S R'']
    {U : ToricPresentation e R} {V : ToricPresentation k R'} {W : ToricPresentation l R''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom := by
  apply RingHom.ext
  intro x
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply, RingHom.comp_apply]

private theorem pm_id {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) :
    (PresentationMap.id U.toAmbient U.J).toRingHom = RingHom.id P[e] := by
  apply RingHom.ext
  intro x
  change TauCeti.PreLambdaHom.id _ x = x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

/-- Morphisms act on the actual toric presentations and preserve
the ideal enlarged by h. They need not match the chosen generators. -/
instance chartCategory : Category.{0} Chart where
  Hom D E := PresentationMap D.pres.toAmbient D.pres.J E.pres.toAmbient E.pres.J
  id D := PresentationMap.id D.pres.toAmbient D.pres.J
  comp f g := PresentationMap.comp g f
  id_comp _ := by apply hom_ext; rw [pm_comp, pm_id, RingHom.comp_id]
  comp_id _ := by apply hom_ext; rw [pm_comp, pm_id, RingHom.id_comp]
  assoc _ _ _ := by
    apply hom_ext
    simp only [pm_comp, RingHom.comp_assoc]

/-- The regular setup in this chart has exactly the original ambient
polynomial algebra, evaluation and lambda structure. -/
@[expose] def Chart.setup (D : Chart) : Setup P[D.vars] D.R := D.equations.setup

variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R'] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R'}

/-- Paper: Complete I.3.5.3.1, p. 102. Every degree uses the original
block presentation. All simplex operations, including codegeneracies,
use the specified relabelling. -/
@[expose] def cech (q : Equations U) : SimplexCategory ⥤ Chart where
  obj a := ⟨_, R, U.blocks a.len, (q.blocks a.len).some⟩
  map f := Hab.blockPresentationMap U f.toOrderHom
  map_id := Hab.blockPresentationMap_id U
  map_comp := Hab.blockPresentationMap_comp U
/-- The original Taylor operation on a simplex is induced by the same
presentation map as the one used for the prime and period functors. -/
theorem simplex_taylor (q : Equations U) {a b : SimplexCategory} (f : a ⟶ b) :
    ((Affine.finiteCech U).map f).hom.toRingHom =
      (U.blocks a.len).localCompletedMap (U.blocks b.len).toPresentation
        ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ ((cech q).map f) := by
  let g := ((U.blocks a.len).exists_rename (U.blocks b.len)
    (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)).choose
  have he : Hab.blockPresentationMap U f.toOrderHom = g :=
    hom_ext ((Hab.blockPresentationMap_toRingHom U f.toOrderHom).trans
      ((U.blocks a.len).exists_rename (U.blocks b.len)
        (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)).choose_spec.symm)
  exact congrArg (fun k => (U.blocks a.len).localCompletedMap (U.blocks b.len).toPresentation
        ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ k) he.symm


/-- The same label substitution in each of the a+1 blocks. -/
@[expose] def relabel (v : Fin e → Fin k) (a : ℕ) (t : Fin ((a+1)*e)) : Fin ((a+1)*k) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)

variable (q : Equations U) (s : Equations V)
    (f : red(R) →+* red(R')) (v : Fin e → Fin k)

/-- The presentation map inducing the actual substitution in degree a. -/
def onBlock (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : SimplexCategory) :
    (cech q).obj a ⟶ (cech s).obj a :=
  (Affine.substitution_spec U V f v hv a).choose

/-- The map on each ambient ring renames the variables according to v. -/
theorem onBlock_map (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : SimplexCategory) :
    (onBlock q s f v hv a).toRingHom = (MvPolynomial.rename (relabel v a.len) (R := S)).toRingHom :=
  (Affine.substitution_spec U V f v hv a).choose_spec.1

/-- The very same presentation map acts on the original Taylor coefficients. -/
theorem onBlock_taylor (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : SimplexCategory) :
    ((Affine.substitution U V f v hv).app a).hom.toRingHom =
      (U.blocks a.len).localCompletedMap (V.blocks a.len).toPresentation
        ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ (onBlock q s f v hv a) :=
  (Affine.substitution_spec U V f v hv a).choose_spec.2

/-- The substitution square holds at the level of presentations
before either prime completion or period extension. -/
@[expose] def substitution (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) : cech q ⟶ cech s where
  app := onBlock q s f v hv
  naturality := by
    intro a b j
    apply hom_ext
    change ((onBlock q s f v hv b).comp (Hab.blockPresentationMap U j.toOrderHom)).toRingHom =
      ((Hab.blockPresentationMap V j.toOrderHom).comp (onBlock q s f v hv a)).toRingHom
    erw [pm_comp, pm_comp]
    erw [onBlock_map, onBlock_map, Hab.blockPresentationMap_toRingHom, Hab.blockPresentationMap_toRingHom]
    have he : relabel v b.len ∘ ToricPresentation.blockIndex j.toOrderHom =
        ToricPresentation.blockIndex j.toOrderHom ∘ relabel v a.len := by
      funext t
      simp only [Function.comp_apply, relabel, ToricPresentation.blockIndex, Equiv.symm_apply_apply]
    exact congrArg AlgHom.toRingHom (((MvPolynomial.rename_comp_rename (R := S) _ _).trans
      (congrArg (MvPolynomial.rename (R := S)) he)).trans
      (MvPolynomial.rename_comp_rename (R := S) _ _).symm)

end Masullo.ADII.Scholze.ToricNerve
