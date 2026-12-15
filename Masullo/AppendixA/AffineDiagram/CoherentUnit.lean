module

public import Masullo.AppendixA.AffineDiagram.KanRecovery
public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import Masullo.AppendixA.AffineDiagram.CoherentUnit_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 49–51: Proposition 4.2.12 (`prop:affdiag-kan`, TeX lines 2973–3051) with
its coherent unit, Example 4.2.2 under the unit, and the strict diagram comparisons of
Lemmas 4.2.14–4.2.15 (`lem:i46-change-presentations`, `lem:affdiag-special`, TeX lines
3121–3204).

Comparisons of diagrams are made before passing to objectwise derived categories: two strict
diagrams `F, G : J → Ch(A)` are compared by a strict roof `F ← Z → G` of natural transformations
which are objectwise quasi-isomorphisms (`common`), so the comparison retains all higher
homotopies (an objectwise derived comparison loses, e.g., the obstruction class in
`H²(C₂, ℤ)` of a two-extension of trivial `C₂`-modules which splits over `ℤ`). The colimit property
of the Kan extension over `t/R` is tested in the localization of the diagram category at the
objectwise quasi-isomorphisms, as in ADII §7.2 (`Masullo.ADII.Higher.IAlgebra.derivedConst`).

Deviation (whole file): as in `Sec4m`, the printed `∞`-categorical statements are recorded through
strict cochain models and their localizations. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

/-! ### Strict diagram comparisons and homotopy colimits -/

section Diagrams

open Masullo.ADII.Higher.IAlgebra (derivedConst)

/-- Paper: Complete Proposition A.4.2.13, p. 518, and Lemma 4.2.14, p. 50. The quasi-isomorphisms of
`ℤ`-indexed complexes of `A`-modules, the weak equivalences inverted in `D(A)`. -/
@[expose] def qis (A : Type) [CommRing A] : MorphismProperty (CochainComplex (ModuleCat.{0} A) ℤ) :=
  fun _ _ f ↦ QuasiIso f

/-- Paper: Complete Lemmas A.4.2.16–A.4.2.17, p. 520 ("equivalent diagrams"). Two strict diagrams of
complexes are equivalent as diagrams: there is a strict roof `F ← Z → G` of natural
transformations which are quasi-isomorphisms at every object. -/
@[expose] def common {A : Type} [CommRing A] {J : Type*} [Category* J]
    (F G : J ⥤ CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  ∃ (Z : J ⥤ CochainComplex (ModuleCat.{0} A) ℤ) (l : Z ⟶ F) (r : Z ⟶ G),
    ∀ j, QuasiIso (l.app j) ∧ QuasiIso (r.app j)

/-- Paper: Complete Lemma A.4.2.16, p. 520. Non-vacuity of `common`: every diagram is equivalent to itself. -/
theorem common_refl {A : Type} [CommRing A] {J : Type*} [Category* J]
    (F : J ⥤ CochainComplex (ModuleCat.{0} A) ℤ) : common F F := by
  refine ⟨F, 𝟙 F, 𝟙 F, fun j ↦ ?_⟩
  simp only [NatTrans.id_app]
  exact ⟨inferInstance, inferInstance⟩

/-- Paper: Complete Proposition A.4.2.13, p. 518, display (A.4.2.20) ("`Lan_{Nt}` computed pointwise as the
colimit over `t/R`"). A strict cocone `c : X → const Y` realizes the homotopy colimit of `X`:
its image in the localization of the diagram category at the objectwise quasi-isomorphisms
represents coherent cocones into every test object `T`, i.e. composing with `c` is a bijection
`Hom_{D(A)}(Y, T) → Hom_{Ho(Fun(J, Ch(A)))}(X, const T)`. -/
@[expose] def realizesColimit {A : Type} [CommRing A] {J : Type*} [Category* J]
    {X : J ⥤ CochainComplex (ModuleCat.{0} A) ℤ} {Y : CochainComplex (ModuleCat.{0} A) ℤ}
    (c : X ⟶ (Functor.const J).obj Y) : Prop :=
  let W := qis A
  let D := diagramEquivalences W J
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ D.Q := Localization.Construction.fac _ _
  ∀ T : CochainComplex (ModuleCat.{0} A) ℤ, Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
    D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ (derivedConst W J).map f)

end Diagrams

/-! ### Proposition 4.2.12: the coherent unit -/

section Coherent

/-- Paper: Complete Proposition A.4.2.13, p. 518, displays (A.4.2.20)–(A.4.2.21). The coherence of a strict
model `K` of the Kan extensions on the entire diagram of strings: a strict diagram
`Z_m : Str → Ch(S_m)`, compatible with the transitions in `m`, with natural objectwise
quasi-isomorphisms `l : Z_m → F_m` and `r : Z_m → 𝒬_m ∘ t` representing the unit on the whole
diagram (strict sections `s` of `l` through which `r` gives the strict units of `K`), and such
that at every algebra `R` the cocone over `t/R` formed from `r` and the structure maps of `𝒬_m`
realizes the homotopy colimit. This replaces independently chosen homotopies on single faces,
which need not extend over pairs of faces (Example 5.1.1, p. 55, needs the comparisons relative
to the boundary). -/
structure Coherent {Ch : Choices} (K : KanModel Ch) where
  /-- The strict diagram representing the unit. -/
  Z : ∀ m, Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ
  /-- Its strict transitions in `m`. -/
  d : ∀ m, Z (m+1) ⟶ Z m ⋙ resStepZ m
  /-- The natural map to the diagram `F_m` of arithmetic fibers. -/
  l : ∀ m, Z m ⟶ fiberFunctor m Ch
  /-- The natural map to `𝒬_m ∘ t`. -/
  r : ∀ m, Z m ⟶ last ⋙ K.G m
  /-- Both maps are objectwise quasi-isomorphisms. -/
  iso : ∀ m σ, QuasiIso ((l m).app σ) ∧ QuasiIso ((r m).app σ)
  /-- `l` commutes with the transitions. -/
  left_step : ∀ m σ, (l (m+1)).app σ ≫ (fiberStep m Ch).app σ =
    (d m).app σ ≫ (resStepZ m).map ((l m).app σ)
  /-- `r` commutes with the transitions. -/
  right_step : ∀ m σ, (r (m+1)).app σ ≫ (K.step m).app (last.obj σ) =
    (d m).app σ ≫ (resStepZ m).map ((r m).app σ)
  /-- Strict sections of `l`. -/
  s : ∀ m σ, (fiberFunctor m Ch).obj σ ⟶ (Z m).obj σ
  /-- `s` splits `l`. -/
  split : ∀ m σ, s m σ ≫ (l m).app σ = 𝟙 _
  /-- Through `s`, `r` gives the strict unit of `K`. -/
  unit : ∀ m σ, s m σ ≫ (r m).app σ = K.unit m σ
  /-- The sections commute with the transitions. -/
  s_step : ∀ m σ, s (m+1) σ ≫ (d m).app σ =
    (fiberStep m Ch).app σ ≫ (resStepZ m).map (s m σ)
  /-- At every algebra the cocone over `t/R` realizes the homotopy colimit. -/
  pointwise : ∀ m (R : AffObj), ∃ c :
      CostructuredArrow.proj last R ⋙ Z m ⟶ (Functor.const _).obj ((K.G m).obj R),
    (∀ i, c.app i = (r m).app i.left ≫ (K.G m).map i.hom) ∧ realizesColimit c

/-- Paper: Complete Proposition A.4.2.13, p. 518, `prop:affdiag-kan`. The complexes
`F_m(σ)` with their face maps determine functors `𝒬_m` on `𝒞`, compatibly with change of
precision: there is a strict model of the Kan extensions whose unit is coherent on the entire
diagram of strings and realizes the pointwise colimit over `t/R`. This is also the joint
non-vacuity witness for `KanModel`, `Coherent` and `realizesColimit`. -/
theorem kan (Ch : Choices) : ∃ K : KanModel Ch, Nonempty (Coherent K) := by sorry

section Sec4m2Helpers

/-- The left leg of the coherent roof is invertible in `D(S_m)`. -/
private theorem sec4m2_isIso_Q_l {Ch : Choices} {K : KanModel Ch} (H : Coherent K) (m : ℕ)
    (σ : Str) : IsIso (DerivedCategory.Q.map ((H.l m).app σ)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} (Sm m)) _).2 (H.iso m σ).1

/-- In `D(S_m)` the strict unit is the roof `r ∘ l⁻¹`. -/
private theorem sec4m2_Q_l_unit {Ch : Choices} {K : KanModel Ch} (H : Coherent K) (m : ℕ)
    (σ : Str) : DerivedCategory.Q.map ((H.l m).app σ) ≫ DerivedCategory.Q.map (K.unit m σ) =
      DerivedCategory.Q.map ((H.r m).app σ) := by
  have hl := sec4m2_isIso_Q_l H m σ
  have hs : DerivedCategory.Q.map (H.s m σ) ≫ DerivedCategory.Q.map ((H.l m).app σ) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, H.split, CategoryTheory.Functor.map_id]
  have hs' : DerivedCategory.Q.map ((H.l m).app σ) ≫ DerivedCategory.Q.map (H.s m σ) = 𝟙 _ := by
    rw [← cancel_mono (DerivedCategory.Q.map ((H.l m).app σ)), Category.assoc, hs,
      Category.comp_id, Category.id_comp]
  rw [← H.unit m σ, CategoryTheory.Functor.map_comp, ← Category.assoc, hs', Category.id_comp]

end Sec4m2Helpers

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete Proposition A.4.2.13, p. 518. The units are natural in the derived category (by the
coherent representation of the unit). -/
theorem qmUnit_naturality (H : Coherent K) (m : ℕ) {τ σ : Str} (ι : τ ⟶ σ) :
    (arithDiagram m Ch).map ι ≫ DerivedCategory.Q.map (K.unit m σ) =
      DerivedCategory.Q.map (K.unit m τ) ≫ (last ⋙ qm K m).map ι := by
  have hl := sec4m2_isIso_Q_l H m τ
  have hτ : ∀ {W : DerivedCategory (ModuleCat.{0} (Sm m))}
      (g : DerivedCategory.Q.obj ((K.G m).obj (last.obj τ)) ⟶ W),
      DerivedCategory.Q.map ((H.l m).app τ) ≫ DerivedCategory.Q.map (K.unit m τ) ≫ g =
        DerivedCategory.Q.map ((H.r m).app τ) ≫ g := fun g ↦ by
    rw [← Category.assoc, sec4m2_Q_l_unit]
  change DerivedCategory.Q.map ((fiberFunctor m Ch).map ι) ≫ DerivedCategory.Q.map (K.unit m σ) =
    DerivedCategory.Q.map (K.unit m τ) ≫ DerivedCategory.Q.map ((K.G m).map (last.map ι))
  refine (cancel_epi (DerivedCategory.Q.map ((H.l m).app τ))).1 ?_
  rw [hτ, ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← (H.l m).naturality,
    CategoryTheory.Functor.map_comp, Category.assoc, sec4m2_Q_l_unit,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, (H.r m).naturality,
    Functor.comp_map]

/-- Paper: Complete Proposition A.4.2.13, p. 518, display (A.4.2.20). The natural identification
`F_m ≅ 𝒬_m ∘ t` whose components are the units of the Kan extension. -/
def qmUnit (H : Coherent K) (m : ℕ) : arithDiagram m Ch ≅ last ⋙ qm K m :=
  NatIso.ofComponents
    (fun σ ↦ @asIso _ _ _ _ (DerivedCategory.Q.map (K.unit m σ)) (isIso_Q_unit K m σ))
    (fun ι ↦ qmUnit_naturality K H m ι)

/-- Paper: Complete Example A.4.2.14, p. 519. Under the unit of Proposition 4.2.12 the edge pullback is the
image `𝒬_m(f)` of the arrow, for every strict model with a coherent unit. -/
theorem edgePullback_eq_qm (H : Coherent K) (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    edgePullback m Ch f =
      (qmUnit K H m).hom.app (singleton R₁) ≫ eqToHom rfl ≫ (qm K m).map f ≫
        (qmUnit K H m).inv.app (singleton R₂) := by
  obtain ⟨hsrc, htgt⟩ := last_endpoints f
  have htf := isIso_targetFace m Ch f
  have e1 : (arithDiagram m Ch).map (sourceFace f) ≫ (qmUnit K H m).hom.app (ofHom f) =
      (qmUnit K H m).hom.app (singleton R₁) ≫ (qm K m).map f := by
    rw [(qmUnit K H m).hom.naturality (sourceFace f), Functor.comp_map, hsrc]
    rfl
  have e2 : (qmUnit K H m).inv.app (singleton R₂) ≫ (arithDiagram m Ch).map (targetFace f) =
      (qmUnit K H m).inv.app (ofHom f) := by
    rw [← (qmUnit K H m).inv.naturality (targetFace f), Functor.comp_map, htgt]
    exact (congrArg (· ≫ _) ((qm K m).map_id R₂)).trans (Category.id_comp _)
  have e3 : (arithDiagram m Ch).map (sourceFace f) =
      ((qmUnit K H m).hom.app (singleton R₁) ≫ (qm K m).map f) ≫
        (qmUnit K H m).inv.app (ofHom f) := by
    exact ((Category.comp_id _).symm.trans (congrArg ((arithDiagram m Ch).map (sourceFace f) ≫ ·)
      (Iso.hom_inv_id_app (qmUnit K H m) (ofHom f)).symm)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (qmUnit K H m).inv.app (ofHom f)) e1))
  rw [edgePullback, IsIso.comp_inv_eq, e3, ← e2]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Category.id_comp _).symm))).trans (Category.assoc _ _ _).symm)

end Coherent

/-! ### Lemmas 4.2.14–4.2.15: strict comparisons of diagrams -/

section Comparisons

/-- Paper: Complete Lemma A.4.2.16, p. 520, `lem:i46-change-presentations`. Two choices of individual
presentations yield equivalent diagrams (4.2.15): the strict diagrams `F_m` for `Ch` and `Ch'`
are joined by a strict roof of objectwise quasi-isomorphisms (through the common enlarged
diagram of p. 50). -/
theorem change (m : ℕ) (Ch Ch' : Choices) :
    common (fiberFunctor m Ch) (fiberFunctor m Ch') := by sorry

/-- Paper: Complete Lemma A.4.2.17, p. 520, `lem:affdiag-special`, displays (A.4.2.26)–(ADI 4.2.28). Ordinary
specialization: at precision `h` the strict diagram `𝒬₁` is equivalent, as a diagram on `𝒞`
(including all pullbacks and higher homotopies), to the ordinary de Rham complexes of the special
fibers; after inverting `m!` the same holds at every precision `m ≥ 1`. -/
theorem specialize {Ch : Choices} (K : KanModel Ch) (H : Coherent K) (m : ℕ) (hm : 1 ≤ m) :
    common (K.G 1) (dFunctor 1 ⋙ extZ 1) ∧
    let loc := (ModuleCat.extendScalars.{0,0,0} (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℤ)
    common (K.G m ⋙ loc) (dFunctor m ⋙ extZ m ⋙ loc) := by sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. On a diagram `F : J → Str` of strings of étale neighborhoods of a
fixed polynomial chart (with face inclusions of neighborhoods), the diagram of arithmetic fibers
is equivalent, as a strict diagram, to a strict diagram `L` of the complexes in the inherited
étale coordinates at the last algebra, reduced modulo `hᵐ`, whose structure maps are the
inherited restrictions of Definition 3.5.4 (coefficientwise by a completed algebra map
extending the map of last algebras, on the same exterior symbols). -/
theorem inherited (Ch : Choices) (m d : ℕ) (J : Type 1) [Category.{0} J] (F : J ⥤ Str)
    (N : ∀ j, Nbhd d (F.obj j))
    (faces : ∀ {i j} (f : i ⟶ j), IsNbFace (F.map f) (N i) (N j)) :
    ∃ (L : J ⥤ CochainComplex (ModuleCat.{0} S) ℕ)
      (e : ∀ j, L.obj j = ((N j).chart (Fin.last (F.obj j).len)).complex),
      (∀ {i j} (f : i ⟶ j), ∃ α : AdicCompletion (hIdeal (last.obj (F.obj i)).ring) (last.obj (F.obj i)).ring →ₐ[S]
        AdicCompletion (hIdeal (last.obj (F.obj j)).ring) (last.obj (F.obj j)).ring,
        (∀ x, α (algebraMap _ _ x) = algebraMap _ _ (toAlg (last.map (F.map f)) x)) ∧
        ∀ r x (I : Fin r ↪o Fin d), (eqToHom (e i).symm ≫ L.map f ≫ eqToHom (e j)).f r x I = α (x I)) ∧
      common (L ⋙ toSmC m ⋙ extZ m) (F ⋙ fiberFunctor m Ch) := by sorry

end Comparisons

end Masullo.ADI.AffineDiagram
