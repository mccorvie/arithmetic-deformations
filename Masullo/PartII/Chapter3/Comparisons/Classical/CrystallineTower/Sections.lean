module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Site
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Milnor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous

/-! Linear restriction on the small crystalline site and descent for injective coefficients. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance sectionsFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n
local notation "ι" n => inclusion p γ g n

attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] continuous cocontinuous

/-- Restriction keeps the underlying thickening, hence also its ring of functions. -/
@[expose] def restrict (n : ℕ) : ModuleSheaf B ⥤ ModuleSheaf (T n) :=
  _root_.SheafOfModules.pushforward.{u+1} (F := ι n)
    (S := structureSheaf (T n)) (R := structureSheaf B) ⟨𝟙 _⟩

/-- Restriction to each finite level is exact. -/
theorem exact_restrict (n : ℕ) :
    exactFunctor (ModuleSheaf B) (ModuleSheaf (T n)) (restrict p γ g n) :=
  _root_.SheafOfModules.exactFunctor_pushforward_of_isCocontinuous (ι n)
    (S := structureSheaf (T n)) (R := structureSheaf B) ⟨𝟙 _⟩

/-- Restriction is additive on modules in the lifted universe. -/
instance additive_restrict (n : ℕ) : (restrict p γ g n).Additive where
  map_add := by intros; rfl

/-- The restricted resolution is termwise injective. -/
theorem injective_finite (n : ℕ) (N : ModuleSheaf B) [Injective N] :
    Injective ((restrict p γ g n).obj N) := by
  have := (fullyFaithful p γ g n).full
  have := (fullyFaithful p γ g n).faithful
  exact injective_restrict (ι n) (K := smallTopology (T n)) N (sieve p γ g n)

/-- The scalar action used in `crystallineSections`. -/
@[expose] def scalars : D →+* Γ((B).S.scheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom

/-- Pull the base scalar down to the finite PD scheme. -/
@[expose] def finiteScalars (n : ℕ) : D →+* Γ((T n).S.scheme, ⊤) :=
  (pAdicLevelSchemeProj P γ p.val (valid p γ n)).hom.appTop.hom.comp (scalars p γ g)

/-- These are precisely the quotient scalars at precision `p^(n+1)`. -/
theorem finiteScalars_eq (n : ℕ) : finiteScalars p γ g n =
    (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))).inv.hom.comp
      (Ideal.Quotient.mk (P ^ (n+1))) :=
  (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Ideal.Quotient.mk (P ^ (n+1)))))).symm

/-- Sections over the original site as modules over the original base. -/
@[expose] def sections : ModuleSheaf B ⥤ ModuleCat.{u+1} D :=
  baseModuleGlobalSections B ⋙ ModuleCat.restrictScalars (scalars p γ g)

/-- Sections over a finite site, still modules over the original base. -/
@[expose] def levelSections (n : ℕ) : ModuleSheaf B ⥤ ModuleCat.{u+1} D :=
  restrict p γ g n ⋙ baseModuleGlobalSections (T n) ⋙
    ModuleCat.restrictScalars (finiteScalars p γ g n)

/-- Linear restriction on sections, given by evaluation on the same thickening. -/
@[expose] def project (n : ℕ) : sections p γ g ⟶ levelSections p γ g n where
  app N := ModuleCat.ofHom (X := (sections p γ g).obj N) (Y := (levelSections p γ g n).obj N)
    { toFun := fun x => ⟨fun A => x.val ((ι n).op.obj A), fun {_ _} k =>
        x.property ((ι n).op.map k)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := by rfl

private theorem onto (n : ℕ) (N : ModuleSheaf B) [Injective N] :
    Function.Surjective ((project p γ g n).app N).hom := by
  have := (fullyFaithful p γ g n).full
  have := (fullyFaithful p γ g n).faithful
  intro s
  obtain ⟨t, ht⟩ := sections_extend (ι n) (K := smallTopology (T n)) N (sieve p γ g n) s
  exact ⟨t, Subtype.ext (funext ht)⟩

section Descent

variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology C}
  {I : ℕ → Type (u+1)} (i : ∀ n, I n → C) (F : Cᵒᵖ ⥤ Type (u+1))

private theorem pull_eq {Z U : C} (f : Z ⟶ U) (x y : F.sections)
    (h : x.val (op U) = y.val (op U)) : x.val (op Z) = y.val (op Z) :=
  (x.property f.op).symm.trans ((congrArg (F.map f.op) h).trans (y.property f.op))

private theorem extend_eq
    (hn : ∀ n v, ∃ w, Nonempty (i n v ⟶ i (n+1) w))
    (s : ℕ → F.sections) (hs : ∀ n v, (s (n+1)).val (op (i n v)) = (s n).val (op (i n v)))
    {Z : C} {n m : ℕ} (h : n ≤ m) (v : I n) (f : Z ⟶ i n v) :
    (s m).val (op Z) = (s n).val (op Z) := by
  have aux : ∃ w, Nonempty (Z ⟶ i m w) ∧ (s m).val (op Z) = (s n).val (op Z) := by
    induction h with
    | refl => exact ⟨v, ⟨f⟩, rfl⟩
    | @step m _ ih =>
      obtain ⟨w, ⟨a⟩, e⟩ := ih
      obtain ⟨t, ⟨b⟩⟩ := hn m w
      exact ⟨t, ⟨a ≫ b⟩, (pull_eq F a _ _ (hs m w)).trans e⟩
  exact aux.choose_spec.2

private theorem descend
    (hc : J.CoversTop (fun a : Σ n, I n => i a.1 a.2)) (hF : Presheaf.IsSheaf J F)
    (hn : ∀ n v, ∃ w, Nonempty (i n v ⟶ i (n+1) w))
    (s : ℕ → F.sections) (hs : ∀ n v, (s (n+1)).val (op (i n v)) = (s n).val (op (i n v))) :
    ∃! x : F.sections, ∀ n v, x.val (op (i n v)) = (s n).val (op (i n v)) := by
  let V := fun a : Σ n, I n => i a.1 a.2
  let z : Presheaf.FamilyOfElementsOnObjects F V := fun a => (s a.1).val (op (V a))
  have hz : z.IsCompatible := by
    intro Z a b f k
    exact ((s a.1).property f.op).trans
      ((extend_eq i F hn s hs (le_max_left a.1 b.1) a.2 f).symm.trans
        ((extend_eq i F hn s hs (le_max_right a.1 b.1) b.2 k).trans ((s b.1).property k.op).symm))
  refine ⟨hz.section_ hc hF, fun n v => hz.section_apply hc hF ⟨n, v⟩, fun y hy => ?_⟩
  exact hc.sections_ext ⟨F, hF⟩ fun a => (hy a.1 a.2).trans (hz.section_apply hc hF a).symm

end Descent

private theorem equality_iff (N : ModuleSheaf B) (n : ℕ) (x y : N.sections) :
    (project p γ g n).app N x = (project p γ g n).app N y ↔
      ∀ v, x.val (op ((ι n).obj v)) = y.val (op ((ι n).obj v)) := by
  constructor
  · intro h v
    exact congrArg (fun z : ((restrict p γ g n).obj N).sections => z.val (op v)) h
  · exact fun h => Subtype.ext (funext fun v => h v.unop)

private theorem glue (N : ModuleSheaf B) (s : ℕ → N.sections)
    (hs : ∀ n, (project p γ g n).app N (s (n+1)) = (project p γ g n).app N (s n)) :
    ∃! x : N.sections, ∀ n, (project p γ g n).app N x = (project p γ g n).app N (s n) := by
  let F := N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u+1}
  have hF : Presheaf.IsSheaf (smallTopology B) F :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ N.isSheaf
  obtain ⟨x, hx, hu⟩ := descend (fun n => (ι n).obj) F (covers p γ g) hF (nested p γ g) s
    (fun n => (equality_iff p γ g N n _ _).mp (hs n))
  exact ⟨x, fun n => (equality_iff p γ g N n _ _).mpr (hx n), fun y hy =>
    hu y (fun n => (equality_iff p γ g N n _ _).mp (hy n))⟩

/-- Taking linear sections preserves addition of sheaf morphisms. -/
instance additive_sections : (sections p γ g).Additive where
  map_add := by intros; rfl

/-- The same additivity at finite precision. -/
instance additive_levelSections (n : ℕ) : (levelSections p γ g n).Additive where
  map_add := by intros; rfl

/-- Restriction of a complex of sections to the finite level. -/
@[expose] def projection (I : CochainComplex (ModuleSheaf B) ℤ) (n : ℕ) :
    ((sections p γ g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶
      ((levelSections p γ g n).mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  (NatTrans.mapHomologicalComplex (project p γ g n) (ComplexShape.up ℤ)).app I

/-- Injective coefficients give surjectivity, nested kernels and unique gluing. -/
theorem restrictions (I : CochainComplex (ModuleSheaf B) ℤ)
    (hinj : ∀ q, Injective (I.X q)) : Restrictions (projection p γ g I) where
  onto n q := onto p γ g n (I.X q)
  nested n q x y h := by
    apply (equality_iff p γ g (I.X q) n x y).mpr
    intro v
    obtain ⟨w, ⟨f⟩⟩ := nested p γ g n v
    exact pull_eq ((I.X q).val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u+1}) f x y
      ((equality_iff p γ g (I.X q) (n+1) x y).mp h w)
  glue q := glue p γ g (I.X q)

/-- The lift-defined transition is ordinary restriction along
`pAdicLevelStepExtend`. The comparison transports sections from the
successive inclusion to the direct one on the identical thickening. -/
theorem step_evaluate (I : CochainComplex (ModuleSheaf B) ℤ)
    (hinj : ∀ q, Injective (I.X q)) (n : ℕ) (q : ℤ)
    (s : ((restrict p γ g (n+1)).obj (I.X q)).sections) (V : CrystallineThickening (T n)) :
    ((((restrictions p γ g I hinj).step n).f q).hom s).val (op V) =
      (I.X q).val.presheaf.map (stepComparison p γ g n V).op
        (s.val (op ((stepInclusion p γ g n).obj V))) := by
  let H := restrictions p γ g I hinj
  obtain ⟨t, ht⟩ := H.onto (n+1) q s
  subst s
  have e : ((H.step n).f q).hom (((projection p γ g I (n+1)).f q).hom t) =
      ((projection p γ g I n).f q).hom t :=
    congrArg (fun m => (m.f q).hom t) (H.comp_step n)
  rw [e]
  exact (t.property (stepComparison p γ g n V).op).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower
