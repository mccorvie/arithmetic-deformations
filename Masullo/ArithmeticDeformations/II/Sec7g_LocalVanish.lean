module

public import Masullo.ArithmeticDeformations.II.Sec7g_SiteTest
public import Mathlib.CategoryTheory.Sites.Abelian

/-! ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`). Local vanishing for
nonnegative cochain complexes of presheaves in the additive descent argument. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite HomologicalComplex

universe u
variable {C : Type u} [Category.{0} C] {B : Type} [CommRing B]

/-- Paper: Theorem 7.3.1, p. 16. In the first degree where cohomology of
sections might be nonzero, restriction to any covering sieve detects zero. -/
@[expose] def JointlyInjectiveOnHomology (J : GrothendieckTopology C)
    (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ) : Prop :=
  ∀ n : ℕ, (∀ m < n, ∀ X : C, IsZero ((evalAt K X).homology m)) →
    ∀ (X : C) (S : Sieve X), S ∈ J X → ∀ x : (evalAt K X).homology n,
      (∀ (Y : C) (f : Y ⟶ X), S f → homologyMap (restrictAlong K f) n x = 0) → x = 0

section Evaluation

variable (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ) (n : ℕ)

private def evalHomologyIso (X : C) :
    (evalAt K X).homology n ≅ (K.homology n).obj (op X) :=
  (K.sc n).mapHomologyIso ((evaluation Cᵒᵖ (ModuleCat.{0} B)).obj (op X))

private theorem homologyMap_restrictAlong {X Y : C} (f : Y ⟶ X) :
    homologyMap (restrictAlong K f) n =
      (evalHomologyIso K n X).hom ≫ (K.homology n).map f.op ≫ (evalHomologyIso K n Y).inv :=
  (K.sc n).homologyMap_mapNatTrans ((evaluation Cᵒᵖ (ModuleCat.{0} B)).map f.op)

end Evaluation

section LocalVanishing

variable (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{0} B)]

private theorem locally_zero_of_isZero_sheafification (P : Cᵒᵖ ⥤ ModuleCat.{0} B)
    [Presheaf.IsLocallyInjective J (toSheafify J P)]
    (hP : IsZero ((presheafToSheaf J (ModuleCat.{0} B)).obj P)) (X : C) (x : P.obj (op X)) :
    ∃ S : Sieve X, S ∈ J X ∧ ∀ (Y : C) (f : Y ⟶ X), S f → P.map f.op x = 0 := by
  have hz : IsZero (sheafify J P) := (sheafToPresheaf J (ModuleCat.{0} B)).map_isZero hP
  have := ModuleCat.isZero_iff_subsingleton.mp (hz.obj (op X))
  refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J P) (X := op X) x 0
    (Subsingleton.elim _ _), fun Y f hf => ?_⟩
  exact Eq.trans hf (map_zero (P.map f.op).hom)

/-- Paper: Theorem 7.3.1, p. 16. If the sheafified complex is acyclic and
covering sieves detect zero in the first possible nonvanishing degree, then
the presheaf complex is acyclic. -/
theorem acyclic_of_acyclic_sheafification
    [∀ P : Cᵒᵖ ⥤ ModuleCat.{0} B, Presheaf.IsLocallyInjective J (toSheafify J P)]
    (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ)
    (hK : (((presheafToSheaf J (ModuleCat.{0} B)).mapHomologicalComplex (.up ℕ)).obj K).Acyclic)
    (hinj : JointlyInjectiveOnHomology J K) : K.Acyclic := by
  have vanish (n : ℕ) : ∀ X : C, IsZero ((evalAt K X).homology n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hz : IsZero ((presheafToSheaf J (ModuleCat.{0} B)).obj (K.homology n)) :=
        (hK n).isZero_homology.of_iso
          ((K.sc n).mapHomologyIso (presheafToSheaf J (ModuleCat.{0} B))).symm
      intro X
      refine ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 fun x => ?_)
      obtain ⟨S, hS, hx⟩ := locally_zero_of_isZero_sheafification J (K.homology n) hz X
        ((evalHomologyIso K n X).hom x)
      refine hinj n ih X S hS x fun Y f hf => ?_
      rw [homologyMap_restrictAlong, ModuleCat.comp_apply, ModuleCat.comp_apply, hx Y f hf]
      exact map_zero (evalHomologyIso K n Y).inv.hom
  intro n
  rw [exactAt_iff_isZero_homology]
  exact Functor.isZero _ fun X => (vanish n X.unop).of_iso (evalHomologyIso K n X.unop).symm

end LocalVanishing

section ShortExact

private theorem quasiIso_of_acyclic_left {A : Type*} [Category* A] [Abelian A]
    {S : ShortComplex (CochainComplex A ℕ)} (hS : S.ShortExact) (h : S.X₁.Acyclic) :
    QuasiIso S.g := by
  refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  have : Mono (homologyMap S.g n) :=
    (hS.homology_exact₂ n).mono_g ((h n).isZero_homology.eq_of_src _ _)
  have : Epi (homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f ((h (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end ShortExact

/-- Paper: Theorem 7.3.1, p. 16. An epimorphism inducing a quasi-isomorphism
after sheafification is a quasi-isomorphism if the local vanishing criterion
holds for its kernel. -/
theorem quasiIso_of_quasiIso_sheafification (J : GrothendieckTopology C)
    [HasSheafify J (ModuleCat.{0} B)]
    [∀ P : Cᵒᵖ ⥤ ModuleCat.{0} B, Presheaf.IsLocallyInjective J (toSheafify J P)]
    {K L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ} (f : K ⟶ L) [Epi f]
    (hf : QuasiIso (((presheafToSheaf J (ModuleCat.{0} B)).mapHomologicalComplex (.up ℕ)).map f))
    (hinj : JointlyInjectiveOnHomology J (kernel f)) : QuasiIso f := by
  have hS : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  have hS' := hS.map_of_exact ((presheafToSheaf J (ModuleCat.{0} B)).mapHomologicalComplex (.up ℕ))
  exact quasiIso_of_acyclic_left hS
    (acyclic_of_acyclic_sheafification J (kernel f) (hS'.acyclic_X₁ hf) hinj)

end Masullo.ADII.Descent
