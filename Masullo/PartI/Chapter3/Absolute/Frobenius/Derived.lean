module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-! Proposition I.3.5.2.2. Derived completeness of the normalized
cochains follows from ordinary completeness degree by degree. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Limits SimplexCategory Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem complete_term (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) {I : Ideal Sh}
    (hD : ∀ n : ℕ, TauCeti.IsDerivedComplete I (D.obj ⦋n⦌)) (n : ℕ) :
    TauCeti.IsDerivedComplete I (normalizedTerm D n) := by
  cases n with
  | zero => exact (hD 0).of_linearEquiv (Submodule.topEquiv).symm
  | succ n =>
    rw [normalizedTerm, ← LinearMap.ker_pi]
    exact (hD _).ker (TauCeti.IsDerivedComplete.pi fun _ => hD n) _

/- As in §I.3.2.4, test the shift on products term by term. Here we allow
any ideal, so that this applies to both parameters of the completion. -/
private theorem shift_iso_of_iso {C : Type*} [Category C] [Preadditive C] [Linear Sh C]
    [HasProductsOfShape ℕ C] {X Y : C} (e : X ≅ Y) (r : Sh) :
    IsIso (oneSubSmulShift X r) ↔ IsIso (oneSubSmulShift Y r) := by
  let p := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso p := by dsimp only [p]; infer_instance
  rw [← isIso_comp_right_iff _ p]
  change IsIso (oneSubSmulShift X r ≫ Limits.Pi.map _) ↔ _
  rw [oneSubSmulShift_naturality, isIso_comp_left_iff]

private theorem shift_iso_iff_recurrence (M : (ModuleCat.{0} Sh)) (r : Sh) :
    IsIso (oneSubSmulShift M r) ↔
      Function.Bijective (fun a : ℕ → M => fun n => a n - r • a (n+1)) := by
  let E := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d : ModuleCat.of Sh (ℕ → M) ⟶ ModuleCat.of Sh (ℕ → M) :=
    ModuleCat.ofHom (LinearMap.pi fun n => LinearMap.proj n - r • LinearMap.proj (n+1))
  have he : E.inv ≫ oneSubSmulShift M r = d ≫ E.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [← isIso_comp_left_iff E.inv, he, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  rfl

private theorem extend_complete_of_recurrence {I : Ideal Sh}
    (C : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hC : ∀ (r : Sh), r ∈ I → ∀ n : ℕ,
      Function.Bijective (fun a : ℕ → C.X n => fun k => a k - r • a (k+1))) :
    IsDerivedComplete I (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  intro r hr
  let K := C.extend ComplexShape.embeddingUpNat
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := (ModuleCat.{0} Sh))
  apply isDerivedCompleteAt_map DerivedCategory.Q K r
  rw [isDerivedCompleteAt_iff_isIso]
  have hK (j : ℤ) : IsIso ((oneSubSmulShift K r).f j) := by
    let E := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) j
    have : E.Linear Sh := ⟨fun {_ _} _ _ => rfl⟩
    have hshift : IsIso (oneSubSmulShift (K.X j) r) := by
      by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
      · obtain ⟨n, hn⟩ := hj
        exact (shift_iso_of_iso (C.extendXIso ComplexShape.embeddingUpNat hn) r).mpr
          ((shift_iso_iff_recurrence (C.X n) r).mpr (hC r hr n))
      · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
          (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
        exact (shift_iso_iff_recurrence (K.X j) r).mpr
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩
    change IsIso (E.map (oneSubSmulShift K r))
    let p := piComparison E (fun _ : ℕ => K)
    have hc : E.map (oneSubSmulShift K r) ≫ p = p ≫ oneSubSmulShift (E.obj K) r := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, piComparison_comp_π, ← E.map_comp, oneSubSmulShift_π,
        Functor.map_sub, Functor.map_smul, Category.assoc, oneSubSmulShift_π,
        Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
    rw [← isIso_comp_right_iff _ p, hc, isIso_comp_left_iff]
    exact hshift
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem complete_over_base (B : CommAlgCat.{0} Sh) (I : Ideal Sh) (J : Ideal B)
    (hJ : J.FG) (he : Ideal.map (algebraMap Sh B) I = J) :
    TauCeti.IsDerivedComplete I (AdicCompletion J B) := by
  apply TauCeti.IsDerivedComplete.of_map («S» := B)
  rw [he]
  have : IsAdicComplete J (AdicCompletion J B) := AdicCompletion.isAdicComplete hJ
  exact TauCeti.IsDerivedComplete.of_isAdicComplete

private theorem prime_complete (p : Nat.Primes) (B : CommAlgCat.{0} Sh) :
    TauCeti.IsDerivedComplete (Ideal.span {(p.val : Sh), algebraMap S Sh h})
      (primeCompletion p B) := by
  refine complete_over_base B _ (primeIdeal p B) (Submodule.fg_span (Set.toFinite _)) ?_
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
  rfl

/-- The normalized complex of a degreewise prime completion is derived complete
for the ideal generated by both parameters. -/
public theorem normalize_complete (p : Nat.Primes) (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (F : CommAlgCat.{0} Sh ⥤ CommAlgCat.{0} Sh) (hF : ∀ B, F.obj B = primeCompletion p B) :
    IsDerivedComplete (Ideal.span {(p.val : Sh), algebraMap S Sh h})
      (DerivedCategory.Q.obj ((normalize (D ⋙ F)).extend ComplexShape.embeddingUpNat)) := by
  apply extend_complete_of_recurrence
  intro r hr n
  have hd (m : ℕ) : TauCeti.IsDerivedComplete
      (Ideal.span {(p.val : Sh), algebraMap S Sh h}) ((D ⋙ F).obj ⦋m⦌) := by
    rw [Functor.comp_obj, hF]
    exact prime_complete p _
  have ht : (fun a : ℕ → normalizedTerm (D ⋙ F) n => fun k => a k - r • a (k+1)) =
      ⇑(TauCeti.telescope (normalizedTerm (D ⋙ F) n) r) := by
    funext a k
    rw [TauCeti.telescope_apply]
  exact (congrArg Function.Bijective ht).mpr ((complete_term (D ⋙ F) hd n).bijective hr)

end Masullo.ADII.Scholze.PrimeAction
