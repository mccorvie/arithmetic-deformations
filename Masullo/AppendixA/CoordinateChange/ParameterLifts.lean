module

public import Masullo.AppendixA.Envelopes.ComparisonSections
public import Masullo.AppendixA.Derived.Nakayama
public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations
import Masullo.AppendixA.CoordinateChange.ParameterLifts_Imports

/-! Complete, Appendix A.

ADI v1, §§3.4.1–3.4.3. Polynomial substitution acts on the ordinary
completions. The target coefficient map is applied after substitution. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open Masullo.ADII (h qInt)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Proposition A.3.4.3, p. 486. Give termwise h-complete S-complexes their completed
base action, extend by zero to negative degrees and pass to the derived category of Ŝ. -/
@[expose] def overHat : CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

section WedgeDet
variable {r n : ℕ}

private def wedgeDet (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem wedgeDet_perm (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * wedgeDet I K := by
  rw [wedgeDet, wedgeDet, ← Matrix.det_permute']
  rfl

private theorem wedgeDet_self {K : Fin r → Fin n} (hK : Function.Injective K) :
    wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [wedgeDet, hM, Matrix.det_one]

private theorem wedgeDet_eq_zero {I K : Fin r → Fin n} (t : Fin r) (ht : ∀ s, I s ≠ K t) :
    wedgeDet I K = 0 := by
  rw [wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem wedgeDet_orderEmb (K K' : Fin r ↪o Fin n) :
    wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem exists_sort {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    have := congrArg Subtype.val (e.symm.injective hab)
    exact hv this
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

private theorem sum_wedgeDet (G : (Fin r → Fin n) → S)
    (hG : ∀ K (σ : Equiv.Perm (Fin r)), G (K ∘ σ) = Equiv.Perm.sign σ * G K) {v : Fin r → Fin n}
    (hv : Function.Injective v) :
    ∑ K : Fin r ↪o Fin n, G K * wedgeDet K v = G v := by
  obtain ⟨K₀, σ, rfl⟩ := exists_sort hv
  simp only [wedgeDet_perm, wedgeDet_orderEmb, hG, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ K₀, ite_eq_left (Finset.mem_univ _), mul_comm]

end WedgeDet

section PermExtend

private theorem exists_perm_extend {α β : Type*} [DecidableEq α] (c : α → β) :
    ∀ (m : ℕ) (f g : Fin m → α), Function.Injective f → Function.Injective g →
      (∀ i, c (f i) = c (g i)) →
      ∃ σ : Equiv.Perm α, (∀ i, σ (f i) = g i) ∧ ∀ x, c (σ x) = c x := by
  intro m
  induction m with
  | zero => exact fun f g _ _ _ ↦ ⟨1, fun i ↦ i.elim0, fun x ↦ rfl⟩
  | succ m ih =>
    intro f g hf hg hc
    obtain ⟨σ, hσ, hcσ⟩ := ih (f ∘ Fin.castSucc) (g ∘ Fin.castSucc)
      (hf.comp (Fin.castSucc_injective m)) (hg.comp (Fin.castSucc_injective m)) (fun i ↦ hc _)
    have hxy : c (σ (f (Fin.last m))) = c (g (Fin.last m)) := (hcσ _).trans (hc _)
    refine ⟨Equiv.swap (σ (f (Fin.last m))) (g (Fin.last m)) * σ, fun i ↦ ?_, fun z ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply]
      induction i using Fin.lastCases with
      | last => exact Equiv.swap_apply_left _ _
      | cast i =>
        have h1 : σ (f i.castSucc) = g i.castSucc := hσ i
        rw [h1]
        refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
        · exact (Fin.castSucc_lt_last i).ne (hf (σ.injective (h1.trans h)))
        · exact (Fin.castSucc_lt_last i).ne (hg h)
    · rw [Equiv.Perm.mul_apply, ← hcσ z]
      by_cases h1 : σ z = σ (f (Fin.last m))
      · rw [h1, Equiv.swap_apply_left, hxy]
      · by_cases h2 : σ z = g (Fin.last m)
        · rw [h2, Equiv.swap_apply_right, hxy]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end PermExtend

section JacksonExt
variable {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A] {D : Fin k → A →ₗ[S] A}
  {comm : ∀ i j, Function.Commute (D i) (D j)}

private theorem jackson_decomp {r : ℕ} (x : (Fin r ↪o Fin k) → A) :
    x = ∑ J, (fun K ↦ if K = J then x J else 0) := by
  funext K
  rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]

private theorem jackson_decomp' {ι : Type*} [Fintype ι] (x : ι → A) :
    x = ∑ J, (fun K ↦ if K = J then x J else 0) := by
  funext K
  rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]

private theorem jackson_hom_ext {C : CochainComplex (ModuleCat S) ℕ}
    (f g : ADII.jacksonComplex D comm ⟶ C)
    (hfg : ∀ r (J : Fin r ↪o Fin k) (b : A), f.f r (fun K ↦ if K = J then b else 0) =
      g.f r (fun K ↦ if K = J then b else 0)) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  have key : ∀ φ ψ : ((Fin r ↪o Fin k) → A) →ₗ[S] C.X r,
      (∀ J b, φ (fun K ↦ if K = J then b else 0) = ψ (fun K ↦ if K = J then b else 0)) →
        φ = ψ := by
    intro φ ψ hφψ
    refine LinearMap.pi_ext fun J b ↦ ?_
    have hs : (Pi.single J b : (Fin r ↪o Fin k) → A) = fun K ↦ if K = J then b else 0 := by
      funext K
      rw [Pi.single_apply]
    rw [hs]
    exact hφψ J b
  exact key (f.f r).hom (g.f r).hom (hfg r)

private theorem pi_linear_apply {ι κ B : Type*} [Fintype ι] [AddCommGroup B] [Module S B]
    (φ : (ι → A) →ₗ[S] (κ → B)) (y : ι → A) (t : κ) :
    φ y t = ∑ J, φ (fun K ↦ if K = J then y J else 0) t := by
  conv_lhs => rw [jackson_decomp' y]
  rw [map_sum, Finset.sum_apply]

end JacksonExt

section OrdinaryExt
variable {R : Type*} [CommRing R] [Algebra S R] {T : PolynomialPresentation R}

private theorem ordinary_hom_ext {C : CochainComplex (ModuleCat S) ℕ}
    (f g : T.ordinaryComplex ⟶ C)
    (hfg : ∀ r (J : Fin r ↪o Fin T.vars) b, f.f r (fun K ↦ if K = J then b else 0) =
      g.f r (fun K ↦ if K = J then b else 0)) : f = g :=
  jackson_hom_ext f g hfg

end OrdinaryExt

section CompletionIso

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "baseComplex" =>
  (Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ))
local notation "restrictComplex" => (Functor.mapHomologicalComplex restrictBase (ComplexShape.up ℕ))

private theorem complete_pi_of {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)] (hm : ∀ i, IsAdicComplete Ih (M i)) : IsAdicComplete Ih (∀ i, M i) := by
  let := Fintype.ofFinite ι
  let E := AdicCompletion.piEquivOfFintype Ih M
  have he (x : ∀ i, M i) (i : ι) : E (AdicCompletion.of Ih (∀ i, M i) x) i =
      AdicCompletion.of Ih (M i) (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of Ih (LinearMap.proj i : (∀ i, M i) →ₗ[S] M i) x
  apply (AdicCompletion.of_bijective_iff (I := Ih) (M := ∀ i, M i)).1
  constructor
  · intro x y hxy
    funext i
    apply ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦
      ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).2 (E y i)
    exact ⟨x, E.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private def unitOf (M : ModuleCat.{0} S) :
    M ⟶ (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M) :=
  ModuleCat.ofHom (X := M) (Y := (restrictBase).obj (ADII.ToricPresentation.hCompletion.obj M))
    { toFun := AdicCompletion.of Ih M
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        change AdicCompletion.of Ih M (r • x) = (algebraMap S Sh r) • AdicCompletion.of Ih M x
        rw [IsScalarTower.algebraMap_smul Sh, map_smul] }

private theorem unitOf_comm {M N : ModuleCat.{0} S} (f : M ⟶ N) :
    unitOf M ≫ (restrictBase).map (ADII.ToricPresentation.hCompletion.map f) = f ≫ unitOf N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact AdicCompletion.map_of Ih f.hom x

private def unitOfComplex (C : CochainComplex (ModuleCat.{0} S) ℕ) :
    C ⟶ (restrictComplex).obj ((baseComplex).obj C) where
  f n := unitOf (C.X n)
  comm' i j _ := unitOf_comm (C.d i j)

private theorem unitOfComplex_iso (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n))) :
    IsIso (unitOfComplex C) := by
  have h (n : ℕ) : IsIso ((unitOfComplex C).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hC n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem quasiIso_completion {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    QuasiIso ((baseComplex).map f) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ restrictBase).1
  have h1 := unitOfComplex_iso C hC
  have h2 := unitOfComplex_iso D hD
  have hcomm : unitOfComplex C ≫ (restrictComplex).map ((baseComplex).map f) =
      f ≫ unitOfComplex D := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact unitOf_comm (f.f n)
  rw [← quasiIso_iff_comp_left (unitOfComplex C) _, hcomm]
  infer_instance

private theorem overHat_isIso {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ D) (hC : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (hD : ∀ n, Function.Bijective (AdicCompletion.of Ih (D.X n))) [QuasiIso f] :
    IsIso (overHat.map f) := by
  have hq := quasiIso_completion f hC hD
  have he : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor _).map ((baseComplex).map f)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hq
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).2 he

private theorem complete_hIdeal (A : Type) [CommRing A] [Algebra S A] (M : Type) [AddCommGroup M]
    [Module A M] [Module S M] [IsScalarTower S A M] (hM : IsAdicComplete (hIdeal A) M) :
    IsAdicComplete Ih M := by
  have hI : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).1 (hI ▸ hM)

end CompletionIso

section PullbackComm

private theorem mem_range_succAbove_iff {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1))
    (x : Fin n) : x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem not_mem_range_succAbove {r n : ℕ} (J : Fin (r+1) ↪o Fin n) (i : Fin (r+1)) :
    J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r+1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [mem_range_succAbove_iff J₁ i₁, mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem wedgeDet_succ_column {r n : ℕ} (I : Fin (r+1) ↪o Fin n) (K : Fin (r+1) → Fin n)
    (i : Fin (r+1)) :
    wedgeDet I K = ∑ j : Fin (r+1), (-1 : S) ^ (j + i : ℕ) * (if I j = K i then 1 else 0) *
      wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r+1) ↪o Fin nU) :
    ∑ j : Fin (r+1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r+1) ↪o Fin nT, wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r+1) ↪o Fin nT, wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r+1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r+1), ∑ i : Fin (r+1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r+1) ↪o Fin nT) (i : Fin (r+1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [sum_insert_remove t (fun K ↦ wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

end PullbackComm

section AdicDensity

private theorem adic_val_eq_zero_of_le {A : Type*} [CommRing A] {I : Ideal A}
    (x : AdicCompletion I A) {m n : ℕ} (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.property hmn, hx, map_zero]

private theorem adic_hom_ext {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f g : AdicCompletion I A →ₗ[S] AdicCompletion I' B)
    (hf : ∀ n, ∃ s, ∀ x : AdicCompletion I A, x.val s = 0 → (f x).val n = 0)
    (hg : ∀ n, ∃ s, ∀ x : AdicCompletion I A, x.val s = 0 → (g x).val n = 0)
    (hfg : ∀ p : A, f (algebraMap A _ p) = g (algebraMap A _ p)) : f = g := by
  refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨s₁, hs₁⟩ := hf n
  obtain ⟨s₂, hs₂⟩ := hg n
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (x.val (max s₁ s₂))
  have hz : (x - algebraMap A _ p).val (max s₁ s₂) = 0 := by
    rw [← AdicCompletion.eval_apply, map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_apply,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.of_apply,
      Submodule.mkQ_apply, hp, sub_self]
  have h₁ := hs₁ _ (adic_val_eq_zero_of_le _ (le_max_left _ _) hz)
  have h₂ := hs₂ _ (adic_val_eq_zero_of_le _ (le_max_right _ _) hz)
  rw [map_sub, ← AdicCompletion.eval_apply, map_sub, sub_eq_zero, AdicCompletion.eval_apply,
    AdicCompletion.eval_apply] at h₁ h₂
  rw [h₁, h₂, hfg]

private theorem mapₐ_cont {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]
    {I : Ideal A} {I' : Ideal B} (f : A →ₐ[S] B) (hf : I ≤ I'.comap f) (n : ℕ)
    (x : AdicCompletion I A) (hx : x.val n = 0) : (AdicCompletion.mapₐ f hf x).val n = 0 := by
  have hle : I' ^ n ≤ I' ^ n • ⊤ := by rw [smul_eq_mul, Ideal.mul_top]
  have hge : I ^ n • ⊤ ≤ I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have h1 := AdicCompletion.factor_evalₐ_eq_eval I' (AdicCompletion.mapₐ f hf x) hle
  have h2 := AdicCompletion.factor_eval_eq_evalₐ I x hge
  rw [AdicCompletion.eval_apply] at h1 h2
  rw [hx, map_zero] at h2
  rw [← h1, AdicCompletion.evalₐ_mapₐ, ← h2, map_zero, map_zero]

private theorem jackson_monomial {e : ℕ} (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    ADII.jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
  Finsupp.lsum_single S (fun d : Fin e →₀ ℕ ↦
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem mapDomain_tsub_single {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a)
    (m : Fin a →₀ ℕ) :
    m.mapDomain v - Finsupp.single (v t) 1 = (m - Finsupp.single t 1).mapDomain v := by
  ext x
  by_cases hx : x ∈ Set.range v
  · obtain ⟨s, rfl⟩ := hx
    rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective v.injective, Finsupp.mapDomain_apply_of_injective v.injective,
      Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [v.injective.eq_iff]
  · rw [Finsupp.tsub_apply, Finsupp.mapDomain_of_notMem_range _ _ hx,
      Finsupp.mapDomain_of_notMem_range _ _ hx, zero_tsub]

private theorem jackson_rename {a b : ℕ} (v : Fin a ↪ Fin b) (t : Fin a) (p : P[a]) :
    ADII.jacksonPolynomial (v t) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (ADII.jacksonPolynomial t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, jackson_monomial, jackson_monomial, map_smul,
      MvPolynomial.rename_monomial, Finsupp.mapDomain_apply_of_injective v.injective, mapDomain_tsub_single]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

private theorem jackson_rename_eq_zero {a b : ℕ} (v : Fin a ↪ Fin b) (u : Fin b)
    (hu : u ∉ Set.range v) (p : P[a]) :
    ADII.jacksonPolynomial u (MvPolynomial.rename v p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, jackson_monomial, Finsupp.mapDomain_of_notMem_range _ _ hu,
      ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private theorem jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b+1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b+1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl

variable {A : Type*} [CommRing A] [Algebra S A]

/-- Continuity of the ordinary coordinate operators: each output precision is controlled by
a finite input precision. This is the second clause of `exists_ordinaryPartial`; it is not
derivable in this module because `ordinaryPartial` is not exposed. -/
private def OrdinaryCont (W : PolynomialPresentation A) : Prop :=
  ∀ (t : Fin W.vars) r, ∃ s, ∀ x : AdicCompletion W.ordinaryIdeal P[W.vars], x.val s = 0 →
    (W.ordinaryPartial t x).val r = 0

private theorem ordinaryComplex_d (W : PolynomialPresentation A) (r : ℕ) :
    W.ordinaryComplex.d r (r+1) = ModuleCat.ofHom (ADII.jacksonDifferential W.ordinaryPartial r) := by
  unfold PolynomialPresentation.ordinaryComplex ADII.jacksonComplex
  exact CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin W.vars) → AdicCompletion W.ordinaryIdeal P[W.vars]))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential W.ordinaryPartial b)) r

end AdicDensity

/-- Paper: Complete Definition A.3.4.4, p. 487. A lift carrying the ambient parameters to distinct
parameters of the target and commuting with the two quotient maps. -/
structure ParameterLift {R R' : Type*} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (T : PolynomialPresentation R) (U : PolynomialPresentation R') (φ : R →ₐ[S] R') where
  vars : Fin T.vars ↪ Fin U.vars
  over : U.data.ε.comp (MvPolynomial.rename vars) = φ.comp T.data.ε

namespace ParameterLift
variable {R R' R'' : Type*} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    [CommRing R''] [Algebra S R''] {T : PolynomialPresentation R} {U : PolynomialPresentation R'}
    {V : PolynomialPresentation R''} {φ : R →ₐ[S] R'} {ψ : R' →ₐ[S] R''} (l : ParameterLift T U φ)

/-- Paper: Complete Proposition A.3.4.6, p. 488. Compatibility of ordinary ideals for the lifted map. -/
theorem ideal_le : T.ordinaryIdeal ≤ U.ordinaryIdeal.comap (MvPolynomial.rename l.vars (R := S)) := by
  rw [PolynomialPresentation.ordinaryIdeal, sup_le_iff]
  constructor
  · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      AlgHom.commutes]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [Ideal.mem_comap]
    refine Ideal.mem_sup_right ?_
    rw [RingHom.mem_ker]
    have := congrArg (fun f => f p) l.over
    simp only [AlgHom.comp_apply] at this
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp ⊢
    rw [this, hp, map_zero]

/-- Paper: Complete (A.3.4.13), p. 488. The continuous map between ordinary completions. -/
@[expose] def ordinaryMap := AdicCompletion.mapₐ (MvPolynomial.rename l.vars (R := S)) l.ideal_le

section MapConstruction

private theorem ordinaryMap_algebraMap (p : P[T.vars]) :
    l.ordinaryMap (algebraMap _ (AdicCompletion T.ordinaryIdeal _) p) =
      algebraMap _ (AdicCompletion U.ordinaryIdeal _) (MvPolynomial.rename l.vars p) := by
  rw [ordinaryMap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.mapₐ_of, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]

private theorem ordinaryMap_partial (hT : OrdinaryCont T) (hU : OrdinaryCont U) (t : Fin T.vars) :
    l.ordinaryMap.toLinearMap ∘ₗ T.ordinaryPartial t =
      U.ordinaryPartial (l.vars t) ∘ₗ l.ordinaryMap.toLinearMap := by
  refine adic_hom_ext _ _ (fun n ↦ ?_) (fun n ↦ ?_) fun p ↦ ?_
  · obtain ⟨s, hs⟩ := hT t n
    exact ⟨s, fun x hx ↦ mapₐ_cont _ _ n _ (hs x hx)⟩
  · obtain ⟨s, hs⟩ := hU (l.vars t) n
    exact ⟨s, fun x hx ↦ hs _ (mapₐ_cont _ _ s x hx)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, T.ordinaryPartial_algebraMap, ordinaryMap_algebraMap,
      ordinaryMap_algebraMap, U.ordinaryPartial_algebraMap, jackson_rename]

private theorem partial_ordinaryMap_eq_zero (hU : OrdinaryCont U) (u : Fin U.vars)
    (hu : u ∉ Set.range l.vars) :
    U.ordinaryPartial u ∘ₗ l.ordinaryMap.toLinearMap = 0 := by
  refine adic_hom_ext _ _ (fun n ↦ ?_) (fun n ↦ ⟨0, fun x _ ↦ rfl⟩) fun p ↦ ?_
  · obtain ⟨s, hs⟩ := hU u n
    exact ⟨s, fun x hx ↦ hs _ (mapₐ_cont _ _ s x hx)⟩
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ordinaryMap_algebraMap,
      U.ordinaryPartial_algebraMap, jackson_rename_eq_zero _ _ hu, map_zero, LinearMap.zero_apply]

/-- The pullback of forms along the parameter lift in degree `r`. -/
private def formMap (r : ℕ) : ((Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) →ₗ[S]
    ((Fin r ↪o Fin U.vars) → AdicCompletion U.ordinaryIdeal P[U.vars]) :=
  LinearMap.pi fun I ↦ ∑ K : Fin r ↪o Fin T.vars,
    wedgeDet I (l.vars ∘ K) • (l.ordinaryMap.toLinearMap ∘ₗ LinearMap.proj K)

private theorem formMap_apply (r : ℕ) (y : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars])
    (I : Fin r ↪o Fin U.vars) :
    l.formMap r y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  simp only [formMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply]

private theorem formMap_comm (hT : OrdinaryCont T) (hU : OrdinaryCont U) (r : ℕ)
    (y : (Fin r ↪o Fin T.vars) → AdicCompletion T.ordinaryIdeal P[T.vars]) :
    ADII.jacksonDifferential U.ordinaryPartial r (l.formMap r y) =
      l.formMap (r+1) (ADII.jacksonDifferential T.ordinaryPartial r y) := by
  funext I'
  rw [jd_apply, formMap_apply]
  simp only [formMap_apply, jd_apply, map_sum, map_smul]
  have hΦ (t : Fin T.vars) (x : AdicCompletion T.ordinaryIdeal P[T.vars]) :
      l.ordinaryMap (T.ordinaryPartial t x) =
        (U.ordinaryPartial (l.vars t) ∘ₗ l.ordinaryMap.toLinearMap) x := by
    rw [← l.ordinaryMap_partial hT hU]
    rfl
  simp only [hΦ]
  exact pullback_comm_core l.vars (fun u ↦ U.ordinaryPartial u ∘ₗ l.ordinaryMap.toLinearMap)
    (l.partial_ordinaryMap_eq_zero hU) y I'

/-- `exists_map`, assuming continuity of the ordinary coordinate operators of both
presentations (the second clause of `PolynomialPresentation.exists_ordinaryPartial`). -/
private theorem exists_map_of_cont (hT : OrdinaryCont T) (hU : OrdinaryCont U) :
    ∃ f : T.ordinaryComplex ⟶ U.ordinaryComplex,
    ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b,
      f.f r (fun K ↦ if K = J then b else 0) I =
        (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det •
        l.ordinaryMap b := by
  refine ⟨CochainComplex.ofHom
    (fun r ↦ ModuleCat.ofHom (l.formMap r)) (fun r ↦ ?_), fun r J I b ↦ ?_⟩
  · rw [ordinaryComplex_d, ordinaryComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (l.formMap_comm hT hU r y).symm)
  · refine (l.formMap_apply r _ I).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun K _ hK ↦ ?_).trans ?_
    · rw [ite_eq_right hK, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

end MapConstruction

/-- Paper: Complete (A.3.4.13), p. 488. On an exterior symbol apply the coefficient map
and insert the distinct parameters, including the permutation sign. -/
theorem exists_map : ∃ f : T.ordinaryComplex ⟶ U.ordinaryComplex,
    ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b,
      f.f r (fun K ↦ if K = J then b else 0) I =
        (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det •
        l.ordinaryMap b :=
  l.exists_map_of_cont (fun t r ↦ T.ordinaryPartial_cont t r) (fun t r ↦ U.ordinaryPartial_cont t r)

/-- Paper: Complete (A.3.4.13), p. 488. The lift on ordinary Jackson complexes. -/
def map : T.ordinaryComplex ⟶ U.ordinaryComplex := l.exists_map.choose

/-- Paper: Complete Proposition A.3.4.6, p. 488. Evaluation of the chosen lift on a coefficient
and a single exterior wedge. -/
theorem map_apply (r : ℕ) (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars) b :
    l.map.f r (fun K ↦ if K = J then b else 0) I =
      (Matrix.of fun i j : Fin r ↦ if I i = l.vars (J j) then (1 : S) else 0).det • l.ordinaryMap b :=
  l.exists_map.choose_spec r J I b

/-- Paper: Complete Lemma A.3.4.18, p. 495. The equality of augmentations for the composite injection. -/
theorem comp_over (m : ParameterLift U V ψ) :
    V.data.ε.comp (MvPolynomial.rename (l.vars.trans m.vars)) = (ψ.comp φ).comp T.data.ε := by
  rw [show (l.vars.trans m.vars : _ → _) = m.vars ∘ l.vars from rfl,
    ← MvPolynomial.rename_comp_rename, ← AlgHom.comp_assoc, m.over, AlgHom.comp_assoc, l.over,
    AlgHom.comp_assoc]

/-- Paper: Complete Lemma A.3.4.18, p. 495. Composition preserves distinctness and the quotient identity. -/
@[expose] def comp (m : ParameterLift U V ψ) : ParameterLift T V (ψ.comp φ) :=
  ⟨l.vars.trans m.vars, l.comp_over m⟩

section MapComp

private theorem map_f_apply (r : ℕ) (y : T.ordinaryComplex.X r) (I : Fin r ↪o Fin U.vars) :
    (l.map.f r).hom y I = ∑ K : Fin r ↪o Fin T.vars, wedgeDet I (l.vars ∘ K) • l.ordinaryMap (y K) := by
  refine (pi_linear_apply (ι := Fin r ↪o Fin T.vars) (κ := Fin r ↪o Fin U.vars)
    (l.map.f r).hom y I).trans ?_
  exact Finset.sum_congr rfl fun K _ ↦ l.map_apply r K I (y K)

private theorem ordinaryMap_comp (m : ParameterLift U V ψ) (b) :
    (l.comp m).ordinaryMap b = m.ordinaryMap (l.ordinaryMap b) := by
  simp only [ordinaryMap, AdicCompletion.mapₐ_mapₐ]
  refine AdicCompletion.mapₐ_congr (fun s ↦ ?_) b
  simp only [comp, AlgHom.comp_apply, MvPolynomial.rename_rename]
  rfl

end MapComp

/-- Paper: Complete Proposition A.3.4.19, p. 496. The cochain maps on ordinary completions compose strictly. -/
theorem map_comp (m : ParameterLift U V ψ) : (l.comp m).map = l.map ≫ m.map := by
  ext r y : 3
  funext I
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, map_f_apply,
    map_f_apply]
  have hR (K : Fin r ↪o Fin U.vars) := l.map_f_apply r y K
  simp only [hR, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_smul, sum_wedgeDet (fun v ↦ wedgeDet I (m.vars ∘ v))
    (fun v σ ↦ wedgeDet_perm I (m.vars ∘ v) σ) (l.vars.injective.comp K.injective),
    ordinaryMap_comp]
  rfl

section Refl

private theorem mapₐ_eq_id {A : Type*} [CommRing A] [Algebra S A] {I : Ideal A} (f : A →ₐ[S] A)
    (hf : I ≤ I.comap f) (he : f = AlgHom.id S A) (x : AdicCompletion I A) :
    AdicCompletion.mapₐ f hf x = x := by
  subst he
  rw [AdicCompletion.mapₐ_id, AlgHom.id_apply]

/-- The identity lift of a presentation to itself. -/
private def refl (T : PolynomialPresentation R) : ParameterLift T T (AlgHom.id S R) :=
  ⟨Function.Embedding.refl _, by
    rw [show ⇑(Function.Embedding.refl (Fin T.vars)) = id from rfl, MvPolynomial.rename_id,
      AlgHom.comp_id, AlgHom.id_comp]⟩

private theorem refl_map (T : PolynomialPresentation R) : (refl T).map = 𝟙 _ := by
  ext r y : 3
  funext I
  rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, map_f_apply]
  have hΦ (b : AdicCompletion T.ordinaryIdeal _) : (refl T).ordinaryMap b = b := by
    exact mapₐ_eq_id _ _ MvPolynomial.rename_id b
  have hw (K : Fin r ↪o Fin T.vars) : wedgeDet I ((refl T).vars ∘ K) = if I = K then 1 else 0 :=
    wedgeDet_orderEmb I K
  simp only [hΦ, hw, ite_smul, one_smul, zero_smul]
  exact (Finset.sum_eq_single_of_mem I (Finset.mem_univ _) fun K _ hK ↦ ite_eq_right (Ne.symm hK)).trans
    (ite_eq_left rfl)

end Refl

section LiftChange

private theorem map_congr {φ' : R →ₐ[S] R'} (hφ : φ = φ') (l₁ : ParameterLift T U φ)
    (l₂ : ParameterLift T U φ') (h : l₁.vars = l₂.vars) : l₁.map = l₂.map := by
  subst hφ
  obtain ⟨v, o⟩ := l₁
  obtain ⟨v', o'⟩ := l₂
  have h' : v = v' := h
  subst h'
  rfl

/-- Lemma 3.4.15, first step: the partial bijection between two lifts extends to a
permutation of the target parameters preserving the augmentation. -/
private theorem exists_perm_lift (l l' : ParameterLift T U φ) :
    ∃ β : ParameterLift U U (AlgHom.id S R'), Function.Surjective β.vars ∧
      ∀ t, β.vars (l.vars t) = l'.vars t := by
  have hfib (t : Fin T.vars) : U.data.ε (MvPolynomial.X (l.vars t)) =
      U.data.ε (MvPolynomial.X (l'.vars t)) := by
    have h1 := congrArg (fun f ↦ f (MvPolynomial.X t)) l.over
    have h2 := congrArg (fun f ↦ f (MvPolynomial.X t)) l'.over
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨σ, hσ, hc⟩ := exists_perm_extend (fun u : Fin U.vars ↦ U.data.ε (MvPolynomial.X u))
    T.vars l.vars l'.vars l.vars.injective l'.vars.injective hfib
  refine ⟨⟨σ.toEmbedding, ?_⟩, σ.surjective, hσ⟩
  refine MvPolynomial.algHom_ext fun u ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.id_comp]
  exact hc u

private theorem map_eq_comp_perm (l l' : ParameterLift T U φ)
    (β : ParameterLift U U (AlgHom.id S R')) (hβ : ∀ t, β.vars (l.vars t) = l'.vars t) :
    l'.map = l.map ≫ β.map := by
  rw [← map_comp]
  exact map_congr (AlgHom.id_comp φ).symm l' (l.comp β)
    (Function.Embedding.ext fun t ↦ (hβ t).symm)

end LiftChange

end ParameterLift

section OverHatHomotopy

private theorem hCompletion_additive : ADII.ToricPresentation.hCompletion.Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    exact (congrArg (AdicCompletion.map (Ideal.span (Set.singleton h))) (ModuleCat.hom_add f g)).trans
      (map_add _ _ _)

/-- Homotopic cochain maps have the same image in the derived category of the completed base. -/
private theorem overHat_map_eq_of_homotopy {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) : overHat.map f = overHat.map g := by
  have := hCompletion_additive
  exact DerivedCategory.Q_map_eq_of_homotopy _
    ((ADII.ToricPresentation.hCompletion.mapHomotopy H).extend ComplexShape.embeddingUpNat)

end OverHatHomotopy

namespace FramedPresentation
variable {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    [CommRing R''] [Algebra S R''] {d e f : ℕ} {g : Chart S R d} {g' : Chart S R' e}
    {g'' : Chart S R'' f} (T : FramedPresentation g) (U : FramedPresentation g')
    (V : FramedPresentation g'') {φ : R →ₐ[S] R'} {ψ : R' →ₐ[S] R''}
local notation "P₁" => T.toPolynomialPresentation
local notation "P₂" => U.toPolynomialPresentation
local notation "P₃" => V.toPolynomialPresentation

/-- Paper: Complete Proposition A.3.4.6, p. 488. The target comparison is invertible in D(Ŝ). -/
theorem isIso_j : IsIso (overHat.map T.j) := by
  have := T.quasiIso_j
  refine overHat_isIso T.j (fun n ↦ (AdicCompletion.of_bijective_iff).2 ?_)
    (fun n ↦ (AdicCompletion.of_bijective_iff).2 ?_)
  · refine complete_pi_of (fun _ : Fin n ↪o Fin d ↦ AdicCompletion (hIdeal R) R) fun _ ↦ ?_
    exact complete_hIdeal R _ (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  · refine complete_pi_of (fun _ : Fin n ↪o Fin T.vars ↦ T.data.completedModule) fun _ ↦ ?_
    exact complete_hIdeal _ _ (Presentation.completed_complete T.data T.regular)

/-- Paper: Complete (A.3.4.14), p. 488. The chosen pullback is j₂⁻¹ k₂ J(Φ) ℓ₁. -/
@[expose] def pullback (l : ParameterLift P₁ P₂ φ) :
    overHat.obj g.complex ⟶ overHat.obj g'.complex :=
  letI := U.isIso_j
  overHat.map (T.ell ≫ l.map ≫ U.k) ≫ inv (overHat.map U.j)

/-- Paper: Complete Lemma A.3.4.12, p. 491. The integral numerator of a corrected power agrees with
the dth Adams operation modulo the dth cyclotomic polynomial. -/
theorem cyclotomic {R : Type*} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
    (n : ℕ) (hn : 1 < n) (v : P[T.vars]) :
    let loc := algebraMap P[T.vars] (Localization (scalarDenoms P[T.vars]))
    ∃ z : P[T.vars], loc z = loc (MvPolynomial.C (ADII.d n)) * T.data.power n (loc v) ∧
      (MvPolynomial.C (Polynomial.cyclotomic n ℤ)) ∣ z - T.data.lambda.adams n v := by sorry

/-- Paper: Complete Lemma A.3.4.13, p. 492. Exact divisions by [n]q for two variables of equal
augmentation. The successive product quotients eventually vanish at each finite precision. -/
theorem permutation_coefficients (i j : Fin T.vars) (_hne : i ≠ j)
    (_heq : T.data.ε (MvPolynomial.X i) = T.data.ε (MvPolynomial.X j)) :
    let x : P[T.vars] := MvPolynomial.X i
    let y : P[T.vars] := MvPolynomial.X j
    let B := fun n ↦ ∏ k ∈ Finset.range n, (y - MvPolynomial.C (Polynomial.X ^ k) * x)
    (∀ n : ℕ+, ∃! u : T.data.completedModule, (qInt n) • u = T.coeff (y^(n : ℕ) - x^(n : ℕ))) ∧
    (∀ n : ℕ+, ∃! w : T.data.completedModule, (qInt n) • w = T.coeff (B n)) ∧
    ∀ k, ∃ n₀, ∀ n : ℕ+, n₀ ≤ (n : ℕ) → ∀ w : T.data.completedModule,
      (qInt n) • w = T.coeff (B n) → w.val k = 0 := by sorry

/-- Paper: Complete Proposition A.3.4.14, p. 493. A quotient-preserving permutation is homotopic
to the identity after the coefficient map for the original regular list. At finite output
precision each component of the homotopy factors through a finite ordinary input precision. -/
theorem permutation_homotopy (l : ParameterLift P₁ P₁ (AlgHom.id S R))
    (_hperm : Function.Surjective l.vars) :
    ∃ H : Homotopy (l.map ≫ T.k) T.k, ∀ i j n, ∃ r, ∀ x : T.ordinaryComplex.X i,
      (∀ I, (x I).val r = 0) → ∀ J, (H.hom i j x J).val n = 0 := by sorry

/-- Paper: Complete Lemma A.3.4.15, p. 494. Changing a lift into the same presentation preserves pullback. -/
theorem pullback_eq_of_lifts (l l' : ParameterLift P₁ P₂ φ) :
    T.pullback U l = T.pullback U l' := by
  obtain ⟨β, hsurj, hβ⟩ := ParameterLift.exists_perm_lift l l'
  obtain ⟨H, -⟩ := U.permutation_homotopy β hsurj
  have hk : overHat.map (β.map ≫ U.k) = overHat.map U.k := overHat_map_eq_of_homotopy H
  have hmap : overHat.map (T.ell ≫ l.map ≫ β.map ≫ U.k) = overHat.map (T.ell ≫ l.map ≫ U.k) := by
    rw [← Category.assoc T.ell, Functor.map_comp, hk, ← Functor.map_comp, Category.assoc]
  rw [pullback, pullback, ParameterLift.map_eq_comp_perm l l' β hβ, Category.assoc, hmap]

/-- Paper: Complete Lemma A.3.4.16, p. 495. Both source and target presentations may be changed while
retaining their chart. The two lifts are chosen independently. -/
theorem pullback_eq (T' : FramedPresentation g) (U' : FramedPresentation g')
    (l : ParameterLift P₁ P₂ φ) (l' : ParameterLift T'.toPolynomialPresentation U'.toPolynomialPresentation φ) :
    T.pullback U l = T'.pullback U' l' := by sorry

/-- Paper: Complete Proposition A.3.4.19, p. 496. The composite lift represents the composite pullback. -/
theorem pullback_comp (l : ParameterLift P₁ P₂ φ) (m : ParameterLift P₂ P₃ ψ) :
    T.pullback V (l.comp m) = T.pullback U l ≫ U.pullback V m := by sorry

/-- Paper: Complete Proposition A.3.4.19, p. 496. Every lift of the identity between presentations
in the same chart induces the identity. -/
theorem pullback_id (T' : FramedPresentation g)
    (l : ParameterLift P₁ T'.toPolynomialPresentation (AlgHom.id S R)) :
    T.pullback T' l = 𝟙 _ := by
  rw [T.pullback_eq T' T T l (ParameterLift.refl P₁), pullback, ParameterLift.refl_map,
    Category.id_comp, ← j]
  exact @IsIso.hom_inv_id _ _ _ _ _ T.isIso_j

/-- Paper: Complete Proposition A.3.4.14, p. 493. On the line one can take two distinct variables
with the same nonconstant augmentation. The transposition is nontrivial on the ordinary
completion and induces the identity pullback. -/
theorem permutation_witness :
    let B := P[1]
    ∃ (T : FramedPresentation (Graph.identityChart 1)) (i j : Fin T.vars)
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S B)),
      i ≠ j ∧ l.vars i = j ∧ l.vars j = i ∧ Function.Surjective l.vars ∧
      T.data.ε (MvPolynomial.X i) = MvPolynomial.X 0 ∧ T.data.ε (MvPolynomial.X j) = MvPolynomial.X 0 ∧
      l.ordinaryMap ≠ AlgHom.id S _ ∧ l.map ≠ 𝟙 _ ∧ T.pullback T l = 𝟙 _ ∧
      ¬ Limits.IsZero (overHat.obj (Graph.identityChart 1).complex) := by sorry

end FramedPresentation
end Masullo.ADI
