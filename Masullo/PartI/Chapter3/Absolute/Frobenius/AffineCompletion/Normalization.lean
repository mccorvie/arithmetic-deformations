module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Terms
import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Regular
import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import StacksFrontier.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Proposition I.3.5.2.2, p. 101. Compare p-adic completion of
normalized cochains with normalization of the (p,h)-completed algebras.
The comparison is natural on cochains. For finite presentations it is
already an isomorphism before passing to the derived category. -/

noncomputable section
namespace Masullo.ADII.Scholze.AffineCompletion

open CategoryTheory Limits Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t" => algebraMap S Sh h
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "unitP(" p ")" =>
  NatTrans.mapHomologicalComplex (modulePrimeCompletionUnit p) (ComplexShape.up ℕ)
local notation "joint(" a ")" => Ideal.span (Set.singleton a) ⊔ Ideal.span (Set.singleton (t))

section Completeness

private theorem normalized_complete (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) {J : Ideal Sh} (hj : J.FG)
    (hc : ∀ n : ℕ, IsAdicComplete J (D.obj ⦋n⦌)) (n : ℕ) :
    IsAdicComplete J ((normalize D).X n) := by
  have hd (m : ℕ) : TauCeti.IsDerivedComplete J (D.obj ⦋m⦌) := by
    have := hc m
    exact TauCeti.IsDerivedComplete.of_isAdicComplete
  change IsAdicComplete J (normalizedTerm D n)
  apply (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hj).mpr
  refine ⟨?_, by have := hc n; infer_instance⟩
  cases n with
  | zero => exact (hd 0).of_linearEquiv Submodule.topEquiv.symm
  | succ n =>
    rw [normalizedTerm, ← LinearMap.ker_pi]
    exact (hd _).ker (TauCeti.IsDerivedComplete.pi fun _ => hd n) _

private theorem joint_complete (p : Nat.Primes) (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (n : ℕ) :
    IsAdicComplete (joint((p.val : Sh))) ((normalize (D ⋙ primeCompletionFunctor p)).X n) := by
  apply normalized_complete _ ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  intro m
  let B := D.obj ⦋m⦌
  let J := primeIdeal p B
  change IsAdicComplete _ (AdicCompletion J B)
  have he : (joint((p.val : Sh))).map (algebraMap Sh B) = J := by
    change (Ideal.span {(p.val : Sh)} ⊔ Ideal.span {t}).map _ = _
    rw [← Ideal.span_insert, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast]
    rfl
  apply (IsAdicComplete.map_algebraMap_iff («S» := (B : Type)) (joint((p.val : Sh)))
    (AdicCompletion J B)).mp
  rw [he]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span (Set.toFinite _))

private theorem prime_complete (p : Nat.Primes) (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (n : ℕ) :
    IsAdicComplete (Ideal.span {(p.val : Sh)}) ((normalize (D ⋙ primeCompletionFunctor p)).X n) :=
  isAdicComplete_of_le_of_fg_of_isAdicComplete le_sup_left
    (joint_complete p D n) (Submodule.fg_span_singleton _)

private theorem unit_iso (p : Nat.Primes) (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsIso ((unitP(p)).app (normalize (D ⋙ primeCompletionFunctor p))) := by
  let u := (unitP(p)).app (normalize (D ⋙ primeCompletionFunctor p))
  have (n : ℕ) : IsIso (u.f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (AdicCompletion.of_bijective_iff.mpr
      (prime_complete p D n))
  exact HomologicalComplex.Hom.isIso_of_components u

end Completeness

section Comparison

variable (p : Nat.Primes)

/-- Paper: Proposition I.3.5.2.2, p. 101. The cochain comparison from termwise
p-completion to normalization after coefficientwise (p,h)-completion. -/
public def normalizationComparison (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    (P(p)).obj (normalize D) ⟶ normalize (D ⋙ primeCompletionFunctor p) :=
  have := unit_iso p D
  (P(p)).map (jointUnit p D) ≫ inv ((unitP(p)).app (normalize (D ⋙ primeCompletionFunctor p)))

/-- The comparison extends the specified completion map of coefficients. -/
public theorem normalizationComparison_unit (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    (unitP(p)).app (normalize D) ≫ normalizationComparison p D = jointUnit p D := by
  have := unit_iso p D
  rw [normalizationComparison, ← Category.assoc, ← NatTrans.naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  rfl

private theorem jointUnit_natural {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E) :
    normalizeMap f ≫ jointUnit p E =
      jointUnit p D ≫ normalizeMap (Functor.whiskerRight f (primeCompletionFunctor p)) := by
  rw [jointUnit, jointUnit, ← normalizeMap_comp, ← normalizeMap_comp]
  apply congrArg normalizeMap
  ext1 a
  exact (completionUnit p).naturality (f.app a)

/-- Commutativity holds for cochain maps, in particular for every `liftMap`. -/
public theorem normalizationComparison_natural {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E) :
    (P(p)).map (normalizeMap f) ≫ normalizationComparison p E =
      normalizationComparison p D ≫ normalizeMap (Functor.whiskerRight f (primeCompletionFunctor p)) := by
  have := unit_iso p D
  have := unit_iso p E
  rw [normalizationComparison, normalizationComparison, ← Category.assoc, ← Functor.map_comp,
    jointUnit_natural, Functor.map_comp, Category.assoc, Category.assoc]
  apply congrArg ((P(p)).map (jointUnit p D) ≫ ·)
  apply (cancel_epi ((unitP(p)).app (normalize (D ⋙ primeCompletionFunctor p)))).mp
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← NatTrans.naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  rfl

end Comparison


section Joint

variable {M X Y : ModuleCat.{0} Sh} {a : Sh}

private theorem vanish {Z : Type} [AddCommGroup Z] [Module Sh Z]
    (hc : TauCeti.IsDerivedComplete (joint(a)) Z)
    (hz : ∀ z : Z, ∃ b c : Z, z = (t) • b + a • c) : Subsingleton Z := by
  apply hc.subsingleton_of_smul_top_eq_top
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  apply top_unique
  intro z _
  obtain ⟨b, c, rfl⟩ := hz z
  exact add_mem
    (Submodule.smul_mem_smul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) Submodule.mem_top)

private theorem onto (f : X ⟶ Y) (s : M ⟶ X) (u : M ⟶ Y)
    (hu : PrimeAction.PairComparison t a u) (he : s ≫ f = u)
    (hx : TauCeti.IsDerivedComplete (joint(a)) X)
    (hy : TauCeti.IsDerivedComplete (joint(a)) Y) : Function.Surjective f := by
  let π := f.hom.range.mkQ
  have : Subsingleton (Y ⧸ f.hom.range) := by
    apply vanish (hx.quotient_range hy f.hom)
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨m, b, c, hm⟩ := hu.lift y
    have hz : π (u m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨s m, ConcreteCategory.congr_hom he m⟩
    have hh := congrArg π hm
    rw [map_sub, hz, sub_zero, map_add, map_smul, map_smul] at hh
    exact ⟨π b, π c, hh⟩
  intro y
  exact (Submodule.Quotient.mk_eq_zero f.hom.range).mp (Subsingleton.elim (π y) 0)


private theorem kernel_decomposition (f : X ⟶ Y) (s : M ⟶ X) (u : M ⟶ Y)
    (hs : PrimeAction.PairComparison t a s) (hu : PrimeAction.PairComparison t a u)
    (he : s ≫ f = u) (x : f.hom.ker) :
    ∃ b c : X, (x : X) = (t) • b + a • c := by
  obtain ⟨m, b, c, hm⟩ := hs.lift x.val
  have hf : f (s m) = u m := ConcreteCategory.congr_hom he m
  have hz : f x.val = 0 := x.property
  have hh := congrArg f hm
  rw [map_sub, hz, hf, zero_sub, map_add, map_smul, map_smul] at hh
  have hh' : u m = (t) • (-f b) + a • (-f c) := by
    rw [smul_neg, smul_neg, ← neg_add, ← hh, neg_neg]
  obtain ⟨v, w, hv⟩ := hu.reflect _ _ _ hh'
  refine ⟨b + s v, c + s w, ?_⟩
  rw [sub_eq_iff_eq_add.mp hm, hv, map_add, map_smul, map_smul, smul_add, smul_add]
  abel

/-- A comparison between two jointly complete modules that receive the
same residues is invertible. For injectivity the relation in the target
is a Koszul relation, so both coefficients can be moved into the kernel. -/
private theorem iso_between_completions (f : X ⟶ Y) (s : M ⟶ X) (u : M ⟶ Y)
    (hs : PrimeAction.PairComparison t a s) (hu : PrimeAction.PairComparison t a u)
    (he : s ≫ f = u) (hx : IsAdicComplete (joint(a)) X) (hy : IsAdicComplete (joint(a)) Y) :
    IsIso f := by
  have dx : TauCeti.IsDerivedComplete (joint(a)) X := TauCeti.IsDerivedComplete.of_isAdicComplete
  have dy : TauCeti.IsDerivedComplete (joint(a)) Y := TauCeti.IsDerivedComplete.of_isAdicComplete
  have sur := onto f s u hu he dx dy
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, sur⟩
  suffices Subsingleton f.hom.ker by
    apply LinearMap.ker_eq_bot.mp
    exact (Submodule.eq_bot_iff _).mpr fun y hy =>
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : f.hom.ker) 0)
  apply vanish (dx.ker dy f.hom)
  intro x
  obtain ⟨b, c, hbc⟩ := kernel_decomposition f s u hs hu he x
  have hz : f x.val = 0 := x.property
  rw [hbc, map_add, map_smul, map_smul] at hz
  have hr : a • f c = (t) • (-f b) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right hz
  obtain ⟨z, hz'⟩ := hu.target.cancel _ _ hr
  obtain ⟨w, hw⟩ := sur z
  have hc : c - (t) • w ∈ f.hom.ker := by
    change f (c - (t) • w) = 0
    rw [map_sub, map_smul, hw, hz', sub_self]
  have hb : b + a • w ∈ f.hom.ker := by
    change f (b + a • w) = 0
    apply hu.target.regular.right_eq_zero_of_smul
    rw [map_add, map_smul, hw, smul_add, smul_comm (t) a, ← hz']
    exact hz
  refine ⟨⟨_, hb⟩, ⟨_, hc⟩, Subtype.ext ?_⟩
  change (x : X) = (t) • (b + a • w) + a • (c - (t) • w)
  rw [hbc, smul_add, smul_sub, smul_comm (t) a]
  abel

end Joint

section Finite

variable (p : Nat.Primes) {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation e R)

private theorem finite_regular (n : ℕ) :
    IsSMulRegular ((normalize (finiteCech U)).X n) (p.val : Sh) :=
  IsSMulRegular.of_injective (normalizedTerm (finiteCech U) n).subtype Subtype.val_injective
    (coefficient_regular p (U.blocks n))

private theorem finite_complete (n : ℕ) :
    IsAdicComplete (Ideal.span {t}) ((normalize (finiteCech U)).X n) :=
  normalized_complete (finiteCech U) (Submodule.fg_span_singleton _)
    (fun i => coefficient_complete (U.blocks i)) n

/-- Paper: Proposition I.3.5.2.2, p. 101. For a finite presentation, p-adic
completion of the normalized terms is canonically isomorphic to normalization
of the (p,h)-completed coefficient diagram. -/
public theorem normalizationComparison_finite_isIso :
    IsIso (normalizationComparison p (finiteCech U)) := by
  let D := finiteCech U
  let C := normalize D
  have hi (n : ℕ) : IsIso ((normalizationComparison p D).f n) := by
    refine iso_between_completions _ (((unitP(p)).app C).f n) ((jointUnit p D).f n)
      (FramedCompletion.unit_comparison (finite_pair p U n) (finite_regular p U n)) (finite_comparison p U n)
      ?_ (FramedCompletion.complete_sup (finite_pair p U n) (finite_complete U n)) (joint_complete p D n)
    exact HomologicalComplex.congr_hom (normalizationComparison_unit p D) n
  exact HomologicalComplex.Hom.isIso_of_components (normalizationComparison p D)

end Finite

section Common

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- The localization used by the affine comparison detects quasi-isomorphisms. -/
public theorem isIso_map_iff {C D : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : C ⟶ D) :
    IsIso ((Qh).map f) ↔ QuasiIso f :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat)

private theorem isIso_lift {D : Type*} [Category* D] (complete : D → Prop)
    {C C' X Y : D} (f : C ⟶ C') (u : C ⟶ X) (v : C' ⟶ Y) (g : X ⟶ Y)
    (hf : IsIso f) (he : u ≫ g = f ≫ v)
    (hu : complete X ∧ ∀ K : D, complete K →
      Function.Bijective (fun m : X ⟶ K => u ≫ m))
    (hv : complete Y ∧ ∀ K : D, complete K →
      Function.Bijective (fun m : Y ⟶ K => v ≫ m)) : IsIso g := by
  obtain ⟨e, he', -⟩ := FramedCompletion.existsUnique_iso complete (asIso f) u v hu hv
  have hg : g = e.hom := (hu.2 Y hv.1).1 (he.trans he'.symm)
  rw [hg]
  infer_instance

/-- Extending a map into the common complex commutes with its two units. -/
public theorem comparison_unit (p : Nat.Primes) (A : SmoothZ)
    {C : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : C ⟶ cochains.obj A) :
    (unitP(p)).app C ≫ (P(p)).map f ≫ normalizationComparison p (common A) =
      f ≫ normalizeMap (toCompletedCommon p A) := by
  have he : (unitP(p)).app C ≫ (P(p)).map f = f ≫ (unitP(p)).app (cochains.obj A) :=
    ((unitP(p)).naturality f).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ normalizationComparison p (common A)) he).trans
    ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (normalizationComparison_unit p (common A)))))

private theorem comparison_of_finite (p : Nat.Primes) (A : SmoothZ)
    {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (f : normalize (finiteCech U) ⟶ cochains.obj A) (hf : QuasiIso f) :
    QuasiIso ((P(p)).map f ≫ normalizationComparison p (common A)) := by
  let C := normalize (finiteCech U)
  let I := Ideal.span {(p.val : Sh)}
  have hu := FramedCompletion.completion_unit p C (finite_complete U)
    (fun n => ⟨finite_regular p U n, finite_pair p U n⟩)
  have hc : IsDerivedComplete I ((Qh).obj ((P(p)).obj C)) :=
    fun r hr => hu.1 r (Ideal.mem_sup_left hr)
  apply (isIso_map_iff _).mp
  refine isIso_lift (IsDerivedComplete I) ((Qh).map f) ((Qh).map ((unitP(p)).app C))
    ((Qh).map (normalizeMap (toCompletedCommon p A))) _
    ((isIso_map_iff _).mpr hf) ?_ ⟨hc, hu.2⟩ (completedCommon_derivedCompletion p A)
  exact ((Qh).map_comp _ _).symm.trans
    ((congrArg (Qh).map (comparison_unit p A f)).trans ((Qh).map_comp _ _))

/-- Paper: Proposition I.3.5.2.2, p. 101. On the common diagram the comparison
is a quasi-isomorphism. Use a finite generating stage for the universal
property, without imposing termwise h-completeness on a filtered colimit. -/
public theorem quasiIso_normalizationComparison_common (p : Nat.Primes) (A : SmoothZ) :
    QuasiIso (normalizationComparison p (common A)) := by
  obtain ⟨i⟩ := (generatingSets_filtered A).nonempty
  let f : normalize (finiteCech (stage A i)) ⟶ cochains.obj A :=
    normalizeMap (colimit.ι (stages A) i)
  have hf : QuasiIso ((P(p)).map f) :=
    quasiIso p f (finite_regular p (stage A i)) (cochains_regular p A) (quasiIso_stage A i)
  exact (quasiIso_iff_comp_left ((P(p)).map f) _).mp
    (comparison_of_finite p A (stage A i) f (quasiIso_stage A i))

end Common

end Masullo.ADII.Scholze.AffineCompletion
