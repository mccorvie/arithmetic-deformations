module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Bifunctor
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Proposition I.3.5.2.2, p. 101. Termwise principal completion on
complexes of regular modules. We lift cycles in an exact complex one digit
at a time, using exactness in the following degree to correct the lift. -/

noncomputable section
namespace Masullo.ADII.Scholze.AffineCompletion

open CategoryTheory HomologicalComplex CochainComplex
open scoped Pointwise

section Approximation

variable {B : Type} [CommRing B] {a : B}
  {M N P T : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module B P] [AddCommGroup T] [Module B T]

local notation "I" => Ideal.span (Set.singleton a)

private theorem represent (y : AdicCompletion I N) :
    ∃ (v : N) (b : AdicCompletion I N), y - AdicCompletion.of I N v = a • b := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I N 1 y)
  refine ⟨v, (FramedCompletion.eval_one_eq_zero _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hv.symm

private theorem reflect (z : P) (w : AdicCompletion I P)
    (hw : AdicCompletion.of I P z = a • w) : ∃ u : P, z = a • u := by
  have hz : z ∈ (I) ^ 1 • (⊤ : Submodule B P) := (Submodule.Quotient.mk_eq_zero _).mp
    ((FramedCompletion.eval_one_eq_zero _).mpr ⟨w, hw⟩)
  rw [pow_one] at hz
  change z ∈ Ideal.span {a} • (⊤ : Submodule B P) at hz
  rw [Submodule.ideal_span_singleton_smul] at hz
  obtain ⟨u, _, hu⟩ := hz
  exact ⟨u, hu.symm⟩

/-- Exactness at two consecutive terms suffices. After dividing the
differential of a representative by the parameter, it is still a cycle. -/
private theorem exact_completion (f : M →ₗ[B] N) (g : N →ₗ[B] P) (k : P →ₗ[B] T)
    (hf : Function.Exact f g) (hg : Function.Exact g k)
    (hp : IsSMulRegular P a) (ht : IsSMulRegular T a) :
    ∀ y, AdicCompletion.map I g y = 0 → ∃ x, AdicCompletion.map I f x = y := by
  let F := (AdicCompletion.map I f).restrictScalars B
  let G := (AdicCompletion.map I g).restrictScalars B
  have hc (X : Type) [AddCommGroup X] [Module B X] :
      TauCeti.IsDerivedComplete I (AdicCompletion I X) := by
    have : IsAdicComplete I (AdicCompletion I X) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
    exact TauCeti.IsDerivedComplete.of_isAdicComplete
  intro y hy
  apply (hc M).subset_range_of_subset_range_add_smul (hc N) (Ideal.mem_span_singleton_self a)
    F («S» := (LinearMap.ker G : Set (AdicCompletion I N))) _ hy
  intro z hz
  change G z = 0 at hz
  obtain ⟨v, b, hb⟩ := represent z
  have he : AdicCompletion.of I P (g v) = a • (-G b) := by
    rw [← AdicCompletion.map_of]
    change G (AdicCompletion.of I N v) = _
    rw [eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp hb).symm, map_sub, hz, zero_sub, map_smul, smul_neg]
  obtain ⟨u, hu⟩ := reflect _ _ he
  have hk : k u = 0 := ht.right_eq_zero_of_smul (by
    rw [← map_smul, ← hu]
    exact (hg _).mpr ⟨v, rfl⟩)
  obtain ⟨w, hw⟩ := (hg _).mp hk
  obtain ⟨x, hx⟩ := (hf (v - a • w)).mp (by rw [map_sub, map_smul, hw, hu, sub_self])
  let c := b + AdicCompletion.of I N w
  have hF : F (AdicCompletion.of I M x) = AdicCompletion.of I N (v - a • w) :=
    (AdicCompletion.map_of I f x).trans (congrArg _ hx)
  have hG : G c = 0 := by
    have he' : a • G (AdicCompletion.of I N w) = a • (-G b) := by
      rw [← he, hu, map_smul, ← hw, ← AdicCompletion.map_of]
      rfl
    dsimp only [c]
    rw [map_add, hp.adicCompletion he', add_neg_cancel]
  refine ⟨_, ⟨AdicCompletion.of I M x, rfl⟩, _, ⟨c, hG, rfl⟩, ?_⟩
  dsimp only [c]
  rw [hF, map_sub, map_smul, smul_add, ← hb]
  abel

end Approximation

section Complexes

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "upN" => ComplexShape.embeddingUpNat

private instance completionAdditive (p : Nat.Primes) : (modulePrimeCompletion p).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun
      (map_add (AdicCompletion.map (Ideal.span {(p.val : Sh)})) f.hom g.hom) x

private theorem acyclic_completed (p : Nat.Primes) (K : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hr : ∀ n, IsSMulRegular (K.X n) (p.val : Sh)) (hK : K.Acyclic) :
    (((modulePrimeCompletion p).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  have hex (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
      Function.Exact (K.d i j).hom (K.d j k).hom := by
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((K.exactAt_iff' i j k (by simp; omega) (by simp; omega)).mp (hK j))
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact exact_completion _ _ _ (hex (n-1) n (n+1) (by omega) rfl)
    (hex n (n+1) (n+2) rfl (by omega)) (hr _) (hr _)

private theorem regular_cone {K L : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (f : K ⟶ L) {a : Sh} (hK : ∀ n, IsSMulRegular (K.X n) a)
    (hL : ∀ n, IsSMulRegular (L.X n) a) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) a := by
  let e := (homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
  apply IsSMulRegular.of_injective e e.injective
  exact fun _ _ hxy => Prod.ext (hK _ (congrArg Prod.fst hxy)) (hL _ (congrArg Prod.snd hxy))

/-- Termwise p-adic completion over Ŝ preserves quasi-isomorphisms between
complexes of p-regular modules in arbitrary integer degrees. -/
public theorem quasiIso_int (p : Nat.Primes) {K L : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (f : K ⟶ L) (hK : ∀ n, IsSMulRegular (K.X n) (p.val : Sh))
    (hL : ∀ n, IsSMulRegular (L.X n) (p.val : Sh)) (hf : QuasiIso f) :
    QuasiIso (((modulePrimeCompletion p).mapHomologicalComplex (.up ℤ)).map f) := by
  rw [KFlatBifunctor.quasiIso_iff_acyclic_mappingCone] at hf ⊢
  have ha := acyclic_completed p _ (regular_cone f hK hL) hf
  exact fun n => (ha n).of_iso (mappingCone.mapHomologicalComplexIso f (modulePrimeCompletion p))

private theorem regular_extend (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    {a : Sh} (hK : ∀ n, IsSMulRegular (K.X n) a) (j : ℤ) :
    IsSMulRegular ((K.extend upN).X j) a := by
  by_cases hj : ∃ n, (upN).f n = j
  · obtain ⟨n, hn⟩ := hj
    let e := (K.extendXIso upN hn).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X upN j (fun i h => hj ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Termwise p-adic completion preserves a quasi-isomorphism of nonnegative
complexes of p-regular Ŝ-modules. Extending by zero before taking the cone
retains the kernel on degree-zero cohomology. -/
public theorem quasiIso (p : Nat.Primes) {K L : CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : K ⟶ L) (hK : ∀ n, IsSMulRegular (K.X n) (p.val : Sh))
    (hL : ∀ n, IsSMulRegular (L.X n) (p.val : Sh)) (hf : QuasiIso f) :
    QuasiIso (((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).map f) := by
  let G := modulePrimeCompletion p
  have he := quasiIso_int p (extendMap f upN) (regular_extend K hK) (regular_extend L hL)
    ((quasiIso_extendMap_iff _ _).mpr hf)
  apply (quasiIso_extendMap_iff _ upN).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G K upN).symm
      (mapHomologicalComplexExtendIso G L upN).symm
      (mapHomologicalComplexExtendIso_inv_naturality G K f upN).symm)).mp he

end Complexes

end Masullo.ADII.Scholze.AffineCompletion
