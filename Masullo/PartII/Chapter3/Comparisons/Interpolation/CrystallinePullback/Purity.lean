module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBound.Transfer
import Mathlib.RingTheory.Regular.LinearMap
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.SimpleModule.Basic

/-! Purity for the bounded-below acyclic cones on the closed fibre.
Local regular sequences produce acyclic coefficient modules which contain
each prime quotient. Induction on cochain degree then gives exactness for
arbitrary coefficients. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory MonoidalCategory CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison.LaurentChart IsLocalRing

universe u
variable {S : Type u} [CommRing S] (K : CochainComplex (ModuleCat.{u} S) ℤ)

private def coeff : ModuleCat.{u} S ⥤ CochainComplex (ModuleCat.{u} S) ℤ where
  obj M := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K
  map f := (NatTrans.mapHomologicalComplex ((curriedTensor _).map f) (.up ℤ)).app K
  map_id M := by
    rw [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [Functor.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

private instance coeff_zero : (coeff K).PreservesZeroMorphisms where
  map_zero M N := by
    ext i : 1
    exact (tensorRight (K.X i)).map_zero M N

private theorem coeff_shortExact (hK : ∀ i, Module.Flat S (K.X i))
    {T : ShortComplex (ModuleCat.{u} S)} (ht : T.ShortExact) :
    (T.map (coeff K)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have := hK i
  exact ht.map_of_exact (tensorRight (K.X i))

private theorem short {M N L : ModuleCat.{u} S}
    (f : M →ₗ[S] N) (g : N →ₗ[S] L) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hK : ∀ i, Module.Flat S (K.X i)) :
    ((ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext hfg.apply_apply_eq_zero))).map (coeff K)).ShortExact :=
  coeff_shortExact K hK (ModuleCat.shortComplex_shortExact _ hfg hf hg)

private theorem quotient_step {A : Type u} [CommRing A] [Algebra S A]
    (hK : ∀ i, Module.Flat S (K.X i)) (I : Ideal A)
    (hi : ((coeff K).obj (ModuleCat.of S (A ⧸ I))).Acyclic)
    (x : A) (hx : IsSMulRegular (A ⧸ I) x) :
    ((coeff K).obj (ModuleCat.of S (A ⧸ (I ⊔ Ideal.span {x})))).Acyclic := by
  let J := I ⊔ Ideal.span {x}
  let f := (x • LinearMap.id : (A ⧸ I) →ₗ[A] A ⧸ I).restrictScalars S
  let g := (Ideal.Quotient.factorₐ S (show I ≤ J from le_sup_left)).toLinearMap
  have hfg : Function.Exact f g := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hc
      refine ⟨Ideal.Quotient.mk _ d, ?_⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add]
      rfl
    · rintro ⟨z, hz⟩
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I (x * d) := hz.symm
      exact ⟨_, Ideal.Quotient.eq.mp h, _, Ideal.mem_span_singleton.mpr ⟨d, rfl⟩,
        sub_add_cancel _ _⟩
  have h := short K (M := ModuleCat.of S (A ⧸ I)) (N := ModuleCat.of S (A ⧸ I))
    (L := ModuleCat.of S (A ⧸ J)) f g hx (Ideal.Quotient.factor_surjective (show I ≤ J from le_sup_left)) hfg hK
  exact fun i => h.exactAt_X₃ i ((hi i).isZero_homology.epi _)
    (fun j _ => (hi j).isZero_homology.mono _)

private theorem local_test {A : Type u} [CommRing A] [IsLocalRing A] [Algebra S A]
    [Module.Flat S A] [IsNoetherianRing A] (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic) :
    ∃ (I : Ideal A) (f : (A ⧸ maximalIdeal A) →ₗ[A] (A ⧸ I)), Function.Injective f ∧
      ((coeff K).obj (ModuleCat.of S (A ⧸ I))).Acyclic := by
  let good := fun I : Ideal A => I ≠ ⊤ ∧ ((coeff K).obj (ModuleCat.of S (A ⧸ I))).Acyclic
  have hb : good ⊥ := by
    let e := (AlgEquiv.quotientBot S A).toLinearEquiv.symm.toModuleIso
    have H : ((coeff K).obj (ModuleCat.of S A)).Acyclic :=
      fun i => (ha i).map (tensorLeft (ModuleCat.of S A))
    exact ⟨bot_ne_top, fun i => (H i).of_iso ((coeff K).mapIso e)⟩
  obtain ⟨I, ⟨hI, hi⟩, hm⟩ := (wellFounded_gt (α := Ideal A)).has_min {I | good I} ⟨⊥, hb⟩
  have hn : ¬ Subsingleton ((A ⧸ maximalIdeal A) →ₗ[A] (A ⧸ I)) := by
    intro hs
    obtain ⟨x, hx, hr⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hs
    have hx' : x ∈ maximalIdeal A := by
      have h := Module.mem_annihilator.mp hx 1
      rw [Algebra.smul_def, mul_one] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    have hlt : I < I ⊔ Ideal.span {x} := by
      apply lt_of_le_of_ne le_sup_left
      intro he
      have hm' : x ∈ I := by rw [he]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have := Submodule.Quotient.nontrivial_iff.mpr hI
      apply one_ne_zero (α := A ⧸ I)
      apply hr
      dsimp only
      rw [smul_zero, Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm'
    exact hm _ ⟨ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
      (sup_le (le_maximalIdeal hI) ((Ideal.span_singleton_le_iff_mem _).mpr hx')),
      quotient_step K hK I hi x hr⟩ hlt
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨f, hf⟩ := exists_ne (α := (A ⧸ maximalIdeal A) →ₗ[A] (A ⧸ I)) 0
  have : IsSimpleModule A (A ⧸ maximalIdeal A) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal A))
  exact ⟨I, f, LinearMap.injective_of_ne_zero hf, hi⟩

private def annih {N : Type u} [AddCommGroup N] [Module S N] (x : N) : Ideal S :=
  (LinearMap.toSpanSingleton S N x).ker

private theorem finite_exact [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    (i : ℤ) (test : Ideal S → Prop) (mono : Monotone test)
    (h : ∀ P : PrimeSpectrum S, test P.asIdeal →
      ((coeff K).obj (ModuleCat.of S (S ⧸ P.asIdeal))).ExactAt i)
    (N : Type u) [AddCommGroup N] [Module S N] [hf : Module.Finite S N] :
    (∀ y : N, test (annih (S := S) y)) → ((coeff K).obj (ModuleCat.of S N)).ExactAt i := by
  induction hf using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S with
  | subsingleton N =>
    intro _
    have : Subsingleton (((coeff K).obj (ModuleCat.of S N)).sc i).X₂ :=
      ModuleCat.isZero_iff_subsingleton.mp ((tensorRight (K.X i)).map_isZero
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of S N)))
    rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
    exact fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  | quotient N p f =>
    intro ht
    apply ExactAt.of_iso _ ((coeff K).mapIso f.symm.toModuleIso)
    apply h p
    apply mono _ (ht (f.symm 1))
    intro s hs
    change s • f.symm 1 = 0 at hs
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have he := congrArg f hs
    rw [map_smul, f.apply_symm_apply, map_zero, Algebra.smul_def, mul_one] at he
    exact he
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    let T := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun x => hfg.apply_apply_eq_zero x))
    have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hfg hf hg
    intro hm
    apply (coeff_shortExact K hK ht).exactAt_X₂ i
    · apply h₁
      intro x
      apply mono _ (hm (f x))
      intro s hs
      change s • f x = 0 at hs
      change s • x = 0
      exact hf (by rw [map_smul, hs, map_zero])
    · apply h₃
      intro x
      obtain ⟨y, rfl⟩ := hg x
      apply mono _ (hm y)
      intro s hs
      change s • y = 0 at hs
      change s • g y = 0
      rw [← map_smul, hs, map_zero]

private theorem tensor_from_finite {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module S X] [Module S Y] [Module S Z]
    [Module.Flat S Z] (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z) (M : ModuleCat.{u} S)
    (h : ∀ N : Submodule S M, Module.Finite S N → Function.Exact (f.lTensor N) (g.lTensor N)) :
    ∀ y, g.lTensor M y = 0 → ∃ x, f.lTensor M x = y := by
  intro y hy
  obtain ⟨N, hn, hN⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {y} (Set.finite_singleton _)
  obtain ⟨z, rfl⟩ := hN (Set.mem_singleton y)
  have comm {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module S A] [Module S B]
      (u : A →ₗ[S] B) (a : TensorProduct S N A) :
      N.subtype.rTensor B (u.lTensor N a) = u.lTensor M (N.subtype.rTensor A a) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have hz : g.lTensor N z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.subtype_injective
    rw [comm, hy, map_zero]
  obtain ⟨x, rfl⟩ := (h N hn z).mp hz
  exact ⟨N.subtype.rTensor X x, (comm f x).symm⟩

private theorem tensor_exactAt_iff (M : ModuleCat.{u} S) (i : ℤ) :
    ((coeff K).obj M).ExactAt i ↔
    Function.Exact ((K.sc i).f.hom.lTensor M) ((K.sc i).g.hom.lTensor M) := by
  rw [exactAt_iff, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

/-- Degreewise version of the prime quotient test. -/
theorem exact_of_primes [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    (i : ℤ) (h : ∀ P : PrimeSpectrum S, (((tensorLeft (ModuleCat.of S (S ⧸ P.asIdeal))).mapHomologicalComplex
      (.up ℤ)).obj K).ExactAt i) (M : ModuleCat.{u} S) :
    (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K).ExactAt i := by
  have : Module.Flat S (K.sc i).X₃ := hK _
  rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
  exact tensor_from_finite (K.sc i).f.hom (K.sc i).g.hom M fun N hn =>
    (tensor_exactAt_iff K (ModuleCat.of S N) i).mp (finite_exact K hK i (fun _ => True)
      (fun _ _ _ _ => trivial) (fun P _ => h P) N (fun _ => trivial))

private theorem next_degree [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    (ha : K.Acyclic) (i : ℤ) (h : ∀ M, ((coeff K).obj M).ExactAt (i - 1)) (M) :
    ((coeff K).obj M).ExactAt i := by
  refine exact_of_primes K hK i (fun P => ?_) M
  let A := Localization.AtPrime P.asIdeal
  have hp : P.asIdeal = (maximalIdeal A).comap (algebraMap S A) :=
    Ideal.ext fun x => (IsLocalization.AtPrime.to_map_mem_maximal_iff A P.asIdeal x).symm
  let u := Ideal.quotientMapₐ (maximalIdeal A) (Algebra.ofId S A) hp.le
  have hu : Function.Injective u :=
    Ideal.quotientMap_injective' (f := algebraMap S A) (H := hp.le) hp.ge
  obtain ⟨I, f, hf, hi⟩ := local_test K (A := A) hK ha
  let j := (f.restrictScalars S).comp u.toLinearMap
  have ht := short K (M := ModuleCat.of S (S ⧸ P.asIdeal)) (N := ModuleCat.of S (A ⧸ I))
    (L := ModuleCat.of S ((A ⧸ I) ⧸ j.range)) j j.range.mkQ (hf.comp hu)
    j.range.mkQ_surjective (LinearMap.exact_map_mkQ_range j) hK
  refine ht.exactAt_X₁ i ((hi i).isZero_homology.mono _) ?_
  intro l hl
  change l + 1 = i at hl
  have he : l = i - 1 := by omega
  subst l
  exact (h (ModuleCat.of S ((A ⧸ I) ⧸ j.range))).isZero_homology.epi _

/-- Over a Noetherian ring an acyclic bounded-below complex of flat
modules stays acyclic after tensoring with any module. At each prime
choose an ideal maximal among proper ideals of the local ring whose
quotient preserves acyclicity. The quotient has nonzero socle. The
cohomology functor in the first possible nonexact degree is left exact
in the coefficient module, so it vanishes on every prime quotient. -/
theorem pure_acyclic [IsNoetherianRing S] (a : ℤ) (h : K.IsStrictlyGE a)
    (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic) (M : ModuleCat.{u} S) :
    (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  have h' (n : ℕ) : ∀ i : ℤ, i < a + n → ∀ N, ((coeff K).obj N).ExactAt i := by
    induction n with
    | zero =>
      intro i hi N
      exact ShortComplex.exact_of_isZero_X₂ _ ((tensorLeft N).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE K a i (by omega)))
    | succ n ih =>
      intro i hi
      exact next_degree K hK ha i (ih (i - 1) (by omega))
  exact fun i => h' (i + 1 - a).toNat i (by omega) M

/-- The prime quotient purity hypothesis in the closed-fibre comparison
holds over every Noetherian ring, without a global dimension bound. -/
theorem noetherian_purity (S : Type u) [CommRing S] [IsNoetherianRing S] :
    PrimeQuotientPurity S :=
  fun K a h hK ha _ => pure_acyclic K a h hK ha _

section Bounds

variable [IsNoetherianRing S]

private theorem torsion_exact (hK : ∀ i, Module.Flat S (K.X i)) (i : ℤ) (P : Ideal S)
    (h : ∀ Q : PrimeSpectrum S, P < Q.asIdeal →
      ((coeff K).obj (ModuleCat.of S (S ⧸ Q.asIdeal))).ExactAt i) (M : ModuleCat.{u} S)
    (hm : ∀ x : M, P < annih (S := S) x) : ((coeff K).obj M).ExactAt i := by
  have : Module.Flat S (K.sc i).X₃ := hK _
  rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
  apply tensor_from_finite (K.sc i).f.hom (K.sc i).g.hom M
  intro N hn
  apply (tensor_exactAt_iff K (ModuleCat.of S N) i).mp
  apply finite_exact K hK i (fun J => P < J) (fun _ _ h' ht => lt_of_lt_of_le ht h') h
  intro y
  exact lt_of_lt_of_le (hm y) (fun s hs => Subtype.ext hs)

/-- Uniform bound on the ordinary cohomology after change to any field. -/
@[expose] def FieldBound (n : ℤ) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra S L],
    CochainComplex.IsLE (((tensorLeft (ModuleCat.of S L)).mapHomologicalComplex (.up ℤ)).obj K) n

private theorem prime_step (hK : ∀ i, Module.Flat S (K.X i)) {n : ℤ} (hb : FieldBound K n)
    (i : ℤ) (hi : n < i) (P : Ideal S) [P.IsPrime]
    (h : ∀ Q : PrimeSpectrum S, P < Q.asIdeal →
      ((coeff K).obj (ModuleCat.of S (S ⧸ Q.asIdeal))).ExactAt (i - 1)) :
    ((coeff K).obj (ModuleCat.of S (S ⧸ P))).ExactAt i := by
  let A := S ⧸ P
  let L := FractionRing A
  let j := (IsScalarTower.toAlgHom S A L).toLinearMap
  let V := ModuleCat.of S (L ⧸ j.range)
  have ht := short K (M := ModuleCat.of S A) (N := ModuleCat.of S L) (L := V)
    j j.range.mkQ (IsFractionRing.injective A L) j.range.mkQ_surjective
    (LinearMap.exact_map_mkQ_range j) hK
  have hv : ((coeff K).obj V).ExactAt (i-1) := by
    apply torsion_exact K hK (i-1) P h
    intro y
    obtain ⟨z, rfl⟩ := j.range.mkQ_surjective y
    apply lt_of_le_of_ne
    · intro s hs
      change s • j.range.mkQ z = 0
      rw [← map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply S A L,
        show algebraMap S A s = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hs,
        map_zero, zero_mul, map_zero]
    intro he
    obtain ⟨⟨b, c⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨t, ht'⟩ := Ideal.Quotient.mk_surjective (I := P) c.val
    have ht : t ∈ P := by
      rw [he]
      change t • j.range.mkQ z = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨b, ?_⟩
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S A L,
        show algebraMap S A t = c.val from ht', mul_comm]
      exact hc.symm
    exact nonZeroDivisors.ne_zero c.property (ht'.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ht))
  have he : ((coeff K).obj (ModuleCat.of S L)).ExactAt i :=
    (CochainComplex.isLE_iff _ n).mp (hb L) i hi
  refine ht.exactAt_X₁ i (he.isZero_homology.mono _) ?_
  intro l hl
  change l+1 = i at hl
  have hel : l = i-1 := by omega
  subst l
  exact hv.isZero_homology.epi _

/-- Uniform bounds for scalar extension to fields give a prime quotient
bound locally. Each strict inclusion of primes costs one degree, so the
increase is at most the height of the maximal ideal. -/
theorem local_bound [IsLocalRing S] (hK : ∀ i, Module.Flat S (K.X i)) {n : ℤ}
    (hb : FieldBound K n) :
    PrimeQuotientBound K (n + (maximalIdeal S).height.toNat) := by
  let d := (maximalIdeal S).height.toNat
  have H (P : Ideal S) : P.IsPrime → ∀ i : ℤ, n + d < i + P.height.toNat →
      ((coeff K).obj (ModuleCat.of S (S ⧸ P))).ExactAt i := by
    induction P using (wellFounded_gt (α := Ideal S)).induction with
    | h P ih =>
      intro hp i hi
      have hle : P.height.toNat ≤ d := ENat.toNat_le_toNat
        (Ideal.height_mono (le_maximalIdeal hp.ne_top)) Ideal.height_ne_top_of_isPrime
      apply prime_step K hK hb i (by omega) P
      intro Q hQ
      have lt : P.height.toNat < Q.asIdeal.height.toNat :=
        by
          rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat Ideal.height_ne_top_of_isPrime,
            ENat.natCast_toNat Ideal.height_ne_top_of_isPrime]
          exact Ideal.height_strict_mono_of_isPrime hQ
      exact ih Q.asIdeal hQ Q.isPrime (i-1) (by omega)
  intro P
  rw [CochainComplex.isLE_iff]
  intro i hi
  exact H P.asIdeal P.isPrime i (lt_of_lt_of_le hi (le_add_of_nonneg_right (by positivity)))

end Bounds
end Masullo.ADIV.Interpolation.CrystallinePullback
