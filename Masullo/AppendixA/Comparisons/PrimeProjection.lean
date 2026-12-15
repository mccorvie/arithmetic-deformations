module

public import Masullo.AppendixA.Comparisons.CompletedBases
public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.AppendixA.Comparisons.PrimeProjection_Imports

/-! Complete, Appendix A.

ADI v1, §6.1, pp. 81–82 (TeX lines 5661–5691): the two local complexes of Definition 6.1.3
(`def:i46-frobenius-basechange`) and Lemma 6.1.4 (`lem:i46-prime-projection`). Conventions are in the
header of `Sec6a`.

* Deviation (formal schemes, `q`-crystalline and prismatic sites). Mathlib has neither formal schemes
  nor the `q`-crystalline or prismatic sites of [BS]. The complexes `(i_p)_* qΩ_{𝔛_p/D_p}` and
  `(i_p)_* Δ_{𝔛_p^{(1)}/D_p}` on `(X₀)_ét` are therefore characterized by their affine values, which
  are explicit and independent of the comparison to be proved:
  - `QSite`: a K-injective complex of sheaves of `D_p`-modules, supported on the closed fibre at `p`,
    whose sections over the special fibre of every étale chart with étale coordinates are computed by
    the coefficient row of the repeated graph (`row`, the alternating complex of the completed
    envelopes `envelopeComplete` of the strings `(R, R, …, R)` along the insertions of copies). This
    is the Čech–Alexander row of the proof of Lemma 6.1.6 ([BS, Remark 16.16]).
  - `DeltaSite`: a K-injective complex, supported on the closed fibre, whose sections over every
    affine étale `V = Spec B → X₀` are the alternating complex of a marked Čech–Alexander diagram
    (`RelativeCech`, ADIV §5.3) over the prism `(D_p, (d_p))` with Frobenius `φ`, for the Frobenius
    base change `D_p/(d_p) ⊗_{D_p/(h), φ̄} (D_p/(h) ⊗_ℤ B)` of (6.1.3).
  Neither interface mentions the other or `𝒦_X`; every comparison of Theorem 6.1.7 is a conclusion.
  The affine algebras are not `p`-adically completed: the passage to the `p`-completion is part of
  the marked calculation (the Čech–Alexander complex of a `p`-completely smooth algebra is computed
  from any dense subalgebra of finite type).
* `QCrysComplex` is the chart-pinned form of a `QSite` complex: its sections on charts are identified
  with the completed `q`-de Rham complexes of §3, naturally for maps of charts. Its existence for the
  selected `q`-crystalline complex is a consequence of Lemmas 6.1.5–6.1.6 (`qSite_chart`, `Sec6c`). -/

public section
noncomputable section
namespace Masullo.ADI.Comparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI Masullo.ADI.AffineDiagram Masullo.ADI.Globalization Masullo.ADI.Primewise
open Masullo.ADIV.PrimeComparison
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S

variable (p : Nat.Primes)

/-! ### Definition 6.1.3: the `q`-crystalline complex -/

section QCrystalline

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("For each graph take the tensor powers of its ambient algebra over
`D_p`, retaining a separate set of polynomial variables for each copy"). The string `(R, R, …, R)`
of `n + 1` copies of `R` joined by identities. -/
@[expose] def copies (R : AffObj) (n : ℕ) : Str := ⟨n, (Functor.const _).obj R⟩

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("use the injections of ordered sets that insert factors"). The face
inclusion `(R)^{n+1} ↪ (R)^{n+2}` omitting position `i`. -/
@[expose] def insertCopy (R : AffObj) (n : ℕ) (i : Fin (n + 2)) : copies R n ⟶ copies R (n + 1) :=
  (⟨Fin.succAboveOrderEmb i, rfl⟩ : Face _ _)

/-- Paper: Complete Lemma A.6.1.6, p. 564 ("Their alternating sum is the horizontal differential ... The row
computes `q`-crystalline cohomology by [BS, Remark 16.16], using the ordinary alternating complex of
its coefficient diagram"). An `ℕ`-indexed complex `L` of `D_p`-modules is the coefficient row of the
repeated graph of `R`: its `n`-th term is (as an `S`-module) the completed primewise envelope
`E_p(P_{(R)^{n+1}}, I_{(R)^{n+1}})` of §4.1 (`envelopeComplete`), and its differential is the
alternating sum of the envelope maps along the insertions of copies. -/
@[expose] def row (Ch : Choices) (R : AffObj) (hr : SpecialNonempty R)
    (L : CochainComplex (ModuleCat.{0} Dp[p]) ℕ) : Prop :=
  let U := ModuleCat.restrictScalars (algebraMap S Dp[p])
  ∃ e : ∀ n, U.obj (L.X n) ≅ ModuleCat.of S
      (envelopeComplete p (idealAt Ch p (copies R n) hr)),
    ∀ n (x : U.obj (L.X n)),
      (e (n + 1)).hom ((U.map (L.d n (n + 1))) x) =
        ∑ i : Fin (n + 2), (-1) ^ i.val *
          envelopeCompleteMap p _ (faceVars Ch (insertCopy R n i) hr).toEmbedding _
            (idealAt_face Ch p (insertCopy R n i) hr) ((e n).hom x)

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.6.1.3, p. 563, with the proofs of Lemma 6.1.5 and Lemma 6.1.6, pp. 81–82. The
affine values of `qΩ_{𝔛_p/D_p}`: for all choices `Ch` and every étale chart `c` with étale
coordinates and nonempty special fibre, the sections of `I` over the special fibre of `c` are
computed by a coefficient row of the repeated graph of the chart algebra (`row`). -/
@[expose] def qCondition (I : CochainComplex
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ) : Prop :=
  ∀ (Ch : Choices) (c : Basis f) (hr : SpecialNonempty ((basisAff f).obj (op c))),
    ∃ L, row p Ch _ hr L ∧ Nonempty (DerivedCategory.Q.obj
      ((secFunctor Dp[p] I).obj (op c.fibreObj)) ≅
      DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat))

variable (f)

/-- Paper: Complete Definition A.6.1.3, p. 563 ("the complex on the small étale site computed by the structure
sheaf of the `q`-crystalline site of [BS, §16.2] for the pair `(D_p, (h))`"), with Theorem 6.1.7(i),
p. 82 ("The functor `(i_p)_*` regards the two complexes on the small étale site of the closed fiber
at `p` as complexes on `(X₀)_ét`"). The complex `(i_p)_* qΩ_{𝔛_p/D_p}`: a K-injective complex of
sheaves of `D_p`-modules on `(X₀)_ét`, whose derived sections vanish on étale `V → X₀` with empty
closed fibre at `p`, and whose chart values are the coefficient rows of the repeated graphs
(`qCondition`).
Deviation: the `q`-crystalline site is not formalized; the complex is characterized by its affine
values (see the file header). -/
structure QSite where
  /-- The K-injective complex representing `(i_p)_* qΩ_{𝔛_p/D_p}`. -/
  I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ
  /-- `I` is K-injective, so its sections compute derived sections. -/
  ki : I.IsKInjective
  /-- Support on the closed fibre at `p`. -/
  supp : ∀ V : (EtaleSite.thickening f 0).Etale, IsEmpty (closedFibre p V.left) →
    IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] I).obj (op V)))
  /-- The chart values: coefficient rows of the repeated graphs. -/
  coeff : qCondition p (f := f) I

/-- Paper: Complete Definition A.6.1.3, p. 563, with the proof of Theorem 6.1.7(iii), p. 83 ("These
identifications respect the affine pullbacks and the changes of étale coordinates"). The chart-pinned
form of a `q`-crystalline complex: a K-injective complex `I` on `(X₀)_ét`, supported on the closed
fibre at `p`, with identifications `RΓ(U₀, I) ≃ (q-Ω^•_{R,g})^{∧,L}_p` (after restriction of scalars
to `Ŝ`) on the special fibre of every étale chart `U = Spec R → X` with étale coordinates `g`,
natural (in `D(Ŝ)`) for all maps of charts over `X`, the map of `q`-de Rham complexes being the
completed affine pullback `AffineChart.map` of §3, which also covers changes of étale coordinates.
This is not an independent input: for the selected `q`-crystalline complex it is derived from
Lemmas 6.1.5–6.1.6 (`qSite_chart`, `Sec6c`). -/
structure QCrysComplex where
  /-- The K-injective complex representing `(i_p)_* qΩ_{𝔛_p/D_p}`. -/
  I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ
  /-- `I` is K-injective, so its sections compute derived sections. -/
  kInjective : I.IsKInjective
  /-- Support on the closed fibre at `p`. -/
  support : ∀ V : (EtaleSite.thickening f 0).Etale, IsEmpty (closedFibre p V.left) →
    IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] I).obj (op V)))
  /-- The chart values. -/
  chartIso : ∀ c : EtaleChartOver f,
    DerivedCategory.Q.obj ((resDp p).obj ((secFunctor Dp[p] I).obj (op c.fibreObj))) ≅
      (pCompletionD p).obj c.toAffineChart.object
  /-- Naturality of the chart values for all maps of charts over `X` (affine pullbacks and
  changes of étale coordinates). -/
  chart_map : ∀ (c c' : EtaleChartOver f) (φ : c.R →ₐ[S] c'.R),
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = c'.map →
    ∀ u : c'.fibreObj ⟶ c.fibreObj, u.left = Spec.map (CommRingCat.ofHom (fibreHom φ)) →
      DerivedCategory.Q.map ((resDp p).map ((secFunctor Dp[p] I).map u.op)) ≫ (chartIso c').hom =
        (chartIso c).hom ≫
          (pCompletionD p).map (AffineChart.map (X := c.toAffineChart) (Y := c'.toAffineChart) φ)

end QCrystalline

/-! ### Definition 6.1.3: the prismatic complex of the Frobenius base change -/

section Prismatic

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.6.1.3, p. 563, display (A.6.1.3) ("The symbol `Δ` denotes the complex computed on
the prismatic site for the base prism `(D_p, (d_p))`. Its argument is the formal scheme
`𝔛_p^{(1)} = 𝔛_p ×̂_{Spf(D_p/(h)), φ̄} Spf(D_p/(d_p))`"). The affine values of
`Δ_{𝔛_p^{(1)}/D_p}`: there is a `δ`-structure on `D_p` whose Frobenius is `φ` (`frobDp`), such that
for every affine étale `V = Spec B → X₀` the sections of `J` over `V` are computed by the alternating
complex of a marked Čech–Alexander diagram (`RelativeCech`) over the prism `(D_p, (d_p))` for the
`D_p/(d_p)`-algebra `D_p/(d_p) ⊗_{D_p/(h), φ̄} (D_p/(h) ⊗_ℤ B)`, the base change along `φ̄` of the
affine piece of `𝔛_p`.
Deviation: the algebra is not `p`-adically completed (see the file header). -/
@[expose] def prismCondition (J : CochainComplex
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ) : Prop :=
  let H := Ideal.span {algebraMap S Dp[p] h}
  let I := Ideal.span {algebraMap S Dp[p] (qInt p.val)}
  let B := Dp[p] ⧸ H
  let C := Dp[p] ⧸ I
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI : Algebra B C := (frobBar p).toAlgebra
  ∃ δ : TauCeti.DeltaRing p.val Dp[p],
    (∀ x, frobDp p x = x ^ p.val + p.val * δ.delta x) ∧
    ∀ V : (EtaleSite.thickening f 0).AffineEtale,
      letI := δ
      let R := CommAlgCat.of C (C ⊗[B] (B ⊗[ℤ] V.left.unop))
      ∃ T : RelativeCech (T := Dp[p]) (H := I) p R,
        Nonempty (DerivedCategory.Q.obj ((secFunctor Dp[p] J).obj
          (op ((Scheme.AffineEtale.Spec _).obj V))) ≅ affineComplex T.rings)

variable (f)

/-- Paper: Complete Definition A.6.1.3, p. 563, with Theorem 6.1.7(i), p. 82. The complex
`(i_p)_* Δ_{𝔛_p^{(1)}/D_p}`: a K-injective complex of sheaves of `D_p`-modules on `(X₀)_ét`, supported
on the closed fibre at `p`, whose affine values are the prismatic Čech–Alexander complexes of the
Frobenius base change (`prismCondition`).
Deviation: the prismatic site is not formalized; the complex is characterized by its affine values
(see the file header). Its comparison with `QSite` is the conclusion `qcomp_prime` (`Sec6`). -/
structure DeltaSite where
  /-- The K-injective complex representing `(i_p)_* Δ_{𝔛_p^{(1)}/D_p}`. -/
  J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Dp[p])) ℤ
  /-- `J` is K-injective. -/
  ki : J.IsKInjective
  /-- Support on the closed fibre at `p`. -/
  supp : ∀ V : (EtaleSite.thickening f 0).Etale, IsEmpty (closedFibre p V.left) →
    IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] J).obj (op V)))
  /-- The affine values: prismatic Čech–Alexander complexes of the Frobenius base change. -/
  coeff : prismCondition p (f := f) J

end Prismatic

/-! ### Private helpers: divisibility by `p` and derived reduction -/

section Sec6bCone

universe u
variable {R : Type u} [CommRing R]

private theorem sec6b_quasiIso_of_surjective {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : C ⟶ D) (hs : ∀ i, Function.Surjective (p.f i).hom)
    (hk : ∀ (i : ℤ) (x : C.X (i + 1)), (p.f (i + 1)).hom x = 0 →
      (C.d (i + 1) (i + 1 + 1)).hom x = 0 →
      ∃ y : C.X i, (p.f i).hom y = 0 ∧ (C.d i (i + 1)).hom y = x) :
    QuasiIso p := by
  have hepi : Epi p := HomologicalComplex.epi_of_epi_f p
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (hs i))
  let T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : T.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := (inferInstance : Mono (kernel.ι p))
      epi_g := hepi }
  have hdeg : ∀ j (x : C.X j), (p.f j).hom x = 0 →
      ∃ n : (kernel p).X j, ((kernel.ι p).f j).hom n = x := by
    intro j x hx
    have hj := (HomologicalComplex.exact_iff_degreewise_exact T).mp hS.exact j
    rw [ShortComplex.moduleCat_exact_iff] at hj
    exact hj x hx
  have hinj : ∀ j, Function.Injective ((kernel.ι p).f j).hom := fun j => by
    have h1 : Mono ((HomologicalComplex.eval _ _ j).map (kernel.ι p)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h1
  have hzero : ∀ j (n : (kernel p).X j), (p.f j).hom (((kernel.ι p).f j).hom n) = 0 :=
    fun j n => by
      have h0 : (kernel.ι p).f j ≫ p.f j = 0 := by
        rw [← HomologicalComplex.comp_f, kernel.condition]
        rfl
      exact congrArg (fun f => f.hom n) h0
  have hacyc : ∀ j, (kernel p).ExactAt j := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro n hn
    have hn' : ((kernel p).d (i + 1) (i + 1 + 1)).hom n = 0 := hn
    obtain ⟨y, hy0, hy⟩ := hk i (((kernel.ι p).f (i + 1)).hom n) (hzero _ n) (by
      rw [← ModuleCat.comp_apply, (kernel.ι p).comm, ModuleCat.comp_apply, hn', map_zero])
    obtain ⟨m, rfl⟩ := hdeg i y hy0
    refine ⟨m, hinj (i + 1) ?_⟩
    have h3 : ((kernel.ι p).f (i + 1)).hom (((kernel p).d i (i + 1)).hom m) =
        (C.d i (i + 1)).hom (((kernel.ι p).f i).hom m) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (kernel.ι p).comm]
    exact h3.trans hy
  have hz : ∀ j, IsZero ((kernel p).homology j) := fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hacyc j)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have hepi' : Epi (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₃ i (i + 1) (by simp)).epi_f ((hz (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

open CochainComplex in
private theorem sec6b_cone_quasiIso {K L : CochainComplex (ModuleCat.{u} R) ℤ} (r : R) (f : K ⟶ L)
    (hf : ∀ i, ∃ (s : L.X i ⟶ K.X i) (t : K.X i ⟶ K.X i),
      s ≫ f.f i = 𝟙 _ ∧ t ≫ f.f i = 0 ∧ r • t = 𝟙 _ - f.f i ≫ s)
    (comm : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L)) :
    QuasiIso (mappingCone.map (r • 𝟙 K) (r • 𝟙 L) f f comm) := by
  choose s t hsf htf hrt using hf
  have hsf' : ∀ i (x : L.X i), f.f i (s i x) = x := fun i x ↦
    congrArg (fun g : L.X i ⟶ L.X i ↦ g x) (hsf i)
  have htf' : ∀ i (x : K.X i), f.f i (t i x) = 0 := fun i x ↦
    congrArg (fun g : K.X i ⟶ L.X i ↦ g x) (htf i)
  have hrt' : ∀ i (x : K.X i), f.f i x = 0 → r • t i x = x := fun i x hx ↦ by
    have h1 : r • t i x = x - s i (f.f i x) := congrArg (fun g : K.X i ⟶ K.X i ↦ g x) (hrt i)
    rw [h1, hx, map_zero, sub_zero]
  have huniq : ∀ i (x : K.X i), f.f i x = 0 → r • x = 0 → x = 0 := fun i x hx hr ↦ by
    have h1 := hrt' i x hx
    rwa [← map_smul, hr, map_zero, eq_comm] at h1
  have hfd : ∀ (i j : ℤ) (x : K.X i), f.f j (K.d i j x) = L.d i j (f.f i x) := fun i j x ↦
    (congrArg (fun g : K.X i ⟶ L.X j ↦ g x) (f.comm i j)).symm
  set g := mappingCone.map (r • 𝟙 K) (r • 𝟙 L) f f comm with hg
  have gl : ∀ (i j : ℤ) (hij : j + (-1) = i) (x : K.X j),
      g.f i ((mappingCone.inl (r • 𝟙 K)).v j i hij x) =
        (mappingCone.inl (r • 𝟙 L)).v j i hij (f.f j x) := fun i j hij x ↦ by
    have : (mappingCone.inl (r • 𝟙 K)).v j i hij ≫ g.f i =
        f.f j ≫ (mappingCone.inl (r • 𝟙 L)).v j i hij := by
      simp [hg, mappingCone.map]
    exact congrArg (fun g : K.X j ⟶ _ ↦ g x) this
  have gr : ∀ (i : ℤ) (x : K.X i),
      g.f i ((mappingCone.inr (r • 𝟙 K)).f i x) = (mappingCone.inr (r • 𝟙 L)).f i (f.f i x) :=
      fun i x ↦ by
    have : (mappingCone.inr (r • 𝟙 K)).f i ≫ g.f i =
        f.f i ≫ (mappingCone.inr (r • 𝟙 L)).f i := by
      simp [hg, mappingCone.map]
    exact congrArg (fun g : K.X i ⟶ _ ↦ g x) this
  have dec : ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (hij : j + (-1) = i)
      (z : (mappingCone (r • 𝟙 M)).X i), ∃ (a : M.X j) (b : M.X i),
      z = (mappingCone.inl (r • 𝟙 M)).v j i hij a + (mappingCone.inr (r • 𝟙 M)).f i b := by
    intro M i j hij z
    refine ⟨(mappingCone.fst (r • 𝟙 M)).1.v i j (by omega) z,
      (mappingCone.snd (r • 𝟙 M)).v i i (add_zero i) z, ?_⟩
    exact (congrArg (fun g : (mappingCone (r • 𝟙 M)).X i ⟶ (mappingCone (r • 𝟙 M)).X i ↦ g z)
      (mappingCone.id_X (r • 𝟙 M) i j (by omega))).symm
  have inj : ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (hij : j + (-1) = i)
      (a a' : M.X j) (b b' : M.X i),
      (mappingCone.inl (r • 𝟙 M)).v j i hij a + (mappingCone.inr (r • 𝟙 M)).f i b =
        (mappingCone.inl (r • 𝟙 M)).v j i hij a' + (mappingCone.inr (r • 𝟙 M)).f i b' →
      a = a' ∧ b = b' := by
    intro M i j hij a a' b b' e
    have h1 : ∀ (a : M.X j) (b : M.X i), (mappingCone.fst (r • 𝟙 M)).1.v i j (by omega)
        ((mappingCone.inl (r • 𝟙 M)).v j i hij a + (mappingCone.inr (r • 𝟙 M)).f i b) = a := by
      intro a b
      rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v]
      simp
    have h2 : ∀ (a : M.X j) (b : M.X i), (mappingCone.snd (r • 𝟙 M)).v i i (add_zero i)
        ((mappingCone.inl (r • 𝟙 M)).v j i hij a + (mappingCone.inr (r • 𝟙 M)).f i b) = b := by
      intro a b
      rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v]
      simp
    exact ⟨(h1 a b).symm.trans ((congrArg _ e).trans (h1 a' b')),
      (h2 a b).symm.trans ((congrArg _ e).trans (h2 a' b'))⟩
  have dl : ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j k : ℤ) (hij : j + (-1) = i)
      (hjk : k + (-1) = j) (a : M.X j),
      (mappingCone (r • 𝟙 M)).d i j ((mappingCone.inl (r • 𝟙 M)).v j i hij a) =
        (mappingCone.inl (r • 𝟙 M)).v k j hjk (-(M.d j k a)) +
          (mappingCone.inr (r • 𝟙 M)).f j (r • a) := by
    intro M i j k hij hjk a
    have := congrArg (fun g : M.X j ⟶ (mappingCone (r • 𝟙 M)).X j ↦ g a)
      (mappingCone.inl_v_d (r • 𝟙 M) j i k hij (by omega))
    refine this.trans ?_
    rw [map_neg, neg_add_eq_sub]
    rfl
  have dr : ∀ (M : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (b : M.X i),
      (mappingCone (r • 𝟙 M)).d i j ((mappingCone.inr (r • 𝟙 M)).f i b) =
        (mappingCone.inr (r • 𝟙 M)).f j (M.d i j b) := fun M i j b ↦
    congrArg (fun g : M.X i ⟶ (mappingCone (r • 𝟙 M)).X j ↦ g b)
      ((mappingCone.inr (r • 𝟙 M)).comm i j)
  refine sec6b_quasiIso_of_surjective g (fun i z ↦ ?_) (fun i x hx hdx ↦ ?_)
  · obtain ⟨a, b, rfl⟩ := dec L i (i + 1) (by omega) z
    refine ⟨(mappingCone.inl (r • 𝟙 K)).v (i + 1) i (by omega) (s _ a) +
      (mappingCone.inr (r • 𝟙 K)).f i (s _ b), ?_⟩
    change g.f i _ = _
    rw [map_add, gl, gr, hsf', hsf']
  · obtain ⟨a, b, rfl⟩ := dec K (i + 1) (i + 1 + 1) (by omega) x
    change g.f (i + 1) _ = 0 at hx
    change (mappingCone (r • 𝟙 K)).d (i + 1) (i + 1 + 1) _ = 0 at hdx
    rw [map_add, gl, gr] at hx
    have hx' := inj L (i + 1) (i + 1 + 1) (by omega) (f.f _ a) 0 (f.f _ b) 0
      (by rw [hx, map_zero, map_zero, add_zero])
    have hdx' := (map_add ((mappingCone (r • 𝟙 K)).d (i + 1) (i + 1 + 1)).hom _ _).symm.trans hdx
    rw [dl K (i + 1) (i + 1 + 1) (i + 1 + 1 + 1) (by omega) (by omega),
      dr K (i + 1) (i + 1 + 1)] at hdx'
    have hd := inj K (i + 1 + 1) (i + 1 + 1 + 1) (by omega) (-(K.d _ _ a)) 0
      (r • a + K.d _ _ b) 0 (by
        rw [map_zero, map_zero, add_zero, map_add, ← add_assoc]
        exact hdx')
    have hb' := hrt' _ b hx'.2
    have ha : a + K.d (i + 1) (i + 1 + 1) (t _ b) = 0 := by
      refine huniq _ _ ?_ ?_
      · rw [map_add, hfd, htf', map_zero, add_zero, hx'.1]
      · rw [smul_add, ← map_smul, hb', hd.2]
    refine ⟨(mappingCone.inl (r • 𝟙 K)).v (i + 1) i (by omega) (t _ b), ?_, ?_⟩
    · change g.f i _ = 0
      rw [gl, htf', map_zero]
    · change (mappingCone (r • 𝟙 K)).d i (i + 1) _ = _
      rw [dl K i (i + 1) (i + 1 + 1) (by omega) (by omega), hb',
        ← eq_neg_of_add_eq_zero_left ha]

end Sec6bCone

section Sec6bStage

private theorem sec6b_isIso_nsmul_ratCC (m n : ℕ) (hn : n ≠ 0)
    (X : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) : IsIso (n • 𝟙 ((ratCC m).obj X)) := by
  have (r : ℕ) : IsIso ((n • 𝟙 ((ratCC m).obj X) : _ ⟶ _).f r) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let M : ModuleCat.{0} (Sm m) := X.X r
    let φ : ℚ →ₗ[ℤ] ℚ := (LinearMap.mulLeft ℚ ((n : ℚ)⁻¹)).restrictScalars ℤ
    let inv : (M ⊗[ℤ] ℚ) →ₗ[Sm m] (M ⊗[ℤ] ℚ) :=
      TensorProduct.AlgebraTensorModule.map LinearMap.id φ
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : ∀ x : M ⊗[ℤ] ℚ, n • inv x = x := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul y q =>
        change n • (y ⊗ₜ[ℤ] ((n : ℚ)⁻¹ * q)) = y ⊗ₜ[ℤ] q
        rw [← TensorProduct.tmul_smul, nsmul_eq_mul, mul_inv_cancel_left₀ hn']
      | add x y hx hy => rw [map_add, smul_add, hx, hy]
    have h2 : ∀ x : M ⊗[ℤ] ℚ, inv (n • x) = x := fun x ↦ by rw [map_nsmul]; exact h1 x
    exact Function.bijective_iff_has_inverse.mpr ⟨inv, h2, h1⟩
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sec6b_isUnit_prime (p ℓ : Nat.Primes) (hℓ : ℓ ≠ p) : IsUnit ((p.val : ℕ) : Sp ℓ) := by
  have hnd : ¬ (ℓ.val : ℤ) ∣ (p.val : ℤ) := fun hd ↦ by
    have := (Nat.prime_dvd_prime_iff_eq ℓ.2 p.2).mp (Int.natCast_dvd_natCast.mp hd)
    exact hℓ (Subtype.ext this)
  have h1 := IsLocalization.map_units (Sp ℓ)
    (⟨((p.val : ℤ) : S), (mem_primeToDenoms ℓ _).mpr ⟨_, hnd, rfl⟩⟩ : primeToDenoms ℓ)
  simpa only [Int.cast_natCast, map_natCast] using h1

private theorem sec6b_isIso_nsmul_primeComplex (Ch : Choices) (p ℓ : Nat.Primes) (hℓ : ℓ ≠ p)
    (m k : ℕ) (σ : Str) (hs : SpecialNonempty (last.obj σ)) :
    IsIso (p.val ^ k • 𝟙 (primeComplex Ch ℓ m σ hs)) := by
  have hu : IsUnit ((p.val ^ k : ℕ) : envelopeHPrec ℓ (idealAt Ch ℓ σ hs) m) := by
    have h1 : IsUnit ((p.val : ℕ) : envelopeAlg ℓ (idealAt Ch ℓ σ hs)) := by
      have := (sec6b_isUnit_prime p ℓ hℓ).map
        (algebraMap (Sp ℓ) (envelopeAlg ℓ (idealAt Ch ℓ σ hs)))
      rwa [map_natCast] at this
    have h2 := h1.map (rectSystem ℓ (envelopeAlg ℓ (idealAt Ch ℓ σ hs)) m).of
    rw [map_natCast] at h2
    rw [Nat.cast_pow]
    exact h2.pow k
  obtain ⟨u, hu⟩ := hu
  have (r : ℕ) : IsIso ((p.val ^ k • 𝟙 (primeComplex Ch ℓ m σ hs) : _ ⟶ _).f r) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x J ↦
      (↑u⁻¹ : envelopeHPrec ℓ (idealAt Ch ℓ σ hs) m) * x J, fun x ↦ ?_, fun x ↦ ?_⟩
    · funext J
      change ↑u⁻¹ * (p.val ^ k • x J) = x J
      rw [nsmul_eq_mul, ← hu, Units.inv_mul_cancel_left]
    · funext J
      change p.val ^ k • (↑u⁻¹ * x J) = x J
      rw [nsmul_eq_mul, ← hu, Units.mul_inv_cancel_left]
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sec6b_pStage_quasiIso (p : Nat.Primes) (a : ℕ)
    {K L : CochainComplex (ModuleCat.{0} Sh) ℤ} (f : K ⟶ L)
    (hf : ∀ i, ∃ (s : L.X i ⟶ K.X i) (t : K.X i ⟶ K.X i),
      s ≫ f.f i = 𝟙 _ ∧ t ≫ f.f i = 0 ∧ p.val ^ (a + 1) • t = 𝟙 _ - f.f i ≫ s) :
    QuasiIso ((pStage p a).map f) := by
  refine sec6b_cone_quasiIso (((p.val : Sh)) ^ (a + 1)) f (fun i ↦ ?_)
    (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  obtain ⟨s, t, h1, h2, h3⟩ := hf i
  refine ⟨s, t, h1, h2, ?_⟩
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact h3

private theorem sec6b_nsmul_inv {C : Type*} [Category C] [Preadditive C] (X : C) (n : ℕ)
    [IsIso (n • 𝟙 X)] : n • inv (n • 𝟙 X) = 𝟙 X := by
  have h := IsIso.hom_inv_id (n • 𝟙 X)
  rwa [Preadditive.nsmul_comp, Category.id_comp] at h

private theorem sec6b_cocone_fst_quasiIso (p : Nat.Primes) (a m : ℕ)
    {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (φ : K ⟶ L)
    (hW : ∀ i, IsIso (p.val ^ (a + 1) • 𝟙 (L.X i))) :
    QuasiIso ((pStage p a).map ((resShZ m).map (CochainComplex.mappingCocone.fst φ))) := by
  refine sec6b_pStage_quasiIso p a _ (fun i ↦ ?_)
  let G := ModuleCat.restrictScalars (shToSm m)
  have := hW (i - 1)
  let s := (CochainComplex.mappingCocone.inl φ).v i i (add_zero i)
  let t := (CochainComplex.mappingCocone.snd φ).v i (i - 1) (by omega) ≫
    inv (p.val ^ (a + 1) • 𝟙 (L.X (i - 1))) ≫
    (CochainComplex.mappingCocone.inr φ).1.v (i - 1) i (by omega)
  have k1 : s ≫ (CochainComplex.mappingCocone.fst φ).f i = 𝟙 _ :=
    CochainComplex.mappingCocone.inl_v_fst_f φ i
  have k2 : t ≫ (CochainComplex.mappingCocone.fst φ).f i = 0 := by
    simp only [t, Category.assoc, CochainComplex.mappingCocone.inr_v_fst_f, comp_zero]
  have k3 : p.val ^ (a + 1) • t = 𝟙 _ - (CochainComplex.mappingCocone.fst φ).f i ≫ s := by
    simp only [t, s]
    rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, sec6b_nsmul_inv, Category.id_comp,
      eq_sub_iff_add_eq']
    exact CochainComplex.mappingCocone.id_X φ i (i - 1) (by omega)
  refine ⟨G.map s, G.map t, ?_, ?_, ?_⟩
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map k1).trans (G.map_id _))
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map k2).trans (G.map_zero _ _))
  · change p.val ^ (a + 1) • G.map t =
      𝟙 (G.obj _) - G.map ((CochainComplex.mappingCocone.fst φ).f i) ≫ G.map s
    rw [← G.map_id, ← G.map_comp]
    exact (Functor.map_nsmul G).symm.trans ((congrArg G.map k3).trans (Functor.map_sub G))

end Sec6bStage

section Sec6bZero

private theorem sec6b_isZero_cone {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (hK : IsZero K) (hL : IsZero L) :
    IsZero (CochainComplex.mappingCone φ) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  refine CochainComplex.mappingCone.ext_from φ (i + 1) i rfl ?_ ?_
  · exact (Functor.map_isZero (HomologicalComplex.eval _ _ (i + 1)) hK).eq_of_src _ _
  · exact (Functor.map_isZero (HomologicalComplex.eval _ _ i) hL).eq_of_src _ _

private theorem sec6b_isZero_milnor (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hX : ∀ n, IsZero (X.obj n)) : IsZero (milnor X) := by
  have h : IsZero (towerProd X) := by
    rw [IsZero.iff_id_eq_zero]
    exact Limits.Pi.hom_ext _ _ fun n ↦ (hX _).eq_of_tgt _ _
  exact Functor.map_isZero (shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ))
    (sec6b_isZero_cone (towerShift X) h h)

private theorem sec6b_isZero_pCompletion (p : Nat.Primes)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) (hL : IsZero L) : IsZero ((pCompletion p).obj L) :=
  sec6b_isZero_milnor _ fun _ ↦ sec6b_isZero_cone _ hL hL

end Sec6bZero

/-! ### Lemma 6.1.4: projection to one prime -/

section Strings

variable (Ch : Choices)

/-- Paper: Complete Lemma A.6.1.4, p. 563. The transition `F_{m+1}(σ) → F_m(σ)` of arithmetic fibres
(`fiberStep`, Lemma 4.2.10) after restriction of scalars to `Ŝ`. -/
@[expose] def fiberStepSh (m : ℕ) :
    fiberFunctor (m + 1) Ch ⋙ resShZ (m + 1) ⟶ fiberFunctor m Ch ⋙ resShZ m :=
  Functor.whiskerRight (fiberStep m Ch) (resShZ (m + 1)) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (fiberFunctor m Ch) (resStepShIso m).hom

/-- Paper: Complete Lemma A.6.1.4, p. 563, display (A.6.1.5). The strict diagram `σ ↦ R lim_m F_m(σ)` on the
category `𝒟` of strings: the Milnor limit, taken stringwise, of the tower of arithmetic fibres
(4.2.14) restricted to `Ŝ`. -/
@[expose] def fiberLimit : Str ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (Functor.ofOpSequence (X := fun m ↦ fiberFunctor m Ch ⋙ resShZ m) (fiberStepSh Ch)).flip ⋙
    milnorFunctor

/-- Paper: Complete Lemma A.6.1.4, p. 563 ("projection of the arithmetic fiber"), with (ADI 4.2.14). The projection
of the arithmetic fibre `F_m(σ)` at precision `hᵐ` to the `p`-th factor `E_{p,m}(σ) = J_{p,m}(P_σ, I_σ)`
of its source `(D_m(R) ⊗ ℚ) ⊕ ∏_ℓ E_{ℓ,m}(σ)`: the map to the source (`fiberToSource`) followed by
the second biproduct projection and the projection to the factor at `p`. -/
@[expose] def primeAt (σ : Str) (hs : SpecialNonempty (last.obj σ)) (m : ℕ) :
    (fiberFunctor m Ch).obj σ ⟶ (extZ m).obj ((toSmC m).obj (primeComplex Ch p m σ hs)) :=
  eqToHom (fiberFunctor_obj m Ch σ hs) ≫ fiberToSource m Ch σ hs ≫
    (extZ m).map (biprod.snd ≫
      Pi.π (fun ℓ : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch ℓ m σ hs)) p)

/-- Paper: Complete Lemma A.6.1.4, p. 563, proof ("By reducing modulo `pᵃ`, we kill the rational entries. On the
product over primes the same reduction is the cone of multiplication by `pᵃ`, hence may be taken
factor by factor. Only the `p`th factor survives. Thus on every string projection to the `p`th factor
is an equivalence modulo `pᵃ`"). For every string `σ` with nonempty last special fibre, every
precision `m` and every `a`, the projection `primeAt` becomes a quasi-isomorphism after derived
reduction modulo `p^{a+1}` (over `Ŝ`). -/
theorem prime_projection_stage (σ : Str) (hs : SpecialNonempty (last.obj σ)) (m a : ℕ) :
    QuasiIso ((pStage p a).map ((resShZ m).map (primeAt p Ch σ hs m))) := by
  have hn : p.val ^ (a + 1) ≠ 0 := pow_ne_zero _ p.2.ne_zero
  unfold primeAt
  simp only [Functor.map_comp]
  have h1 : QuasiIso ((pStage p a).map ((resShZ m).map (fiberToSource m Ch σ hs))) := by
    refine sec6b_cocone_fst_quasiIso p a m ((extZ m).map (fiberMap m Ch σ hs)) (fun i ↦ ?_)
    have := sec6b_isIso_nsmul_ratCC m (p.val ^ (a + 1)) hn (prodD m (last.obj σ))
    let F := extZ m ⋙ HomologicalComplex.eval _ _ i
    have h2 : IsIso (F.map (p.val ^ (a + 1) • 𝟙 ((ratCC m).obj (prodD m (last.obj σ))))) :=
      inferInstance
    rwa [Functor.map_nsmul, F.map_id] at h2
  have h2 : ∀ g : (ratCC m).obj ((dFunctor m).obj (last.obj σ)) ⊞ prodE m Ch σ hs ⟶
      (toSmC m).obj (primeComplex Ch p m σ hs),
      g = biprod.snd ≫ Pi.π (fun ℓ : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch ℓ m σ hs)) p →
      QuasiIso ((pStage p a).map ((resShZ m).map ((extZ m).map g))) := by
    rintro g rfl
    refine sec6b_pStage_quasiIso p a _ (fun i ↦ ?_)
    classical
    let E := fun ℓ : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch ℓ m σ hs)
    have hD := sec6b_isIso_nsmul_ratCC m (p.val ^ (a + 1)) hn ((dFunctor m).obj (last.obj σ))
    have hE : ∀ ℓ, ℓ ≠ p → IsIso (p.val ^ (a + 1) • 𝟙 (E ℓ)) := fun ℓ hℓ ↦ by
      have := sec6b_isIso_nsmul_primeComplex Ch p ℓ hℓ m (a + 1) σ hs
      have : (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).Additive :=
        (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).left_adjoint_additive
      have : (toSmC m).Additive := inferInstanceAs
        ((ModuleCat.extendScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
      have h2 : IsIso ((toSmC m).map (p.val ^ (a + 1) • 𝟙 (primeComplex Ch ℓ m σ hs))) :=
        inferInstance
      rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h2
    let s : E p ⟶ ∏ᶜ E := Pi.lift fun ℓ ↦
      if hℓ : p = ℓ then eqToHom (congrArg E hℓ) else 0
    let t : ∀ ℓ, E ℓ ⟶ E ℓ := fun ℓ ↦
      if hℓ : ℓ = p then 0 else
        have := hE ℓ hℓ
        inv (p.val ^ (a + 1) • 𝟙 (E ℓ))
    have hsπ : s ≫ Pi.π E p = 𝟙 (E p) := by
      simp [s]
    have htπ : Limits.Pi.map t ≫ Pi.π E p = 0 := by
      rw [Limits.Pi.map_π]
      simp [t]
    have ht : p.val ^ (a + 1) • Limits.Pi.map t = 𝟙 _ - Pi.π E p ≫ s := by
      refine Pi.hom_ext _ _ fun ℓ ↦ ?_
      rw [Preadditive.nsmul_comp, Limits.Pi.map_π, Preadditive.sub_comp, Category.id_comp,
        Category.assoc]
      have hsℓ : s ≫ Pi.π E ℓ = if hℓ : p = ℓ then eqToHom (congrArg E hℓ) else 0 :=
        Limits.Pi.lift_comp_π _ _
      rw [hsℓ]
      by_cases hℓ : ℓ = p
      · subst hℓ
        simp [t]
      · have := hE ℓ hℓ
        rw [dite_eq_right (Ne.symm hℓ), comp_zero, sub_zero]
        simp only [t, dite_eq_right hℓ]
        rw [← Preadditive.comp_nsmul, sec6b_nsmul_inv, Category.comp_id]
    let A := (ratCC m).obj ((dFunctor m).obj (last.obj σ))
    have : (resShZ m).Additive := inferInstanceAs
      ((ModuleCat.restrictScalars (shToSm m)).mapHomologicalComplex (.up ℤ)).Additive
    let F := extZ m ⋙ resShZ m ⋙ HomologicalComplex.eval _ _ i
    let s' : E p ⟶ A ⊞ ∏ᶜ E := s ≫ biprod.inr
    let t' : A ⊞ ∏ᶜ E ⟶ A ⊞ ∏ᶜ E := biprod.map (inv (p.val ^ (a + 1) • 𝟙 A)) (Limits.Pi.map t)
    let g : A ⊞ ∏ᶜ E ⟶ E p := biprod.snd ≫ Pi.π E p
    have k1 : s' ≫ g = 𝟙 _ := by
      simp only [s', g, Category.assoc, biprod.inr_snd_assoc, hsπ]
    have k2 : t' ≫ g = 0 := by
      simp only [t', g, biprod.map_snd_assoc, htπ, comp_zero]
    have k3 : p.val ^ (a + 1) • t' = 𝟙 _ - g ≫ s' := by
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp only [t', g, s', Preadditive.comp_nsmul, biprod.inl_map, Preadditive.comp_sub,
          Category.comp_id, Category.assoc, biprod.inl_snd_assoc, zero_comp, sub_zero]
        rw [← Preadditive.nsmul_comp, sec6b_nsmul_inv, Category.id_comp]
      · simp only [t', g, s', Preadditive.comp_nsmul, biprod.inr_map, Preadditive.comp_sub,
          Category.comp_id, Category.assoc, biprod.inr_snd_assoc]
        rw [← Preadditive.nsmul_comp, ht, Preadditive.sub_comp, Category.id_comp, Category.assoc]
    refine ⟨F.map s', F.map t', ?_, ?_, ?_⟩
    · change F.map s' ≫ F.map g = 𝟙 _
      rw [← F.map_comp, k1, F.map_id]
    · change F.map t' ≫ F.map g = 0
      rw [← F.map_comp, k2, F.map_zero]
    · change p.val ^ (a + 1) • F.map t' = 𝟙 (F.obj (A ⊞ ∏ᶜ E)) - F.map g ≫ F.map s'
      rw [← F.map_id, ← Functor.map_nsmul, ← F.map_comp, ← F.map_sub]
      exact congrArg F.map k3
  have h3 := h2 _ rfl
  refine quasiIso_comp _ _ (hφ := inferInstance) (hφ' := ?_)
  exact quasiIso_comp _ _ (hφ := h1) (hφ' := h3)

/-- Paper: Complete Lemma A.6.1.4, p. 563 ("We take `σ` to be a string"), with Lemma 4.2.4, pp. 45–46. On a
string whose last special fibre is empty (such as the singleton of `S[1/h]`) both sides of (6.1.4)
vanish: the arithmetic fibres are zero, hence so is the derived `p`-completion of their limit. -/
theorem prime_projection_zero (σ : Str) (hs : ¬ SpecialNonempty (last.obj σ)) :
    IsZero (DerivedCategory.Q.obj ((pCompletion p).obj ((fiberLimit Ch).obj σ))) := by
  refine Functor.map_isZero DerivedCategory.Q (sec6b_isZero_pCompletion p _ ?_)
  refine sec6b_isZero_milnor _ fun n ↦ ?_
  have : (resShZ n.unop).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (shToSm n.unop)).mapHomologicalComplex (.up ℤ)).Additive
  exact Functor.map_isZero (resShZ n.unop) (isZero_fiberFunctor n.unop Ch σ hs)

/-- Paper: Complete Lemma A.6.1.4, p. 563, display (A.6.1.5), with its proof ("The factors so obtained at each
`hᵐ` are derived `p`-complete. By interchanging the derived limits over `a` and `m`, we identify the
completed diagram with `J_p(P_σ, I_σ)`"). The equivalence `e` of (6.1.4) at `σ` is induced by the
projection: there is a tower `J_m` with terms the `p`-th factors `E_{p,m}(σ)` (restricted to `Ŝ`) and
a map of towers `π` from the arithmetic fibres whose components are `primeAt`, inducing a
quasi-isomorphism of derived `p`-completions of Milnor limits; and `e` is the image of `π` followed
by an identification `b` of the completed limit of the `J_{p,m}(P_σ, I_σ)` with `J_p(P_σ, I_σ)`.
Deviation: the transitions `s` of the target tower are those forced by the naturality of `π` (its
components being pinned), and `b` is asserted to exist (it is the identification
`J_p = lim_m J_{p,m}` of Definition 4.1.7 through `completeToHPrec`); comparisons with `J_p` are made
in `D(S)` (`restrictSh`), `J_p` being a complex of `S`-modules. -/
@[expose] def PrimeTower (σ : Str) (hs : SpecialNonempty (last.obj σ))
    (e : DerivedCategory.Q.obj (restrictSh.obj ((pCompletion p).obj ((fiberLimit Ch).obj σ))) ≅
      DerivedCategory.Q.obj
        ((completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat)) : Prop :=
  let T := (Functor.ofOpSequence (X := fun m ↦ fiberFunctor m Ch ⋙ resShZ m)
    (fiberStepSh Ch)).flip.obj σ
  let J := fun m ↦ (resShZ m).obj ((extZ m).obj ((toSmC m).obj (primeComplex Ch p m σ hs)))
  ∃ (s : ∀ m, J (m + 1) ⟶ J m) (π : T ⟶ Functor.ofOpSequence s)
    (b : DerivedCategory.Q.obj
        (restrictSh.obj ((pCompletion p).obj (milnor (Functor.ofOpSequence s)))) ≅
      DerivedCategory.Q.obj
        ((completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat)),
    (∀ m, π.app (op m) = (resShZ m).map (primeAt p Ch σ hs m)) ∧
    QuasiIso ((pCompletion p).map (milnorMap π)) ∧
    e.hom = DerivedCategory.Q.map (restrictSh.map ((pCompletion p).map (milnorMap π))) ≫ b.hom

/-- Paper: Complete Lemma A.6.1.4, p. 563, `lem:i46-prime-projection`, display (A.6.1.5), TeX 5670–5691. On taking
derived `p`-completions, projection of the arithmetic fibre induces equivalences
`(R lim_m F_m(σ))^{∧,L}_p ≃ J_p(P_σ, I_σ)` for every string `σ` with nonempty last special fibre
(`PrimeTower`: the equivalence is the one induced by `primeAt`), compatible with every inclusion of
faces `ι : τ ↪ σ` (the face map of `J_p` being `faceComplete` along the inclusion of graph
variables). The case of an empty last special fibre is `prime_projection_zero`.
Deviation: compared in `D(S)` (see `PrimeTower`). -/
theorem prime_projection :
    ∃ e : ∀ (σ : Str) (hs : SpecialNonempty (last.obj σ)),
        DerivedCategory.Q.obj (restrictSh.obj ((pCompletion p).obj ((fiberLimit Ch).obj σ))) ≅
          DerivedCategory.Q.obj
            ((completeComplex p (idealAt Ch p σ hs)).extend ComplexShape.embeddingUpNat),
      (∀ σ hs, PrimeTower p Ch σ hs (e σ hs)) ∧
      ∀ {τ σ : Str} (ι : τ ⟶ σ) (hs : SpecialNonempty (last.obj σ)),
        DerivedCategory.Q.map (restrictSh.map ((pCompletion p).map ((fiberLimit Ch).map ι))) ≫
            (e σ hs).hom =
          (e τ (specialNonempty_face ι hs)).hom ≫
            DerivedCategory.Q.map (HomologicalComplex.extendMap
              (faceComplete p _ (faceVars Ch ι hs) _ (idealAt_face Ch p ι hs))
              ComplexShape.embeddingUpNat) := by
  sorry

end Strings

end Masullo.ADI.Comparison
