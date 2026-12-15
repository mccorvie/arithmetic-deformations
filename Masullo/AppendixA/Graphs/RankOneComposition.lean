module

public import Masullo.AppendixA.Graphs.JacksonMaps
import Masullo.AppendixA.Graphs.RankOneComposition_Imports

/-! Complete, Appendix A.

ADI v1, §3.3. The translated third edge and rank-one graph comparisons. -/

public section
noncomputable section
namespace Masullo.ADI.Graph
open CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {d e k : ℕ} (a : Fin e → MvPolynomial (Fin d) (Polynomial ℤ))

section

variable {K L M : CochainComplex (ModuleCat.{0} S) ℕ}

/-- `Q ∘ extend` inverts quasi-isomorphisms of ℕ-indexed complexes. -/
private theorem isIso_Q_extendMap (φ : K ⟶ L) [QuasiIso φ] :
    IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) := by
  have : QuasiIso (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff φ _).mpr inferInstance
  infer_instance

/-- `Q ∘ extend` is functorial. -/
private theorem Q_extendMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    DerivedCategory.Q.map (HomologicalComplex.extendMap (φ ≫ ψ) ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) := by
  rw [HomologicalComplex.extendMap_comp, Functor.map_comp]

end

section

/-- The h-adic ideal of the polynomial line is proper (specialize `q ↦ 1`, `X ↦ 0`). -/
private theorem hIdeal_line_ne_top : hIdeal P[1] ≠ ⊤ := by
  intro htop
  let φ : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : φ (algebraMap S P[1] Masullo.ADII.h) = 0 := by
    simp [φ, Masullo.ADII.h]
  have h1 : (1 : P[1]) ∈ hIdeal P[1] := htop ▸ Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg φ hc
  rw [map_mul, hφ, zero_mul, map_one] at this
  exact one_ne_zero this

/-- The h-adic completion of the polynomial line is nonzero. -/
private theorem completion_line_one_ne_zero : (1 : AdicCompletion (hIdeal P[1]) P[1]) ≠ 0 := by
  intro h1
  have := congrArg (AdicCompletion.evalOneₐ (hIdeal P[1])) h1
  rw [map_one, map_zero] at this
  exact hIdeal_line_ne_top (Ideal.Quotient.zero_eq_one_iff.mp this.symm)

/-- A Jackson derivative kills the constant `1`. -/
private theorem chart_jackson_one {C B : Type*} [CommRing C] [Algebra S C] [CommRing B]
    [Algebra C B] [Algebra S B] {d : ℕ} (g : Chart C B d) (i : Fin d) : g.jackson i 1 = 0 := by
  have := g.jackson_mul i 1 1
  rw [mul_one, map_one (g.scaling i), mul_one, one_mul] at this
  exact left_eq_add.mp this

/-- The constant `1` is a nonzero degree-zero cocycle, so the line complex is not zero in `D(S)`. -/
private theorem not_isZero_Q_identityChart_one :
    ¬ Limits.IsZero (DerivedCategory.Q.obj
      ((identityChart 1).complex.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  let K := (identityChart 1).complex
  have h1 : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} S) 0).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :=
    Functor.map_isZero _ hz
  have h2 : Limits.IsZero ((K.extend ComplexShape.embeddingUpNat).homology 0) :=
    h1.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} S) 0).app _).symm
  have h3 : Limits.IsZero (K.homology 0) :=
    h2.of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).symm
  have h4 : (K.sc' 0 0 1).Exact :=
    (K.exactAt_iff' 0 0 1 CochainComplex.prev_nat_zero (by simp)).mp
      ((K.exactAt_iff_isZero_homology 0).mpr h3)
  rw [ShortComplex.moduleCat_exact_iff] at h4
  have hd : ∀ ω, (ConcreteCategory.hom (K.d 0 1)) ω = (identityChart 1).differential 0 ω :=
    fun ω ↦ rfl
  have hf : K.d 0 0 = 0 := K.shape 0 0 (by simp)
  obtain ⟨x, hx⟩ := h4 (fun _ ↦ 1) ((hd (fun _ ↦ 1)).trans (funext fun J ↦ by
    rw [Chart.differential_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [chart_jackson_one, smul_zero]))
  have hx' : (ConcreteCategory.hom (K.d 0 0)) x = fun _ ↦ 1 := hx
  rw [hf] at hx'
  exact completion_line_one_ne_zero (congrFun hx' (OrderEmbedding.ofIsEmpty)).symm

end

/-- Paper: Complete Lemma A.3.2.4, p. 470. The derived graph morphism composed with the base
inclusion gives the other factor inclusion. -/
theorem pullback_spec :
    let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
    let emb := ComplexShape.embeddingUpNat
    pullback a ≫ Q.map (HomologicalComplex.extendMap (iX a) emb) =
      Q.map (HomologicalComplex.extendMap (iY a) emb) :=
  pullback_comp_iX a

-- The forward-dependent Lemma 3.3.20 is in the unimported leaf Sec3w.

/-- Paper: Complete Lemma A.3.3.24, p. 483. The three edge complexes map into the actual graph
on Y and Z based at X. The edges on X agree on X, and the two images of each of the
Y and Z factors agree before localization. Their quasi-isomorphisms implement the
composition of graph pullbacks. -/
theorem rank_one_edges (b : Fin k → P[e])
    (_ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (_hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    let ba := fun j ↦ substitution a (b j)
    let c : Fin (e+k) → P[d] := Fin.addCases a ba
    ∃ (f : complex a ⟶ complex c) (g : complex b ⟶ complex c) (u : complex ba ⟶ complex c),
      iX a ≫ f = iX c ∧ iX ba ≫ u = iX c ∧ iY a ≫ f = iX b ≫ g ∧ iY b ≫ g = iY ba ≫ u ∧
      QuasiIso f ∧ QuasiIso u ∧ (IsChange a → IsChange b → QuasiIso g) := by sorry

/-- Paper: Complete Lemma A.3.3.24, p. 483. Rank-one polynomial substitutions, allowing zero,
compose under the derived graph pullbacks. -/
theorem pullback_rank_one (b : Fin k → P[e])
    (_ha : ∀ i, (presentation a).lambda.IsLine (left d e (a i)))
    (_hb : ∀ j, (presentation b).lambda.IsLine (left e k (b j))) :
    pullback b ≫ pullback a = pullback (fun j ↦ substitution a (b j)) := by
  obtain ⟨f, g, u, h₁, h₂, h₃, h₄, -, hu, -⟩ := rank_one_edges a b _ha _hb
  have := hu
  have := isIso_Q_extendMap u
  have e₁ := Q_extendMap_comp (iX a) f
  have e₂ := Q_extendMap_comp (iX (fun j ↦ substitution a (b j))) u
  have e₃ := Q_extendMap_comp (iY a) f
  have e₄ := Q_extendMap_comp (iY b) g
  have e₅ := Q_extendMap_comp (iX b) g
  have e₆ := Q_extendMap_comp (iY (fun j ↦ substitution a (b j))) u
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃, e₅] at e₃
  rw [h₄, e₆] at e₄
  refine (existsUnique_pullback (fun j ↦ substitution a (b j))).unique ?_
    (pullback_spec (fun j ↦ substitution a (b j)))
  rw [← cancel_mono (DerivedCategory.Q.map (HomologicalComplex.extendMap u _)), Category.assoc,
    Category.assoc, ← e₂, e₁, ← Category.assoc (pullback a), pullback_spec a, ← e₃,
    ← Category.assoc, pullback_spec b, ← e₄]

/-- Paper: Complete Lemma A.3.3.25, p. 483. Two spans respecting the same polynomial section
give direct transport from the first graph to the third via that section. -/
theorem common_section {k' : ℕ} (b : Fin k → P[d]) (c : Fin k' → P[d]) :
    let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
    let emb := ComplexShape.embeddingUpNat
    let s₁ := Q.map (HomologicalComplex.extendMap (iX a) emb)
    let s₂ := Q.map (HomologicalComplex.extendMap (iX b) emb)
    let s₃ := Q.map (HomologicalComplex.extendMap (iX c) emb)
    ∀ f g, s₁ ≫ f = s₂ → s₂ ≫ g = s₃ → s₁ ≫ (f ≫ g) = s₃ ∧ ∀ t, s₁ ≫ t = s₃ → t = f ≫ g := by
  intro Q emb s₁ s₂ s₃ f g h₁ h₂
  have := quasiIso_iX a
  have : IsIso s₁ := isIso_Q_extendMap (iX a)
  refine ⟨by rw [← Category.assoc, h₁, h₂], fun t ht ↦ ?_⟩
  rw [← cancel_epi s₁, ht, ← Category.assoc, h₁, h₂]

/-- Paper: Complete Lemma A.3.3.24, p. 483. The polynomial identity gives a nonconstant
rank-one substitution and nonzero graph transport. -/
theorem rank_one_witness :
    let a : Fin 1 → P[1] := MvPolynomial.X
    (∀ i, (presentation a).lambda.IsLine (left 1 1 (a i))) ∧ IsChange a ∧
      pullback a = 𝟙 _ ∧ pullback a ≠ 0 := by
  intro a
  have hline : ∀ i, (presentation a).lambda.IsLine (left 1 1 (a i)) := fun i ↦ by
    simpa only [a, left, MvPolynomial.rename_X] using (presentation_spec a).2.2 (Fin.castAdd 1 i)
  have hsub : substitution a = AlgHom.id S P[1] := MvPolynomial.aeval_X_left
  have hchange : IsChange a := ⟨rfl, by rw [hsub]; exact Function.bijective_id⟩
  have hcomp := pullback_rank_one a a hline hline
  have haa : (fun j ↦ substitution a (a j)) = a := by
    funext j; rw [hsub, AlgHom.id_apply]
  rw [haa] at hcomp
  have := quasiIso_iX a
  have := quasiIso_iY a hchange
  have := isIso_Q_extendMap (iX a)
  have := isIso_Q_extendMap (iY a)
  have hiso : IsIso (pullback a) := by
    have : IsIso (pullback a ≫ DerivedCategory.Q.map
        (HomologicalComplex.extendMap (iX a) ComplexShape.embeddingUpNat)) := by
      rw [pullback_spec a]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (DerivedCategory.Q.map (HomologicalComplex.extendMap (iX a) ComplexShape.embeddingUpNat))
  have hid : pullback a = 𝟙 _ := by
    rw [← cancel_epi (pullback a), hcomp, Category.comp_id]
  refine ⟨hline, hchange, hid, fun h0 ↦ not_isZero_Q_identityChart_one ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero, ← hid, h0]

end Masullo.ADI.Graph
