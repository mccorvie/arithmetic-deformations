module

public import Masullo.AppendixA.Primewise.LastAlgebraComparison
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Masullo.AppendixA.AffineDiagram.Strings_Imports

/-! Complete, Appendix A.

ADI v1, §4.2, p. 45: Definitions 4.2.1–4.2.2.

The bases `S_m = S/(hᵐ)`, the category `𝒞` of smooth `S`-algebras admitting étale coordinates
with its chosen coordinates and presentations, and the category `𝒟` of nonempty strings with its
face inclusions and last-object functor `t`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definition 4.2.1: the bases and the affine category -/

section Sec4fBaseHelpers

/-- `h = q − 1` has degree one. -/
private theorem sec4f_natDegree_h : h.natDegree = 1 :=
  Polynomial.natDegree_X_sub_C (1 : ℤ)

/-- `h = q − 1` is monic. -/
private theorem sec4f_monic_h : h.Monic :=
  Polynomial.monic_X_sub_C (1 : ℤ)

/-- `h²` does not divide `h`, by degrees. -/
private theorem sec4f_h_sq_not_dvd : ¬ h ^ 2 ∣ h := by
  intro hd
  have hle := Polynomial.natDegree_le_of_dvd hd sec4f_monic_h.ne_zero
  rw [sec4f_monic_h.natDegree_pow, sec4f_natDegree_h] at hle
  omega

/-- `h` is not a unit of `S`. -/
private theorem sec4f_h_not_isUnit : ¬ IsUnit h := by
  intro hu
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [sec4f_natDegree_h] at this
  exact one_ne_zero this

/-- The class of `s` in `S_m` vanishes exactly when `hᵐ ∣ s`. -/
private theorem sec4f_algebraMap_Sm_eq_zero_iff (m : ℕ) (s : S) :
    algebraMap S (S ⧸ Ideal.span {h ^ m}) s = 0 ↔ h ^ m ∣ s := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- The `h`-adic ideal of the polynomial line is proper (specialize `q ↦ 1`, `x ↦ 0`). -/
private theorem sec4f_hIdeal_line_ne_top : hIdeal P[1] ≠ ⊤ := by
  intro htop
  let φ : P[1] →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hφ : φ (algebraMap S P[1] h) = 0 := by
    simp [φ, Masullo.ADII.h]
  have h1 : (1 : P[1]) ∈ hIdeal P[1] := htop ▸ Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have := congrArg φ hc
  rw [map_mul, hφ, zero_mul, map_one] at this
  exact one_ne_zero this

end Sec4fBaseHelpers

section Bases

/-- Paper: Complete Definition A.4.2.1, p. 512, display (ADI 4.2.1). The base at finite precision
`S_m = S/(hᵐ)` with `S = ℤ[q]` and `h = q − 1`. The completed base
`Ŝ = lim_m S_m = ℤ[[h]]` is the `h`-adic completion `AdicCompletion (h) S` used for `D(Ŝ)`
since §3.4 (`Masullo.ADI.overHat`). -/
@[expose] def Sm (m : ℕ) : Type := S ⧸ Ideal.span {h ^ m}

instance instCommRingSmSec4f (m : ℕ) : CommRing (Sm m) :=
  inferInstanceAs (CommRing (S ⧸ Ideal.span {h ^ m}))

instance instAlgebraSmSec4f (m : ℕ) : Algebra S (Sm m) :=
  inferInstanceAs (Algebra S (S ⧸ Ideal.span {h ^ m}))

/-- Paper: Complete Definition A.4.2.1, p. 512. The structure map `S → S_m` is the quotient by `(hᵐ)`. -/
theorem ker_algebraMap_Sm (m : ℕ) : RingHom.ker (algebraMap S (Sm m)) = Ideal.span {h ^ m} :=
  Ideal.mk_ker

/-- Paper: Complete Definition A.4.2.1, p. 512. The structure map `S → S_m` is surjective. -/
theorem algebraMap_Sm_surjective (m : ℕ) : Function.Surjective (algebraMap S (Sm m)) :=
  Ideal.Quotient.mk_surjective

/-- Paper: Complete Definition A.4.2.1, p. 512, display (ADI 4.2.1). The precision step `S_{m+1} → S_m`, the
quotient map `S/(h^{m+1}) → S/(hᵐ)`; reduction from `m + 1` to `m` in Lemmas 4.2.8 and 4.2.10
and Propositions 4.2.12 and 4.2.16 is restriction of scalars along it. -/
@[expose] def smStep (m : ℕ) : Sm (m + 1) →+* Sm m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h (Nat.le_succ m)))

/-- Paper: Complete Definition A.4.2.1, p. 512. The precision step is compatible with the structure maps
from `S`. -/
theorem smStep_algebraMap (m : ℕ) (s : S) :
    smStep m (algebraMap S (Sm (m + 1)) s) = algebraMap S (Sm m) s :=
  rfl

/-- Paper: Complete Definition A.4.2.1, p. 512. Non-vacuity of the precision step: it is surjective, and
`S₂ → S₁` kills `h` while `h ≠ 0` in `S₂`. -/
theorem smStep_witness : Function.Surjective (smStep 1) ∧
    smStep 1 (algebraMap S (Sm 2) h) = 0 ∧ algebraMap S (Sm 2) h ≠ 0 := by
  refine ⟨Ideal.Quotient.factor_surjective _, ?_, ?_⟩
  · rw [smStep_algebraMap]
    exact (sec4f_algebraMap_Sm_eq_zero_iff 1 h).mpr (dvd_of_eq (pow_one h))
  · exact fun h0 ↦ sec4f_h_sq_not_dvd ((sec4f_algebraMap_Sm_eq_zero_iff 2 h).mp h0)

/-- Paper: Complete Definition A.4.2.1, p. 512. Non-vacuity: for `m ≥ 1` the ring `S_m` is nonzero and
`h` is nonzero but nilpotent in it (for `m ≥ 2`), so `S_m` is neither `0` nor `S`. -/
theorem Sm_witness : Nontrivial (Sm 1) ∧ algebraMap S (Sm 2) h ≠ 0 ∧
    algebraMap S (Sm 2) h ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ sec4f_h_not_isUnit ?_
    rw [pow_one] at htop
    exact Ideal.span_singleton_eq_top.mp htop
  · exact fun h0 ↦ sec4f_h_sq_not_dvd ((sec4f_algebraMap_Sm_eq_zero_iff 2 h).mp h0)
  · rw [← map_pow]
    exact (sec4f_algebraMap_Sm_eq_zero_iff 2 (h ^ 2)).mpr dvd_rfl

end Bases

section Category

/-- Paper: Complete Definition A.4.2.1, p. 512. An object of `𝒞`: a smooth `S`-algebra admitting étale
coordinates, i.e. some chart `MvPolynomial (Fin d) S → R` in the sense of Definition 2.2.1
(which records smoothness and étaleness of the coordinate map). -/
structure AffObj where
  ring : CommAlgCat.{0} S
  admits : ∃ d, Nonempty (Chart S ring d)

/-- Paper: Complete Definition A.4.2.1, p. 512. The category `𝒞`, with all `S`-algebra homomorphisms as
arrows, regardless of their effect on coordinates. -/
instance instCategoryAffObjSec4f : Category AffObj where
  Hom X Y := X.ring →ₐ[S] Y.ring
  id X := AlgHom.id S X.ring
  comp f g := g.comp f

/-- Paper: Complete Definition A.4.2.1, p. 512. An arrow of `𝒞` as the underlying `S`-algebra map. -/
@[expose] def toAlg {X Y : AffObj} (f : X ⟶ Y) : X.ring →ₐ[S] Y.ring := f

/-- Paper: Complete Definition A.4.2.1, p. 512. Composition in `𝒞` is composition of algebra maps. -/
theorem toAlg_comp {X Y Z : AffObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toAlg (f ≫ g) = (toAlg g).comp (toAlg f) :=
  rfl

/-- Paper: Complete Definition A.4.2.1, p. 512. The identity of `𝒞` is the identity algebra map. -/
theorem toAlg_id (X : AffObj) : toAlg (𝟙 X) = AlgHom.id S X.ring :=
  rfl

/-- Paper: Complete Definition A.4.2.1, p. 512. The special fiber `R/hR` is nonzero. -/
@[expose] def SpecialNonempty (R : AffObj) : Prop := Nontrivial (R.ring ⧸ hIdeal R.ring)

/-- Paper: Complete Definition A.4.2.1, p. 512. Nonzero special fiber forces `R ≠ 0`. -/
theorem nontrivial_of_specialNonempty {R : AffObj} (hR : SpecialNonempty R) : Nontrivial R.ring :=
  haveI : Nontrivial (R.ring ⧸ hIdeal R.ring) := hR
  (Ideal.Quotient.mk (hIdeal R.ring)).domain_nontrivial

/-- Paper: Complete Proposition A.4.2.23, p. 525. An `S`-algebra map `R₁ → R₂` with `R₂ ≠ 0` forces
`R₁ ≠ 0`. -/
theorem nontrivial_of_hom {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) (h₂ : Nontrivial R₂.ring) :
    Nontrivial R₁.ring :=
  (toAlg f).toRingHom.domain_nontrivial

/-- Paper: Complete Definition A.4.2.1, p. 512, and Proposition 4.2.21, p. 54. The chosen data of `𝒞`: one
system of étale coordinates for each `R`, and one augmented polynomial presentation
`ε_R : P(R) ↠ R` as in Lemma 3.4.2 (a framed presentation at the chosen coordinates) for each
`R ≠ 0`.

Deviation: Definition 4.2.1 chooses presentations only for `R` with `R/hR ≠ 0`, while
Proposition 4.2.21 chooses them for every `R ≠ 0`. We record the larger choice once; the
arithmetic diagram (`Sec4g.posPres`) only uses the presentations with `R/hR ≠ 0`, so
Definitions 4.2.1–4.2.17 are unaffected. -/
structure Choices where
  dim : AffObj → ℕ
  chart : ∀ R : AffObj, Chart S R.ring (dim R)
  pres : ∀ R : AffObj, Nontrivial R.ring → FramedPresentation (chart R)

/-- Paper: Complete Definition A.4.2.1, p. 512. Choices exist: every object has a chart by definition, and
every nonzero algebra has a framed presentation by Lemma 3.4.2
(`FramedPresentation.exists_of_chart`). -/
theorem choices_nonempty : Nonempty Choices :=
  ⟨{ dim := fun R ↦ R.admits.choose
     chart := fun R ↦ R.admits.choose_spec.some
     pres := fun R hR ↦
       haveI : Nontrivial R.ring := hR
       (FramedPresentation.exists_of_chart R.admits.choose_spec.some).choose }⟩

/-- Paper: Complete Definition A.4.2.1, p. 512. Non-vacuity: the polynomial line `S[x]` is an object of `𝒞`
with nonzero special fiber `S[x]/hS[x] = ℤ[x]`. -/
theorem affObj_witness : ∃ R : AffObj, SpecialNonempty R ∧ Nonempty (Chart S R.ring 1) :=
  ⟨⟨CommAlgCat.of S P[1], 1, ⟨Graph.identityChart 1⟩⟩,
    Ideal.Quotient.nontrivial_iff.mpr sec4f_hIdeal_line_ne_top, ⟨Graph.identityChart 1⟩⟩

end Category

/-! ### Definition 4.2.2: strings, faces and the last-object functor -/

section Strings

/-- Paper: Complete Definition A.4.2.2, p. 513, display (ADI 4.2.2). A string of length `b` in `𝒞`: a composable
sequence `R₀ → R₁ → ⋯ → R_b`, i.e. a functor `Fin (b + 1) ⥤ 𝒞`. The composite
`f_{ij} = f_j ∘ ⋯ ∘ f_{i+1}` is `arr.map (homOfLE (i ≤ j))`, and `f_{ii} = 1`. Positions are
distinguished even when algebras and maps coincide. Strings are nonempty (length `b ≥ 0`
means `b + 1 ≥ 1` positions). -/
structure Str where
  len : ℕ
  arr : ComposableArrows AffObj len

/-- Paper: Complete Definition A.4.2.2, p. 513. An arrow `ι : τ ↪ σ` of `𝒟`: a strictly increasing injection
of positions identifying `τ` with the indicated face of `σ` (the face uses the composites
between consecutive retained positions). -/
@[ext]
structure Face (τ σ : Str) where
  pos : Fin (τ.len + 1) ↪o Fin (σ.len + 1)
  eq : τ.arr = pos.monotone.functor ⋙ σ.arr

/-- Paper: Complete Definition A.4.2.2, p. 513. The category `𝒟` of nonempty strings with face inclusions. -/
instance instCategoryStrSec4f : Category Str where
  Hom := Face
  id σ := ⟨RelEmbedding.refl (· ≤ ·), rfl⟩
  comp ι κ := ⟨ι.pos.trans κ.pos, by rw [ι.eq, κ.eq]; rfl⟩
  id_comp ι := Face.ext rfl
  comp_id ι := Face.ext rfl
  assoc ι κ μ := Face.ext rfl

/-- Paper: Complete Definition A.4.2.2, p. 513. Composition of face inclusions composes positions. -/
theorem comp_pos {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) :
    (ι ≫ κ : Face ρ σ).pos = (ι : Face ρ τ).pos.trans (κ : Face τ σ).pos :=
  rfl

/-- Paper: Complete Definition A.4.2.2, p. 513. The identity face retains every position. -/
theorem id_pos (σ : Str) : (𝟙 σ : Face σ σ).pos = RelEmbedding.refl (· ≤ ·) :=
  rfl

/-- Paper: Complete Definition A.4.2.2, p. 513. The object of a face at position `k` is the object of the
string at the retained position. -/
theorem face_obj {τ σ : Str} (ι : τ ⟶ σ) (k : Fin (τ.len + 1)) :
    τ.arr.obj k = σ.arr.obj ((ι : Face τ σ).pos k) := by
  rw [(ι : Face τ σ).eq]
  rfl

/-- Paper: Complete Definition A.4.2.2, p. 513, display (A.4.2.3). The last object `t(σ) = R_b`. -/
@[expose] def lastObj (σ : Str) : AffObj := σ.arr.obj (Fin.last σ.len)

/-- Paper: Complete Definition A.4.2.2, p. 513, display (A.4.2.3). The map on last objects
`t(ι) = f_{i_a b} : R_{i_a} → R_b`. -/
@[expose] def lastMap {τ σ : Str} (ι : τ ⟶ σ) : lastObj τ ⟶ lastObj σ :=
  eqToHom (face_obj ι (Fin.last τ.len)) ≫ σ.arr.map (homOfLE (Fin.le_last _))

section Sec4fStringHelpers

/-- The map on last objects, with the retained last position named: `t(ι) = f_{j b}` whenever
`ι` sends the last position of `τ` to `j`. -/
private theorem sec4f_lastMap_eq {τ σ : Str} (ι : τ ⟶ σ) (j : Fin (σ.len + 1))
    (hj : (ι : Face τ σ).pos (Fin.last τ.len) = j) :
    lastMap ι = eqToHom ((face_obj ι (Fin.last τ.len)).trans (congrArg σ.arr.obj hj)) ≫
      σ.arr.map (homOfLE (Fin.le_last j)) := by
  subst hj
  rfl

/-- `t` preserves composition, for a face `κ` given by its positions inside `σ`. -/
private theorem sec4f_lastMap_comp_aux {ρ σ : Str} {n : ℕ} (a : ComposableArrows AffObj n)
    (pos : Fin (n + 1) ↪o Fin (σ.len + 1)) (eq : a = pos.monotone.functor ⋙ σ.arr)
    (ι : ρ ⟶ (⟨n, a⟩ : Str)) :
    lastMap (ι ≫ (⟨pos, eq⟩ : Face ⟨n, a⟩ σ)) =
      lastMap ι ≫ lastMap (τ := ⟨n, a⟩) (σ := σ) (⟨pos, eq⟩ : Face ⟨n, a⟩ σ) := by
  subst eq
  rw [sec4f_lastMap_eq (ι ≫ _) _ rfl, sec4f_lastMap_eq ι _ rfl,
    sec4f_lastMap_eq (σ := σ) _ _ rfl]
  simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  congr 1
  exact (congrArg σ.arr.map (Subsingleton.elim _ _)).trans (σ.arr.map_comp _ _)

end Sec4fStringHelpers

/-- Paper: Complete Definition A.4.2.2, p. 513. `t` preserves identities. -/
theorem lastMap_id (σ : Str) : lastMap (𝟙 σ) = 𝟙 (lastObj σ) := by
  have hj : (𝟙 σ : Face σ σ).pos (Fin.last σ.len) = Fin.last σ.len := by
    rw [id_pos]
    rfl
  rw [sec4f_lastMap_eq (𝟙 σ) (Fin.last σ.len) hj,
    Subsingleton.elim (homOfLE (Fin.le_last (Fin.last σ.len))) (𝟙 _),
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Paper: Complete Definition A.4.2.2, p. 513. `t` preserves composition: `f_{j_c b} f_{i_a j_c}` along a
face of a face. -/
theorem lastMap_comp {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) :
    lastMap (ι ≫ κ) = lastMap ι ≫ lastMap κ := by
  obtain ⟨n, a⟩ := τ
  obtain ⟨pos, eq⟩ := κ
  exact sec4f_lastMap_comp_aux a pos eq ι

/-- Paper: Complete Definition A.4.2.2, p. 513, display (A.4.2.3). The last-object functor `t : 𝒟 → 𝒞`. -/
@[expose] def last : Str ⥤ AffObj where
  obj := lastObj
  map := lastMap
  map_id := lastMap_id
  map_comp := lastMap_comp

/-- Paper: Complete Definition A.4.2.2, p. 513. The singleton string `(R)` of length zero. -/
@[expose] def singleton (R : AffObj) : Str := ⟨0, ComposableArrows.mk₀ R⟩

/-- Paper: Complete Definition A.4.2.2, p. 513. The string `(f)` of length one. -/
@[expose] def ofHom {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : Str := ⟨1, ComposableArrows.mk₁ f⟩

/-- Paper: Complete Definition A.4.2.2, p. 513. The inclusion of the first endpoint `(R₁) ↪ (f)`. -/
theorem exists_sourceFace {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    ∃ ι : singleton R₁ ⟶ ofHom f, (ι : Face _ _).pos 0 = 0 :=
  ⟨⟨Fin.castSuccOrderEmb, ComposableArrows.ext₀ rfl⟩, rfl⟩

/-- Paper: Complete Definition A.4.2.2, p. 513. The inclusion of the second endpoint `(R₂) ↪ (f)`. -/
theorem exists_targetFace {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    ∃ ι : singleton R₂ ⟶ ofHom f, (ι : Face _ _).pos 0 = 1 :=
  ⟨⟨Fin.succOrderEmb 1, ComposableArrows.ext₀ rfl⟩, rfl⟩

/-- Paper: Complete Definition A.4.2.2, p. 513. The first endpoint inclusion. -/
def sourceFace {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : singleton R₁ ⟶ ofHom f :=
  (exists_sourceFace f).choose

/-- Paper: Complete Definition A.4.2.2, p. 513. The first endpoint inclusion retains position `0`. -/
theorem sourceFace_pos {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : (sourceFace f : Face _ _).pos 0 = 0 :=
  (exists_sourceFace f).choose_spec

/-- Paper: Complete Definition A.4.2.2, p. 513. The second endpoint inclusion. -/
def targetFace {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : singleton R₂ ⟶ ofHom f :=
  (exists_targetFace f).choose

/-- Paper: Complete Definition A.4.2.2, p. 513. The second endpoint inclusion retains position `1`. -/
theorem targetFace_pos {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) : (targetFace f : Face _ _).pos 0 = 1 :=
  (exists_targetFace f).choose_spec

/-- Paper: Complete Definition A.4.2.2, p. 513, display (A.4.2.3). On the edge `(f)` the last-object functor
sends the first endpoint inclusion to `f` and the second to the identity. -/
theorem last_endpoints {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    last.map (sourceFace f) = f ∧ last.map (targetFace f) = 𝟙 R₂ := by
  constructor
  · refine (sec4f_lastMap_eq (sourceFace f) 0 (sourceFace_pos f)).trans ?_
    exact Category.id_comp _
  · refine (sec4f_lastMap_eq (targetFace f) 1 (targetFace_pos f)).trans ?_
    exact Category.id_comp _

end Strings

end Masullo.ADI.AffineDiagram
