module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# A first quadrant abutment in modules

For a spectral object of truncations the interval `[⊥, b)` gives the stage
strictly below `b`. In total degree `d`, the decreasing filtration at `i`
is the image of the stage at `d + 1 - i`. We take images in a specified
model of the abutment, so the quotients are actual submodule quotients.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v

variable {R : Type u} [CommRing R]

section Images

private theorem quotient_of_images (S : ShortComplex (ModuleCat.{v} R)) (h : S.ShortExact)
    {M : ModuleCat.{v} R} (a : S.X₁ ⟶ M) (b : S.X₂ ⟶ M) [Mono b] (w : S.f ≫ b = a) :
    Nonempty (S.X₃ ≅ ModuleCat.of R
      (LinearMap.range b.hom ⧸ (LinearMap.range a.hom).comap (LinearMap.range b.hom).subtype)) := by
  let e := LinearEquiv.ofInjective b.hom ((ModuleCat.mono_iff_injective b).mp inferInstance)
  let g := S.g.hom.comp e.symm.toLinearMap
  have hg : Function.Surjective g := h.moduleCat_surjective_g.comp e.symm.surjective
  have hk : LinearMap.ker g =
      (LinearMap.range a.hom).comap (LinearMap.range b.hom).subtype := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range]
    change S.g (e.symm (e y)) = 0 ↔ ∃ z, a z = b y
    rw [e.symm_apply_apply, ← w]
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := (S.moduleCat_exact_iff.mp h.exact) y hy
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      have he : S.f z = y := (ModuleCat.mono_iff_injective b).mp inferInstance hz
      exact he ▸ S.zero_apply z
  exact ⟨((g.quotKerEquivOfSurjective hg).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk).toModuleIso⟩

end Images

section Filtration

variable (X : Abelian.SpectralObject (ModuleCat.{v} R) EInt)
    (d : ℤ) {M : ModuleCat.{v} R}
    (e : (X.H d).obj (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅ M)

private def inclusion (b : EInt) :=
  X.fromOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top)
    (homOfLE bot_le) rfl d ≫ e.hom

private def imageAt (b : EInt) : Submodule R M :=
  LinearMap.range (inclusion X d e b).hom

private theorem inclusion_comp {a b : EInt} (h : a ≤ b) :
    X.opcyclesMap _ _ _ _
        (threeδ₂Toδ₁ (homOfLE bot_le) (homOfLE h) (homOfLE le_top)
          (homOfLE bot_le) (homOfLE le_top) rfl rfl) d ≫ inclusion X d e b =
      inclusion X d e a := by
  dsimp only [inclusion]
  rw [← Category.assoc, X.opcyclesMap_fromOpcycles _ _ _ _
    (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) rfl (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) rfl
    _ (𝟙 _) d (by simp) (by simp),
    (X.H d).map_id, Category.comp_id]

private theorem imageAt_mono : Monotone (imageAt X d e) := by
  intro a b hab
  rintro _ ⟨x, rfl⟩
  rw [← inclusion_comp X d e hab]
  exact ⟨_, rfl⟩

private theorem interval_quotient {a b : EInt} (h : a ≤ b) :
    Nonempty (X.E (homOfLE bot_le) (homOfLE h) (homOfLE le_top) (d - 1) d (d + 1) ≅
      ModuleCat.of R (imageAt X d e b ⧸
        (imageAt X d e a).comap (imageAt X d e b).subtype)) := by
  have : Mono (inclusion X d e b) := by
    dsimp only [inclusion]
    infer_instance
  exact quotient_of_images _
    (X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact (homOfLE bot_le) (homOfLE h)
      (homOfLE le_top) (homOfLE bot_le) (homOfLE le_top) rfl rfl (d - 1) d (d + 1))
    _ (inclusion X d e b) (inclusion_comp X d e h)

variable [X.IsFirstQuadrant]

private theorem imageAt_bot (b : EInt) (hb : b ≤ (0 : ℤ)) :
    imageAt X d e b = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  have hz := X.isZero_opcycles (homOfLE bot_le) (homOfLE (le_top : b ≤ ⊤)) d
    (X.isZero₁_of_isFirstQuadrant ⊥ b bot_le hb d)
  exact congrArg ModuleCat.Hom.hom (hz.eq_of_src (inclusion X d e b) 0)

private theorem imageAt_top (b : EInt) (hb : d < b) :
    imageAt X d e b = ⊤ := by
  have := X.isIso_fromOpcycles (homOfLE bot_le) (homOfLE (le_top : b ≤ ⊤))
    (homOfLE bot_le) rfl d (X.isZero₂_of_isFirstQuadrant b ⊤ le_top d hb)
  have : Epi (inclusion X d e b) := by
    dsimp only [inclusion]
    infer_instance
  exact LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp this)

end Filtration

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. No differential
can enter or leave bidegree `(i,j)` on or after page `i+j+2`. -/
public theorem stable_differentials (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{v} R))
    (i j : ℕ) (r : ℤ) (hr : (i : ℤ) + j + 2 ≤ r) (b : ℕ × ℕ) :
    (E.page r (by omega)).d (i,j) b = 0 ∧ (E.page r (by omega)).d b (i,j) = 0 := by
  constructor <;> apply HomologicalComplex.shape <;>
    simp only [ComplexShape.spectralSequenceNat_rel_iff] <;> omega

section Pages

variable (X : Abelian.SpectralObject (ModuleCat.{v} R) EInt) [X.IsFirstQuadrant]

private theorem stable_interval (i j : ℕ) (d r : ℤ) (hd : d = i + j) (hr : d + 2 ≤ r) :
    Nonempty ((X.E₂SpectralSequenceNat.page r).X (i, j) ≅
      X.E (homOfLE bot_le)
        (homOfLE (show ((j : ℤ) : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))
        (homOfLE le_top) (d - 1) d (d + 1)) := by
  let a : EInt := (j - r + 2 : ℤ)
  let b : EInt := (j : ℤ)
  let c : EInt := (j + 1 : ℤ)
  let z : EInt := (j + r - 1 : ℤ)
  have ha : a ≤ (0 : ℤ) := WithBotTop.coe_le_coe.mpr (by omega)
  have hz : (d - 1 : ℤ) < z := WithBotTop.coe_lt_coe.mpr (by omega)
  have hab : a ≤ b := WithBotTop.coe_le_coe.mpr (by omega)
  have hbc : b ≤ c := WithBotTop.coe_le_coe.mpr (by omega)
  have hcz : c ≤ z := WithBotTop.coe_le_coe.mpr (by omega)
  exact ⟨X.spectralSequencePageXIso coreE₂CohomologicalNat r (by omega) (i, j)
    a b c z rfl rfl rfl rfl (d - 1) d (d + 1) hd ≪≫
    (X.isoMapFourδ₁Toδ₀' ⊥ a b c z bot_le hab hbc hcz (d - 1) d (d + 1)
      (X.isZero₁_of_isFirstQuadrant ⊥ a bot_le ha _)).symm ≪≫
    X.isoMapFourδ₄Toδ₃' ⊥ b c z ⊤ bot_le hbc hcz le_top (d - 1) d (d + 1)
      (X.isZero₂_of_isFirstQuadrant z ⊤ le_top _ hz)⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. For a first quadrant spectral
object in modules, the second page is the cohomology of the one-step intervals.
The images of the lower truncations filter any given model of the full interval.
In degree `d`, all pages from `d + 2` onward give its successive quotients. -/
public theorem firstQuadrant_abutment
    (M : ℕ → ModuleCat.{v} R)
    (e : ∀ d : ℕ, Nonempty ((X.H d).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅ M d)) :
    (∀ i j : ℕ, Nonempty ((X.E₂SpectralSequenceNat.page 2).X (i,j) ≅
      (X.H (i + j)).obj (mk₁ (homOfLE
        (show ((j : ℤ) : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))))) ∧
    ∀ d : ℕ, ∃ F : ℕ → Submodule R (M d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
      ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
        Nonempty ((X.E₂SpectralSequenceNat.page r (by omega)).X (i,j) ≅
          ModuleCat.of R (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  constructor
  · intro i j
    exact ⟨X.spectralSequenceFirstPageXIso coreE₂CohomologicalNat (i, j)
      _ _ rfl rfl _ rfl⟩
  intro d
  obtain ⟨u⟩ := e d
  let F := fun i : ℕ => imageAt X d u ((d + 1 - i : ℤ) : EInt)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact imageAt_mono X d u (WithBotTop.coe_le_coe.mpr (by omega))
  · exact imageAt_top X d u _ (WithBotTop.coe_lt_coe.mpr (by omega))
  · exact imageAt_bot X d u _ (WithBotTop.coe_le_coe.mpr (by omega))
  · intro i j hij r hr
    obtain ⟨v⟩ := stable_interval X i j d r (by omega) hr
    have h₀ : F i = imageAt X d u (j + 1 : ℤ) :=
      congrArg (fun k : ℤ => imageAt X d u k) (show (d + 1 - i : ℤ) = j + 1 by omega)
    have h₁ : F (i + 1) = imageAt X d u (j : ℤ) :=
      congrArg (fun k : ℤ => imageAt X d u k) (show (d + 1 - ↑(i+1) : ℤ) = j by omega)
    rw [h₀, h₁]
    exact ⟨v ≪≫ (interval_quotient X d u
      (show ((j : ℤ) : EInt) ≤ ((j+1 : ℤ) : EInt) by simp)).some⟩

end Pages

end Masullo.ADIV.Interpolation.HodgeTateSpectral
