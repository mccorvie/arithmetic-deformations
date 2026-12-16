module

public import Masullo.PartI.Chapter1.Jackson.PolynomialComplex
public import Masullo.GeneralBases.Sec5
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Complete I.3.5.5.1. Exterior powers of the index set of a family of
commuting operators on a cochain complex. The first index is exterior
degree, and the second one will be normalized nerve degree. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory HomologicalComplex Limits
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "single" => CochainComplex.single₀
variable {T : Type} [CommRing T]
variable {e : ℕ}

section
variable {M N : ModuleCat.{0} T} {K : CochainComplex (ModuleCat.{0} T) ℕ}

/-- Exactness criterion for an augmentation, phrased on coefficients. -/
theorem augmented_iff (f : (single _).obj M ⟶ K) :
    QuasiIso f ↔
      ((∀ x : K.X 0, K.d 0 1 x = 0 → ∃ y : M, f.f 0 y = x) ∧ Function.Injective (f.f 0)) ∧
      (∀ n (x : K.X (n+1)), K.d (n+1) (n+2) x = 0 → ∃ y, K.d n (n+1) y = x) := by
  have h₀ : QuasiIsoAt f 0 ↔
      (∀ x : K.X 0, K.d 0 1 x = 0 → ∃ y : M, f.f 0 y = x) ∧ Function.Injective (f.f 0) := by
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
      (K.shape _ _ (by decide)), ShortComplex.moduleCat_exact_iff, ModuleCat.mono_iff_injective]
    rfl
  have hs (n : ℕ) : QuasiIsoAt f (n+1) ↔
      ∀ x : K.X (n+1), K.d (n+1) (n+2) x = 0 → ∃ y, K.d n (n+1) y = x := by
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    rfl
  constructor
  · intro hf
    exact ⟨h₀.mp (hf.quasiIsoAt 0), fun n => (hs n).mp (hf.quasiIsoAt _)⟩
  · rintro ⟨h, h'⟩
    constructor
    rintro (_ | n)
    · exact h₀.mpr h
    · exact (hs n).mpr (h' n)

variable (ι : Type)

/-- Coordinatewise map of modules. -/
@[expose] def copies (g : M ⟶ N) : ModuleCat.of T (ι → M) ⟶ ModuleCat.of T (ι → N) :=
  ModuleCat.ofHom (LinearMap.pi fun i => g.hom.comp (LinearMap.proj i))

/-- The horizontal complex with a copy for each increasing tuple. -/
@[expose] def family (K : CochainComplex (ModuleCat.{0} T) ℕ) :
    CochainComplex (ModuleCat.{0} T) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of T (ι → K.X n))
    (fun n => copies ι (K.d n (n+1))) (fun n => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => funext fun i =>
        ConcreteCategory.congr_hom (K.d_comp_d n (n+1) (n+2)) (x i))

theorem family_d (n : ℕ) : (family ι K).d n (n+1) = copies ι (K.d n (n+1)) :=
  CochainComplex.of_d _ (fun j => copies ι (K.d j (j+1))) n

/-- Apply the given coefficient augmentation on each exterior symbol. -/
def familyMap (f : (single _).obj M ⟶ K) :
    (single _).obj (ModuleCat.of T (ι → M)) ⟶ family ι K :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨copies ι (f.f 0), by
    rw [family_d]
    have h : f.f 0 ≫ K.d 0 1 = 0 := (f.comm 0 1).trans (by
      rw [show ((single _).obj M).d 0 1 = 0 from rfl, zero_comp])
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => funext fun i => ConcreteCategory.congr_hom h (x i)⟩

theorem familyMap_apply (f : (single _).obj M ⟶ K) (x : ι → M) (i : ι) :
    (familyMap ι f).f 0 x i = f.f 0 (x i) := by
  erw [familyMap, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Exactness of the
augmented horizontal complex passes to every exterior degree. -/
theorem familyMap_quasiIso (f : (single _).obj M ⟶ K) (hf : QuasiIso f) :
    QuasiIso (familyMap ι f) := by
  obtain ⟨⟨hz,hi⟩,hs⟩ := (augmented_iff f).mp hf
  refine (augmented_iff _).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [family_d] at hx
    choose y hy using fun i => hz (x i) (congrFun hx i)
    exact ⟨y, funext fun i => (familyMap_apply ι f y i).trans (hy i)⟩
  · intro x y h
    exact funext fun i => hi ((familyMap_apply ι f x i).symm.trans
      ((congrFun h i).trans (familyMap_apply ι f y i)))
  · intro n x hx
    rw [family_d] at hx
    rw [family_d]
    choose y hy using fun i => hs n (x i) (congrFun hx i)
    exact ⟨y, funext hy⟩

end

section

variable {M N : ModuleCat.{0} T}
local notation "I[" p "]" => Fin p ↪o Fin e

/-- Exterior differential for a family of linear operators. -/
@[expose] def wedge (D : Fin e → (M ⟶ M)) (p : ℕ) :
    ModuleCat.of T (I[p] → M) ⟶ ModuleCat.of T (I[p+1] → M) :=
  ModuleCat.ofHom (LinearMap.pi fun I => ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
    ((D (I j)).hom.comp (LinearMap.proj (j.succAboveOrderEmb.trans I))))

theorem wedge_apply (D : Fin e → (M ⟶ M)) (p : ℕ) (x : I[p] → M) (I : I[p+1]) :
    wedge D p x I = ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
      D (I j) (x (j.succAboveOrderEmb.trans I)) := by
  change (wedge D p).hom x I = _
  simp only [wedge, ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem wedge_natural (D : Fin e → (M ⟶ M)) (D' : Fin e → (N ⟶ N))
    (f : M ⟶ N) (hf : ∀ i, D i ≫ f = f ≫ D' i) (p : ℕ) :
    wedge D p ≫ copies I[p+1] f = copies I[p] f ≫ wedge D' p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change f.hom (wedge D p x I) = wedge D' p (fun i => f (x i)) I
  rw [wedge_apply, wedge_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^j.val • ·) (ConcreteCategory.congr_hom (hf (I j)) _)

section
variable [Algebra S T]
local notation "U" => ModuleCat.restrictScalars (algebraMap S T)
local notation "Ds(" D ")" => (fun j => ModuleCat.Hom.hom (CategoryTheory.Functor.map (U) (D j)))

private theorem wedge_restrict (D : Fin e → (M ⟶ M)) (p : ℕ) (x : I[p] → M) :
    wedge D p x = jacksonDifferential (A := (U).obj M) Ds(D) p x := by
  funext I
  rw [wedge_apply]
  have h : jacksonDifferential (A := (U).obj M) Ds(D) p x I =
      ∑ j : Fin (p+1), (((-1 : ℤ)^j.val) •
        (((U).map (D (I j))).hom.comp (LinearMap.proj (R := S)
          (φ := fun _ => (U).obj M) (j.succAboveOrderEmb.trans I)))) x :=
    LinearMap.sum_apply _ _ _
  exact h.symm

private theorem wedge_sq (D : Fin e → (M ⟶ M))
    (hD : ∀ i j, Function.Commute (D i) (D j)) (p : ℕ) :
    wedge D p ≫ wedge D (p+1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change wedge D (p+1) (wedge D p x) = 0
  exact (congrArg (wedge D (p+1)) (wedge_restrict D p x)).trans
    ((wedge_restrict D (p+1) _).trans
      (LinearMap.congr_fun (jacksonDifferential_sq (A := (U).obj M) Ds(D) hD p) x))
end

variable {K : CochainComplex (ModuleCat.{0} T) ℕ} (D : Fin e → (K ⟶ K))

/-- Differential along the exterior direction with cochain coefficients. -/
def exteriorStep (p : ℕ) : family I[p] K ⟶ family I[p+1] K := by
  refine CochainComplex.ofHom (fun n => wedge (fun i => (D i).f n) p) (fun n => ?_)
  rw [family_d, family_d]
  exact (wedge_natural _ _ _ (fun i => (D i).comm _ _) p).symm

theorem exteriorStep_f (p n : ℕ) :
    (exteriorStep D p).f n = wedge (fun i => (D i).f n) p := by rfl

variable [Algebra S T]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The first quadrant
double complex of increasing fibre symbols on commuting cochain operators. -/
@[expose] def exterior (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n)) :
    HomologicalComplex₂ (ModuleCat.{0} T) upN upN :=
  CochainComplex.of (fun p => family I[p] K) (exteriorStep D) (fun p => by
    apply HomologicalComplex.hom_ext
    intro n
    rw [comp_f, zero_f, exteriorStep_f, exteriorStep_f]
    exact wedge_sq _ (fun i j => hD i j n) p)

theorem exterior_d (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n)) (p : ℕ) :
    (exterior D hD).d p (p+1) = exteriorStep D p :=
  CochainComplex.of_d _ (exteriorStep D) p

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
