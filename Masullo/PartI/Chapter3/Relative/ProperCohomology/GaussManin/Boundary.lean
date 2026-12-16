module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Contraction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete I.3.5.5.2, p. 109. The ordinary directional connecting
operator on the cohomology of the relative de Rham complex of a chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

section Representatives

variable {B : Type} [CommRing B] (K : CochainComplex (ModuleCat.{0} B) ℕ) (n : ℕ)

/-- An explicit cycle representing a class in the categorical homology. -/
@[expose] def Represents (x : K.X n) (a : K.homology n) : Prop :=
  ∃ z : K.cycles n, K.iCycles n z = x ∧ K.homologyπ n z = a

theorem represents_of_closed (x : K.X n) (hx : K.d n (n+1) x = 0) :
    ∃ a, Represents K n x a := by
  have h : x ∈ (K.sc n).g.hom.ker := by
    change K.d n ((ComplexShape.up ℕ).next n) x = 0
    rwa [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
  let z := (K.sc n).moduleCatCyclesIso.inv ⟨x,h⟩
  exact ⟨_, z, ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles ⟨x,h⟩, rfl⟩

variable {K n} {x y : K.X n} {a b : K.homology n}

theorem Represents.closed (h : Represents K n x a) : K.d n (n+1) x = 0 := by
  obtain ⟨z,rfl,-⟩ := h
  exact ConcreteCategory.congr_hom (K.iCycles_d n (n+1)) z

theorem Represents.sub (h : Represents K n x a) (k : Represents K n y b) :
    Represents K n (x-y) (a-b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z-w,map_sub (K.iCycles n).hom z w,map_sub (K.homologyπ n).hom z w⟩

theorem Represents.add (h : Represents K n x a) (k : Represents K n y b) :
    Represents K n (x+y) (a+b) := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z+w,map_add (K.iCycles n).hom z w,map_add (K.homologyπ n).hom z w⟩

private theorem Represents.zero_iff (h : Represents K n x a) :
    a = 0 ↔ ∃ t, K.d ((ComplexShape.up ℕ).prev n) n t = x := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [← ((ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance).eq_iff,
    map_zero, ← ModuleCat.comp_apply, K.homology_π_ι, ModuleCat.comp_apply]
  exact (K.sc n).moduleCat_pOpcycles_eq_zero_iff _

private theorem Represents.zero_succ {x : K.X (n+1)} {a : K.homology (n+1)}
    (h : Represents K (n+1) x a) : a = 0 ↔ ∃ t, K.d n (n+1) t = x := by
  rw [h.zero_iff, (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]

end Representatives

variable (E) (n : ℕ)
local notation "DR" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

/-- Paper: Complete I.3.5.5.2, p. 109. Lift a relative cycle to absolute
forms, differentiate, and read off the ith coefficient modulo F². -/
@[expose] def Connects (i : Fin d) (a b : (DR).homology n) : Prop :=
  ∃ x : Ω[E,n], Represents (DR) n (project n E x) a ∧
    Represents (DR) n (component F E n i (deRhamDifferential (A := ℤ) n x)) b

theorem connects_exists (i : Fin d) (a : (DR).homology n) :
    ∃ b, Connects F E n i a b := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((DR).homologyπ n)).mp inferInstance a
  obtain ⟨x,hx⟩ := project_surjective E n ((DR).iCycles n z)
  have h : Represents (DR) n (project n E x) ((DR).homologyπ n z) := ⟨z,hx.symm,rfl⟩
  have hz : project (n+1) E (deRhamDifferential (A := ℤ) n x) = 0 := by
    rw [project_d]
    have e := h.closed
    rw [deRhamComplex_d] at e
    exact e
  have he := component_d F E n i _ hz
  rw [deRhamDifferential_comp_self, map_zero, eq_comm, neg_eq_zero] at he
  obtain ⟨b,hb⟩ := represents_of_closed (DR) n
    (component F E n i (deRhamDifferential (A := ℤ) n x)) (by rw [deRhamComplex_d]; exact he)
  exact ⟨b,x,h,hb⟩

private theorem project_zero_injective : Function.Injective (project 0 E) := by
  have : Algebra.Smooth R E.obj := E.property
  obtain ⟨s,hs⟩ := (KaehlerDifferential.map ℤ R E.obj E.obj).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (map_surjective ℤ R E.obj))
  have h : (exteriorPower.map 0 s).comp (project 0 E) = LinearMap.id := by
    rw [project, ← exteriorPower.map_comp]
    apply LinearMap.ext_on (exteriorPower.ιMulti_span E.obj 0 (Ω[E.obj⁄ℤ]))
    rintro _ ⟨a,rfl⟩
    rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply]
    exact congrArg _ (funext fun i => Fin.elim0 i)
  exact Function.LeftInverse.injective (g := exteriorPower.map 0 s) (fun x => LinearMap.congr_fun h x)

private theorem connects_zero (i : Fin d) (b : (DR).homology n)
    (h : Connects F E n i 0 b) : b = 0 := by
  obtain ⟨x,hx,hb⟩ := h
  cases n with
  | zero =>
    obtain ⟨t,ht⟩ := hx.zero_iff.mp rfl
    have h0 := (DR).shape ((ComplexShape.up ℕ).prev 0) 0
      (by change ¬ _ + 1 = (0 : ℕ); omega)
    rw [h0] at ht
    have hz : project 0 E x = 0 := ht.symm
    have e := project_zero_injective E (hz.trans (map_zero _).symm)
    subst x
    apply hb.zero_iff.mpr
    exact ⟨0, (map_zero ((DR).d _ _).hom).trans (by rw [map_zero, map_zero]; rfl)⟩
  | succ n =>
    obtain ⟨t,ht⟩ := hx.zero_succ.mp rfl
    obtain ⟨w,hw⟩ := project_surjective E n t
    have hy : project (n+1) E (x - deRhamDifferential (A := ℤ) n w) = 0 := by
      rw [map_sub, project_d, hw, sub_eq_zero]
      rw [deRhamComplex_d] at ht
      exact ht.symm
    have e := component_d F E n i _ hy
    rw [map_sub, deRhamDifferential_comp_self, sub_zero] at e
    apply hb.zero_succ.mpr
    refine ⟨-component F E n i (x - deRhamDifferential (A := ℤ) n w), ?_⟩
    rw [deRhamComplex_d]
    exact (map_neg (deRhamDifferential (A := R) n) _).trans e.symm

theorem connects_unique (i : Fin d) (a b c : (DR).homology n)
    (h : Connects F E n i a b) (k : Connects F E n i a c) : b = c := by
  obtain ⟨x,hx,hy⟩ := h
  obtain ⟨y,hx',hy'⟩ := k
  apply sub_eq_zero.mp
  apply connects_zero F E n i
  refine ⟨x-y,?_,?_⟩
  · rw [map_sub, ← sub_self a]
    exact hx.sub hx'
  · rw [map_sub, map_sub]
    exact hy.sub hy'

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The directional connecting
homomorphism on ordinary relative de Rham cohomology of a chart. -/
def boundary (i : Fin d) : (DR).homology n →+ (DR).homology n where
  toFun a := (connects_exists F E n i a).choose
  map_zero' := connects_zero F E n i _ (connects_exists F E n i 0).choose_spec
  map_add' a b := by
    apply connects_unique F E n i (a+b) _ _ (connects_exists F E n i (a+b)).choose_spec
    obtain ⟨x,hx,hy⟩ := (connects_exists F E n i a).choose_spec
    obtain ⟨y,hx',hy'⟩ := (connects_exists F E n i b).choose_spec
    refine ⟨x+y,?_,?_⟩
    · rw [map_add]
      exact hx.add hx'
    · rw [map_add, map_add]
      exact hy.add hy'

theorem boundary_eq (i : Fin d) (a b : (DR).homology n) (h : Connects F E n i a b) :
    boundary F E n i a = b :=
  connects_unique F E n i a _ b (connects_exists F E n i a).choose_spec h

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
