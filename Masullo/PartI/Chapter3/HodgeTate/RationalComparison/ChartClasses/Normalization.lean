module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ConcreteCategory
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Diagonal

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2932–2936, 3040–3060).
Complete, Theorem I.3.1.3.1, pp. 76–77 (1:thm:hab-rat, lines 5632–5636, 5732–5752).

Apply the normalization projector of §7 to the *full* alternating coface complex.
Its surjectivity on cohomology supplies normalized representatives. Its action
on primitives detects exactly the relations among those representatives.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.Coface

open CategoryTheory AlgebraicTopology HomologicalComplex
open scoped Simplicial

variable {R : Type} [CommRing R]

section Classes

variable (C : CochainComplex (ModuleCat.{0} R) ℕ) {n : ℕ}

/-- The ordinary cohomology class of a cocycle of a nonnegative complex. -/
def cls (n : ℕ) (z : C.X n) (hz : C.d n (n+1) z = 0) : C.homology n :=
  C.homologyπ n (C.cyclesMk z (n+1) (by simp) hz)

/-- The inclusion into the cokernel sends the class to the residue of the given cochain. -/
theorem ι_cls (z : C.X n) (hz : C.d n (n+1) z = 0) :
    C.homologyι n (cls C n z hz) = C.pOpcycles n z := by
  rw [cls, ← ModuleCat.comp_apply, homology_π_ι, ModuleCat.comp_apply]
  exact congrArg (C.pOpcycles n) (show C.iCycles n (C.cyclesMk z (n+1) (by simp) hz) = z
    from C.i_cyclesMk z (n+1) (by simp) hz)

private theorem cls_eq_zero (z : C.X n) (hz : C.d n (n+1) z = 0) :
    cls C n z hz = 0 ↔ ∃ x : C.X ((ComplexShape.up ℕ).prev n),
      C.d ((ComplexShape.up ℕ).prev n) n x = z := by
  rw [← (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance |>.eq_iff,
    ι_cls, map_zero]
  exact (C.sc n).moduleCat_pOpcycles_eq_zero_iff z

/-- A degree-zero cocycle has zero class precisely when it vanishes. -/
theorem cls_zero_iff (z : C.X 0) (hz : C.d 0 1 z = 0) :
    cls C 0 z hz = 0 ↔ z = 0 := by
  rw [cls_eq_zero, CochainComplex.prev_nat_zero, C.shape 0 0 (by decide)]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- In positive degrees a cocycle has zero class precisely when it has a primitive. -/
theorem cls_succ_iff (z : C.X (n+1)) (hz : C.d (n+1) (n+2) z = 0) :
    cls C (n+1) z hz = 0 ↔ ∃ x : C.X n, C.d n (n+1) x = z := by
  rw [cls_eq_zero, CochainComplex.prev_nat_succ]

end Classes

variable (X : CosimplicialObject (ModuleCat.{0} R)) {n : ℕ}
local notation "C" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X)

/-- In degree zero no vanishing conditions are imposed. In positive degree
we take the joint kernel of all codegeneracies. -/
@[expose] def Normalized : (n : ℕ) → X.obj ⦋n⦌ → Prop
  | 0, _ => True
  | n+1, z => ∀ i : Fin (n+1), X.σ i z = 0

private theorem projected (p : C ⟶ C) (hp : ∀ n (i : Fin (n+1)), p.f (n+1) ≫ X.σ i = 0)
    (z : (C).X n) : Normalized X n (p.f n z) := by
  cases n with
  | zero => trivial
  | succ n => exact fun i => ConcreteCategory.congr_hom (hp n i) z

/-- Every class of the alternating complex has a representative killed by
the codegeneracies. This uses surjectivity of the projector on cohomology. -/
theorem exists_normalized (n : ℕ) (y : (C).homology n) :
    ∃ (z : (C).X n) (hz : (C).d n (n+1) z = 0), Normalized X n z ∧ cls C n z hz = y := by
  obtain ⟨p, hq, hp, _, _⟩ := Descent.exists_normalization_projector X
  have hi : IsIso (homologyMap p n) :=
    (quasiIsoAt_iff_isIso_homologyMap p n).mp ((quasiIso_iff p).mp hq n)
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap p n)).mp inferInstance y
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((C).homologyπ n)).mp inferInstance b
  let z := cyclesMap p n a
  have hz : (C).d n (n+1) ((C).iCycles n z) = 0 := ConcreteCategory.congr_hom ((C).iCycles_d _ _) z
  refine ⟨_, hz, ?_, ?_⟩
  · change Normalized X n ((C).iCycles n (cyclesMap p n a))
    rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]
    exact projected X p hp _
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (homologyπ_naturality p n) a).symm
    rw [cls]
    apply congrArg ((C).homologyπ n)
    exact (ModuleCat.mono_iff_injective ((C).iCycles n)).mp inferInstance
      ((C).i_cyclesMk _ _ _ _)

/-- If a normalized cochain is a boundary in the full complex, it admits
a normalized primitive in the preceding degree, including degree zero. -/
theorem normalized_primitive (z : (C).X (n+1)) (hz : Normalized X (n+1) z)
    (x : (C).X n) (hx : (C).d n (n+1) x = z) :
    ∃ w : (C).X n, Normalized X n w ∧ (C).d n (n+1) w = z := by
  obtain ⟨p, _, hp, _, hfix⟩ := Descent.exists_normalization_projector X
  let f : ModuleCat.of R R ⟶ X.obj ⦋n+1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z)
  have hf (i : Fin (n+1)) : f ≫ X.σ i = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (map_smul (X.σ i).hom (r : R) z).trans
      ((congrArg ((r : R) • ·) (hz i)).trans (smul_zero _))
  refine ⟨p.f n x, projected X p hp x, ?_⟩
  rw [← ModuleCat.comp_apply, p.comm, ModuleCat.comp_apply, hx]
  have e : f 1 = z := one_smul R z
  exact (congrArg (p.f (n+1)) e.symm).trans
    ((ConcreteCategory.congr_hom (hfix n f hf) 1).trans e)

end Masullo.ADII.Hab.PowerDescent.Coface
