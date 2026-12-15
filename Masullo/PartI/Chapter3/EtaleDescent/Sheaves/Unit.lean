module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! §I.1.6.4. Detection of the unit by degree-zero cohomology of ℐ-algebras. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.ChainAlgebra

open CategoryTheory Limits HomologicalComplex

local notation "eI" => FintypeCat.of (Fin 0)
local notation "oI" => FintypeCat.of (Fin 1)
local notation "dI" => FintypeCat.of (Sum (Fin 1) (Fin 1))
variable {R : CommRingCat.{0}}

section Classes

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ}

private lemma mem_cycle (x : K.X 0) (hx : K.d 0 1 x = 0) : x ∈ (K.sc 0).g.hom.ker := by
  change K.d 0 ((ComplexShape.up ℤ).next 0) x = 0
  rw [CochainComplex.next]
  exact hx

private def cyc (K : CochainComplex (ModuleCat.{0} R) ℤ) (x : K.X 0)
    (hx : K.d 0 1 x = 0) : K.cycles 0 :=
  (K.sc 0).moduleCatCyclesIso.inv ⟨x, mem_cycle x hx⟩

private lemma cyc_val (x : K.X 0) (hx : K.d 0 1 x = 0) : K.iCycles 0 (cyc K x hx) = x :=
  ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_iCycles ⟨x, mem_cycle x hx⟩

private def cl (K : CochainComplex (ModuleCat.{0} R) ℤ) (x : K.X 0)
    (hx : K.d 0 1 x = 0) : K.homology 0 := K.homologyπ 0 (cyc K x hx)

private lemma cl_val (x : K.X 0) (hx : K.d 0 1 x = 0) :
    K.homologyι 0 (cl K x hx) = K.pOpcycles 0 x := by
  have h := ConcreteCategory.congr_hom (K.homology_π_ι 0) (cyc K x hx)
  exact h.trans (congrArg (fun z => K.pOpcycles 0 z) (cyc_val x hx))

private lemma rep (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : K.homology 0) :
    ∃ (x : K.X 0) (hx : K.d 0 1 x = 0), cl K x hx = a := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance a
  let x := K.iCycles 0 z
  have hx : K.d 0 1 x = 0 := ConcreteCategory.congr_hom (K.iCycles_d 0 1) z
  refine ⟨x, hx, congrArg (fun z => K.homologyπ 0 z) ?_⟩
  exact (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance (cyc_val x hx)

private lemma cl_map (f : K ⟶ L) (x : K.X 0) (hx : K.d 0 1 x = 0)
    (y : L.X 0) (hy : L.d 0 1 y = 0) (he : f.f 0 x = y) :
    homologyMap f 0 (cl K x hx) = cl L y hy := by
  apply (ModuleCat.mono_iff_injective (L.homologyι 0)).mp inferInstance
  refine (ConcreteCategory.congr_hom (homologyι_naturality f 0) (cl K x hx)).trans ?_
  rw [ConcreteCategory.comp_apply, cl_val, cl_val]
  exact (ConcreteCategory.congr_hom (p_opcyclesMap f 0) x).trans
    (congrArg (fun z => L.pOpcycles 0 z) he)

private lemma cl_dvd (r : R) (x y : K.X 0) (hx : K.d 0 1 x = 0) (hy : K.d 0 1 y = 0) :
    cl K x hx = r • cl K y hy ↔ ∃ z : K.X (-1), K.d (-1) 0 z = x - r • y := by
  rw [← ((ModuleCat.mono_iff_injective (K.homologyι 0)).mp inferInstance).eq_iff,
    cl_val, map_smul, cl_val, ← map_smul]
  refine ((K.sc 0).moduleCat_pOpcycles_eq_iff x (r • y)).trans ?_
  change (∃ z, K.d ((ComplexShape.up ℤ).prev 0) 0 z = x - r • y) ↔ _
  rw [CochainComplex.prev]
  rfl

end Classes

section Product

variable (A : ChainAlgebra R)

private def toOne : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty

private def unitCycle : (A.level oI).X 0 :=
  (A.rename (I := eI) (J := oI) toOne).f 0 A.unit

private lemma closed_map {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
    (x : K.X 0) (hx : K.d 0 1 x = 0) : L.d 0 1 (f.f 0 x) = 0 :=
  (ConcreteCategory.congr_hom (f.comm 0 1) x).trans
    ((congrArg (fun z => f.f 1 z) hx).trans (map_zero (f.f 1).hom))

private lemma closed_unit : (A.level oI).d 0 1 (unitCycle A) = 0 :=
  closed_map _ _ A.laws.unit_closed

/-- The image of the closed algebra unit in the cohomology of the singleton level. -/
def unitClass : (A.level oI).homology 0 := cl _ (unitCycle A) (closed_unit A)

/-- A morphism of ℐ-algebras takes the singleton unit class to the singleton unit class. -/
theorem unitClass_natural {A B : ChainAlgebra R} (f : Hom A B) :
    homologyMap (f.app oI) 0 A.unitClass = B.unitClass := by
  apply cl_map
  exact (ConcreteCategory.congr_hom (congrArg (fun φ => φ.f 0)
    (f.natural (I := eI) (J := oI) toOne)) A.unit).trans
      (congrArg (fun z => (B.rename (I := eI) (J := oI) toOne).f 0 z) f.unit)

private def rightInclusion : Fin 1 ↪ Sum (Fin 1) (Fin 1) :=
  (Equiv.emptySum (Fin 0) (Fin 1)).symm.toEmbedding.trans
    (toOne.sumMap (Function.Embedding.refl _))

private lemma unit_product (x : (A.level oI).X 0) :
    A.mul oI oI 0 0 (unitCycle A) x =
      (A.rename (I := oI) (J := dI) rightInclusion).f 0 x := by
  let ι := toOne.sumMap (Function.Embedding.refl (Fin 1))
  let e := Equiv.emptySum (Fin 0) (Fin 1)
  let E := FintypeCat.of (Sum (Fin 0) (Fin 1))
  have h := A.laws.natural (I := eI) (J := oI) (K := oI) (L := oI)
    toOne (Function.Embedding.refl _) 0 0 A.unit x
  rw [A.rename_id, HomologicalComplex.id_f, ModuleCat.id_apply] at h
  have hu : (A.rename (I := E) (J := oI) e.toEmbedding).f 0 (A.mul eI oI 0 0 A.unit x) = x :=
    eq_of_heq (A.laws.left_unit oI 0 x)
  have hc : (A.rename (I := E) (J := oI) e.toEmbedding) ≫
      A.rename (I := oI) (J := dI) rightInclusion = A.rename (I := E) (J := dI) ι := by
    rw [← A.rename_comp]
    have he : e.toEmbedding.trans rightInclusion = ι := by
      ext i
      change ι (e.symm (e i)) = ι i
      rw [Equiv.symm_apply_apply]
    rw [he]
  refine h.symm.trans ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun φ => φ.f 0) hc.symm)
    (A.mul eI oI 0 0 A.unit x)).trans
      (congrArg (fun z => (A.rename (I := oI) (J := dI) rightInclusion).f 0 z) hu)

private lemma mul_d (x : (A.level oI).X 0) (hx : (A.level oI).d 0 1 x = 0)
    (z : (A.level oI).X (-1)) :
    (A.level dI).d (-1) 0 (A.mul oI oI (-1) 0 z x) =
      A.mul oI oI 0 0 ((A.level oI).d (-1) 0 z) x := by
  have h := A.laws.leibniz oI oI (-1) 0 z x
  change (A.level oI).d 0 (0+1) x = 0 at hx
  simp only [hx, map_zero, smul_zero, add_zero] at h
  exact h

private lemma mul_closed (x y : (A.level oI).X 0) (hx : (A.level oI).d 0 1 x = 0)
    (hy : (A.level oI).d 0 1 y = 0) :
    (A.level dI).d 0 1 (A.mul oI oI 0 0 y x) = 0 := by
  have h := A.laws.leibniz oI oI 0 0 y x
  change (A.level oI).d 0 (0+1) x = 0 at hx
  change (A.level oI).d 0 (0+1) y = 0 at hy
  simp only [hx, hy, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at h
  exact h

end Product

/-- If the unit is divisible by a scalar, every degree-zero class is divisible by it.
Multiply at two independent indices and use the positive quasi-isomorphism from the singleton. -/
theorem divisible_of_unitClass (A : ChainAlgebra R) (r : R)
    (h : ∃ y, A.unitClass = r • y) (a : (A.level oI).homology 0) :
    ∃ b, a = r • b := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨y, hy, rfl⟩ := rep _ b
  obtain ⟨x, hx, rfl⟩ := rep _ a
  obtain ⟨z, hz⟩ := (cl_dvd r _ _ (closed_unit A) hy).mp hb
  let f := A.rename (I := oI) (J := dI) rightInclusion
  have hf : QuasiIso f := A.positive (I := oI) (J := dI) rightInclusion ⟨(0 : Fin 1)⟩
  have hi : IsIso (homologyMap f 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hf 0)
  let w := cl _ _ (mul_closed A x y hx hy)
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective (homologyMap f 0)).mp inferInstance w
  refine ⟨v, (ModuleCat.mono_iff_injective (homologyMap f 0)).mp inferInstance ?_⟩
  rw [map_smul, hv, cl_map f x hx _ (closed_map f x hx) rfl]
  refine (cl_dvd r _ _ _ (mul_closed A x y hx hy)).mpr ⟨A.mul oI oI (-1) 0 z x, ?_⟩
  rw [mul_d A x hx, hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    unit_product]

end Masullo.ADII.Higher.ChainAlgebra
