module

public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–956).

For the descent comparison, factor a map of nonnegative cochain complexes by
adjoining to its source the disks on the terms of its target. Only two disks
meet each positive degree, so binary biproducts suffice.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent

open CategoryTheory Limits
open scoped ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section Disks

variable (L : CochainComplex C ℕ)

@[implicit_reducible] private def previous : ℕ → C
  | 0 => 0
  | n + 1 => L.X n

/-- The first summand maps identically to the second summand in the next degree. -/
private def diskDifferential (n : ℕ) : L.X n ⊞ previous L n ⟶ L.X (n + 1) ⊞ L.X n :=
  biprod.fst ≫ biprod.inr

/-- The locally finite sum of the disks on the objects `L.X n` in degrees `n` and `n + 1`. -/
@[implicit_reducible] private def disks : CochainComplex C ℕ :=
  CochainComplex.of (fun n => L.X n ⊞ previous L n) (diskDifferential L)
    (fun _ => by
      dsimp only [diskDifferential]
      erw [Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero])

private lemma disks_d (n : ℕ) :
    (disks L).d n (n + 1) = biprod.fst ≫ biprod.inr :=
  CochainComplex.of_d (fun i => L.X i ⊞ previous L i) (diskDifferential L) n

private def previousMap : ∀ n, previous L n ⟶ L.X n
  | 0 => 0
  | n + 1 => L.d n (n + 1)

private lemma previousMap_d (n : ℕ) : previousMap L n ≫ L.d n (n + 1) = 0 := by
  cases n with
  | zero => exact zero_comp
  | succ n => exact L.d_comp_d n (n + 1) (n + 2)

/-- Map the disk starting at `n` to `L` by the identity in degree `n` and `L.d n (n + 1)`
in degree `n + 1`. -/
private def disksTo : disks L ⟶ L :=
  CochainComplex.ofHom (fun n => biprod.desc (𝟙 _) (previousMap L n)) (by
    intro n
    rw [disks_d, Category.assoc, biprod.inr_desc, biprod.desc_eq, Category.comp_id,
      Preadditive.add_comp, Category.assoc, previousMap_d, comp_zero, add_zero]
    rfl)

private lemma disksTo_epi : Epi (disksTo L) :=
  HomologicalComplex.epi_of_epi_f _ (fun n =>
    epi_of_epi_fac (biprod.inl_desc (𝟙 _) (previousMap L n)))

/-- Moving the second summand back to its starting degree contracts every disk. -/
private def disksContraction : Homotopy (𝟙 (disks L)) 0 where
  hom i j :=
    if h : j + 1 = i then
      eqToHom (congrArg (disks L).X h.symm) ≫ biprod.snd ≫ biprod.inl
    else 0
  zero _ _ h := dite_eq_right h
  comm i := by
    rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
      Homotopy.dNext_cochainComplex]
    simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp, disks_d, Category.assoc]
    erw [biprod.inr_snd_assoc]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero]
      apply biprod.hom_ext
      · rw [Category.id_comp, Category.assoc, biprod.inl_fst, Category.comp_id]
      · exact (isZero_zero C).eq_of_tgt _ _
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp, disks_d, Category.assoc]
      erw [biprod.inl_fst_assoc]
      exact biprod.total.symm

end Disks

section Biproduct

/-- The projection onto `K` is a homotopy inverse to its inclusion when `D` is contractible. -/
private def inlEquiv (K D : CochainComplex C ℕ) (h : Homotopy (𝟙 D) 0) :
    HomotopyEquiv K (K ⊞ D) where
  hom := biprod.inl
  inv := biprod.fst
  homotopyHomInvId := Homotopy.ofEq biprod.inl_fst
  homotopyInvHomId := by
    let h' := (h.compRight (biprod.inr : D ⟶ K ⊞ D)).compLeft (biprod.snd : K ⊞ D ⟶ D)
    let H := (Homotopy.refl (biprod.fst ≫ biprod.inl)).add h'.symm
    exact (Homotopy.ofEq (by rw [zero_comp, comp_zero, add_zero])).trans
      (H.trans (Homotopy.ofEq (by rw [Category.id_comp, biprod.total])))

end Biproduct

/-- Paper: Theorem 7.3.1, p. 16. Auxiliary factorization for descent.
Every map of nonnegative cochain complexes in an abelian category factors
as a quasi-isomorphism followed by an epimorphism. -/
theorem epiFactorization {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    ∃ (K' : CochainComplex C ℕ) (i : K ⟶ K') (p : K' ⟶ L),
      i ≫ p = f ∧ QuasiIso i ∧ Epi p := by
  have := disksTo_epi L
  exact ⟨K ⊞ disks L, biprod.inl, biprod.desc f (disksTo L), biprod.inl_desc _ _,
    (inlEquiv K _ (disksContraction L)).quasiIso_hom, inferInstance⟩

end Masullo.ADII.Descent
