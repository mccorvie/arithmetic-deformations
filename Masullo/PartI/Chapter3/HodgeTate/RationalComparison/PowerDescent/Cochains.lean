module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2969–3005).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5677–5703).

A split module calculation on the two nerves. A basis over the objects containing
the unit gives one independent basis label per vertex. A coface inserts the unit.
On the summands with a nonunit label we duplicate the first such vertex and
project its first copy onto the unit. Only the codegeneracies downstairs are
used. In particular, projection need not preserve products.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open CategoryTheory AlgebraicTopology
open scoped Simplicial

variable {R : Type} [CommRing R] {L : Type} [Zero L] [DecidableEq L]
  {D B : CosimplicialObject (ModuleCat.{0} R)}

local notation "C[" X "]" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X)
local notation "T[" n "]" => (Fin (n+1) → L)

/-- Coordinates for the rings of functions on the vertexwise pullback. The only
compatibility required of the module bases is the coface formula. -/
structure VertexBasis (L : Type) [Zero L] [DecidableEq L]
    (D B : CosimplicialObject (ModuleCat.{0} R)) where
  coord (n : ℕ) : B.obj ⦋n⦌ ≃ₗ[R] ((Fin (n+1) → L) → D.obj ⦋n⦌)
  face (n : ℕ) (i : Fin (n+2)) (x : B.obj ⦋n⦌) (b : Fin (n+2) → L) :
    coord (n+1) ((B.δ i).hom x) b =
      if b i = 0 then (D.δ i).hom (coord n x (b ∘ i.succAbove)) else 0

namespace VertexBasis

variable (E : VertexBasis L D B)

private theorem alt (X : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : X.obj ⦋n⦌) :
    (C[X].d n (n+1)).hom x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (X.δ i).hom x := by
  have hd : C[X].d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private def pureMap (n : ℕ) : D.obj ⦋n⦌ →ₗ[R] B.obj ⦋n⦌ :=
  (E.coord n).symm.toLinearMap.comp (LinearMap.single R (fun _ => D.obj ⦋n⦌) (0 : T[n]))

private theorem coord_pure (n : ℕ) (x : D.obj ⦋n⦌) (b : T[n]) :
    E.coord n (E.pureMap n x) b = if b = 0 then x else 0 := by
  simp only [pureMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.single_apply, Pi.single_apply]

private theorem pure_face (n : ℕ) (i : Fin (n+2)) (x : D.obj ⦋n⦌) :
    (B.δ i).hom (E.pureMap n x) = E.pureMap (n+1) ((D.δ i).hom x) := by
  apply (E.coord _).injective
  funext b
  rw [E.face, E.coord_pure, E.coord_pure]
  by_cases hb : b = 0
  · subst b
    simp only [Pi.zero_apply, show (0 : T[n+1]) ∘ i.succAbove = 0 from rfl, ite_true]
  rw [ite_eq_right hb]
  split_ifs with h h'
  · exfalso
    apply hb
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h' k
  · exact map_zero _
  · rfl

/-- Pullback, with the unit basis vector at every vertex. -/
def pullback : C[D] ⟶ C[B] where
  f n := ModuleCat.ofHom (E.pureMap n)
  comm' n j h := by
    change n + 1 = j at h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change D.obj ⦋n⦌ at x
    change (C[B].d n (n+1)).hom (E.pureMap n x) =
      E.pureMap (n+1) ((C[D].d n (n+1)).hom x)
    rw [alt, alt]
    simp only [map_sum, map_zsmul, E.pure_face]
    rfl

/-- Projection onto the distinguished basis summand simultaneously at every vertex. -/
def project : C[B] ⟶ C[D] where
  f n := ModuleCat.ofHom ((LinearMap.proj (0 : T[n])).comp (E.coord n).toLinearMap)
  comm' n j h := by
    change n + 1 = j at h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change B.obj ⦋n⦌ at x
    change (C[D].d n (n+1)).hom (E.coord n x 0) =
      E.coord (n+1) ((C[B].d n (n+1)).hom x) 0
    rw [alt, alt]
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, E.face,
      Pi.zero_apply, ite_true]
    rfl

/-- Coordinates of the forward cochain map. -/
theorem pullback_apply (n : ℕ) (x : D.obj ⦋n⦌) (b : T[n]) :
    E.coord n ((E.pullback.f n).hom x) b = if b = 0 then x else 0 :=
  E.coord_pure n x b

/-- The backward cochain map takes the tuple of zero labels. -/
theorem project_apply (n : ℕ) (x : B.obj ⦋n⦌) :
    (E.project.f n).hom x = E.coord n x 0 := by rfl

/-- The projection is a strict retraction, even before passing to cohomology. -/
theorem pullback_project : E.pullback ≫ E.project = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (E.pullback_apply n x 0).trans (ite_eq_left rfl)

section Insertion

variable {n : ℕ}

private def ins (p : Fin (n+1)) (b : T[n]) : T[n+1] :=
  Fin.insertNth (α := fun _ => L) p.castSucc 0 b

private theorem ins_hit (p : Fin (n+1)) (b : T[n]) : ins p b p.castSucc = 0 :=
  Fin.insertNth_apply_same _ _ _

private theorem ins_skip (p i : Fin (n+1)) (b : T[n]) :
    ins p b (p.castSucc.succAbove i) = b i :=
  Fin.insertNth_apply_succAbove _ _ _ _

private theorem ins_swap (i : Fin (n+2)) (j : Fin (n+1)) (b : T[n+1]) :
    let p := i.succAbove j
    ins p b ∘ (p.castSucc.succAbove i).succAbove = ins j (b ∘ i.succAbove) := by
  intro p
  have he : i.predAbove p.castSucc = j.castSucc := by
    rcases le_or_gt i j.castSucc with h|h
    · rw [show p = j.succ from Fin.succAbove_of_le_castSucc _ _ h, ← Fin.succ_castSucc,
        Fin.predAbove_succ_of_le _ _ h]
    · rw [show p = j.castSucc from Fin.succAbove_of_castSucc_lt _ _ h,
        Fin.predAbove_castSucc_of_le _ _ h.le]
  apply (Fin.eq_insertNth_iff (α := fun _ => L)).mpr
  constructor
  · rw [Function.comp_apply, ← he, Fin.succAbove_succAbove_predAbove, ins_hit]
  · rw [← he]
    exact (Fin.removeNth_removeNth_eq_swap (ins p b) i p.castSucc).symm.trans
      (congrArg (Fin.removeNth (α := fun _ => L) i) (Fin.removeNth_insertNth _ _ _))

end Insertion

/-- Extra degeneracy on the complement of the distinguished summand. -/
def contract (n : ℕ) : B.obj ⦋n+1⦌ →ₗ[R] B.obj ⦋n⦌ :=
  (E.coord n).symm.toLinearMap.comp (LinearMap.pi fun b =>
    if h : ∃ i, b i ≠ 0 then
      let p := Fin.find (fun i => b i ≠ 0) h
      (-1 : ℤ) ^ p.val • (D.σ p).hom.comp
        ((LinearMap.proj (ins p b)).comp (E.coord (n+1)).toLinearMap)
    else 0)

private theorem contract_zero (n : ℕ) (x : B.obj ⦋n+1⦌) :
    E.coord n (E.contract n x) 0 = 0 := by
  simp only [contract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, Pi.zero_apply, ne_eq,
    not_true_eq_false, exists_false, dite_false, LinearMap.zero_apply]

private theorem contract_at (n : ℕ) (x : B.obj ⦋n+1⦌) (b : T[n]) (p : Fin (n+1))
    (hp : b p ≠ 0) (hf : ∀ j < p, b j = 0) :
    E.coord n (E.contract n x) b =
      (-1 : ℤ) ^ p.val • (D.σ p).hom (E.coord (n+1) x (ins p b)) := by
  have h : ∃ i, b i ≠ 0 := ⟨p, hp⟩
  have he : Fin.find (fun i => b i ≠ 0) h = p :=
    (Fin.find_eq_iff h).mpr ⟨hp, fun j hj => not_not.mpr (hf j hj)⟩
  simp only [contract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, dite_eq_left h, he,
    LinearMap.smul_apply, LinearMap.proj_apply]

private theorem fixed (n : ℕ) (x : B.obj ⦋n⦌) (b : T[n]) (p : Fin (n+1)) :
    (-1 : ℤ) ^ p.val • (D.σ p).hom
      ((-1 : ℤ) ^ p.castSucc.val • E.coord (n+1) ((B.δ p.castSucc).hom x) (ins p b)) =
      E.coord n x b := by
  have he : ins p b ∘ p.castSucc.succAbove = b := funext fun i => ins_skip p i b
  rw [E.face, ite_eq_left (ins_hit p b), he, map_zsmul, Fin.val_castSucc, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact ConcreteCategory.congr_hom (D.δ_comp_σ_self (i := p)) _

private theorem signed_swap {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (x : D.obj ⦋n+1⦌) :
    let p := i.succAbove j
    (-1 : ℤ) ^ p.val • (D.σ p).hom
      ((-1 : ℤ) ^ (p.castSucc.succAbove i).val • (D.δ (p.castSucc.succAbove i)).hom x) =
      -((-1 : ℤ) ^ i.val • (D.δ i).hom ((-1 : ℤ) ^ j.val • (D.σ j).hom x)) := by
  intro p
  rw [map_zsmul, map_zsmul, smul_smul, smul_smul, ← neg_smul]
  rcases le_or_gt i j.castSucc with h|h
  · have hi : i < j.succ := Fin.le_castSucc_iff.mp h
    have he : (D.σ j.succ).hom ((D.δ i.castSucc).hom x) = (D.δ i).hom ((D.σ j).hom x) :=
      ConcreteCategory.congr_hom (D.δ_comp_σ_of_le h) x
    rw [show p = j.succ from Fin.succAbove_of_le_castSucc _ _ h,
      Fin.succAbove_castSucc_of_lt _ _ hi, he, Fin.val_succ, Fin.val_castSucc,
      pow_succ, mul_neg_one, neg_mul, mul_comm]
  · have he : (D.σ j.castSucc).hom ((D.δ i.succ).hom x) = (D.δ i).hom ((D.σ j).hom x) :=
      ConcreteCategory.congr_hom (D.δ_comp_σ_of_gt h) x
    rw [show p = j.castSucc from Fin.succAbove_of_castSucc_lt _ _ h,
      Fin.succAbove_castSucc_of_le _ _ h.le, he, Fin.val_succ, Fin.val_castSucc,
      pow_succ, mul_neg_one, mul_neg, mul_comm]

private theorem cancel (n : ℕ) (x : B.obj ⦋n+1⦌) (b : T[n+1]) (p : Fin (n+2))
    (hp : b p ≠ 0) (hf : ∀ j < p, b j = 0) (i : Fin (n+2)) :
    (-1 : ℤ) ^ p.val • (D.σ p).hom
      ((-1 : ℤ) ^ (p.castSucc.succAbove i).val •
        E.coord (n+2) ((B.δ (p.castSucc.succAbove i)).hom x) (ins p b)) =
      -((-1 : ℤ) ^ i.val • E.coord (n+1) ((B.δ i).hom (E.contract n x)) b) := by
  rw [E.face, E.face, ins_skip]
  by_cases hi : b i = 0
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show p ≠ i from fun h => hp (h ▸ hi))
    rw [ite_eq_left hi, ite_eq_left hi, ins_swap,
      E.contract_at n x (b ∘ i.succAbove) j hp (fun k hk => hf _ (Fin.strictMono_succAbove i hk))]
    exact signed_swap i j _
  · rw [ite_eq_right hi, ite_eq_right hi, smul_zero, map_zero, smul_zero, smul_zero, neg_zero]

private theorem expand_d (n : ℕ) (x : B.obj ⦋n⦌) (b : T[n+1]) :
    E.coord (n+1) ((C[B].d n (n+1)).hom x) b =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • E.coord (n+1) ((B.δ i).hom x) b := by
  rw [alt]
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]

private theorem contract_d (n : ℕ) (x : B.obj ⦋n⦌) (b : T[n]) (p : Fin (n+1))
    (hp : b p ≠ 0) (hf : ∀ j < p, b j = 0) :
    E.coord n (E.contract n ((C[B].d n (n+1)).hom x)) b =
      E.coord n x b + ∑ i : Fin (n+1), (-1 : ℤ) ^ p.val • (D.σ p).hom
        ((-1 : ℤ) ^ (p.castSucc.succAbove i).val •
          E.coord (n+1) ((B.δ (p.castSucc.succAbove i)).hom x) (ins p b)) := by
  erw [E.contract_at _ _ b p hp hf, E.expand_d, Fin.sum_univ_succAbove _ p.castSucc,
    map_add, smul_add, E.fixed, map_sum, Finset.smul_sum]

private theorem first {n : ℕ} (b : T[n]) (hb : b ≠ 0) :
    ∃ p, b p ≠ 0 ∧ ∀ j < p, b j = 0 := by
  have h : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb
  exact ⟨Fin.find _ h, Fin.find_spec h, fun j hj => not_not.mp (Fin.find_min h hj)⟩

private theorem at_zero (x : B.obj ⦋0⦌) :
    x = E.contract 0 ((C[B].d 0 1).hom x) + E.pureMap 0 (E.coord 0 x 0) := by
  apply (E.coord _).injective
  funext b
  rw [map_add, Pi.add_apply, E.coord_pure]
  by_cases hb : b = 0
  · subst b
    erw [ite_eq_left rfl, E.contract_zero]
    exact (zero_add _).symm
  obtain ⟨p, hp, hf⟩ := first b hb
  rw [ite_eq_right hb, add_zero, E.contract_d 0 x b p hp hf]
  symm
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  rw [E.face, ins_skip, show i = p by omega, ite_eq_right hp, smul_zero, map_zero, smul_zero]

private theorem at_succ (n : ℕ) (x : B.obj ⦋n+1⦌) :
    x = E.contract (n+1) ((C[B].d (n+1) (n+2)).hom x) +
      (show B.obj ⦋n+1⦌ from (C[B].d n (n+1)).hom (E.contract n x)) +
      E.pureMap (n+1) (E.coord (n+1) x 0) := by
  apply (E.coord _).injective
  funext b
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, E.coord_pure, E.expand_d]
  by_cases hb : b = 0
  · subst b
    erw [ite_eq_left rfl, E.contract_zero, zero_add]
    symm
    refine add_eq_right.mpr (Finset.sum_eq_zero fun i _ => ?_)
    rw [E.face, ite_eq_left (show (0 : T[n+1]) i = 0 from rfl),
      show (0 : T[n+1]) ∘ i.succAbove = 0 from rfl, E.contract_zero, map_zero, smul_zero]
  obtain ⟨p, hp, hf⟩ := first b hb
  rw [ite_eq_right hb, add_zero, E.contract_d _ x b p hp hf]
  simp only [E.cancel n x b p hp hf, Finset.sum_neg_distrib, neg_add_cancel_right]

private def h (i j : ℕ) : C[B].X i ⟶ C[B].X j :=
  if hij : j + 1 = i then hij ▸ ModuleCat.ofHom (E.contract j) else 0

private theorem h_step (n : ℕ) : E.h (n+1) n = ModuleCat.ofHom (E.contract n) :=
  dite_eq_left rfl

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The nonunit summands are
contractible by the signed codegeneracy at their first nonunit vertex. -/
def homotopy : Homotopy (𝟙 C[B]) (E.project ≫ E.pullback) where
  hom := E.h
  zero i j hij := dite_eq_right (show ¬j + 1 = i from hij)
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl), E.h_step]
    cases n with
    | zero =>
      rw [prevD_eq_zero _ _ (by change ¬ _ + 1 = (0 : ℕ); omega), add_zero]
      exact ModuleCat.hom_ext (LinearMap.ext E.at_zero)
    | succ n =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl), E.h_step]
      exact ModuleCat.hom_ext (LinearMap.ext (E.at_succ n))

/-- Adjacent component of the homotopy on the all-unit coordinate. -/
theorem homotopy_zero (n : ℕ) (x : B.obj ⦋n+1⦌) :
    E.coord n ((E.homotopy.hom (n+1) n).hom x) 0 = 0 := by
  change E.coord n ((E.h (n+1) n).hom x) 0 = _
  rw [h_step]
  exact E.contract_zero n x

/-- The nonzero coordinates use the first nonunit label, insert a unit
immediately before it, and collapse those two copies downstairs. -/
theorem homotopy_apply (n : ℕ) (x : B.obj ⦋n+1⦌) (b : T[n]) (p : Fin (n+1))
    (hp : b p ≠ 0) (hf : ∀ j < p, b j = 0) :
    E.coord n ((E.homotopy.hom (n+1) n).hom x) b =
      (-1 : ℤ) ^ p.val • (D.σ p).hom (E.coord (n+1) x
        (Fin.insertNth (α := fun _ => L) p.castSucc 0 b)) := by
  change E.coord n ((E.h (n+1) n).hom x) b = _
  rw [h_step]
  exact E.contract_at n x b p hp hf

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Descent for a
vertexwise free change of objects with a distinguished unit basis vector. -/
def equivalence : HomotopyEquiv C[D] C[B] where
  hom := E.pullback
  inv := E.project
  homotopyHomInvId := Homotopy.ofEq E.pullback_project
  homotopyInvHomId := E.homotopy.symm

/-- The equivalence uses pullback as its forward map. -/
theorem equivalence_hom : E.equivalence.hom = E.pullback := by rfl

/-- The inverse is simultaneous projection onto the unit labels. -/
theorem equivalence_inv : E.equivalence.inv = E.project := by rfl

end VertexBasis
end Masullo.ADII.Hab.PowerDescent
