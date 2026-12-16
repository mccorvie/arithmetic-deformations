module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Exterior

/-! Complete I.3.5.5.1. A map killed by each fibre operator lands
in the total in exterior degree zero. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory HomologicalComplex HomologicalComplex₂ Limits Preadditive
attribute [local instance] AffineCris.cochainSigns
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "single" => CochainComplex.single₀
variable {T : Type} [CommRing T] [Algebra S T] {e : ℕ}
local notation "I[" p "]" => Fin p ↪o Fin e
local notation "row" => Functor.mapHomologicalComplex (single (ModuleCat T)) upN
variable {M K : CochainComplex (ModuleCat.{0} T) ℕ} (D : Fin e → (K ⟶ K))
local notation "extK(" h ")" => exterior D h
variable (f : M ⟶ K)

private def empty (n : ℕ) : M.X n ⟶ (family I[0] K).X n :=
  ModuleCat.ofHom (LinearMap.pi fun _ => (f.f n).hom)

private theorem zero_wedge (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n))
    (hf : ∀ i, f ≫ D i = 0) (n : ℕ) :
    empty (e := e) f n ≫ ((extK(hD)).flip.X n).d 0 1 = 0 := by
  change empty (e := e) f n ≫ ((extK(hD)).d 0 1).f n = 0
  rw [exterior_d, exteriorStep_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change wedge (fun i => (D i).f n) 0 (fun _ => f.f n x) I = 0
  rw [wedge_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (D (I j)).f n (f.f n x) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hf (I j)) n) x
  rw [hz, smul_zero]

/-- The coefficient inclusion as a map from a single term into
the exterior complex in each normalized degree. -/
def column (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n))
    (hf : ∀ i, f ≫ D i = 0) (n : ℕ) :
    (single _).obj (M.X n) ⟶ (extK(hD)).flip.X n :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨empty (e := e) f n, zero_wedge D f hD hf n⟩

theorem column_f (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n))
    (hf : ∀ i, f ≫ D i = 0) (n : ℕ) (x : M.X n) (I : I[0]) :
    (column D f hD hf n).f 0 x I = f.f n x := by
  erw [column, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- Assemble the inclusions in exterior degree zero. -/
@[expose] def columns (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n))
    (hf : ∀ i, f ≫ D i = 0) : (row).obj M ⟶ (extK(hD)).flip := by
  refine CochainComplex.ofHom (column D f hD hf) (fun n => ?_)
  apply from_single_hom_ext
  rw [comp_f, comp_f]
  change ((single _).map (M.d n (n+1))).f 0 ≫ _ = _ ≫ (family I[0] K).d n (n+1)
  erw [CochainComplex.single₀_map_f_zero, family_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  exact (column_f D f hD hf (n+1) (M.d n (n+1) x) I).trans
    ((ConcreteCategory.congr_hom (f.comm n (n+1)).symm x).trans
      (congrArg (K.d n (n+1)) (column_f D f hD hf n x I).symm))

section
variable {C : HomologicalComplex₂ (ModuleCat.{0} T) upN upN}

/-- Edge map into the total with exterior degree zero. -/
def columnEdge (u : (row).obj M ⟶ C.flip) : M ⟶ C.total upN :=
  CochainComplex.ofHom (fun n => (u.f n).f 0 ≫ C.ιTotal upN 0 n n (Nat.zero_add n)) (fun n => by
    have he := HomologicalComplex.congr_hom (u.comm n (n+1)) 0
    rw [comp_f, comp_f] at he
    change (u.f n).f 0 ≫ (C.X 0).d n (n+1) =
      ((single _).map (M.d n (n+1))).f 0 ≫ _ at he
    rw [CochainComplex.single₀_map_f_zero] at he
    have hz : (u.f n).f 0 ≫ (C.d 0 1).f n = 0 := ((u.f n).comm 0 1).trans (by
      rw [show ((row).obj M |>.X n).d 0 1 = 0 from rfl, zero_comp])
    rw [total_d, Category.assoc, comp_add, C.ι_D₁, C.ι_D₂,
      C.d₁_eq upN (show (upN).Rel 0 1 from rfl) n (n+1) (Nat.add_comm 1 n),
      C.d₂_eq upN 0 (show (upN).Rel n (n+1) from rfl) (n+1) (Nat.zero_add _),
      show ComplexShape.ε₂ upN upN upN (0,n) = 1 from rfl, one_smul, comp_add,
      Linear.comp_units_smul, ← Category.assoc ((u.f n).f 0), hz, zero_comp,
      smul_zero, zero_add, ← Category.assoc ((u.f n).f 0), he, Category.assoc])

theorem columnEdge_f (u : (row).obj M ⟶ C.flip) (n : ℕ) :
    (columnEdge u).f n = (u.f n).f 0 ≫ C.ιTotal upN 0 n n (Nat.zero_add n) := by rfl

theorem columnEdge_quasiIso (u : (row).obj M ⟶ C.flip) (h : ∀ n, QuasiIso (u.f n)) :
    QuasiIso (columnEdge u) :=
  AffineCris.quasiIso_of_columnEdge _ u h _ (columnEdge_f u)

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
