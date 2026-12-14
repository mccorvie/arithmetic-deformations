module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Functor.OfSequence
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.LinearAlgebra.Isomorphisms
import StacksFrontier.Homology.DerivedCategory.InverseSystem.SurjectiveTowerDifference

/-!
Milnor triangles for a complex with surjective restrictions to an increasing family
of subsites. The transitions are uniquely determined by restriction of global lifts.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u
variable {D : Type u} [CommRing D]
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Degreewise hypotheses on the restriction maps of a resolution. The last
condition glues sections after lifting them individually to global sections. -/
structure Restrictions {K : CochainComplex (ModuleCat.{u+1} D) ℤ}
    {X : ℕ → CochainComplex (ModuleCat.{u+1} D) ℤ} (π : ∀ n, K ⟶ X n) : Prop where
  onto (n : ℕ) (q : ℤ) : Function.Surjective ((π n).f q).hom
  nested (n : ℕ) (q : ℤ) (x y : K.X q) :
    (π (n+1)).f q x = (π (n+1)).f q y → (π n).f q x = (π n).f q y
  glue (q : ℤ) (s : ℕ → K.X q)
    (h : ∀ n, (π n).f q (s (n+1)) = (π n).f q (s n)) :
    ∃! x, ∀ n, (π n).f q x = (π n).f q (s n)

namespace Restrictions

variable {K : CochainComplex (ModuleCat.{u+1} D) ℤ}
  {X : ℕ → CochainComplex (ModuleCat.{u+1} D) ℤ} {π : ∀ n, K ⟶ X n}

section
private theorem ker_le (n : ℕ) (q : ℤ) (H : Restrictions π) :
    LinearMap.ker ((π (n+1)).f q).hom ≤ LinearMap.ker ((π n).f q).hom := by
  intro x hx
  exact (H.nested n q x 0 ((LinearMap.mem_ker.mp hx).trans
    (map_zero ((π (n+1)).f q).hom).symm)).trans (map_zero ((π n).f q).hom)

private def component (H : Restrictions π) (n : ℕ) (q : ℤ) :
    (X (n+1)).X q ⟶ (X n).X q :=
  ModuleCat.ofHom (LinearMap.liftOfSurjective (H.onto (n+1) q)
    ⟨((π n).f q).hom, ker_le n q H⟩)

private theorem component_eq (H : Restrictions π) (n : ℕ) (q : ℤ) :
    (π (n+1)).f q ≫ component H n q = (π n).f q := by
  ext x
  exact LinearMap.equivOfSurjective_apply (H.onto (n+1) q) (ker_le n q H)
end

/-- Restriction between successive levels, computed on any global lift. -/
def step (H : Restrictions π) (n : ℕ) : X (n+1) ⟶ X n where
  f := component H n
  comm' i j _ := by
    have : Epi ((π (n+1)).f i) := (ModuleCat.epi_iff_surjective _).mpr (H.onto _ _)
    rw [← cancel_epi ((π (n+1)).f i), ← Category.assoc, component_eq,
      HomologicalComplex.Hom.comm, ← Category.assoc, HomologicalComplex.Hom.comm,
      Category.assoc, component_eq]

/-- The transition is characterized by this factorization since all projections are epic. -/
theorem comp_step (H : Restrictions π) (n : ℕ) : π (n+1) ≫ H.step n = π n :=
  HomologicalComplex.hom_ext _ _ fun q => component_eq H n q

section

private theorem epi_step (H : Restrictions π) (n : ℕ) : Epi (H.step n) := by
  have : Epi (π (n+1) ≫ H.step n) := by
    rw [H.comp_step]
    exact HomologicalComplex.epi_of_epi_f _ fun q => (ModuleCat.epi_iff_surjective _).2 (H.onto _ _)
  exact epi_of_epi (π (n+1)) _

private def cone (H : Restrictions π) : Cone (Functor.ofOpSequence H.step) where
  pt := K
  π := NatTrans.ofOpSequence π fun n => by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (H.comp_step n).symm

private def limitCone (H : Restrictions π) : IsLimit (cone H) :=
  HomologicalComplex.isLimitOfEval _ _ fun q =>
    isLimitOfReflects (forget (ModuleCat.{u+1} D)) (Classical.choice ((Types.isLimit_iff _).mpr (by
      intro t ht
      choose s hs using fun n => H.onto n q (t ⟨n⟩)
      have hc (n : ℕ) : (π n).f q (s (n+1)) = (π n).f q (s n) := by
        refine Eq.trans ?_ (hs n).symm
        have h : (H.step n).f q (t ⟨n+1⟩) = t ⟨n⟩ := by
          have e := ht (homOfLE (Nat.le_add_right n 1)).op
          change ((Functor.ofOpSequence H.step).map _).f q _ = _ at e
          rw [Functor.ofOpSequence_map_homOfLE_succ] at e
          exact e
        rw [← component_eq H n q]
        exact (congrArg ((H.step n).f q) (hs (n+1))).trans h
      obtain ⟨x, hx, hu⟩ := H.glue q s hc
      exact ⟨x, fun n => (hx n.unop).trans (hs n.unop),
        fun y hy => hu y (fun n => (hy ⟨n⟩).trans (hs n).symm)⟩)))

end

end Restrictions

section Difference

private def diff {A : Type*} [Category* A] [Preadditive A] {U : ℕ → A} [HasProduct U]
    (t : ∀ n, U (n+1) ⟶ U n) : (∏ᶜ U) ⟶ ∏ᶜ U :=
  Pi.lift fun n => Pi.π U n - Pi.π U (n+1) ≫ t n

private lemma map_diff {A B : Type*} [Category* A] [Preadditive A] [Category* B]
    [Preadditive B] (G : A ⥤ B) [G.Additive] {U : ℕ → A} [HasProduct U]
    [HasProduct (fun n => G.obj (U n))] (t : ∀ n, U (n+1) ⟶ U n) :
    G.map (diff t) ≫ piComparison G U =
      piComparison G U ≫ diff (U := fun n => G.obj (U n)) (fun n => G.map (t n)) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_comp_π, ← G.map_comp]
  simp only [diff, Pi.lift_comp_π, G.map_sub, G.map_comp, Category.assoc, Preadditive.comp_sub,
    piComparison_comp_π, piComparison_comp_π_assoc]

private theorem epi_diff {U : ℕ → ModuleCat.{u+1} D} (t : ∀ n, U (n+1) ⟶ U n)
    (ht : ∀ n, Epi (t n)) : Epi (diff t) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro b
  let e := ModuleCat.piIsoPi U
  obtain ⟨a, ha⟩ := Stacks.InverseSystem.surjective_pi_sub_shift (fun n => (t n).hom)
    (fun n => (ModuleCat.epi_iff_surjective _).mp (ht n)) (e.hom b)
  refine ⟨e.inv a, e.toLinearEquiv.injective ?_⟩
  funext n
  change (diff t ≫ Pi.π U n) (e.inv a) = e.hom b n
  rw [diff, Pi.lift_comp_π]
  change (e.hom (e.inv a)) n - (t n) ((e.hom (e.inv a)) (n+1)) = _
  have he : e.hom (e.inv a) = a := e.toLinearEquiv.apply_symm_apply _
  rw [he]
  exact congrFun ha n

variable {K : CochainComplex (ModuleCat.{u+1} D) ℤ}
  {X : ℕ → CochainComplex (ModuleCat.{u+1} D) ℤ} {π : ∀ n, K ⟶ X n}

private theorem epi_diff_step (H : Restrictions π) : Epi (diff H.step) := by
  apply HomologicalComplex.epi_of_epi_f
  intro q
  let E := HomologicalComplex.eval (ModuleCat.{u+1} D) (ComplexShape.up ℤ) q
  have : Epi (diff (U := fun n => E.obj (X n)) fun n => E.map (H.step n)) :=
    epi_diff.{u} (U := fun n => E.obj (X n)) (fun n => E.map (H.step n))
      (fun n => by
        have := H.epi_step n
        exact inferInstanceAs (Epi ((H.step n).f q)))
  have : Epi (E.map (diff H.step) ≫ piComparison E X) := by
    rw [map_diff]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (piComparison E X)).mp this

private theorem complex_exact (H : Restrictions π) :
    ∃ h : Pi.lift π ≫ diff H.step = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have h : Pi.lift π ≫ diff H.step = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, diff, Pi.lift_comp_π, Preadditive.comp_sub, Pi.lift_comp_π,
      Pi.lift_comp_π_assoc, H.comp_step, sub_self, zero_comp]
  have hk : IsLimit (KernelFork.ofι _ h) := by
    let aux (s : KernelFork (diff H.step)) : Cone (Functor.ofOpSequence H.step) :=
      { pt := s.pt
        π := NatTrans.ofOpSequence (fun n => s.ι ≫ Pi.π X n) (fun n => by
          have w := congrArg (fun a => a ≫ Pi.π X n) s.condition
          simp only [Category.assoc, diff, Pi.lift_comp_π, Preadditive.comp_sub, zero_comp] at w
          rw [Functor.ofOpSequence_map_homOfLE_succ]
          exact (Category.id_comp _).trans ((sub_eq_zero.mp w).trans (Category.assoc _ _ _).symm)) }
    refine Fork.IsLimit.mk _ (fun s => (H.limitCone).lift (aux s)) ?_ ?_
    · intro s
      apply Pi.hom_ext
      intro n
      change (H.limitCone.lift (aux s) ≫ Pi.lift π) ≫ Pi.π X n = _
      erw [Category.assoc, Pi.lift_comp_π]
      exact H.limitCone.fac (aux s) ⟨n⟩
    · intro s m hm
      apply H.limitCone.hom_ext
      intro n
      refine Eq.trans ?_ (H.limitCone.fac (aux s) n).symm
      change m ≫ Pi.lift π = s.ι at hm
      change m ≫ π n.unop = s.ι ≫ Pi.π X n.unop
      erw [← hm, Category.assoc, Pi.lift_comp_π]
  exact ⟨h, { exact := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ h) hk
              mono_f := mono_of_isLimit_fork hk
              epi_g := epi_diff_step H }⟩

end Difference

local instance towerLimits : HasLimitsOfShape (Discrete ℕ) (ModuleCat.{u+1} D) :=
  ModuleCat.hasLimitsOfShape

/-- Exact countable products in the larger module universe. -/
theorem exactProducts : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u+1} D) :=
  by
    let F := forget₂ (ModuleCat.{u+1} D) AddCommGrpCat.{u+1}
    have : PreservesColimits F := ModuleCat.forget₂PreservesColimitsOfSize.{u+1,u,u+1,u+1} D
    have : ReflectsFiniteColimits F :=
      { reflects := fun J _ _ => ModuleCat.reflectsColimitsOfShape.{u+1,u,0,0} D J }
    have : PreservesLimits F := ModuleCat.forget₂AddCommGroup_preservesLimits
    exact HasExactLimitsOfShape.domain_of_functor (Discrete ℕ) F

/-- Countable products in the derived category used by the comparison. -/
theorem products : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u+1} D)) :=
  have : HasProductsOfShape ℕ (ModuleCat.{u+1} D) := ModuleCat.hasLimitsOfShape
  have := exactProducts (D := D)
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

attribute [local instance] exactProducts products

section Transport

private theorem move_triangle {A : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ]
    [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
    [HasProductsOfShape ℕ A] {U V : ℕ → A}
    (t : ∀ n, U (n+1) ⟶ U n) (s : ∀ n, V (n+1) ⟶ V n)
    {L M : A} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n)
    (e : L ≅ M) (r : ∀ n, U n ≅ V n)
    (ha : ∀ n, a n ≫ (r n).hom = e.hom ≫ b n)
    (ht : ∀ n, t n ≫ (r n).hom = (r (n+1)).hom ≫ s n)
    (h : ∃ δ, Triangle.mk (Pi.lift b) (diff s) δ ∈ distTriang A) :
    ∃ δ, Triangle.mk (Pi.lift a) (diff t) δ ∈ distTriang A := by
  obtain ⟨δ, hδ⟩ := h
  let R := Pi.mapIso r
  refine ⟨R.hom ≫ δ ≫ (shiftFunctor A (1 : ℤ)).map e.inv,
    isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _ e R R ?_ ?_ ?_)⟩
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₁, R, Category.assoc, Pi.mapIso_hom_π,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc, ha]
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₂, R, Category.assoc, Pi.mapIso_hom_π, diff,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc, Preadditive.comp_sub,
      Preadditive.sub_comp, Pi.mapIso_hom_π_assoc, ht]
  · simp only [Triangle.mk_mor₃, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      (shiftFunctor A (1 : ℤ)).map_id]
    exact congrArg (R.hom ≫ ·) (Category.comp_id _)

variable {K : CochainComplex (ModuleCat.{u+1} D) ℤ}
  {X : ℕ → CochainComplex (ModuleCat.{u+1} D) ℤ} {π : ∀ n, K ⟶ X n}

open DerivedCategory in
private theorem localized (H : Restrictions π) :
    ∃ δ, Triangle.mk (Pi.lift fun n => Q.map (π n))
      (diff (U := fun n => Q.obj (X n)) (fun n => Q.map (H.step n))) δ ∈
        distTriang (DerivedCategory (ModuleCat.{u+1} D)) := by
  obtain ⟨h, hS⟩ := complex_exact H
  have : HasProductsOfShape ℕ (ModuleCat.{u+1} D) := ModuleCat.hasLimitsOfShape
  have : PreservesLimitsOfShape (Discrete ℕ) (Q (C := ModuleCat.{u+1} D)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let e := asIso (piComparison Q X)
  have hp : Q.map (Pi.lift π) ≫ e.hom = Pi.lift (fun n => Q.map (π n)) := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π]
    change Q.map _ ≫ piComparison Q X ≫ Pi.π _ n = _
    rw [piComparison_comp_π, ← Q.map_comp, Pi.lift_comp_π]
  refine ⟨e.inv ≫ triangleOfSESδ hS,
    isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)⟩
  · change Pi.lift (fun n => Q.map (π n)) ≫ e.inv = 𝟙 _ ≫ Q.map (Pi.lift π)
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change diff _ ≫ e.inv = e.inv ≫ Q.map (diff H.step)
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg (e.inv ≫ ·) (map_diff Q H.step)).trans (e.inv_hom_id_assoc _)).symm
  · change (_ ≫ triangleOfSESδ hS) ≫
      (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = _ ≫ triangleOfSESδ hS
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

open DerivedCategory in
/-- The Milnor triangle with both the actual restriction legs and the transitions
transported to the specified derived objects. -/
theorem Restrictions.triangle (H : Restrictions π)
    {L : DerivedCategory (ModuleCat.{u+1} D)} {U : ℕ → DerivedCategory (ModuleCat.{u+1} D)}
    (e : L ≅ Q.obj K) (r : ∀ n, U n ≅ Q.obj (X n)) :
    ∃ δ, Triangle.mk (Pi.lift fun n => e.hom ≫ Q.map (π n) ≫ (r n).inv)
      (Pi.lift fun n => Pi.π U n - Pi.π U (n+1) ≫ (r (n+1)).hom ≫
        Q.map (H.step n) ≫ (r n).inv) δ ∈ distTriang (DerivedCategory (ModuleCat.{u+1} D)) :=
  move_triangle (U := U) (V := fun n => Q.obj (X n))
    (fun n => (r (n+1)).hom ≫ Q.map (H.step n) ≫ (r n).inv)
    (fun n => Q.map (H.step n)) (fun n => e.hom ≫ Q.map (π n) ≫ (r n).inv)
    (fun n => Q.map (π n)) e r
    (fun n => by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (fun n => by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) (localized H)

end Transport
end Masullo.ADIV.PrimeComparison.CrystallineTower
