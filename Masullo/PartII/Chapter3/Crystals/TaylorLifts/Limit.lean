module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Change

/-! Finite projective lifts over a tower of quotients. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open CategoryTheory Opposite ModuleCat ChartDescent
open scoped TensorProduct
universe u

section
variable {A B : Type u} [CommRing A] [CommRing B] {p : A →+* B}
  {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}

/-- Induction on the generators of an extension of scalars. -/
theorem gen_induction (p : A →+* B) (M : ModuleCat.{u} A)
    (P : (extendScalars p).obj M → Prop)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ b : B, ∀ x : M, P (b • gen p x))
    (z : (extendScalars p).obj M) : P z := by
  let _ := p.toAlgebra
  change TensorProduct A B M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add _ _ hx hy
  | tmul a x =>
    have h : a • gen p x = (a ⊗ₜ[A] x : TensorProduct A B M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' a (1 : B) x).trans (by rw [smul_eq_mul, mul_one])
    exact h ▸ mul a x

private theorem gen_onto (hp : Function.Surjective p) (e : (extendScalars p).obj M ≅ N) :
    Function.Surjective (fun x : M => e.hom (gen p x)) := by
  intro y
  obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
  suffices h : ∃ x : M, gen p x = z from h.imp (fun _ hx => congrArg e.hom hx)
  refine gen_induction p M (fun z => ∃ x : M, gen p x = z) ?_ ?_ z
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, ((extendRestrictScalarsAdj p).unit.app M).hom.map_add x y⟩
  · intro b x
    obtain ⟨a,rfl⟩ := hp b
    exact ⟨a • x, ((extendRestrictScalarsAdj p).unit.app M).hom.map_smul a x⟩

private theorem dual_change (e : (extendScalars p).obj M ≅ N) (d : M ⟶ ModuleCat.of A A) :
    ∃ a : N ⟶ ModuleCat.of B B, ∀ x : M, a (e.hom (gen p x)) = p (d x) := by
  let b : M ⟶ (restrictScalars p).obj (ModuleCat.of B B) :=
    ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj (ModuleCat.of B B)) {
      toFun x := p (d x)
      map_add' x y := (congrArg p (d.hom.map_add x y)).trans (map_add p _ _)
      map_smul' a x := (congrArg p (d.hom.map_smul a x)).trans (map_mul p _ _) }
  let a := ((extendRestrictScalarsAdj p).homEquiv _ _).symm b
  refine ⟨e.inv ≫ a, fun x => ?_⟩
  rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply e.hom e.inv, e.hom_inv_id]
  exact congrArg (fun q => q x) (((extendRestrictScalarsAdj p).homEquiv _ _).apply_symm_apply b)
end

variable {A : CommRingCat.{u}} {B : ℕ → CommRingCat.{u}} {p : ∀ n, A →+* B n}
  {N : ∀ n, ModuleCat.{u} (B n)} {t : ∀ n, N (n+1) → N n}

/-- A tower of quotients with the given scalar limit. -/
structure ScalarLimit {A : CommRingCat.{u}} {B : ℕ → CommRingCat.{u}}
    (p : ∀ n, A →+* B n) : Prop where
  onto (n) : Function.Surjective (p n)
  glue (z : ℕ → A) : (∀ n, p n (z (n+1)) = p n (z n)) → ∃! x : A, ∀ n, p n x = p n (z n)

/-- A finite projective lift with prescribed reduction maps. -/
structure Lift {A : CommRingCat.{u}} {B : ℕ → CommRingCat.{u}} (p : ∀ n, A →+* B n)
    (N : ∀ n, ModuleCat.{u} (B n)) (t : ∀ n, N (n+1) → N n) where
  M : ModuleCat.{u} A
  fin : Module.Finite A M ∧ Module.Projective A M
  e : ∀ n, (extendScalars (p n)).obj M ≅ N n
  comm : ∀ n (x : M), t n ((e (n+1)).hom (gen (p (n+1)) x)) = (e n).hom (gen (p n) x)

namespace Lift
variable (L : Lift p N t)

/-- The reduction of a lifted element. -/
@[expose] def ev (n : ℕ) := ((extendRestrictScalarsAdj (p n)).homEquiv L.M (N n)) (L.e n).hom

/-- Glue a compatible family using a finite dual frame of the lifted module. -/
theorem glue (h : ScalarLimit p) (z : ∀ n, N n) (hz : ∀ n, t n (z (n+1)) = z n) :
    ∃! x : L.M, ∀ n, L.ev n x = z n := by
  obtain ⟨hf,hp⟩ := L.fin
  obtain ⟨m,b,d,hd⟩ := dual_frame L.M
  choose y hy using fun n => gen_onto (h.onto n) (L.e n) (z n)
  change ∀ n, (L.e n).hom (gen (p n) (y n)) = z n at hy
  have coord (i : Fin m) (n : ℕ) : p n (d i (y (n+1))) = p n (d i (y n)) := by
    obtain ⟨a,ha⟩ := dual_change (L.e n) (d i)
    rw [← ha, ← ha, ← L.comm n (y (n+1)), hy, hz, hy]
  choose a ha using fun i => (h.glue (fun n => d i (y n)) (coord i)).exists
  refine ⟨∑ i, a i • b i, fun n => ?_, fun x hx => ?_⟩
  · have eq : L.ev n (∑ i, a i • b i) = L.ev n (∑ i, (d i (y n) : A) • b i) := by
      refine (map_sum (L.ev n).hom (fun i => a i • b i) _).trans (Eq.trans ?_
        (map_sum (L.ev n).hom (fun i => (d i (y n) : A) • b i) _).symm)
      apply Finset.sum_congr rfl
      intro i _
      exact ((L.ev n).hom.map_smul _ _).trans ((congrArg
        (fun c : B n => c • (show N n from L.ev n (b i))) (ha i n)).trans
          ((L.ev n).hom.map_smul _ _).symm)
    rw [hd] at eq
    exact eq.trans (hy n)
  · refine (hd x).symm.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun c : A => c • b i) ?_)
    apply (h.glue (fun n => d i (y n)) (coord i)).unique _ (ha i)
    intro n
    obtain ⟨c,hc⟩ := dual_change (L.e n) (d i)
    exact (hc x).symm.trans ((congrArg c ((hx n).trans (hy n).symm)).trans (hc _))

theorem ext (h : ScalarLimit p) {x y : L.M} (w : ∀ n, L.ev n x = L.ev n y) : x = y :=
  (L.glue h (fun n => L.ev n y) (fun n => L.comm n y)).unique w (fun _ => rfl)

private theorem hom (K : Lift p N t) (h : ScalarLimit p) :
    ∃ f : L.M ⟶ K.M, ∀ n (x : L.M), K.ev n (f x) = L.ev n x := by
  have g (x : L.M) := K.glue h (fun n => L.ev n x) (fun n => L.comm n x)
  let f (x : L.M) := (g x).choose
  have hf (n) (x : L.M) : K.ev n (f x) = L.ev n x := (g x).choose_spec.1 n
  refine ⟨ofHom (X := L.M) (Y := K.M) { toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    refine K.ext h fun n => ?_
    exact (hf n _).trans (((L.ev n).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (hf n x).symm (hf n y).symm).trans ((K.ev n).hom.map_add _ _).symm))
  · intro a x
    refine K.ext h fun n => ?_
    exact (hf n _).trans (((L.ev n).hom.map_smul _ _).trans
      ((congrArg (fun w => a • w) (hf n x).symm).trans ((K.ev n).hom.map_smul _ _).symm))

/-- Two lifts are identified by the reductions. -/
theorem iso (K : Lift p N t) (h : ScalarLimit p) :
    ∃ f : L.M ≅ K.M, ∀ n (x : L.M), K.ev n (f.hom x) = L.ev n x := by
  obtain ⟨f,hf⟩ := L.hom K h
  obtain ⟨g,hg⟩ := K.hom L h
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      L.ext h fun n => (hg n _).trans (hf n x))
  · exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      K.ext h fun n => (hf n _).trans (hg n x))

end Lift
end Masullo.ADIV.AdicComparison
