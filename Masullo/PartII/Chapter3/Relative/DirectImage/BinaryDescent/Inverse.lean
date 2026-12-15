module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Linear
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Lift
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Realization
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Comparison of two presentations of
the same principal open. Assign lifts to generators in degree zero.
Extending the assignments in every slot gives the inverse map, and
extending two different assignments on consecutive blocks of slots
gives the homotopies. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "Q[" X "," i "," n "]" => D[X,i] ⧸ System.level F[X,i] n
local notation "R₀" => A ⧸ G.I
local notation "Poly[" X "]" => MvPolynomial (DiagonalChart.V (SmoothChart.chart X)) (R₀)

local notation "B[" X "," i "," n "]" => Fibre.tr D[X,i] n
local notation "slots[" X "," i "]" => Fin (SimplexCategory.len i + 1) × DiagonalChart.V (SmoothChart.chart X)

section
variable {S : Type u} [CommRing S]
variable {c : (A ⧸ G.I) →+* S}
    {P Q H : Δ ⥤ ModuleCat.{u} A}

private def order (n : ℕ) : ℕ+ := ⟨n+1, Nat.succ_pos n⟩

-- A finite presentation at every positive order, together with its
-- specified limit. Only the factorial quotients need divided powers.
private structure SlotSystem (c : (A ⧸ G.I) →+* S) (P : Δ ⥤ ModuleCat.{u} A) where
  V : Type u
  val : V → S
  B : Δ → ℕ → DividedPowerRing.{u}
  base : ∀ i n, (R₀) →+* B i n
  red : ∀ i n, B i n →+* S
  var : ∀ i : Δ, ∀ n, Fin (i.len+1) → V → B i n
  bound : ∀ i n, (pdSystem (B i n).dividedPowers).level (n+1) = ⊥
  ker : ∀ i n, RingHom.ker (red i n) = (B i n).ideal
  onto : ∀ i n, Function.Surjective (red i n)
  red_base : ∀ i n r, red i n (base i n r) = c r
  red_var : ∀ i n s v, red i n (var i n s v) = val v
  uniq : ∀ i n (D : DividedPowerRing.{u}) (f g : B i n →+* D),
    (B i n).dividedPowers.IsDPMorphism D.dividedPowers f →
    (B i n).dividedPowers.IsDPMorphism D.dividedPowers g →
    (∀ r, f (base i n r) = g (base i n r)) →
    (∀ s v, f (var i n s v) = g (var i n s v)) → f = g
  lift : ∀ i n (D : DividedPowerRing.{u}) (b : (R₀) →+* D) (t : D →+* S),
    (pdSystem D.dividedPowers).level (n+1) = ⊥ →
    RingHom.ker t = D.ideal → Function.Surjective t → (∀ r, t (b r) = c r) →
    ∀ w : Fin (i.len+1) → V → D, (∀ s v, t (w s v) = val v) →
      ∃ f : B i n →+* D, (B i n).dividedPowers.IsDPMorphism D.dividedPowers f ∧
        (∀ r, f (base i n r) = b r) ∧ ∀ s v, f (var i n s v) = w s v
  step : ∀ i n, B i (n+1) →+* B i n
  step_dp : ∀ i n, (B i (n+1)).dividedPowers.IsDPMorphism (B i n).dividedPowers (step i n)
  step_base : ∀ i n r, step i n (base i (n+1) r) = base i n r
  step_var : ∀ i n s v, step i n (var i (n+1) s v) = var i n s v
  step_surj : ∀ i n, Function.Surjective (step i n)
  op : ∀ {i j : Δ}, (i ⟶ j) → ∀ n, B i n →+* B j n
  op_dp : ∀ {i j : Δ} (θ : i ⟶ j) n,
    (B i n).dividedPowers.IsDPMorphism (B j n).dividedPowers (op θ n)
  op_base : ∀ {i j : Δ} (θ : i ⟶ j) n r, op θ n (base i n r) = base j n r
  op_var : ∀ {i j : Δ} (θ : i ⟶ j) n s v, op θ n (var i n s v) = var j n (θ.toOrderHom s) v
  proj : ∀ i n, P.obj i → B i n
  proj_add : ∀ i n x y, proj i n (x+y) = proj i n x + proj i n y
  proj_smul : ∀ i n (r : A) x,
    proj i n (r • x) = base i n (Ideal.Quotient.mk G.I r) * proj i n x
  proj_op : ∀ {i j : Δ} (θ : i ⟶ j) n x, proj j n (P.map θ x) = op θ n (proj i n x)
  proj_step : ∀ i n x, step i n (proj i (n+1) x) = proj i n x
  ext : ∀ i x y, (∀ n, proj i n x = proj i n y) → x = y
  complete : ∀ i (v : ∀ n, B i n), (∀ n, step i n (v (n+1)) = v n) →
    ∃ x, ∀ n, proj i n x = v n

namespace SlotSystem
variable (M : SlotSystem c P) (L : SlotSystem c Q)

private def Good {i : Δ} (x : P.obj i) (v : S) := ∀ n, M.red i n (M.proj i n x) = v

private theorem reduction {i : Δ} {m : ℕ} {D : DividedPowerRing.{u}}
    (f : M.B i m →+* D) (hf : (M.B i m).dividedPowers.IsDPMorphism D.dividedPowers f)
    (t : D →+* S) (ht : RingHom.ker t = D.ideal)
    (hc : ∀ r, t (f (M.base i m r)) = c r)
    (hv : ∀ s v, t (f (M.var i m s v)) = M.val v) :
    t.comp f = M.red i m := by
  refine M.uniq i m (botDPRing S) _ _ ((closed_dp t ht.ge).comp _ hf)
    (closed_dp _ (M.ker i m).ge) (fun r => (hc r).trans (M.red_base i m r).symm)
    (fun s v => (hv s v).trans (M.red_var i m s v).symm)

private theorem lift_section (i : Δ) (z : S) : ∃ x : P.obj i, M.Good x z := by
  obtain ⟨v, hv⟩ := M.onto i 0 z
  let y : ∀ n, M.B i n := Nat.rec v fun n b => (M.step_surj i n b).choose
  have hy (n : ℕ) : M.step i n (y (n+1)) = y n := (M.step_surj i n (y n)).choose_spec
  obtain ⟨x, hx⟩ := M.complete i y hy
  refine ⟨x, fun n => ?_⟩
  rw [hx]
  induction n with
  | zero => exact hv
  | succ n ih =>
    have h := M.reduction (M.step i n) (M.step_dp i n) (M.red i n) (M.ker i n)
      (fun r => by rw [M.step_base, M.red_base]) (fun s v => by rw [M.step_var, M.red_var])
    rw [← h, RingHom.comp_apply, hy, ih]

private def mark (i : Δ) (s : Fin (i.len+1)) (v : M.V) : P.obj i :=
  (M.complete i (fun n => M.var i n s v) (fun _ => M.step_var _ _ _ _)).choose

private theorem proj_mark (i : Δ) (s : Fin (i.len+1)) (v : M.V) (n : ℕ) :
    M.proj i n (M.mark i s v) = M.var i n s v :=
  (M.complete i (fun n => M.var i n s v) (fun _ => M.step_var _ _ _ _)).choose_spec n

private theorem map_mark (θ : i ⟶ j) (s : Fin (i.len+1)) (v : M.V) :
    P.map θ (M.mark i s v) = M.mark j (θ.toOrderHom s) v := by
  apply M.ext
  intro n
  rw [M.proj_op, M.proj_mark, M.proj_mark, M.op_var]

private def Admits {i j : Δ} (h : P.obj i ⟶ Q.obj j) : Prop :=
  ∀ n, ∃ f : M.B i n →+* L.B j n,
    (M.B i n).dividedPowers.IsDPMorphism (L.B j n).dividedPowers f ∧
    (∀ r, f (M.base i n r) = L.base j n r) ∧
    (∀ x, L.proj j n (h x) = f (M.proj i n x)) ∧ (L.red j n).comp f = M.red i n

private theorem admits_op (θ : i ⟶ j) : M.Admits M (P.map θ) :=
  fun n => ⟨_, M.op_dp θ n, M.op_base θ n, M.proj_op θ n,
    M.reduction _ (M.op_dp θ n) _ (M.ker j n) (fun r => by rw [M.op_base, M.red_base])
      (fun s v => by rw [M.op_var, M.red_var])⟩

private theorem admits_good {h : P.obj i ⟶ Q.obj j} (hh : M.Admits L h)
    {x : P.obj i} {v : S} (hx : M.Good x v) : L.Good (h x) v := by
  intro n
  obtain ⟨f, -, -, e, a⟩ := hh n
  rw [e, ← RingHom.comp_apply, a, hx n]

private theorem admits_comp (K : SlotSystem (G := G) c H) {f : P.obj i ⟶ Q.obj j} {g : Q.obj j ⟶ H.obj k}
    (hf : M.Admits L f) (hg : L.Admits K g) : M.Admits K (f ≫ g) := by
  intro n
  obtain ⟨p, hp, bp, ep, ap⟩ := hf n
  obtain ⟨q, hq, bq, eq, aq⟩ := hg n
  refine ⟨_, hq.comp _ hp, fun r => ?_, fun x => ?_, ?_⟩
  · rw [RingHom.comp_apply, bp, bq]
  · rw [ModuleCat.comp_apply, eq, ep, RingHom.comp_apply]
  · rw [← RingHom.comp_assoc, aq, ap]

private theorem admits_ext {f g : P.obj i ⟶ Q.obj j} (hf : M.Admits L f) (hg : M.Admits L g)
    (h : ∀ s v, f (M.mark i s v) = g (M.mark i s v)) : f = g := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => L.ext j _ _ fun n => ?_
  obtain ⟨p, hp, bp, ep, -⟩ := hf n
  obtain ⟨q, hq, bq, eq, -⟩ := hg n
  have e : p = q := by
    refine M.uniq i n _ _ _ hp hq (fun r => (bp r).trans (bq r).symm) ?_
    intro s v
    have a := congrArg (L.proj j n) (h s v)
    rwa [ep, eq, M.proj_mark] at a
  exact (ep x).trans (e.symm ▸ (eq x).symm)

private theorem extend (w : Fin (i.len+1) → M.V → Q.obj j)
    (hw : ∀ s v, L.Good (w s v) (M.val v)) :
    ∃ h : P.obj i ⟶ Q.obj j, M.Admits L h ∧ ∀ s v, h (M.mark i s v) = w s v := by
  choose f hf bf vf using fun n => M.lift i n (L.B j n) (L.base j n) (L.red j n) (L.bound j n)
    (L.ker j n) (L.onto j n) (L.red_base j n) (fun s v => L.proj j n (w s v)) (fun s v => hw s v n)
  have e (n : ℕ) : (L.step j n).comp (f (n+1)) = (f n).comp (M.step i n) := by
    refine M.uniq i (n+1) _ _ _ ((L.step_dp j n).comp _ (hf _)) ((hf n).comp _ (M.step_dp i n))
      (fun r => ?_) (fun s v => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, bf, L.step_base, M.step_base, bf]
    · rw [RingHom.comp_apply, RingHom.comp_apply, vf, L.proj_step, M.step_var, vf]
  have hex (x : P.obj i) : ∃ y : Q.obj j, ∀ n, L.proj j n y = f n (M.proj i n x) := by
    refine L.complete j _ (fun n => ?_)
    rw [← RingHom.comp_apply, e, RingHom.comp_apply, M.proj_step]
  choose h hh using hex
  let l : P.obj i ⟶ Q.obj j := ModuleCat.ofHom (show P.obj i →ₗ[A] Q.obj j from
    { toFun := h
      map_add' := by
        intro a b
        apply L.ext
        intro n
        rw [hh, M.proj_add, map_add, L.proj_add, hh, hh]
      map_smul' := by
        intro r a
        change h (r • a) = r • h a
        apply L.ext
        intro n
        rw [hh, M.proj_smul, map_mul, bf, L.proj_smul, hh] })
  refine ⟨l, fun n => ⟨_, hf n, bf n, fun x => hh x n, M.reduction _ (hf n) _ (L.ker j n)
    (fun r => by rw [bf, L.red_base]) (fun s v => by rw [vf]; exact hw s v n)⟩, ?_⟩
  intro s v
  change h _ = _
  apply L.ext
  intro n
  rw [hh, M.proj_mark, vf]

private def vertex (i : Δ) (s : Fin (i.len+1)) : SimplexCategory.mk 0 ⟶ i :=
  SimplexCategory.Hom.mk (OrderHom.const _ s)

private theorem along : ∃ h : P ⟶ Q, ∀ i, M.Admits L (h.app i) := by
  choose w hw using fun v => L.lift_section (SimplexCategory.mk 0) (M.val v)
  choose f hf ef using fun i => M.extend L (i := i) (j := i)
    (fun s v => Q.map (vertex i s) (w v))
    (fun s v => L.admits_good L (L.admits_op _) (hw v))
  refine ⟨{ app := f, naturality := ?_ }, hf⟩
  intro i j θ
  refine M.admits_ext L (M.admits_comp M L (M.admits_op θ) (hf j))
    (M.admits_comp L L (hf i) (L.admits_op θ)) (fun s v => ?_)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, M.map_mark, ef, ef, ← ModuleCat.comp_apply,
    ← Q.map_comp]
  rfl

private def twice {a b : ℕ} (θ : Fin a →o Fin b) : Fin (a+a) →o Fin (b+b) where
  toFun := Fin.append (Fin.castAdd b ∘ θ) (Fin.natAdd b ∘ θ)
  monotone' := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij ⊢
    · exact θ.monotone hij
    · omega
    · omega
    · exact Nat.add_le_add_left (θ.monotone (Nat.le_of_add_le_add_left hij)) _

private theorem twice_left {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.castAdd a i) = Fin.castAdd b (θ i) := Fin.append_left _ _ _

private theorem twice_right {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.natAdd a i) = Fin.natAdd b (θ i) := Fin.append_right _ _ _

private def double : Δ ⥤ Δ where
  obj a := .mk (a.len+1+a.len)
  map φ := SimplexCategory.Hom.mk (twice φ.toOrderHom)
  map_id a := by
    ext i : 3
    change twice (OrderHom.id : Fin (a.len+1) →o _) i = i
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)
  map_comp {a b c} φ ψ := by
    ext i : 3
    change twice (ψ.toOrderHom.comp φ.toOrderHom) i =
      twice ψ.toOrderHom (twice φ.toOrderHom i)
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)

private def first : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.castAdd (a.len+1), fun _ _ h => h⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_left _ _ i).symm

private def second : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.natAdd (a.len+1), fun _ _ h => Nat.add_le_add_left h _⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_right _ _ i).symm

private theorem homotopic (f : P ⟶ P)
    (hf : ∀ i, M.Admits M (f.app i)) : BlockHomotopic f (𝟙 P) := by
  let w (i : Δ) : Fin ((double.obj i).len+1) → M.V → P.obj i :=
    Fin.append (m := i.len+1) (n := i.len+1)
      (fun s v => f.app i (M.mark i s v)) (M.mark i)
  have h (i : Δ) (s : Fin ((double.obj i).len+1)) (v : M.V) :
      M.Good (w i s v) (M.val v) := by
    have hm (s : Fin (i.len+1)) : M.Good (M.mark i s v) (M.val v) :=
      fun n => (congrArg (M.red i n) (M.proj_mark i s v n)).trans (M.red_var i n s v)
    cases s using Fin.addCases (m := i.len+1) (n := i.len+1) with
    | left s =>
      simp only [w, Fin.append_left]
      exact M.admits_good M (hf i) (hm s)
    | right s =>
      simp only [w, Fin.append_right]
      exact hm s
  choose t ht et using fun i => M.extend M (i := double.obj i) (j := i) (w i) (h i)
  let α : double ⋙ P ⟶ P :=
    { app := t
      naturality := by
        intro i j θ
        refine M.admits_ext M (M.admits_comp M M (M.admits_op (double.map θ)) (ht j))
          (M.admits_comp M M (ht i) (M.admits_op θ)) (fun s v => ?_)
        dsimp only [Functor.comp_map]
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply, M.map_mark, et, et]
        change w j (twice θ.toOrderHom s) v = P.map θ (w i s v)
        cases s using Fin.addCases (m := i.len+1) (n := i.len+1) <;>
          simp only [w, twice_left, twice_right, Fin.append_left, Fin.append_right, M.map_mark]
        rw [← ModuleCat.comp_apply, ← f.naturality, ModuleCat.comp_apply, M.map_mark] }
  refine ⟨double, first, second, α, ?_, ?_⟩
  · ext1 i
    refine M.admits_ext M (hf i)
      (M.admits_comp M M (M.admits_op (first.app i)) (ht i)) (fun s v => ?_)
    change _ = t i (P.map (first.app i) (M.mark i s v))
    erw [M.map_mark (i := i) (j := double.obj i) (first.app i), et]
    change _ = w i (Fin.castAdd (i.len+1) s) v
    simp only [w, Fin.append_left]
  · ext1 i
    have hi : M.Admits M (𝟙 (P.obj i)) := by
      rw [← P.map_id]
      exact M.admits_op _
    refine M.admits_ext M hi
      (M.admits_comp M M (M.admits_op (second.app i)) (ht i)) (fun s v => ?_)
    change M.mark i s v = t i (P.map (second.app i) (M.mark i s v))
    erw [M.map_mark (i := i) (j := double.obj i) (second.app i), et]
    change _ = w i (Fin.natAdd (i.len+1) s) v
    simp only [w, Fin.append_right]

private theorem invert
    (f : P ⟶ Q) (hf : ∀ i, M.Admits L (f.app i)) : HasBlockInverse f := by
  obtain ⟨h, hh⟩ := L.along M
  exact ⟨h, M.homotopic _ (fun i => M.admits_comp L M (hf i) (hh i)),
    L.homotopic _ (fun i => L.admits_comp M L (hh i) (hf i))⟩

end SlotSystem
end

open TauCeti
section
variable {D : ℕ → Type u} [∀ n, CommRing (D n)]

private theorem tail_ext (p : ∀ n, D (n+1) →+* D n) (x y : ringTowerLimit p) (h : ∀ n, x.val (n+1) = y.val (n+1)) :
    x = y := by
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    rw [← mem_ringTowerLimit.mp x.property 0, ← mem_ringTowerLimit.mp y.property 0, h]
  | succ n => exact h n

private theorem tail_complete (p : ∀ n, D (n+1) →+* D n)
    (v : ∀ n, D (n+1)) (h : ∀ n, p (n+1) (v (n+1)) = v n) :
    ∃ x : ringTowerLimit p, ∀ n, x.val (n+1) = v n := by
  let z : ∀ n, D n := fun n => Nat.casesOn n (p 0 (v 0)) v
  refine ⟨⟨z, mem_ringTowerLimit.mpr ?_⟩, fun _ => rfl⟩
  rintro (_ | n)
  · rfl
  · exact h n
end

local notation "cs[" X "]" => openScalars ((SmoothChart.point X) ≫ g) (DiagonalChart.U (SmoothChart.chart X))

private def scalarAt (X : SmoothChart g) (i : Δ) (n : ℕ+) : (R₀) →+* B[X,i,n] :=
  (gen X i n).comp MvPolynomial.C

private def varAt (X : SmoothChart g) (i : Δ) (n : ℕ+) (s : Fin (i.len+1)) (v : X.chart.V) :
    B[X,i,n] := gen X i n (MvPolynomial.X (s,v))

private theorem scalar_closed (X : SmoothChart g) (i : Δ) (n : ℕ+) (r : R₀) :
    aug X i n (scalarAt X i n r) = cs[X] r := by
  have e := RingHom.congr_fun (pdAugmentation_exists X.chart i n).exists.choose_spec.2
    (MvPolynomial.C r)
  erw [MvPolynomial.eval₂Hom_C] at e
  exact e

private theorem var_closed (X : SmoothChart g) (i : Δ) (n : ℕ+) (s : Fin (i.len+1))
    (v : X.chart.V) : aug X i n (varAt X i n s v) = v.val := by
  have e := RingHom.congr_fun (pdAugmentation_exists X.chart i n).exists.choose_spec.2
    (MvPolynomial.X (s,v))
  erw [MvPolynomial.eval₂Hom_X'] at e
  exact e

private theorem finite_dp (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ+) :
    B[X,i,n].dividedPowers.IsDPMorphism B[Z,j,n].dividedPowers (pdLevel a θ n.val) :=
  DividedPowers.IsDPMorphism.of_comp _ _ _ (cut X i n) _ rfl (cut_dp X i n)
    ((cut_dp Z j n).comp _ (pd_dp a θ))

private theorem step_dp (X : SmoothChart g) (i : Δ) (n : ℕ) :
    B[X,i,order (n+1)].dividedPowers.IsDPMorphism B[X,i,order n].dividedPowers
      (F[X,i].step (n+1)) :=
  DividedPowers.IsDPMorphism.of_comp _ _ _ (cut X i (order (n+1))) _ rfl
    (cut_dp X i (order (n+1))) (cut_dp X i (order n))

private theorem scalar_map (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ+) (r : R₀) :
    pdLevel a θ n.val (scalarAt X i n r) = scalarAt Z j n r := by
  refine congrArg (cut Z j n) ((RingHom.congr_fun (pd_polynomial a θ) (MvPolynomial.C r)).trans ?_)
  exact congrArg P[Z,j].algebraMap.toRingHom (MvPolynomial.rename_C _ _)

private def restrictVar (a : X ⟶ Z) (v : X.chart.V) : Z.chart.V :=
  ⟨a.map.appLE _ _ a.lands v.val, a.members _ v.property⟩

private theorem var_map (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ+) (s : Fin (i.len+1))
    (v : X.chart.V) :
    pdLevel a θ n.val (varAt X i n s v) = varAt Z j n (θ.toOrderHom s) (restrictVar a v) := by
  refine congrArg (cut Z j n) ((RingHom.congr_fun (pd_polynomial a θ)
    (MvPolynomial.X (s,v))).trans ?_)
  exact congrArg P[Z,j].algebraMap.toRingHom (MvPolynomial.rename_X _ _)

private theorem var_op (θ : i ⟶ j) (n : ℕ+) (s : Fin (i.len+1)) (v : X.chart.V) :
    pdLevel (𝟙 X) θ n.val (varAt X i n s v) = varAt X j n (θ.toOrderHom s) v := by
  rw [var_map]
  apply congrArg
  apply Subtype.ext
  change (𝟙 X.test : X.test ⟶ X.test).appLE X.chart.U X.chart.U le_rfl _ = _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change X.test.presheaf.map (𝟙 _) _ = _
  rw [X.test.presheaf.map_id]
  rfl

private theorem eval_lifts (X : SmoothChart g) (i : Δ) (n : ℕ+)
    {R : Type u} [CommRing R] (a : Γ(X.test, X.chart.U) →+* R)
    (D : DividedPowerRing.{u}) (b : (R₀) →+* D) (t : D →+* R)
    (hb : ∀ r, t (b r) = a (cs[X] r))
    (w : Fin (i.len+1) → X.chart.V → D) (hw : ∀ s v, t (w s v) = a v.val) :
    t.comp (MvPolynomial.eval₂Hom b (fun v : slots[X,i] => w v.1 v.2)) =
      a.comp ((aug X i n).comp (gen X i n)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hb]
    exact congrArg a (scalar_closed X i n r).symm
  · rintro ⟨s,v⟩
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hw]
    exact congrArg a (var_closed X i n s v).symm

private theorem scalar_coeff (X : SmoothChart g) (i : Δ) (n : ℕ+) (r : R₀) :
    (algebraMap (R₀) (X.chart.completedPD i.len) r).val n.val = scalarAt X i n r := by
  change cut X i n (P[X,i].structureMap.toRingHom r) = _
  rw [← P[X,i].algebraMap_comp]
  rfl

private def target (X : SmoothChart g) :
    SlotSystem (G := G) (cs[X]) ((special g).obj X) where
  V := X.chart.V
  val := Subtype.val
  B i n := B[X,i,order n]
  base i n := scalarAt X i (order n)
  red i n := aug X i (order n)
  var i n := varAt X i (order n)
  bound i n := Fibre.bound _ (order n)
  ker i n := aug_ker X i (order n)
  onto i n := by
    intro z
    obtain ⟨p, hp⟩ := X.chart.generates z
    exact ⟨_, (aug_slot X i (order n) 0 p).trans hp⟩
  red_base i n := scalar_closed X i (order n)
  red_var i n := var_closed X i (order n)
  uniq i n D f g hf hg h e := cut_ext hf hg (MvPolynomial.ringHom_ext h (fun v => e v.1 v.2))
  lift i n D b t hd ht _ hb w hw := by
    obtain ⟨f, hf, e, -⟩ := cut_lift X i (order n) D hd t ht (RingHom.id _)
      _ (eval_lifts X i (order n) (RingHom.id _) D b t hb w hw)
    exact ⟨f, hf, fun r => (RingHom.congr_fun e (MvPolynomial.C r)).trans
      (MvPolynomial.eval₂Hom_C _ _ _), fun s v => (RingHom.congr_fun e (MvPolynomial.X (s,v))).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  step i n := F[X,i].step (n+1)
  step_dp := step_dp X
  step_base _ _ _ := rfl
  step_var _ _ _ _ := rfl
  step_surj i n := by
    intro z
    obtain ⟨y, rfl⟩ := (show Function.Surjective (cut X i (order n)) from
      Ideal.Quotient.mk_surjective) z
    exact ⟨cut X i (order (n+1)) y, rfl⟩
  op θ n := pdLevel (𝟙 X) θ (n+1)
  op_dp θ n := finite_dp (𝟙 X) θ (order n)
  op_base θ n := scalar_map (𝟙 X) θ (order n)
  op_var θ n := var_op θ (order n)
  proj i n x := (show X.chart.completedPD i.len from x).val (n+1)
  proj_add _ _ _ _ := rfl
  proj_smul i n r x := congrArg (fun b : Q[X,i,n+1] =>
    b * (show X.chart.completedPD i.len from x).val (n+1))
      (scalar_coeff X i (order n) (Ideal.Quotient.mk G.I r))
  proj_op {i j} θ n x := by
    change (show X.chart.completedPD j.len from (Substitution.pdDiagram X.chart).map θ x).val _ = _
    rw [← lin_self]
    rfl
  proj_step i n x := mem_ringTowerLimit.mp
    (show X.chart.completedPD i.len from x).property (n+1)
  ext i := tail_ext (D := fun m => Q[X,i,m]) F[X,i].step
  complete i := tail_complete (D := fun m => Q[X,i,m]) F[X,i].step

private theorem canonical_scalar (a : X ⟶ Z) (r : R₀) :
    cs[Z] r = a.map.appLE _ _ a.lands (cs[X] r) := by
  have e := Scheme.Hom.appLE_comp_appLE a.map (X.point ≫ g) ⊤ X.chart.U Z.chart.U le_top a.lands
  rw [← Category.assoc, a.over] at e
  exact RingHom.congr_fun
    (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (R₀))).inv ≫ v).hom) e).symm r

private theorem step_surj (X : SmoothChart g) (i : Δ) (u : Poly[X]) (n : ℕ) :
    Function.Surjective (locStep X i u n) := by
  have : IsLocalization.Away (F[X,i].step n (atSlot X i (n+1) 0 u)) (away X i n u) :=
    awayLocalization X i n u
  refine loc_surj (F[X,i].step n) ?_ (atSlot X i (n+1) 0 u) (locStep X i u n)
    (locStep_loc (i := i) (u := u) n)
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ b, rfl⟩

private theorem open_step_dp (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) :
    (thick X i (order (n+1)) u).dividedPowers.IsDPMorphism
      (thick X i (order n) u).dividedPowers (locStep X i u (n+1)) := by
  apply (loc_dp_iff _).mpr
  have e : (locStep X i u (n+1)).comp (loc X i (n+2) u) =
      (loc X i (n+1) u).comp (F[X,i].step (n+1)) :=
    RingHom.ext (locStep_loc (i := i) _)
  erw [e]
  exact (loc_dp X i (order n) u).comp _ (step_dp X i n)

private theorem open_op_dp (θ : i ⟶ j) (n : ℕ+) (u : Poly[X]) :
    (thick X i n u).dividedPowers.IsDPMorphism (thick X j n u).dividedPowers
      (changeSlot θ n.val u) := by
  apply (loc_dp_iff _).mpr
  have e : (changeSlot θ n.val u).comp (loc X i n.val u) =
      (loc X j n.val u).comp (pdLevel (𝟙 X) θ n.val) :=
    RingHom.ext (changeSlot_loc θ n.val u)
  erw [e]
  exact (loc_dp X j n u).comp _ (finite_dp (𝟙 X) θ n)

private def openScalar (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X]) :
    (R₀) →+* thick X i n u := (loc X i n.val u).comp (scalarAt X i n)

private def openVar (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X])
    (s : Fin (i.len+1)) (v : X.chart.V) : thick X i n u :=
  loc X i n.val u (varAt X i n s v)

private theorem open_scalar_map (θ : i ⟶ j) (n : ℕ+) (u : Poly[X]) (r : R₀) :
    changeSlot θ n.val u (openScalar X i n u r) = openScalar X j n u r :=
  (changeSlot_loc θ n.val u _).trans (congrArg (loc X j n.val u) (scalar_map (𝟙 X) θ n r))

private theorem open_var_map (θ : i ⟶ j) (n : ℕ+) (u : Poly[X]) (s : Fin (i.len+1))
    (v : X.chart.V) :
    changeSlot θ n.val u (openVar X i n u s v) = openVar X j n u (θ.toOrderHom s) v :=
  (changeSlot_loc θ n.val u _).trans (congrArg (loc X j n.val u) (var_op θ n s v))

private theorem local_scalar_coeff (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X]) (r : R₀) :
    (sc X i u r).val n.val = openScalar X i n u r :=
  (locLimit_val i u _ n.val).trans (congrArg (loc X i n.val u) (scalar_coeff X i n r))

private def source (a : X ⟶ Z) (ha : IsOpenImmersion a.map)
    {u : Poly[X]} (hu : Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test)) :
    SlotSystem (G := G) (cs[Z]) (localPD X u) where
  V := X.chart.V
  val v := a.map.appLE _ _ a.lands v.val
  B i n := thick X i (order n) u
  base i n := openScalar X i (order n) u
  red i n := (localized_augmentation a ha hu i (order n)).choose
  var i n := openVar X i (order n) u
  bound i n := thick_bound X i (order n) u
  ker i n := (localized_augmentation a ha hu i (order n)).choose_spec.1
  onto i n := localized_surj a ha hu i (order n) _
    (localized_augmentation a ha hu i (order n)).choose_spec.2
  red_base i n r := ((localized_augmentation a ha hu i (order n)).choose_spec.2
    (scalarAt X i (order n) r)).trans
      ((congrArg (a.map.appLE _ _ a.lands) (scalar_closed X i (order n) r)).trans
        (canonical_scalar a r).symm)
  red_var i n s v := ((localized_augmentation a ha hu i (order n)).choose_spec.2
    (varAt X i (order n) s v)).trans
      (congrArg (a.map.appLE _ _ a.lands) (var_closed X i (order n) s v))
  uniq i n D f g hf hg h e :=
    thick_ext hf hg (MvPolynomial.ringHom_ext h (fun v => e v.1 v.2))
  lift i n D b t hd ht hs hb w hw := by
    let d := (a.map.appLE _ _ a.lands).hom
    obtain ⟨f, hf, e, -⟩ := thick_lift X i (order n) u D hd t ht hs d (unit_of_range a hu.le)
      _ (eval_lifts X i (order n) d D b t (fun r => (hb r).trans (canonical_scalar a r)) w hw)
    exact ⟨f, hf, fun r => (RingHom.congr_fun e (MvPolynomial.C r)).trans
      (MvPolynomial.eval₂Hom_C _ _ _), fun s v => (RingHom.congr_fun e (MvPolynomial.X (s,v))).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  step i n := locStep X i u (n+1)
  step_dp i n := open_step_dp X i n u
  step_base i n r := locStep_loc (i := i) (u := u) (n+1) (scalarAt X i (order (n+1)) r)
  step_var i n s v := locStep_loc (i := i) (u := u) (n+1) (varAt X i (order (n+1)) s v)
  step_surj i n := step_surj X i u (n+1)
  op θ n := changeSlot θ (n+1) u
  op_dp θ n := open_op_dp θ (order n) u
  op_base θ n := open_scalar_map θ (order n) u
  op_var θ n := open_var_map θ (order n) u
  proj i n x := (show localized X i u from x).val (n+1)
  proj_add _ _ _ _ := rfl
  proj_smul i n r x := congrArg (fun b : away X i (n+1) u =>
    b * (show localized X i u from x).val (n+1))
      (local_scalar_coeff X i (order n) u (Ideal.Quotient.mk G.I r))
  proj_op θ n x := changeLimit_val θ u x (n+1)
  proj_step i n x := mem_ringTowerLimit.mp (show localized X i u from x).property (n+1)
  ext i := tail_ext (D := fun m => away X i m u) (locStep X i u)
  complete i := tail_complete (D := fun m => away X i m u) (locStep X i u)

private theorem test_dp {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ+)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    (thick X i n u).dividedPowers.IsDPMorphism B[Z,j,n].dividedPowers
      (toTest a θ n.val h) := by
  apply (loc_dp_iff _).mpr
  have e : (toTest a θ n.val h).comp (loc X i n.val u) = pdLevel a θ n.val :=
    RingHom.ext (toTest_loc a θ n.val h)
  erw [e]
  exact finite_dp a θ n

private theorem test_scalar {u : Poly[X]} (a : X ⟶ Z) (i : Δ) (n : ℕ+)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) (r : R₀) :
    toTest a (𝟙 i) n.val h (openScalar X i n u r) = scalarAt Z i n r :=
  (toTest_loc a (𝟙 i) n.val h _).trans (scalar_map a (𝟙 i) n r)

private theorem test_var {u : Poly[X]} (a : X ⟶ Z) (i : Δ) (n : ℕ+)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) (s : Fin (i.len+1)) (v : X.chart.V) :
    toTest a (𝟙 i) n.val h (openVar X i n u s v) = varAt Z i n s (restrictVar a v) :=
  (toTest_loc a (𝟙 i) n.val h _).trans (var_map a (𝟙 i) n s v)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For a principal open the comparison
from the localized PD diagonal to the chosen chart admits an inverse
up to block homotopies. No compatibility of chosen generators other
than that of the given chart arrow is required. -/
public theorem compareOpen_inverse (a : X ⟶ Z) (ha : IsOpenImmersion a.map)
    (u : Poly[X]) (hu : Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test))
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    HasBlockInverse (compareOpen a h) := by
  let M := source a ha hu
  let L := target Z
  apply M.invert L
  intro i n
  let f : M.B i n →+* L.B i n := toTest a (𝟙 i) (n+1) h
  have hd : (M.B i n).dividedPowers.IsDPMorphism (L.B i n).dividedPowers f :=
    test_dp a (𝟙 i) (order n) h
  have hb (r : R₀) : f (M.base i n r) = L.base i n r := test_scalar a i (order n) h r
  refine ⟨f, hd, hb, fun x => toTestLimit_val a (𝟙 i) h x (n+1),
    M.reduction f hd _ (L.ker i n) (fun r => by rw [hb, L.red_base]) ?_⟩
  intro s v
  exact (congrArg (L.red i n) (show f (M.var i n s v) = L.var i n s (restrictVar a v)
    from test_var a i (order n) h s v)).trans (L.red_var i n s (restrictVar a v))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
