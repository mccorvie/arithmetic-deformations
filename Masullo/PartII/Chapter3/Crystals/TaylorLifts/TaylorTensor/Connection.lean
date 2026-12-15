module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Diagrams
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Compute the connection of a pairing directly from the two maps to the
first-order PD diagonal. The quadratic error vanishes there because the
ordinary square of the diagonal ideal lies in its second PD filtration ideal.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped MonoidalCategory TensorProduct
universe u

section Difference
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (X : Cris S)
private def proj : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
local notation "Q" => proj X

private theorem square_zero (z w : X.iOne.carrier) : Q z * Q w = 0 := by
  classical
  rw [← map_mul]
  change Ideal.Quotient.mk X.dividedSquare _ = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((X.iOne.toIsSubDPIdeal.dividedPowers X.bOne.dividedPowers).pow_le_pdFiltration 2
      (by rw [pow_two]; exact Ideal.mul_mem_mul z.property w.property))

variable {M N L : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [Module X.B M] [Module X.B N] [Module X.B L]
  {M' N' L' : Type u} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
  [Module X.firstOrder.B M'] [Module X.firstOrder.B N'] [Module X.firstOrder.B L']

/-- The conormal inclusions intertwine a pair of linear maps as soon as
those maps agree on the splitting used for the scalar action. -/
private theorem conormal_map (r : M → M') (s : L → L')
    (i : M ⊗[X.B] X.Omega →+ M') (j : L ⊗[X.B] X.Omega →+ L')
    (hi : ∀ m (z : X.iOne.carrier),
      i (m ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) = Q z • r m)
    (hj : ∀ m (z : X.iOne.carrier),
      j (m ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) = Q z • s m)
    (f : M →ₗ[X.B] L) (g : M' →ₗ[X.firstOrder.B] L') (h : ∀ m, g (r m) = s (f m))
    (t : M ⊗[X.B] X.Omega) :
    j (f.rTensor X.Omega t) = g (i t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul m ω =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
    exact (hj (f m) z).trans ((congrArg g (hi m z)).trans
      ((g.map_smul _ _).trans (congrArg (Q z • ·) (h m)))).symm

private theorem conormal_pair_zero (r : M → M') (s : N → N')
    (i : M ⊗[X.B] X.Omega →+ M') (j : N ⊗[X.B] X.Omega →+ N')
    (hi : ∀ m (z : X.iOne.carrier),
      i (m ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) = Q z • r m)
    (hj : ∀ n (z : X.iOne.carrier),
      j (n ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) = Q z • s n)
    (g : M' →ₗ[X.firstOrder.B] N' →ₗ[X.firstOrder.B] L')
    (t : M ⊗[X.B] X.Omega) (u : N ⊗[X.B] X.Omega) :
    g (i t) (j u) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, zero_add]
  | tmul m ω =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
    | tmul n η =>
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ η
      refine (congrArg₂ (fun a b => g a b) (hi m z) (hj n w)).trans ?_
      rw [g.map_smul, LinearMap.smul_apply, map_smul, smul_smul, square_zero, zero_smul]

private theorem difference (g : M' →ₗ[X.firstOrder.B] N' →ₗ[X.firstOrder.B] L')
    (x y : M') (z w : N') (h : g (x - y) (z - w) = 0) :
    g x z - g y w = g (x - y) w + g y (z - w) := by
  have he : g x z - g y z = g x w - g y w := by
    rw [map_sub, g.map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  rw [g.map_sub, LinearMap.sub_apply, map_sub, ← he]
  abel

end Difference

section Local
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (F G E : Crystal S)

private theorem connection_pair
    (b : ∀ X : Cris S, F.value X →ₗ[X.B] G.value X →ₗ[X.B] E.value X)
    (hb : ∀ {X Y : Cris S} (f : X ⟶ Y) (x : F.value X) (y : G.value X),
      b Y (F.obj.map f.op.op x) (G.obj.map f.op.op y) = E.obj.map f.op.op (b X x y))
    (X : Cris S) (x : F.value X) (y : G.value X) :
    E.connection X (b X x y) =
      ((b X).flip y).rTensor X.Omega (F.connection X x) +
      (b X x).rTensor X.Omega (G.connection X y) := by
  obtain ⟨_, _, hs⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hs .left
  obtain ⟨r, hr, _⟩ := hs .right
  obtain ⟨i, _, hi, hF⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨j, _, hj, hG⟩ := (G.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨k, hinj, hk, hE⟩ := (E.existsUnique_connection X).exists.choose_spec l r hl hr
  let res (P : Crystal S) (a : X ⟶ X.firstOrder) (m : P.value X) : P.value X.firstOrder :=
    P.obj.map a.op.op m
  let u := b X.firstOrder
  have hz : u (res F l x - res F r x) (res G l y - res G r y) = 0 := by
    have e := conormal_pair_zero X (res F r) (res G r) i j hi hj u
      (F.connection X x) (G.connection X y)
    exact (congrArg₂ (fun v w => u v w) (hF x) (hG y)).symm.trans e
  have hu := conormal_map X (res F r) (res E r) i k hi hk ((b X).flip y)
    (u.flip (res G r y)) (fun v => hb r v y) (F.connection X x)
  have hv := conormal_map X (res G r) (res E r) j k hj hk (b X x)
    (u (res F r x)) (hb r x) (G.connection X y)
  apply hinj
  rw [map_add, hu, hv]
  exact (hE _).trans ((congrArg₂ (· - ·) (hb l x y).symm (hb r x y).symm).trans
    ((difference X u _ _ _ _ hz).trans
      (congrArg₂ (· + ·) (congrArg (u.flip (res G r y)) (hF x).symm)
        (congrArg (u (res F r x)) (hG y).symm))))

end Local
section Crystals
open GlobalCris FibreConnection
variable {H : Situation.{u}} {F G E : GlobalCris.Crystal H}

/-- Coefficients of a GB crystal over the diagram of commutative rings. -/
@[expose] def coeff (F : GlobalCris.Crystal H) :
    PresheafOfModulesOfCommRing.{u} (crystallineRings H) :=
  (coefficients H).obj F

/-- The bilinear pairing on any crystalline thickening. -/
@[expose] def crystalPair (φ : coeff F ⊗ coeff G ⟶ coeff E) (Y : GlobalCris.Object H) :
    moduleAt F Y →ₗ[Y.D.B] moduleAt G Y →ₗ[Y.D.B] moduleAt E Y :=
  (TensorProduct.mk Y.D.B (moduleAt F Y) (moduleAt G Y)).compr₂
    (show moduleAt F Y ⊗[Y.D.B] moduleAt G Y →ₗ[Y.D.B] moduleAt E Y from (φ.app (op Y)).hom)

/-- A pairing restricts along any arrow, in particular the two lists of lifts. -/
theorem crystalPair_map (φ : coeff F ⊗ coeff G ⟶ coeff E)
    {Y Z : GlobalCris.Object H} (f : Z ⟶ Y)
    (x : moduleAt F Y) (y : moduleAt G Y) :
    crystalPair φ Z ((coeff F).map f.op x) ((coeff G).map f.op y) =
      (coeff E).map f.op (crystalPair φ Y x y) :=
  let z : moduleAt F Y ⊗[Y.D.B] moduleAt G Y := x ⊗ₜ[Y.D.B] y
  PresheafOfModules.naturality_apply φ f.op z

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The connection extracted from a product
of transports is the sum of the two partial connections, already on each
crystalline thickening. This holds for every natural bilinear pairing. -/
theorem connection_crystalPair (φ : coeff F ⊗ coeff G ⟶ coeff E)
    (Y : GlobalCris.Object H) [Algebra.FiniteType Y.chart.A Y.chart.base.R]
    (x : moduleAt F Y) (y : moduleAt G Y) :
    (fixedCrystal E Y.chart).connection Y.D (crystalPair φ Y x y) =
      ((crystalPair φ Y).flip y).rTensor Y.D.Omega ((fixedCrystal F Y.chart).connection Y.D x) +
      (crystalPair φ Y x).rTensor Y.D.Omega ((fixedCrystal G Y.chart).connection Y.D y) :=
  connection_pair (fixedCrystal F Y.chart) (fixedCrystal G Y.chart) (fixedCrystal E Y.chart)
    (fun T => crystalPair φ ⟨Y.chart, T⟩)
    (fun {_ _} f => crystalPair_map φ (Y.chart.fixed.map f.op)) Y.D x y

/-- Paper: Complete Example II.3.4.2.2, p. 185. A section coming from the unit is horizontal
at 1, since the two first-order faces take 1 to the same section. -/
theorem connection_unit_one (φ : PresheafOfModulesOfCommRing.unit (crystallineRings H) ⟶ coeff E)
    (Y : GlobalCris.Object H) [Algebra.FiniteType Y.chart.A Y.chart.base.R] :
    (fixedCrystal E Y.chart).connection Y.D (φ.app (op Y) (1 : Y.D.B)) = 0 := by
  let X := Y.D
  obtain ⟨_, _, hs⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hs .left
  obtain ⟨r, hr, _⟩ := hs .right
  obtain ⟨i, hi, _, hd⟩ := ((fixedCrystal E Y.chart).existsUnique_connection X).exists.choose_spec
    l r hl hr
  let Z : GlobalCris.Object H := ⟨Y.chart, X.firstOrder⟩
  have h (f : Z ⟶ Y) : (coeff E).map f.op (φ.app (op Y) (1 : Y.D.B)) =
      φ.app (op Z) (1 : Z.D.B) :=
    (PresheafOfModules.naturality_apply φ f.op (1 : Y.D.B)).symm.trans
      (congrArg (φ.app (op Z)) f.ring.map_one)
  apply hi
  exact (hd _).trans ((sub_eq_zero.mpr ((h (Y.chart.fixed.map l.op)).trans
    (h (Y.chart.fixed.map r.op)).symm)).trans i.map_zero.symm)

end Crystals
end Masullo.ADIV.TaylorIdentification
