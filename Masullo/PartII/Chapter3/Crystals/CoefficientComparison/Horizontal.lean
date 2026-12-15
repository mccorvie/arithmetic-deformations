module

public import Masullo.GeneralBases.Sec6b
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms

/-! The first-order criterion for horizontality also applies to maps
that change the base. This is used for the restriction maps of a crystal. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
universe u

section Tensor

-- Local versions of the private tensor lemmas in GB §6.
/-- Tensor product of two maps over a common change of scalars. -/
@[expose] def tensorSemilinearAddHom {R R' M M' W W' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W']
    {f : R →+* R'} (g : M →ₛₗ[f] M') (k : W →ₛₗ[f] W') :
    M ⊗[R] W →+ M' ⊗[R'] W' :=
  letI : Module R (M' ⊗[R'] W') := Module.compHom _ f
  let bil : M →ₗ[R] W →ₗ[R] M' ⊗[R'] W' :=
    { toFun := fun m ↦
        { toFun := fun w ↦ g m ⊗ₜ[R'] k w
          map_add' := fun w₁ w₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r w ↦ by
            rw [map_smulₛₗ, TensorProduct.tmul_smul]; rfl }
      map_add' := fun m₁ m₂ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, TensorProduct.add_tmul,
          LinearMap.add_apply]
      map_smul' := fun r m ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smulₛₗ,
          LinearMap.smul_apply]; rfl }
  (TensorProduct.lift bil).toAddMonoidHom

/-- Equality on pure tensors with differentials suffices for equality of additive maps. -/
theorem tensor_addHom_ext_of_span {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m w =>
    have hw : w ∈ Submodule.span B (Set.range e) := he.symm ▸ Submodule.mem_top
    revert m
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun m ↦ h m i
    | zero => intro m; simp only [TensorProduct.tmul_zero, map_zero]
    | add x y _ _ ihx ihy => intro m; simp only [TensorProduct.tmul_add, map_add, ihx m, ihy m]
    | smul r x _ ih => intro m; rw [← TensorProduct.smul_tmul, ih (r • m)]

end Tensor

section Comparison

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (E : Crystal S) (T : Cris S)

/-- The two inclusions into the principal parts of order one. -/
@[expose] def face (s : WalkingPair) : T ⟶ T.firstOrder :=
  (T.firstOrder_sections.choose_spec.2 s).choose

/-- Evaluation of a section along one of the two inclusions. -/
@[expose] def pull (s : WalkingPair) (m : E.value T) : E.value T.firstOrder :=
  E.obj.map (face T s).op.op m

private theorem inclusion :
    ∃ ι : E.value T ⊗[T.B] T.Omega →+ E.value T.firstOrder, Function.Injective ι ∧
      (∀ m b, ι (m ⊗ₜ[T.B] T.d b) =
        ((face T .left).hom b - (face T .right).hom b) • pull E T .right m) ∧
      ∀ m, ι (E.connection T m) = pull E T .left m - pull E T .right m := by
  have hl := (T.firstOrder_sections.choose_spec.2 .left).choose_spec.1
  have hr := (T.firstOrder_sections.choose_spec.2 .right).choose_spec.1
  obtain ⟨ι, hi, hd, hc⟩ := (E.existsUnique_connection T).exists.choose_spec
    (face T .left) (face T .right) hl hr
  refine ⟨ι, hi, ?_, hc⟩
  intro m b
  obtain ⟨hb, h⟩ := T.d_apply b
  rw [h]
  refine (hd m ⟨_, hb⟩).trans ?_
  let q : T.bOne →+* T.firstOrder.B := Ideal.Quotient.mk T.dividedSquare
  exact congrArg (· • pull E T .right m) ((map_sub q _ _).trans
    (congrArg₂ Sub.sub (RingHom.congr_fun hl b).symm (RingHom.congr_fun hr b).symm))

variable {A' : DividedPowerRing.{u}} {S' : CrisBase A'} [Algebra.FiniteType A' S'.R]
  (E' : Crystal S') (T' : Cris S')

/-- A semilinear comparison at first order commuting with both faces
identifies the induced connections over the indicated map on forms. -/
theorem horizontal (q : T.B →+* T'.B) (g : T.firstOrder.B →+* T'.firstOrder.B)
    (a : E.value T →+ E'.value T') (b : E.value T.firstOrder →+ E'.value T'.firstOrder)
    (hb : ∀ x m, b (x • m) = g x • b m)
    (hf : ∀ s x, g ((face T s).hom x) = (face T' s).hom (q x))
    (hp : ∀ s m, b (pull E T s m) = pull E' T' s (a m))
    (k : E.value T ⊗[T.B] T.Omega →+ E'.value T' ⊗[T'.B] T'.Omega)
    (hk : ∀ m x, k (m ⊗ₜ[T.B] T.d x) = a m ⊗ₜ[T'.B] T'.d (q x)) :
    ∀ m, k (E.connection T m) = E'.connection T' (a m) := by
  obtain ⟨ι, _, hd, hc⟩ := inclusion E T
  obtain ⟨ι', hi', hd', hc'⟩ := inclusion E' T'
  have h : ι'.comp k = b.comp ι := by
    apply tensor_addHom_ext_of_span T.d (d_span T)
    intro m x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hk, hd', hd, hb, map_sub,
      hf, hf, hp]
  intro m
  apply hi'
  exact (DFunLike.congr_fun h _).trans ((congrArg b (hc m)).trans
    ((map_sub b _ _).trans ((congrArg₂ Sub.sub (hp _ _) (hp _ _)).trans (hc' _).symm)))

end Comparison

section Global
open GlobalCris
variable {H : Situation.{u}} (G : GlobalCris.Crystal H) {X Y : GlobalCris.Object H}

private def coefficient (T : GlobalCris.Object H) : ModuleCat.{u} T.D.B :=
  ((coefficients H).obj G).obj (op T)

private def res (f : X ⟶ Y) :
    coefficient G Y →ₛₗ[f.ring] coefficient G X where
  toFun := ((coefficients H).obj G).map f.op
  map_add' := map_add _
  map_smul' := ((coefficients H).obj G).map_smul f.op

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The first-order connections of the same
global crystal commute with restriction, including change of base open. -/
theorem restrict_connection [Algebra.FiniteType X.chart.A X.chart.base.R]
    [Algebra.FiniteType Y.chart.A Y.chart.base.R] (f : X ⟶ Y) :
    let P := fixedCrystal G Y.chart
    let Q := fixedCrystal G X.chart
    let a : P.value Y.D → Q.value X.D := ((coefficients H).obj G).map f.op
    ∃ k : P.value Y.D ⊗[Y.D.B] Y.D.Omega →+ Q.value X.D ⊗[X.D.B] X.D.Omega,
      (∀ m x, k (m ⊗ₜ[Y.D.B] Y.D.d x) = a m ⊗ₜ[X.D.B] X.D.d (f.ring x)) ∧
      ∀ m, k (P.connection Y.D m) = Q.connection X.D (a m) := by
  intro P Q a
  obtain ⟨τ, g, hτ, hg, _⟩ := FirstOrder.lift f
  let k := tensorSemilinearAddHom (res G f) τ
  have hk (m : P.value Y.D) (x : Y.D.B) :
      k (m ⊗ₜ[Y.D.B] Y.D.d x) = a m ⊗ₜ[X.D.B] X.D.d (f.ring x) :=
    congrArg (a m ⊗ₜ[X.D.B] ·) (hτ x)
  refine ⟨k, hk, horizontal P Y.D Q X.D f.ring g.ring (res G f).toAddMonoidHom
    (res G g).toAddMonoidHom (res G g).map_smulₛₗ ?_ ?_ k hk⟩
  · intro s x
    exact (congrArg (fun u : FirstOrder.obj X ⟶ Y => u.ring x) (hg s))
  · intro s m
    let L := (coefficients H).obj G
    exact (L.map_comp_apply (FirstOrder.face Y s).op g.op m).symm.trans
      ((L.congr_map_apply (congrArg Quiver.Hom.op (hg s)) m).trans
        (L.map_comp_apply f.op (FirstOrder.face X s).op m))

end Global
end Masullo.ADIV.FibreConnection
