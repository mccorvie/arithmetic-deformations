module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenComparison
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Composition

/-! Complete I.3.5.6.1, pp. 114–115. Horizontal arrows after arithmetic
gluing. Preservation of the lattices can be tested on generators, and
then both horizontality and the functor laws follow by precision detection. -/

noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory QObj
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))

variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} {G : ZFrame e R}

/-- Open operator compatibility for one object. -/
@[expose] public def OpenCompatible (X : QObj F) (Y : QObj G)
    (m : ℕ) (b : precTensor R m Y.M ≃ₗ[Bm(R, m)] precTensor R m X.M) : Prop :=
  ∀ j w, b ((precBaseChange G m Y).D j w) =
    ((precBaseChange F m X).changeFrame G).D j (b w)

/-- Integral objects on the second lift with the prescribed open
comparisons. There are no maps on arrows in this data. -/
public structure FrameLattices (F : ZFrame d R) (G : ZFrame e R) where
  obj : QObj F → QObj G
  b : ∀ (m : ℕ) (X : QObj F), precTensor R m (obj X).M ≃ₗ[Bm(R, m)] precTensor R m X.M
  operator : ∀ (m : ℕ) (X : QObj F), OpenCompatible X (obj X) m (b m X)

namespace FrameLattices
variable (L : FrameLattices F G) {X Y : QObj F}

private theorem base_horizontal (m : ℕ) (f : X ⟶ Y) (i : Fin d) (x : precTensor R m X.M) :
    precTensorMap m f.f ((precBaseChange F m X).D i x) =
      (precBaseChange F m Y).D i (precTensorMap m f.f x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a v =>
    erw [precBaseChange_tmul, map_add, precTensorMap, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, precBaseChange_tmul, f.horizontal]
    rfl

/-- The open image of a morphism. -/
public def arrow (m : ℕ) (f : X ⟶ Y) :
    precTensor R m (L.obj X).M →ₗ[Bm(R, m)] precTensor R m (L.obj Y).M :=
  (L.b m Y).symm.toLinearMap.comp ((precTensorMap m f.f).comp (L.b m X).toLinearMap)

private theorem arrow_apply (m : ℕ) (f : X ⟶ Y) (x : precTensor R m (L.obj X).M) :
    L.b m Y (L.arrow m f x) = precTensorMap m f.f (L.b m X x) :=
  (L.b m Y).apply_symm_apply _

/-- The open arrow recovers the given base change after applying the comparison. -/
public theorem arrow_image (m : ℕ) (f : X ⟶ Y) (x : precTensor R m (L.obj X).M) :
    L.b m Y (L.arrow m f x) = precTensorMap m f.f (L.b m X x) :=
  arrow_apply L m f x

private theorem arrow_horizontal (m : ℕ) (f : X ⟶ Y) (j : Fin e)
    (x : precTensor R m (L.obj X).M) :
    L.arrow m f ((precBaseChange G m (L.obj X)).D j x) =
      (precBaseChange G m (L.obj Y)).D j (L.arrow m f x) := by
  apply (L.b m Y).injective
  rw [L.arrow_apply, L.operator m X j, L.operator m Y j, L.arrow_apply]
  exact (PrecQConnection.changeFrame_horizontal_iff G _ _ _).mpr (base_horizontal m f) j _

/-- The open arrow is integral at each order and compatible on the common
localization. Integral representatives need not be chosen compatibly. -/
@[expose] public def Stable : Prop :=
  ∀ {X Y : QObj F} (f : X ⟶ Y) (m : ℕ) (v : (L.obj X).M),
    LinearMap.rTensor (L.obj Y).M (precNext R m).toLinearMap
      (L.arrow (m + 1) f (precOf (m + 1) v)) =
      (LinearMap.rTensor (L.obj Y).M (precWiden R m).toLinearMap
        (L.arrow m f (precOf m v)) : Bt(R, m) ⊗[Ah(R)] (L.obj Y).M) ∧
    ∃ w : (L.obj Y).M, precOf m w = L.arrow m f (precOf m v)

/-- Unique horizontal lift of the prescribed open arrow. -/
public theorem lift (h : L.Stable) (f : X ⟶ Y) :
    ∃! g : L.obj X ⟶ L.obj Y, ∀ m, precTensorMap m g.f = L.arrow m f := by
  obtain ⟨g, hg, hu⟩ := (L.obj Y).existsUnique_precTensorMap (fun m => L.arrow m f)
    (fun m v => (h f m v).1) (fun m v => (h f m v).2)
  refine ⟨⟨g, ?_⟩, hg, fun u he => hom_ext (hu u.f he)⟩
  intro j v
  refine (L.obj Y).precOf_ext fun m => ?_
  have he := L.arrow_horizontal m f j (precOf m v)
  rwa [← hg, precBaseChange_precOf, precTensorMap_precOf, precTensorMap_precOf,
    precBaseChange_precOf] at he

private theorem natural (h : L.Stable) (m : ℕ) (f : X ⟶ Y) (x : precTensor R m (L.obj X).M) :
    L.b m Y (precTensorMap m (L.lift h f).exists.choose.f x) =
      precTensorMap m f.f (L.b m X x) := by
  rw [(L.lift h f).exists.choose_spec m, L.arrow_apply]

private theorem map_comp (h : L.Stable) {Z : QObj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (L.lift h (f ≫ g)).exists.choose =
      (L.lift h f).exists.choose ≫ (L.lift h g).exists.choose := by
  apply hom_ext_of_prec
  intro m
  apply precTensor_linear_ext
  intro v
  apply (L.b m Z).injective
  rw [L.natural h, comp_f, comp_f, precTensorMap_precOf, LinearMap.comp_apply,
    ← precTensorMap_precOf, L.natural h, ← precTensorMap_precOf, L.natural h]
  rw [precTensorMap, LinearMap.baseChange_comp]
  rfl

/-- The integral functor is determined on morphisms by the open comparisons. -/
@[expose] public def transport (h : L.Stable) : QObj F ⥤ QObj G where
  obj := L.obj
  map f := (L.lift h f).exists.choose
  map_id X := by
    apply hom_ext_of_prec
    intro m
    apply LinearMap.ext
    intro x
    apply (L.b m X).injective
    rw [L.natural h, id_f, id_f, precTensorMap, precTensorMap, LinearMap.baseChange_id,
      LinearMap.baseChange_id]
    rfl
  map_comp := by exact L.map_comp h

/-- Paper: Complete I.3.5.6.1, p. 114. The lifted functor satisfies all four
finite logarithm and transition requirements of a canonical change. -/
public theorem isLog (h : L.Stable)
    (fiber : ∀ X, (L.obj X).M ≃ₗ[Ah(R)] X.M)
    (reduction : ∀ m X v, L.b m X (precOf m v) - precOf m (fiber X v) ∈
      Ideal.span {precH R m} • (⊤ : Submodule Bm(R, m) (precTensor R m X.M)))
    (transition : ∀ (m : ℕ) (X : QObj F) (v : (L.obj X).M),
      LinearMap.rTensor X.M (precNext R m).toLinearMap (L.b (m + 1) X (precOf (m + 1) v)) =
        (LinearMap.rTensor X.M (precWiden R m).toLinearMap (L.b m X (precOf m v)) :
          Bt(R, m) ⊗[Ah(R)] X.M)) :
    IsLogFrameChange F G (L.transport h) fiber L.b :=
  ⟨fun m X j => (open_horizontal_iff m X (L.obj X) (L.b m X).toLinearMap j).mp
    (L.operator m X j), fun m _ _ => L.natural h m, reduction, transition⟩

end FrameLattices
end Masullo.ADII.Scholze
