module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GluedObject
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartNatural

/-! Complete I.3.5.7. The integral functor and its finite logarithms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

namespace Glued
open CategoryTheory QObj
variable (F : ZFrame d R) (G : ZFrame e R)

/-- Integral lattices on all source objects, in the actual patched coordinates. -/
@[expose] def lattices : FrameLattices F G where
  obj := obj G
  b m X := change G X m
  operator m X := compatible G X m

theorem stable : (lattices F G).Stable := by
  intro X Y f m v
  let z := fun k => (lattices F G).arrow k f (precOf k v)
  have he (k : ℕ) : change G Y k (z k) =
      precTensorMap k f.f (change G X k (precOf k v)) :=
    (lattices F G).arrow_image k f (precOf k v)
  exact ⟨arrow_transition f (change G X) (change G Y) (patched G X).2.2.2
    (patched G Y).2.2.2 v z he m,
    integral_arrow G f (patched G X) (patched G Y) m v (z m) (he m)⟩

/-- Paper: Complete I.3.5.6.1, pp. 114–115. The change of frame on
objects and horizontal maps. -/
@[expose] def transport : QObj F ⥤ QObj G := (lattices F G).transport (stable F G)

private theorem scalar_reduction (X : QObj F) (m : ℕ) (v : X.M) :
    change G X m (precOf m v) - precOf m v ∈
      Ideal.span {precH R m} • (⊤ : Submodule Bm(R,m) (precTensor R m X.M)) := by
  obtain ⟨w,hw⟩ := (patched G X).1 m v
  have he : change G X m (precOf m v) =
      precOf m v + precH R m • (show precTensor R m X.M from w) := by
    have h : precH R m • w = algebraMap S Ah(R) h • w :=
      IsScalarTower.algebraMap_smul Bm(R,m) _ _
    exact hw.trans (congrArg (fun y : Bm(R,m) ⊗[Ah(R)] X.M => (1 ⊗ₜ[Ah(R)] v) + y) h.symm)
  rw [he,add_sub_cancel_left]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The transported connection satisfies the logarithmic chain rule at
each order. Its natural comparison reduces to the identity and commutes
with changes of precision. -/
theorem isLog : IsLogFrameChange F G (transport F G)
    (fun X => LinearEquiv.refl Ah(R) X.M) (fun m X => change G X m) :=
  (lattices F G).isLog (stable F G) (fun X => LinearEquiv.refl Ah(R) X.M)
    (fun m X => scalar_reduction F G X m) (fun m X => (patched G X).2.2.2 m)

end Glued
end Masullo.ADII.Scholze.TaylorCrystal
