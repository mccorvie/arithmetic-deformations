module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartIsoNatural
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Transport

/-! Complete I.3.5.6.1. Integral comparison on the universal mixed test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj

/-- Paper: Complete I.3.5.6.1, pp. 110–115. Detect the two dilation
identities and the ordinary diagonal using horizontal representatives. -/
theorem chart_compares (Φ : QObj F ⥤ QObj G)
    (k : ∀ X : QObj F, (extendScalars H.a).obj (Φ.obj X).M ≅ (system p X).single H A E)
    (b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (hb : ∀ m X, OpenCompatible X (Φ.obj X) m (b m X))
    (hrep : ∀ m (X : QObj F) v, D.overlap m X.M (b m X (precOf m v)) =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M
        (targetGen X B D H A E ((k X).hom (gen H.a (Φ.obj X).M v))))
    (sep : ∀ (X : QObj F) (x y : (system p X).single H A E), (∀ m,
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (targetGen X B D H A E x) =
        moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (targetGen X B D H A E y)) →
      x = y)
    (hnat : ∀ {X Y : QObj F} (g : X ⟶ Y) (v : (Φ.obj X).M),
      singleMap g H A E ((k X).hom (gen H.a (Φ.obj X).M v)) =
        (k Y).hom (gen H.a (Φ.obj Y).M ((Φ.map g).f v))) :
    B.Compares Φ b := by
  obtain ⟨u,he⟩ := chart_iso_natural B D H A E Φ k hnat
  have hk := fun X => comparison_horizontal X (Φ.obj X) B D H A E (k X)
    (fun m => b m X) (fun m => hb m X) (fun m => hrep m X) (sep X)
  refine ⟨u,comparison_dilation B D H A E Φ k hk u he,?_⟩
  intro m _ X v
  rw [he]
  exact (hrep m X v).symm.trans (overlap_openPush B D m X.M _)

end Masullo.ADII.Scholze.TaylorCrystal
