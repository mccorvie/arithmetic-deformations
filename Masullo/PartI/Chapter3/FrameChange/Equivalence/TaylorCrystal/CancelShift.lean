module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Exchange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

/-! Complete I.3.5.7. Cancellation of opposite actions on an intermediate module. -/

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
local notation "u(" R ")" => algebraMap S Ah(R) h

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))


namespace RoundTrip
open QObj
variable {d e : ℕ} {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {Φ : QObj F ⥤ QObj G} {Ψ : QObj G ⥤ QObj F}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {c : ∀ m (Y : QObj G), precTensor R m (Ψ.obj Y).M ≃ₗ[Bm(R,m)] precTensor R m Y.M}
  {u : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}
  {v : ∀ Y : QObj G, (Ψ.obj Y).M ≃ₗ[Ah(R)] Y.M}

/-- Equality of two scalar changes with propositionally equal ring maps. -/
theorem along_equal {T L K : Type} [CommRing T] [CommRing L] [CommRing K]
    (a : T →+* L) (r : T →+* K) {s t : L →+* K} (e : s = t)
    (hs : s.comp a = r) (ht : t.comp a = r) (M : ModuleCat.{0} T)
    (x : (extendScalars a).obj M) :
    moved a s hs M x = moved a t ht M x := by
  subst t
  rfl

/-- Two comparisons seeing the same shift on the intermediate frame cancel
when evaluated on an integral generator of the outer frame. -/
theorem cancel_shift {T L : Type} [CommRing T] [CommRing L]
    (a r : T →+* L) (s : L →+* L) (hs : s.comp r = r)
    (X Y Z : ModuleCat.{0} T)
    (f : (extendScalars r).obj Z ≅ (extendScalars a).obj Y)
    (g : (extendScalars a).obj Y ≅ (extendScalars r).obj X)
    (δ : Y → Y)
    (hf : ∀ y, moved r s hs Z (f.inv (gen a Y y)) = f.inv (gen a Y (δ y)))
    (hg : ∀ y, moved r s hs X (g.hom (gen a Y y)) = g.hom (gen a Y (δ y))) (z : Z) :
    moved r s hs X (g.hom (f.hom (gen r Z z))) = g.hom (f.hom (gen r Z z)) := by
  have h (w : (extendScalars a).obj Y) :
      moved r s hs X (g.hom w) = g.hom (f.hom (moved r s hs Z (f.inv w))) := by
    refine gen_induct a Y (fun t => moved r s hs X (g.hom t) =
      g.hom (f.hom (moved r s hs Z (f.inv t)))) ?_ ?_ w
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro b y
      rw [map_smul,moved_scalar,hg,map_smul,moved_scalar,hf,map_smul,
        Iso.inv_hom_id_apply,map_smul]
  rw [h,Iso.hom_inv_id_apply,moved_gen]

end RoundTrip
end Masullo.ADII.Scholze.TaylorCrystal
