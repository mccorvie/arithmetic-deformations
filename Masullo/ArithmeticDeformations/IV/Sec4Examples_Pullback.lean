module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Jets

/-! Pulling a square-zero difference over a rational ring back to the integral chart. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open scoped Pointwise
section
variable {A : Type} [CommRing A] {S : CrisBase (botDPRing A)} {T : Cris S}

private theorem compatible (D : DividedPowerRing.{0}) (φ : botDPRing A →+* D) :
    DividedPowerRing.IsCompatible (botDPRing A) D φ := by
  have he : D.ideal + (botDPRing A).ideal.map φ = D.ideal := by
    change D.ideal + (⊥ : Ideal (botDPRing A)).map φ = _
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  unfold DividedPowerRing.IsCompatible
  rw [he]
  exact ⟨D.dividedPowers, AffineCharts.isDPMorphism_bot _ _,
    (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem pull_aux {P H : Type} [CommRing P] [CommRing H] [IsAddTorsionFree P]
    (hi : Function.Injective T.augmentation)
    (p : P →+* T.B) (h : RingHom.ker p ^ 2 = 0)
    (l r : T.B →+* P) (hl : ∀ z, p (l z) = z) (hr : ∀ z, p (r z) = z)
    (hb : ∀ z, l (algebraMap (botDPRing A) T.B z) = r (algebraMap (botDPRing A) T.B z))
    (q : P →+* H) :
    ∃ (U : Cris S) (_ : IsAddTorsionFree U.B) (f g : T ⟶ U) (ψ : U.B →+* H),
      U.B.dividedPowers.pdFiltration 2 = ⊥ ∧
      ψ.comp f.hom.toRingHom = q.comp l ∧ ψ.comp g.hom.toRingHom = q.comp r := by
  classical
  let D := DividedPowerRing.of P (RingHom.ker p) (DividedPowers.OfSquareZero.dividedPowers h)
  let i := r.comp (algebraMap (botDPRing A) T.B)
  let : Algebra (botDPRing A) D := i.toAlgebra
  let π : D →ₐ[botDPRing A] S.R :=
    { __ := T.augmentation.toRingHom.comp p
      commutes' := fun z => (congrArg T.augmentation (hr _)).trans (T.augmentation.commutes z) }
  have hz : D.dividedPowers.pdFiltration 2 = ⊥ :=
    DividedPowers.OfSquareZero.pdFiltration_eq_bot h le_rfl
  let U : Cris S :=
    { B := D
      compatible := compatible D _
      augmentation := π
      surjective := fun z => by
        obtain ⟨x,hx⟩ := T.surjective z
        exact ⟨r x, (congrArg T.augmentation (hr _)).trans hx⟩
      ker_eq := by
        ext x
        exact ⟨fun hx => hi ((RingHom.mem_ker.mp hx).trans (map_zero _).symm),
          fun hx => RingHom.mem_ker.mpr
            ((congrArg T.augmentation (show p x = 0 from hx)).trans (map_zero _))⟩
      bounded := ⟨1,2,by rw [show (2 : ℕ+).val = 2 from rfl,hz]; exact Submodule.smul_bot' _⟩ }
  have hT : T.B.ideal = ⊥ :=
    T.ker_eq.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp hi)
  have dp (k : T.B →+* U.B) : T.B.dividedPowers.IsDPMorphism U.B.dividedPowers k := by
    refine DividedPowers.IsDPMorphism.on_span _ _ (hT.trans Ideal.span_empty.symm) ?_ ?_
    · intro _ hx; exact hx.elim
    · intro _ _ hx; exact hx.elim
  let f : T ⟶ U := ⟨{ __ := l, commutes' := hb }, dp l,
    AlgHom.ext fun x => congrArg T.augmentation (hl x)⟩
  let g : T ⟶ U := ⟨{ __ := r, commutes' := fun _ => rfl }, dp r,
    AlgHom.ext fun x => congrArg T.augmentation (hr x)⟩
  exact ⟨U, inferInstanceAs (IsAddTorsionFree P), f, g, q, hz, rfl, rfl⟩


/-- Realize any pair of maps differing by a square-zero ideal as a pair of
integral PD lifts followed by evaluation in the target. -/
public theorem pull [IsAddTorsionFree T.B] (hi : Function.Injective T.augmentation)
    {H : Type} [CommRing H] [IsAddTorsionFree H] (η χ : T.B →+* H)
    {J : Ideal H} (hJ : J ^ 2 = 0) (he : ∀ z, η z - χ z ∈ J)
    (hb : ∀ z, η (algebraMap (botDPRing A) T.B z) = χ (algebraMap (botDPRing A) T.B z)) :
    ∃ (U : Cris S) (_ : IsAddTorsionFree U.B) (f g : T ⟶ U) (ψ : U.B →+* H),
      U.B.dividedPowers.pdFiltration 2 = ⊥ ∧
      ψ.comp f.hom.toRingHom = η ∧ ψ.comp g.hom.toRingHom = χ := by
  let π := Ideal.Quotient.mk J
  let P := (π.comp (RingHom.snd T.B H)).eqLocus
    (π.comp (χ.comp (RingHom.fst T.B H)))
  let p := (RingHom.fst T.B H).comp P.subtype
  let q := (RingHom.snd T.B H).comp P.subtype
  let l : T.B →+* P :=
    { toFun := fun z => ⟨(z,η z), Ideal.Quotient.eq.mpr (he z)⟩
      map_zero' := Subtype.ext (Prod.ext rfl (map_zero η))
      map_one' := Subtype.ext (Prod.ext rfl (map_one η))
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add η x y))
      map_mul' := fun x y => Subtype.ext (Prod.ext rfl (map_mul η x y)) }
  let r : T.B →+* P :=
    { toFun := fun z => ⟨(z,χ z), rfl⟩
      map_zero' := Subtype.ext (Prod.ext rfl (map_zero χ))
      map_one' := Subtype.ext (Prod.ext rfl (map_one χ))
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add χ x y))
      map_mul' := fun x y => Subtype.ext (Prod.ext rfl (map_mul χ x y)) }
  have hq (x : P) (hx : x ∈ RingHom.ker p) : q x ∈ J := by
    have hz : π (q x) = π (χ (p x)) := x.property
    rw [RingHom.mem_ker.mp hx, map_zero, map_zero] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have h : RingHom.ker p ^ 2 = 0 := by
    rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    apply Ideal.mem_bot.mpr
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (· * p y) (RingHom.mem_ker.mp hx)).trans (zero_mul _)
    · have hm := Ideal.mul_mem_mul (hq x hx) (hq y hy)
      rw [← sq, hJ, Ideal.zero_eq_bot] at hm
      exact Ideal.mem_bot.mp hm
  have : IsAddTorsionFree P := Function.Injective.isAddTorsionFree P.subtype.toAddMonoidHom
    Subtype.val_injective
  exact pull_aux hi p h l r (fun _ => rfl) (fun _ => rfl)
    (fun z => Subtype.ext (Prod.ext rfl (hb z))) q

end
end Masullo.ADIV.Torus
