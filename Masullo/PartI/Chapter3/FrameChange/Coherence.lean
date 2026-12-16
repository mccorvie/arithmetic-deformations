module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GluedMixed
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RoundIdentity
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorBraided
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Coherence
import Masullo.PartI.Chapter3.FrameChange.Equivalence_Imports

/-! Complete I.3.5.6.1, pp. 110–115. The integral comparison on the mixed
tests supplies both an inverse comparison and braided tensor constraints.
The comparison of three frames then gives the coherent family. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

variable {d : ℕ} {R : Type} [CommRing R]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. For two étale frames `x, y` of `R` there is a canonical symmetric monoidal equivalence
`𝒬_x(R) ≃ 𝒬_y(R)`. The construction is integral, including at the prime 2. -/
theorem exists_frameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) :
    Nonempty (CanonicalFrameChange F F') := by
  have l := TaylorCrystal.Glued.isLog F F'
  have t := TaylorCrystal.Glued.mixed F F'
  have : (TaylorCrystal.Glued.transport F F').IsEquivalence :=
    TaylorCrystal.RoundTrip.equivalence l (TaylorCrystal.Glued.isLog F' F)
      t (TaylorCrystal.Glued.mixed F' F)
  obtain ⟨br,hbr⟩ := TaylorCrystal.exists_braided l t
  exact ⟨{
    equiv := (TaylorCrystal.Glued.transport F F').asEquivalence
    braided := br
    sLinear := fun s f => l.sLinear s f
    fiberIso := fun X => LinearEquiv.refl Ah(R) X.M
    chainRule := l.chainRule
    fiberIso_natural := fun f => l.fiberIso_natural f
    precIso := fun m X => TaylorCrystal.Glued.change F' X m
    isLog := l
    prec_monoidal := hbr
    mixed := t }⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. For three frames the canonical equivalences have natural
composition isomorphisms `c : Φ_{yz} ∘ Φ_{xy} ≅ Φ_{xz}` satisfying the associativity
condition for four frames. The isomorphisms `c` are monoidal, reduce to the composite
identification of special fibres modulo `h`, and at every finite precision intertwine
the composite of the logarithmic identifications `precIso`. -/
theorem exists_frameChange_cocycle (R : Type) [CommRing R] :
    ∃ (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
      (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor),
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        letI := (Φ F₁ F₂).braided
        letI := (Φ F₂ F₃).braided
        letI := (Φ F₁ F₃).braided
        NatTrans.IsMonoidal (c F₁ F₂ F₃).hom) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
          (X : QObj F₁) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).fiberIso X (((c F₁ F₂ F₃).hom.app X).f v) -
            (Φ F₁ F₂).fiberIso X ((Φ F₂ F₃).fiberIso ((Φ F₁ F₂).equiv.functor.obj X) v) ∈
          (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) (m : ℕ)
          (X : QObj F₁)
          (w : QObj.precTensor R m
            ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).precIso m X (QObj.precTensorMap m ((c F₁ F₂ F₃).hom.app X).f w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) w)) ∧
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : QObj F₁),
        ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
            (Φ F₁ F₄).equiv.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
              (Φ F₁ F₄).equiv.functor.obj X) := by
  let Φ {d₁ d₂ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) :=
    Classical.choice (exists_frameChange F₁ F₂)
  obtain ⟨c,hc⟩ := exists_frameChange_cocycle_for_family (@Φ)
  exact ⟨@Φ,@c,hc⟩

section Sec9hTranslation

/-- The two opposite translations give inverse changes of polynomial coordinate. -/
private theorem sec9h_translated_frame :
    ∃ G : ZFrame 1 (MvPolynomial (Fin 1) ℤ),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + 1
  let g : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - 1
  have hgf : g.comp f = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one,
      sub_add_cancel, AlgHom.id_apply]
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one,
      add_sub_cancel_right, AlgHom.id_apply]
  have hf : Function.Bijective f := Function.bijective_iff_has_inverse.mpr
    ⟨g, AlgHom.congr_fun hgf, AlgHom.congr_fun hfg⟩
  exact ⟨⟨f, RingHom.Etale.of_bijective hf⟩, MvPolynomial.aeval_X _ _⟩

/-- The Leibniz rule on the coordinate detects a zero module if a direction vanishes. -/
private theorem sec9h_D_ne_zero {F : ZFrame d R} (X : QObj F) [Nontrivial X.M]
    (i : Fin d) : X.conn.D i ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : X.M)
  have hD := X.conn.leibniz i (F.lift.t i) v
  rw [h0, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, partial_lift_coordinate, one_smul,
    smul_zero, add_zero] at hD
  exact hv hD.symm

/-- All the nonvanishing assertions on the line follow from the underlying
module and precision identifications, independently of the change chosen. -/
private theorem sec9h_line_nonvanishing
    {G : ZFrame 1 (MvPolynomial (Fin 1) ℤ)}
    (Φ : CanonicalFrameChange (ZFrame.polynomial 1) G) :
    let U := QObj.unit (ZFrame.polynomial 1)
    Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2
        (1 : Ah(MvPolynomial (Fin 1) ℤ))) ≠ 0 := by
  intro U
  have : Nontrivial U.M := qObj_witness.1
  have ht := (Φ.fiberIso U).symm.injective.nontrivial
  exact ⟨ht, sec9h_D_ne_zero _ 0, (map_ne_zero_iff _ (Φ.precIso 2 U).symm.injective).mpr
    QObj.precTensor_witness.2⟩

/-- For the explicit translation it remains to construct the equivalence on all
objects. Its behavior on the unit and at precision two requires no further choices. -/
private theorem sec9h_line_of_translation
    (hΦ : Nonempty (CanonicalFrameChange (ZFrame.polynomial 1) sec9h_translated_frame.choose)) :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := QObj.unit F
    ∃ (G : ZFrame 1 R) (Φ : CanonicalFrameChange F G),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (letI := Φ.braided
       PrecUnit Φ.equiv.functor 2 (Φ.precIso 2) ∧
       PrecTensor Φ.equiv.functor 2 (Φ.precIso 2)) ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2 (1 : Ah(R))) ≠ 0 := by
  obtain ⟨Φ⟩ := hΦ
  obtain ⟨ht, hD, hne⟩ := sec9h_line_nonvanishing Φ
  exact ⟨_, Φ, sec9h_translated_frame.choose_spec, ht, hD, Φ.prec_monoidal 2, hne⟩

end Sec9hTranslation

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, on the translated line. Joint witness on the
polynomial line `R = ℤ[x]` for a change to the translated frame `y = x + 1`: there is a
canonical change of frame `Φ` such that `Φ` of the unit is nontrivial with nonzero
operator `D₀`, `precIso 2` is compatible with the unit and tensor maps of the braided
functor, and `precIso 2` inverts `1 ⊗ 1` to a nonzero element. -/
theorem frameChange_line_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := QObj.unit F
    ∃ (G : ZFrame 1 R) (Φ : CanonicalFrameChange F G),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (letI := Φ.braided
       PrecUnit Φ.equiv.functor 2 (Φ.precIso 2) ∧
       PrecTensor Φ.equiv.functor 2 (Φ.precIso 2)) ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2 (1 : Ah(R))) ≠ 0 := by
  exact sec9h_line_of_translation (exists_frameChange _ _)

end Masullo.ADII.Scholze
