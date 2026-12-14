module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
public import Masullo.PartII.Chapter3.PrimewiseComparison.Division
public import TauCeti.RingTheory.DeltaRing.Completion
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-! §II.3.7.1. Complete the presentation of the free lifts and test its mapping
property on bounded prisms. This does not require flatness of the presentation. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

section

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [CommRing A] [CommRing T]
    [DeltaRing p A] [DeltaRing p T]

/-- Extend a δ-map to a complete ring along adic completion. The precision
drops by one when applying δ. -/
theorem deltaCompletionLift {I : Ideal A} (hI : I.FG) (hp : (p : A) ∈ I)
    {J : Ideal T} [IsAdicComplete J T] (f : A →+* T)
    (hf : IsDeltaMap p f) (hJ : I.map f ≤ J) :
    letI := DeltaRing.adicCompletion hp
    ∃! g : AdicCompletion I A →+* T, IsDeltaMap p g ∧
      g.comp (algebraMap A (AdicCompletion I A)) = f := by
  let := DeltaRing.adicCompletion hp
  let C := AdicCompletion I A
  let i := algebraMap A C
  let g := AdicCompletion.liftOfComplete f hJ
  have he (x : A) : g (i x) = f x := AdicCompletion.liftOfComplete_algebraMap f hJ x
  have he' : g.comp i = f := RingHom.ext he
  let K := I.map i
  have le (k : C →+* T) (hk : k.comp i = f) : K ≤ J.comap k :=
    Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).le.trans (hk.symm ▸ hJ))
  refine ⟨g, ⟨⟨fun x => ?_⟩, he'⟩, fun k hk =>
    AdicCompletion.ringHom_ext hI (le k hk.2) (le g he') (hk.2.trans he'.symm)⟩
  apply congrFun (IsHausdorff.funext' J (f := fun y : C => g (delta p y))
    (g := fun y => delta p (g y)) ?_) x
  intro n y
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI (n+1) y
  rw [Ideal.map_pow] at ha
  have hpK : (p : C) ∈ K := by simpa only [map_natCast] using Ideal.mem_map_of_mem i hp
  have hpJ : (p : T) ∈ J := by simpa only [map_natCast] using hJ (Ideal.mem_map_of_mem f hp)
  have hm {m : ℕ} {z : C} (hz : z ∈ K ^ m) : g z ∈ J ^ m :=
    ((Ideal.pow_right_mono (le g he') m).trans (Ideal.le_comap_pow _ m)) hz
  have h₁ := hm (delta_sub_delta_mem_pow hpK ha)
  have h₂ := delta_sub_delta_mem_pow hpJ
    (show g y - g (i a) ∈ J ^ (n+1) from (map_sub g _ _) ▸ hm ha)
  rw [map_sub, delta_adicCompletion_algebraMap hp, he, hf.map_delta, ← he] at h₁
  exact (Ideal.Quotient.eq.mpr h₁).trans (Ideal.Quotient.eq.mpr h₂).symm

variable {B : Type*} [CommRing B] [Algebra B A] [Algebra B T]

private theorem sec5_complete_lifts {V : Type*} (d : B) (x : V → A) (t : V → T)
    (Q : Prism p T) (hb : Q.IsBounded) (hQ : Q.ideal = Ideal.span {algebraMap B T d})
    (hu : ∃! f : A →ₐ[B] T, IsDeltaMap p f.toRingHom ∧ ∀ i, f (x i) = t i) :
    let H := Ideal.span {(p : A)} ⊔ Ideal.span {algebraMap B A d}
    letI := DeltaRing.adicCompletion (show (p : A) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∃! f : AdicCompletion H A →ₐ[B] T, IsDeltaMap p f.toRingHom ∧
      ∀ i, f (algebraMap A (AdicCompletion H A) (x i)) = t i := by
  intro H
  have hp : (p : A) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  let C := AdicCompletion H A
  let j := IsScalarTower.toAlgHom B A C
  have hj : IsDeltaMap p j.toRingHom := ⟨fun a => (delta_adicCompletion_algebraMap hp a).symm⟩
  have hfg : H.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hc := boundedPrism_complete Q hb ⟨_, hQ⟩
  obtain ⟨f, ⟨hf, hfx⟩, hfu⟩ := hu
  have hmap : H.map f.toRingHom ≤ Ideal.span {(p : T)} ⊔ Q.ideal := by
    simp only [H, Ideal.map_sup, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_natCast, AlgHom.commutes, hQ, le_refl]
  obtain ⟨g, ⟨hg, he⟩, hgu⟩ := deltaCompletionLift hfg hp f.toRingHom hf hmap
  let l : C →ₐ[B] T :=
    { toRingHom := g
      commutes' := fun b => by
        rw [IsScalarTower.algebraMap_apply B A C]
        exact (RingHom.congr_fun he _).trans (f.commutes b) }
  refine ⟨l, ⟨hg, fun i => (RingHom.congr_fun he _).trans (hfx i)⟩, fun k hk => ?_⟩
  have h := hfu (k.comp j) ⟨hk.1.comp hj, hk.2⟩
  exact AlgHom.ext fun z => RingHom.congr_fun
    (hgu k.toRingHom ⟨hk.1, congrArg AlgHom.toRingHom h⟩) z

end

section

variable (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)

local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "J" => divisionRelations p d g
local notation "I" => deltaSaturation p (algebraMap B P d) J
local notation "U" => P ⧸ I
local notation "y" => fun i : V => Ideal.Quotient.mk I (FreeDeltaAlgebra.X (Sum.inl i) 0)
local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap B U d}
local notation "C" => AdicCompletion H U

/-- In the completed model the base is a δ-substitution and the chosen generators
solve all the equations modulo the orientation. -/
theorem completedDivision_spec :
    letI := quotient I (delta_mem_deltaSaturation p _ J)
    letI := DeltaRing.adicCompletion (show (p : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    IsDeltaMap p (algebraMap B C) ∧
      ∀ e, algebraMap B C d ∣ MvPolynomial.aeval (fun i => algebraMap U C (y i)) (g e) := by
  let := quotient I (delta_mem_deltaSaturation p _ J)
  have hp : (p : U) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hU : IsDeltaMap p (algebraMap B U) :=
    (isDeltaMap_quotient_mk (delta_mem_deltaSaturation p _ J)).comp
      FreeDeltaAlgebra.isDeltaMap_algebraMap
  have hj : IsDeltaMap p (algebraMap U C) := ⟨fun a =>
    (delta_adicCompletion_algebraMap hp a).symm⟩
  refine ⟨?_, fun e => ?_⟩
  · rw [IsScalarTower.algebraMap_eq B U C]
    exact hj.comp hU
  · let j := IsScalarTower.toAlgHom B U C
    have h := congrArg j ((divisionRelations_spec p d g).2 e)
    rw [MvPolynomial.comp_aeval_apply, map_mul, AlgHom.commutes] at h
    exact ⟨_, h⟩

/-- The completed saturated presentation represents lifts of the coordinates
with the required residues in every bounded prism over B with ideal generated
by the image of d. This assertion concerns maps out of the presentation. -/
theorem completedDivision_lift {T : Type*} [CommRing T] [Algebra B T] [DeltaRing p T]
    (Q : Prism p T) (hb : Q.IsBounded) (hQ : Q.ideal = Ideal.span {algebraMap B T d})
    (hT : IsDeltaMap p (algebraMap B T)) (t : V → T)
    (ht : ∀ e, MvPolynomial.aeval t (g e) ∈ Q.ideal) :
    letI := quotient I (delta_mem_deltaSaturation p _ J)
    letI := DeltaRing.adicCompletion (show (p : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∃! f : C →ₐ[B] T, IsDeltaMap p f.toRingHom ∧
      ∀ i, f (algebraMap U C (y i)) = t i := by
  let := quotient I (delta_mem_deltaSaturation p _ J)
  let D : Q.Orientation := ⟨_, hQ⟩
  have hu := divisionRelations_lift p d g hT D.isRegular.left t fun e =>
    Ideal.mem_span_singleton.mp (hQ ▸ ht e)
  exact sec5_complete_lifts d (y) t Q hb hQ hu

end

end Masullo.ADIV.PrimeComparison
