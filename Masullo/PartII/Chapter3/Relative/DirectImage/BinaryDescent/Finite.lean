module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Site
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import TauCeti.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Reduction of *all* smooth test arrows
to finite factorial thickenings. In particular this includes both composites
through the two members of a binary cover. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}

section
open DividedPowers
variable {S B : Type u} [CommRing S] [CommRing B] {c : botDPRing S →+* B}
    {J : Ideal B} {h : (botDPRing S).ideal.map c ≤ J}

/-- A PD map out of an envelope over the trivial PD base is determined
by its values on the presentation ring. -/
public theorem dp_ext (P : DividedPowerEnvelope (botDPRing S) c J h)
    (T : DividedPowerRing.{u}) {f g : P.object →+* T}
    (hf : IsDPMorphism P.object.dividedPowers T.dividedPowers f)
    (hg : IsDPMorphism P.object.dividedPowers T.dividedPowers g)
    (e : f.comp P.algebraMap.toRingHom = g.comp P.algebraMap.toRingHom) : f = g := by
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext P T (.mk' hf) (.mk' hg) ?_ e)
  apply DPMorphism.ext
  funext x
  change f (P.structureMap.toRingHom x) = g (P.structureMap.toRingHom x)
  rw [← P.algebraMap_comp]
  exact RingHom.congr_fun e (c x)

-- Testing equality in a rational algebra allows arbitrary ring maps out
-- of a PD envelope. The source need not be torsion-free.
private theorem rational_ext (P : DividedPowerEnvelope (botDPRing S) c J h)
    {T D : Type u} [CommRing T] [CommRing D] [Algebra ℚ D]
    (u : T →+* D) (hu : Function.Injective u) {f g : P.object →+* T}
    (e : f.comp P.algebraMap.toRingHom = g.comp P.algebraMap.toRingHom) : f = g := by
  classical
  let Q := DividedPowerRing.of D ⊤ (RatAlgebra.dividedPowers ⊤)
  have hd (v : P.object →+* D) : IsDPMorphism P.object.dividedPowers Q.dividedPowers v := by
    apply isDPMorphism_of_isSMulRegular_factorial _ _ le_top
    intro n
    have hn : IsUnit (n.factorial : D) := by
      rw [← map_natCast (algebraMap ℚ D)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).map _
    exact hn.mul_right_injective
  have he := dp_ext P Q (hd (u.comp f)) (hd (u.comp g)) (congrArg u.comp e)
  exact RingHom.ext fun x => hu (RingHom.congr_fun he x)

private theorem flat_inclusion (B : Type u) [CommRing B] [Algebra A B] [Module.Flat A B]
    (N : Normalization G) :
    Function.Injective (TensorProduct.mk ℤ ℚ ((A ⧸ G.I) ⊗[A] B) 1) := by
  let T := (A ⧸ G.I) ⊗[A] B
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : HasUniqueDiv (A ⧸ G.I) := ⟨fun _ hn _ _ h =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩
  have : Module.Flat ℤ T := Module.Flat.trans ℤ (A ⧸ G.I) ((A ⧸ G.I) ⊗[A] B)
  exact Module.Flat.tensorProduct_mk_injective ℤ T ℚ

end

local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "R₀" => A ⧸ G.I

private theorem pd_ext (N : Normalization G) {f g : D[X,i] →+* D[Z,j]}
    (h : f.comp P[X,i].algebraMap.toRingHom = g.comp P[X,i].algebraMap.toRingHom) : f = g := by
  let B := Z.chart.envelope j.len N
  have : Module.Flat A B := Z.chart.envelope_flat j.len N
  obtain ⟨e, -⟩ := Z.chart.discrete_fibre j.len N
  let l := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B G.I
  let r := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := (R₀) ⊗[A] B)
  exact rational_ext P[X,i] (r.toRingHom.comp (l.toRingHom.comp e.symm.toRingHom))
    ((flat_inclusion B N).comp (l.injective.comp e.symm.injective)) h

private def vars (a : X ⟶ Z) (θ : i ⟶ j) :
    Fin (i.len + 1) × X.chart.V → Fin (j.len + 1) × Z.chart.V :=
  fun x => (θ.toOrderHom x.1, ⟨a.map.appLE _ _ a.lands x.2.val, a.members _ x.2.property⟩)

private theorem scalar (a : X ⟶ Z) :
    openScalars (Z.point ≫ g) Z.chart.U =
      (a.map.appLE _ _ a.lands).hom.comp (openScalars (X.point ≫ g) X.chart.U) := by
  have e := Scheme.Hom.appLE_comp_appLE a.map (X.point ≫ g) ⊤ X.chart.U Z.chart.U le_top a.lands
  rw [← Category.assoc, a.over] at e
  exact (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (R₀))).inv ≫ v).hom) e).symm

private theorem lift_exists (a : X ⟶ Z) (θ : i ⟶ j) :
    ∃! k : D[X,i] →+* D[Z,j],
      DividedPowers.IsDPMorphism D[X,i].dividedPowers D[Z,j].dividedPowers k ∧
      k.comp P[X,i].algebraMap.toRingHom =
        P[Z,j].algebraMap.toRingHom.comp (MvPolynomial.rename (R := R₀) (vars a θ)).toRingHom := by
  let b := P[Z,j].algebraMap.toRingHom.comp (MvPolynomial.rename (R := R₀) (vars a θ)).toRingHom
  have hb : (RingHom.ker (MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
      (fun x : Fin (i.len + 1) × X.chart.V => x.2.val))).map b ≤ D[Z,j].ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    apply P[Z,j].algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker] at ht
    change MvPolynomial.eval₂Hom (openScalars (Z.point ≫ g) Z.chart.U)
      (fun x : Fin (j.len + 1) × Z.chart.V => x.2.val) (MvPolynomial.rename (vars a θ) t) = 0
    rw [MvPolynomial.eval₂Hom_rename, scalar a]
    exact (MvPolynomial.map_eval₂Hom _ _ (a.map.appLE _ _ a.lands).hom t).symm.trans
      ((congrArg (a.map.appLE _ _ a.lands).hom ht).trans (map_zero _))
  obtain ⟨k, he, hd⟩ := AffineCharts.envelope_exists P[X,i] D[Z,j] b hb
    (AffineCharts.isDPMorphism_bot _ _)
  exact ⟨k, ⟨hd, he⟩, fun _ hl => dp_ext P[X,i] D[Z,j] hl.1 hd (hl.2.trans he.symm)⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The divided power substitution of an
arbitrary smooth affine test map and a map of simplex positions. -/
public def pd (a : X ⟶ Z) (θ : i ⟶ j) : D[X,i] →+* D[Z,j] :=
  (lift_exists a θ).exists.choose

/-- The substitutions preserve all divided powers. -/
public theorem pd_dp (a : X ⟶ Z) (θ : i ⟶ j) :
    DividedPowers.IsDPMorphism D[X,i].dividedPowers D[Z,j].dividedPowers (pd a θ) :=
  (lift_exists a θ).exists.choose_spec.1

/-- On the polynomial presentation the map is given by the named pullbacks. -/
public theorem pd_polynomial (a : X ⟶ Z) (θ : i ⟶ j) :
    (pd a θ).comp P[X,i].algebraMap.toRingHom =
      P[Z,j].algebraMap.toRingHom.comp (MvPolynomial.rename (R := R₀)
        (fun x : Fin (i.len+1) × X.chart.V => (θ.toOrderHom x.1,
          (⟨a.map.appLE _ _ a.lands x.2.val, a.members _ x.2.property⟩ : Z.chart.V)))).toRingHom :=
  (lift_exists a θ).exists.choose_spec.2

private theorem pd_poly (a : X ⟶ Z) (θ : i ⟶ j) :
    (pd a θ).comp P[X,i].algebraMap.toRingHom =
      P[Z,j].algebraMap.toRingHom.comp (MvPolynomial.rename (R := R₀) (vars a θ)).toRingHom :=
  pd_polynomial a θ

private theorem factor_red (N : Normalization G)
    (l : X.chart.envelope i.len N →+* Z.chart.envelope j.len N)
    (hl : ∀ x, l (algebraMap A _ x) = algebraMap A _ x) :
    ∃ t : D[X,i] →+* D[Z,j], t.comp (X.chart.reduction i.len N) =
      (Z.chart.reduction j.len N).comp l := by
  let r := (Z.chart.reduction j.len N).comp l
  obtain ⟨u, hu⟩ := Z.chart.discrete_fibre j.len N
  obtain ⟨v, hv⟩ := X.chart.discrete_fibre i.len N
  have hk : G.I.map (algebraMap A (X.chart.envelope i.len N)) ≤ RingHom.ker r := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change Z.chart.reduction j.len N (l (algebraMap A _ x)) = 0
    rw [hl, ← hu, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), map_zero]
  let f := Ideal.Quotient.lift _ r (fun x hx => RingHom.mem_ker.mp (hk hx))
  refine ⟨f.comp v.symm.toRingHom, ?_⟩
  apply RingHom.ext
  intro x
  change f (v.symm (X.chart.reduction i.len N x)) = r x
  rw [← hv, RingHom.comp_apply]
  exact (congrArg f (v.symm_apply_apply _)).trans (Ideal.Quotient.lift_mk _ _ _)

private theorem rename_reduction (a : X ⟶ Z) (θ : i ⟶ j)
    (p : MvPolynomial (Fin (i.len+1) × X.chart.V) A) :
    MvPolynomial.rename (vars a θ) (MvPolynomial.map (Ideal.Quotient.mk G.I) p) =
      MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.rename (vars a θ) p) := by
  exact (MvPolynomial.map_rename _ _ _).symm

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The lift in the polynomial condition of
the smooth site commutes with ordinary reduction, independently of the
chosen lift or the two precision indices. -/
public theorem reduction_natural (N : Normalization G) (a : X ⟶ Z) (θ : i ⟶ j)
    (l : X.chart.envelope i.len N →+* Z.chart.envelope j.len N)
    (hl : l.comp (X.chart.polynomialMap i.len N) =
      (Z.chart.polynomialMap j.len N).comp (MvPolynomial.rename
        (fun x : Fin (i.len+1) × X.chart.V => (θ.toOrderHom x.1,
          (⟨a.map.appLE _ _ a.lands x.2.val, a.members _ x.2.property⟩ : Z.chart.V)))).toRingHom) :
    (pd a θ).comp (X.chart.reduction i.len N) = (Z.chart.reduction j.len N).comp l := by
  change l.comp _ = (Z.chart.polynomialMap j.len N).comp (MvPolynomial.rename (vars a θ)).toRingHom at hl
  have ha (r : A) : l (algebraMap A _ r) = algebraMap A _ r := by
    have h := RingHom.congr_fun hl (MvPolynomial.C r)
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C] at h
    exact h
  obtain ⟨t, ht⟩ := factor_red (X := X) (Z := Z) (i := i) (j := j) N l ha
  have he : pd a θ = t := by
    apply pd_ext N
    apply RingHom.ext
    intro p
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective (σ := Fin (i.len+1) × X.chart.V)
      (Ideal.Quotient.mk G.I) Ideal.Quotient.mk_surjective p
    have hc := RingHom.congr_fun (X.chart.reduction_exists i.len N).exists.choose_spec q
    have hd := RingHom.congr_fun (Z.chart.reduction_exists j.len N).exists.choose_spec
      (MvPolynomial.rename (vars a θ) q)
    refine (RingHom.congr_fun (pd_poly a θ) _).trans ?_
    refine (congrArg P[Z,j].algebraMap.toRingHom (rename_reduction a θ q)).trans hd.symm |>.trans ?_
    exact (congrArg (Z.chart.reduction j.len N) (RingHom.congr_fun hl q).symm).trans
      ((RingHom.congr_fun ht _).symm.trans (congrArg t hc))
  rw [he, ht]

/-- Composition on the ordinary PD envelopes is strict, including the
two possible composites of restrictions to an intersection. -/
public theorem pd_comp (a : X ⟶ Z) (b : Z ⟶ W) (θ : i ⟶ j) (η : j ⟶ k) :
    pd (a ≫ b) (θ ≫ η) = (pd b η).comp (pd a θ) := by
  have e : vars (a ≫ b) (θ ≫ η) = vars b η ∘ vars a θ := by
    funext x
    refine Prod.ext rfl (Subtype.ext ?_)
    change (b.map ≫ a.map).appLE _ _ _ x.2.val =
      b.map.appLE _ _ b.lands (a.map.appLE _ _ a.lands x.2.val)
    rw [← Scheme.Hom.appLE_comp_appLE b.map a.map _ Z.chart.U _ a.lands b.lands]
    rfl
  refine dp_ext P[X,i] D[W,k] (pd_dp _ _)
    (DividedPowers.IsDPMorphism.comp _ (pd_dp b η) (pd_dp a θ)) ?_
  erw [pd_poly, RingHom.comp_assoc, pd_poly, ← RingHom.comp_assoc, pd_poly, RingHom.comp_assoc, e]
  apply congrArg P[W,k].algebraMap.toRingHom.comp
  apply RingHom.ext
  intro x
  exact (MvPolynomial.rename_rename _ _ x).symm

private theorem finite_le (N : Normalization G) (X : SmoothChart g) (i : Δ)
    (m r : ℕ+) {n : ℕ} (hn : n ≤ r.val) :
    X.chart.precisionIdeal i.len N m r ≤ (F[X,i].level n).comap (X.chart.reduction i.len N) := by
  rw [DiagonalChart.precisionIdeal]
  refine sup_le ?_ ?_
  · obtain ⟨e, he⟩ := X.chart.discrete_fibre i.len N
    refine (Ideal.map_mono (Ideal.pow_le_self m.ne_zero)).trans ?_
    intro x hx
    rw [Ideal.mem_comap, ← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact Ideal.zero_mem _
  · rw [← Ideal.map_le_iff_le_comap]
    exact (X.chart.reduction_upper i.len N r).trans (F[X,i].anti hn)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Reduction to factorial level n, for any
base precision and any order at least n. The level zero quotient is allowed. -/
public def reduce (N : Normalization G) (X : SmoothChart g) (i : Δ)
    (m r : ℕ+) {n : ℕ} (hn : n ≤ r.val) :
    X.chart.coefficient i.len N m r →+* D[X,i] ⧸ F[X,i].level n :=
  Ideal.quotientMap _ _ (finite_le N X i m r hn)

/-- The finite comparison is induced by the ordinary reduction. -/
public theorem reduce_mk (N : Normalization G) (X : SmoothChart g) (i : Δ)
    (m r : ℕ+) {n : ℕ} (hn : n ≤ r.val) (v : X.chart.envelope i.len N) :
    reduce N X i m r hn (Ideal.Quotient.mk _ v) =
      Ideal.Quotient.mk _ (X.chart.reduction i.len N v) := by
  exact Ideal.quotientMap_mk (H := finite_le N X i m r hn) (x := v)

/-- Every finite factorial residue arises from the finite chart. -/
public theorem reduce_surjective (N : Normalization G) (X : SmoothChart g) (i : Δ)
    (m r : ℕ+) {n : ℕ} (hn : n ≤ r.val) :
    Function.Surjective (reduce N X i m r hn) := by
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨e, he⟩ := X.chart.discrete_fibre i.len N
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm z)
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [reduce_mk, ← he, RingHom.comp_apply, hx]
  exact congrArg (Ideal.Quotient.mk _) (e.apply_symm_apply _)

/-- The PD map at a fixed factorial order. -/
@[expose] public def pdLevel (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ) :
    D[X,i] ⧸ F[X,i].level n →+* D[Z,j] ⧸ F[Z,j].level n :=
  Ideal.quotientMap (I := F[X,i].level n) (F[Z,j].level n) (pd a θ) (pd_le (pd_dp a θ) n)

/-- Restriction to an intersection can be computed through either leg. -/
public theorem pdLevel_comp (a : X ⟶ Z) (b : Z ⟶ W) (θ : i ⟶ j) (η : j ⟶ k) (n : ℕ) :
    pdLevel (a ≫ b) (θ ≫ η) n = (pdLevel b η n).comp (pdLevel a θ n) := by
  apply RingHom.ext
  intro v
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact congrArg (Ideal.Quotient.mk (F[W,k].level n)) (RingHom.congr_fun (pd_comp a b θ η) x)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
