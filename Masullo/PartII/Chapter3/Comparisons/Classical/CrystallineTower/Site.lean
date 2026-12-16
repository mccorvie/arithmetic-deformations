module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Restriction
public import StacksFrontier.AlgebraicGeometry.Crystalline.FiniteLevelTower
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.RestrictionCalculus
import StacksFrontier.AlgebraicGeometry.Pushout.ThickeningPushout

/-! Finite PD bases and the covering of the actual small site by their images. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance towerFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

/-- Every positive power of the principal PD ideal is stable under divided powers. -/
theorem valid (n : ℕ) : IsPAdicLevel P γ p.val (n+1) := by
  have h : P ^ (n+1) ≤ P := Ideal.pow_le_self (by omega)
  refine ⟨h, h, ?_⟩
  intro m hm x hx
  change x ∈ P ^ (n+1) at hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha : (p.val : D) * a ∈ P := Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
  rw [mul_assoc, γ.dpow_mul ha]
  change _ ∈ P ^ (n+1)
  rw [pow_succ]
  exact Ideal.mul_mem_mul
    ((P ^ n).pow_mem_of_mem (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      m (Nat.pos_of_ne_zero hm))
    (γ.dpow_mem hm ha)

local notation "cf" => (g ≫ Iso.inv (DividedPowerScheme.specClosedFiberIso (DividedPowerRing.of D P γ)))
local notation "nilp" => fibre_nilpotent p g (Ideal.mem_span_singleton_self _)

/-- The situation used by `crystallineSections`, on the ordinary fibre. -/
@[expose] def site : GlobalCrystallineSituation.{u} :=
  specSituation P γ p.val Y cf nilp

/-- The situation at precision `p^(n+1)`, with its quotient divided powers and
the identification of the closed fibre supplied by the PD quotient map. -/
@[expose] def finiteSite (n : ℕ) : GlobalCrystallineSituation.{u} :=
  pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n

/-- Inclusion of the finite small crystalline site. -/
@[expose] def inclusion (n : ℕ) : CrystallineThickening (T n) ⥤ CrystallineThickening B :=
  pAdicLevelExtend P γ p.val (valid p γ n) Y cf nilp

local notation "ι" n => inclusion p γ g n

/-- Restriction along the inclusion is continuous. -/
theorem continuous (n : ℕ) :
    (ι n).IsContinuous (smallTopology (T n)) (smallTopology B) :=
  pAdicLevelExtend_isContinuous P γ p.val (valid p γ n) Y cf nilp

/-- Cocontinuity gives exactness of module restriction. -/
theorem cocontinuous (n : ℕ) :
    (ι n).IsCocontinuous (smallTopology (T n)) (smallTopology B) :=
  smallChangeBase_isCocontinuous (S := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (S' := specSituation P γ p.val Y cf nilp)
    (f := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (g := 𝟙 Y)
    (h := pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)

/-- The inclusion is fully faithful by the closed immersion of bases. -/
def fullyFaithful (n : ℕ) : (ι n).FullyFaithful :=
  pAdicLevelExtendFullyFaithful P γ p.val (valid p γ n) Y cf nilp

section

private theorem sieveChange {U V : GlobalCrystallineSituation.{u}}
    {a : U.S ⟶ V.S} {b : U.X ⟶ V.X} [IsOpenImmersion b]
    (h : U.toClosedFiber ≫ DividedPowerScheme.closedFiberMap a = b ≫ V.toClosedFiber) :
    SieveImage (smallChangeBase U V a b h) := by
  intro X Y f
  have := CrystallineThickening.isIso_smallOfSquareComparison f
  exact ⟨CrystallineThickening.smallOfSquare f,
    ⟨(asIso (CrystallineThickening.smallOfSquareComparison f)).symm⟩⟩

end

/-- Every object mapping to a finite-level thickening can be read at that level. -/
theorem sieve (n : ℕ) : SieveImage (ι n) :=
  sieveChange (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := specSituation P γ p.val Y cf nilp)
    (a := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (b := 𝟙 Y)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)

section

private def twice {U V W : GlobalCrystallineSituation.{u}}
    {f : U.S ⟶ V.S} {g : U.X ⟶ V.X}
    {f' : V.S ⟶ W.S} {g' : V.X ⟶ W.X}
    {f'' : U.S ⟶ W.S} {g'' : U.X ⟶ W.X}
    [IsOpenImmersion g] [IsOpenImmersion g'] [IsOpenImmersion g'']
    (h : U.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f = g ≫ V.toClosedFiber)
    (h' : V.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f' = g' ≫ W.toClosedFiber)
    (h'' : U.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f'' = g'' ≫ W.toClosedFiber)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (X : CrystallineThickening U) :
    (smallChangeBase U W f'' g'' h'').obj X ⟶
      (smallChangeBase V W f' g' h').obj ((smallChangeBase U V f g h).obj X) := by
  refine ObjectProperty.homMk
    { sourceHom := 𝟙 _
      targetHom := 𝟙 _
      immersion_naturality := (Category.comp_id X.obj.thickening.immersion).trans
        (Category.id_comp _).symm
      base_naturality := ?_
      toX_naturality := ?_ }
  · change 𝟙 _ ≫ (X.obj.toBase ≫ f) ≫ f' = X.obj.toBase ≫ f''
    rw [Category.id_comp, Category.assoc, hf]
  · change 𝟙 _ ≫ (X.obj.toX ≫ g) ≫ g' = X.obj.toX ≫ g''
    rw [Category.id_comp, Category.assoc, hg]

private theorem twice_natural {U V W : GlobalCrystallineSituation.{u}}
    {f : U.S ⟶ V.S} {g : U.X ⟶ V.X}
    {f' : V.S ⟶ W.S} {g' : V.X ⟶ W.X}
    {f'' : U.S ⟶ W.S} {g'' : U.X ⟶ W.X}
    [IsOpenImmersion g] [IsOpenImmersion g'] [IsOpenImmersion g'']
    (h : U.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f = g ≫ V.toClosedFiber)
    (h' : V.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f' = g' ≫ W.toClosedFiber)
    (h'' : U.toClosedFiber ≫ DividedPowerScheme.closedFiberMap f'' = g'' ≫ W.toClosedFiber)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    {X Y : CrystallineThickening U} (k : X ⟶ Y) :
    (smallChangeBase U W f'' g'' h'').map k ≫ twice h h' h'' hf hg Y =
      twice h h' h'' hf hg X ≫ (smallChangeBase V W f' g' h').map
        ((smallChangeBase U V f g h).map k) := by
  apply ObjectProperty.hom_ext
  apply GlobalCrystallineSituation.Thickening.Hom.ext <;>
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end

/-- The Stacks transition functor from precision `n+1` to precision `n+2`. -/
@[expose] def stepInclusion (n : ℕ) :
    CrystallineThickening (T n) ⥤ CrystallineThickening (T (n+1)) :=
  pAdicLevelStepExtend P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _) Y cf nilp

/-- Direct and successive inclusions use the same thickening. The comparison
uses identity maps on the source and the target of its immersion. -/
def stepComparison (n : ℕ) (V : CrystallineThickening (T n)) :
    (ι n).obj V ⟶ (ι (n+1)).obj ((stepInclusion p γ g n).obj V) :=
  twice (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := pAdicLevelSituation P γ p.val (valid p γ (n+1)) Y cf nilp)
    (W := specSituation P γ p.val Y cf nilp)
    (f := pAdicLevelTransitionScheme P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _))
    (g := 𝟙 Y) (g' := 𝟙 Y) (g'' := 𝟙 Y)
    (f' := pAdicLevelSchemeProj P γ p.val (valid p γ (n+1)))
    (f'' := pAdicLevelSchemeProj P γ p.val (valid p γ n))
    (pAdicLevelStep_changeBase_condition P γ p.val (valid p γ n)
      (valid p γ (n+1)) (Nat.le_succ _) Y cf nilp)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ (n+1)) Y cf nilp)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    (pAdicLevelTransitionScheme_comp_proj P γ p.val _ _ _) (Category.id_comp _) V

/-- The comparison for successive restrictions varies naturally with the thickening. -/
theorem stepComparison_natural (n : ℕ) {U V : CrystallineThickening (T n)} (k : U ⟶ V) :
    (ι n).map k ≫ stepComparison p γ g n V =
      stepComparison p γ g n U ≫ (ι (n+1)).map ((stepInclusion p γ g n).map k) :=
  twice_natural (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (V := pAdicLevelSituation P γ p.val (valid p γ (n+1)) Y cf nilp)
    (W := specSituation P γ p.val Y cf nilp)
    (f := pAdicLevelTransitionScheme P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _))
    (g := 𝟙 Y) (g' := 𝟙 Y) (g'' := 𝟙 Y)
    (f' := pAdicLevelSchemeProj P γ p.val (valid p γ (n+1)))
    (f'' := pAdicLevelSchemeProj P γ p.val (valid p γ n))
    (pAdicLevelStep_changeBase_condition P γ p.val (valid p γ n)
      (valid p γ (n+1)) (Nat.le_succ _) Y cf nilp)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ (n+1)) Y cf nilp)
    (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    (pAdicLevelTransitionScheme_comp_proj P γ p.val _ _ _) (Category.id_comp _) k

/-- The underlying map on the target scheme of a thickening is the identity. -/
private theorem stepComparison_target_aux (n : ℕ) (U : CrystallineThickening (T n)) :
    (stepComparison p γ g n U).hom.targetHom = 𝟙 U.obj.thickening.target := rfl

/-- The transition induces the identity on the target scheme. -/
theorem stepComparison_target (n : ℕ) (U : CrystallineThickening (T n)) :
    (stepComparison p γ g n U).hom.targetHom = 𝟙 U.obj.thickening.target :=
  stepComparison_target_aux p γ g n U

/-- Every level embeds in the next, by the transition on the actual PD sites. -/
theorem nested (n : ℕ) (V : CrystallineThickening (T n)) :
    ∃ W, Nonempty ((ι n).obj V ⟶ (ι (n+1)).obj W) :=
  ⟨_, ⟨stepComparison p γ g n V⟩⟩

section Lifting

open DividedPowerScheme

attribute [local implicit_reducible] DividedPowerScheme.specDividedPowerScheme

private theorem lift_spec {U : DividedPowerScheme.{u}} (b : U ⟶ specBase P γ)
    (n : ℕ) (h : (p.val : Γ(U.scheme, ⊤)) ^ (n+1) = 0) :
    ∃ a : U ⟶ pAdicLevelScheme P γ p.val (valid p γ n),
      a ≫ pAdicLevelSchemeProj P γ p.val (valid p γ n) = b := by
  let A := DividedPowerRing.of D P γ
  let q := pAdicLevelProj P γ p.val (valid p γ n)
  let t := specDividedPowerHomEquiv U A b
  let l : D ⧸ P ^ (n+1) →+* Γ(U.scheme, ⊤) :=
    Ideal.Quotient.lift _ (show D →+* Γ(U.scheme, ⊤) from t.toRingHom) (by
      intro x hx
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [map_mul, map_pow, map_natCast, h, zero_mul])
  have hl : l.comp q.toRingHom = t.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  let φ : pAdicLevelRing P γ p.val (valid p γ n) ⟶ U.dividedPowers.toDividedPowerRing (op ⊤) :=
    DividedPowers.DPMorphism.mk' (f := l)
      (DividedPowers.IsDPMorphism.of_comp _ _ _ q.toRingHom _ rfl q.isDPMorphism
        (isDPMorphism_of_eq hl.symm t.isDPMorphism))
  refine ⟨toSpecDividedPowerScheme U _ φ, ?_⟩
  apply toSpecDividedPowerScheme_hom_ext
  change ((toSpecDividedPowerScheme U _ φ ≫ specDividedPowerMap q).hom.appTop.hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = t.toRingHom
  rw [DividedPowerScheme.Hom.comp_hom, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_assoc, specDividedPowerMap_hom]
  have e := congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q.toRingHom))
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at e
  rw [← e, ← RingHom.comp_assoc, toSpecDividedPowerScheme_appTop]
  exact hl

private theorem rebase {U W : GlobalCrystallineSituation.{u}}
    {f : U.S ⟶ W.S} {b : U.X ⟶ W.X} [IsOpenImmersion b] (hm : Mono f.hom)
    (h : U.toClosedFiber ≫ closedFiberMap f = b ≫ W.toClosedFiber)
    (V : CrystallineThickening W)
    (a : V.obj.thickening.target ⟶ U.S) (ha : a ≫ f = V.obj.toBase)
    (j : V.obj.thickening.source ⟶ U.X) (hj' : IsOpenImmersion j) (hj : j ≫ b = V.obj.toX) :
    ∃ A, Nonempty (V ⟶ (smallChangeBase U W f b h).obj A) := by
  let Z : Thickening U :=
    { thickening := V.obj.thickening
      toBase := a
      toX := j
      over_base := by
        rw [← cancel_mono f.hom, Category.assoc, ← DividedPowerScheme.Hom.comp_hom,
          ha, V.obj.over_base, sourceToBase, sourceToBase, Category.assoc, Category.assoc,
          ← closedFiberMap_comp_closedFiberι, ← Category.assoc U.toClosedFiber, h,
          Category.assoc, ← Category.assoc j, hj] }
  refine ⟨⟨Z, hj'⟩, ⟨ObjectProperty.homMk
    { sourceHom := 𝟙 _
      targetHom := 𝟙 _
      immersion_naturality := (Category.comp_id V.obj.thickening.immersion).trans
        (Category.id_comp _).symm
      toX_naturality := (Category.id_comp (j ≫ b)).trans hj
      base_naturality := (Category.id_comp (a ≫ f)).trans ha }⟩⟩

private theorem lift_affine (V : CrystallineThickening B) [IsAffine V.obj.thickening.target.scheme] :
    ∃ n W, Nonempty (V ⟶ (ι n).obj W) := by
  let r : D ⧸ P →+* Γ(V.obj.thickening.source, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P))).inv ≫ g.appTop ≫ V.obj.toX.appTop).hom
  have h : (p.val : D ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨n, hn⟩ := Stacks.Thickenings.IsThickening.isNilpotent_of_mem_ker_appTop
    V.obj.thickening.isThickening (a := (p.val : Γ(V.obj.thickening.target.scheme, ⊤)))
    (RingHom.mem_ker.mpr (by
      rw [map_natCast, ← map_natCast r, h, map_zero]))
  obtain ⟨a, ha⟩ := lift_spec p γ V.obj.toBase n (pow_eq_zero_of_le (Nat.le_succ n) hn)
  have hj : @IsOpenImmersion V.obj.thickening.source
      (pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp).X V.obj.toX := V.property
  refine ⟨n, ?_⟩
  have hm : Mono (pAdicLevelSchemeProj P γ p.val (valid p γ n)).hom := inferInstance
  exact rebase (U := pAdicLevelSituation P γ p.val (valid p γ n) Y cf nilp)
    (W := specSituation P γ p.val Y cf nilp)
    (f := pAdicLevelSchemeProj P γ p.val (valid p γ n)) (b := 𝟙 Y)
    hm (pAdicLevelSituation_changeBase_condition P γ p.val (valid p γ n) Y cf nilp)
    V a ha V.obj.toX hj (Category.comp_id _)

end Lifting

/-- The finite-level images cover the final sheaf. Each affine open has its own
nilpotence bound, so this works without a quasi-compactness hypothesis. -/
theorem covers :
    (smallTopology B).CoversTop (fun i : Σ n : ℕ, CrystallineThickening (T n) =>
      (ι i.1).obj i.2) := by
  intro V
  choose W hW hmem hle using fun t : ULift.{u+1} V.obj.thickening.target.scheme =>
    exists_isAffineOpen_mem_and_subset (X := V.obj.thickening.target.scheme)
      (x := t.down) (U := ⊤) trivial
  have hE := V.isZariskiCovering_restrictOpenCover W (fun x => ⟨⟨x⟩, hmem ⟨x⟩⟩)
  refine (smallTopology B).superset_covering ?_ (smallZariskiCovering_mem_smallTopology B _ hE)
  rintro Z f ⟨U, a, b, ⟨i⟩, rfl⟩
  have := CrystallineThickening.isAffine_restrictOpen V (hW i)
  obtain ⟨n, A, ⟨j⟩⟩ := lift_affine p γ g (V.restrictOpen (W i))
  exact ⟨⟨n, A⟩, ⟨a ≫ j⟩⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower
