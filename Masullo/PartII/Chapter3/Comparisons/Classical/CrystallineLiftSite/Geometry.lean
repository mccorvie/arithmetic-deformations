module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Site
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.SmoothLiftingComparison

/-!
ADIV v1 §5.3, pp. 30–31 and §6.1, p. 33. Complete II.3.8.2, pp. 207–208.
The ordinary fibre and its smooth liftings over all positive powers of p.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open Crystalline.DividedPowerScheme Crystalline.GlobalCrystallineSituation.SmallSite

universe u

variable {R D : Type u} [CommRing R] [CommRing D]

section Quotients

variable (ρ : R →+* D) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  {I J K : Ideal D}

local notation:max "base" I:arg => Spec.map (CommRingCat.ofHom (RingHom.comp (Ideal.Quotient.mk I) ρ))
local notation:max "incl" h:arg => Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))

private theorem factor_base (h : I ≤ J) : incl h ≫ base I = base J := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- The map from the base change of X to D/J to the base change to D/I. -/
@[expose] def liftMap (h : I ≤ J) : pullback f (base J) ⟶ pullback f (base I) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ incl h)
    (by rw [pullback.condition, Category.assoc, factor_base])

/-- The map between the lifts is over X. -/
theorem liftMap_fst (h : I ≤ J) :
    liftMap ρ f h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The base map of the change of lifts is the canonical quotient map. -/
theorem liftMap_snd (h : I ≤ J) :
    liftMap ρ f h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ incl h :=
  pullback.lift_snd _ _ _

/-- Each lift at lower precision is the base change of every higher one. -/
theorem liftMap_cartesian (h : I ≤ J) :
    IsPullback (liftMap ρ f h) (pullback.snd f (base J)) (pullback.snd f (base I)) (incl h) := by
  refine IsPullback.of_right ?_ (liftMap_snd ρ f h) (IsPullback.of_hasPullback f (base I))
  rw [liftMap_fst, factor_base]
  exact IsPullback.of_hasPullback _ _

/-- The comparison morphisms compose, also when D/K is the ordinary fibre. -/
theorem liftMap_comp (h : I ≤ J) (k : J ≤ K) :
    liftMap ρ f k ≫ liftMap ρ f h = liftMap ρ f (h.trans k) := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftMap_fst, liftMap_fst, liftMap_fst]
  · rw [Category.assoc, liftMap_snd, ← Category.assoc, liftMap_snd, liftMap_snd,
      Category.assoc, ← Spec.map_comp]
    exact congrArg (pullback.snd _ _ ≫ ·) (congrArg Spec.map
      (CommRingCat.hom_ext (Ideal.Quotient.factor_comp h k)))

/-- The maps between lifts commute with a morphism of schemes over R.
This includes the maps of the ordinary closed fibres, by taking J = (p). -/
theorem liftMap_naturality {X' : Scheme.{u}} (f' : X' ⟶ Spec (CommRingCat.of R))
    (a : X ⟶ X') (ha : a ≫ f' = f) (h : I ≤ J) :
    liftMap ρ f h ≫ pullback.map f (base I) f' (base I) a (𝟙 _) (𝟙 _)
        (by simp only [ha, Category.comp_id]) (by simp only [Category.id_comp, Category.comp_id]) =
      pullback.map f (base J) f' (base J) a (𝟙 _) (𝟙 _)
        (by simp only [ha, Category.comp_id]) (by simp only [Category.id_comp, Category.comp_id]) ≫
        liftMap ρ f' h := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.map_fst, ← Category.assoc, liftMap_fst, Category.assoc,
      liftMap_fst, pullback.map_fst]
  · rw [Category.assoc, pullback.map_snd, Category.comp_id, liftMap_snd, Category.assoc,
      liftMap_snd, ← Category.assoc, pullback.map_snd, Category.comp_id]

end Quotients

variable (p : Nat.Primes)
local instance liftSiteFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))

local notation:max "pd" n:arg => pAdicLevelScheme P γ p.val (valid p γ n)
local notation:max "proj" n:arg => pAdicLevelSchemeProj P γ p.val (valid p γ n)
local notation:max "q" n:arg => P ^ (n+1)
local notation:max "red" n:arg => (Ideal.pow_le_self (Nat.succ_ne_zero n) : q n ≤ P)

/-- The identification with Spec(D/p) used by the finite site, including the
identification of the closed fibre of the original PD base. -/
@[expose] def closedFibreIso (n : ℕ) :
    closedFiber (pd n) ≅ Spec (CommRingCat.of (D ⧸ P)) :=
  pAdicLevelClosedFiberIso P γ p.val (valid p γ n) ≪≫
    specClosedFiberIso (DividedPowerRing.of D P γ)

section

private theorem immersion {U V : DividedPowerScheme.{u}} (a : U ⟶ V) [Mono a.hom]
    (e : closedFiber U ≅ closedFiber V) (he : e.hom = closedFiberMap a)
    {Z : Scheme.{u}} (b : closedFiber V ≅ Z) (j : Z ⟶ V.scheme)
    (hj : b.hom ≫ j = closedFiberι V) (i : Z ⟶ U.scheme) (hi : i ≫ a.hom = j) :
    (e ≪≫ b).hom ≫ i = closedFiberι U := by
  rw [← cancel_mono a.hom, Category.assoc, hi, Iso.trans_hom,
    Category.assoc, hj, he, closedFiberMap_comp_closedFiberι]

private theorem iso_comp {U V W Z : Scheme.{u}} (e : U ≅ W) (e' : V ≅ W) (b : W ≅ Z) :
    (e.hom ≫ e'.inv) ≫ (e' ≪≫ b).hom = (e ≪≫ b).hom := by
  rw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.trans_hom]

end

/-- Under the closed-fibre identification the immersion is the spectrum of
the canonical quotient D/pⁿ⁺¹ → D/p. -/
theorem closedFibreIso_immersion (n : ℕ) :
    (closedFibreIso p γ n).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (red n))) =
      closedFiberι (pd n) := by
  refine immersion (proj n) _ (pAdicLevelClosedFiberIso_hom_eq P γ p.val (valid p γ n))
    _ _ (specClosedFiberIso_hom_specQuotientImmersion (DividedPowerRing.of D P γ))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (red n)))) ?_
  erw [pAdicLevelSchemeProj_hom, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.factor_comp_mk (red n)))

/-- The identification with Spec(D/p) is natural for the actual PD transitions. -/
theorem closedFibreIso_transition {m n : ℕ} (h : m ≤ n) :
    closedFiberMap (pAdicLevelTransitionScheme P γ p.val (valid p γ m) (valid p γ n)
      (Nat.succ_le_succ h)) ≫ (closedFibreIso p γ n).hom = (closedFibreIso p γ m).hom := by
  rw [closedFiberMap_pAdicLevelTransitionScheme]
  exact iso_comp _ _ (specClosedFiberIso (DividedPowerRing.of D P γ))

/-- The structure map of the very same finite situation recovers the prescribed
map to Spec(D/p), for any scheme over D/p. -/
theorem finiteSite_toClosedFibre {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of (D ⧸ P))) (n : ℕ) :
    (finiteSite p γ g n).toClosedFiber ≫ (closedFibreIso p γ n).hom = g := by
  change ((g ≫ (specClosedFiberIso (DividedPowerRing.of D P γ)).inv) ≫
    (pAdicLevelClosedFiberIso P γ p.val (valid p γ n)).inv) ≫ _ = _
  erw [closedFibreIso, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section

private theorem prime_nilpotent (n : ℕ) :
    IsNilpotent (p.val : Γ(Spec (CommRingCat.of (D ⧸ q n)), ⊤)) := by
  have h : IsNilpotent (p.val : D ⧸ q n) := by
    refine ⟨n+1, ?_⟩
    erw [← map_natCast (Ideal.Quotient.mk (q n)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  simpa only [map_natCast] using h.map (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ q n))).inv.hom

end

variable (ρ : R →+* D) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

local notation:max "base" I:arg => Spec.map (CommRingCat.ofHom (RingHom.comp (Ideal.Quotient.mk I) ρ))
local notation "fibre" => pullback.snd f (base P)
local notation:max "T" n:arg => finiteSite p γ fibre n

/-- The pullback square with the canonical PD closed fibre as its bottom left
corner. The top arrow is the map of ordinary base changes along D/pⁿ⁺¹ → D/p. -/
theorem lifting_cartesian (n : ℕ) :
    IsPullback (liftMap ρ f (red n)) (T n).toClosedFiber (pullback.snd f (base (q n)))
      (closedFiberι (T n).S) := by
  refine (liftMap_cartesian ρ f (red n)).of_iso' (Iso.refl _) (Iso.refl _)
    (closedFibreIso p γ n) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (finiteSite_toClosedFibre p γ fibre n).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (closedFibreIso_immersion p γ n).trans (Category.comp_id _).symm

/-- Paper: Complete §II.3.9.3. For the ordinary fibre in §5.3 the global smooth lift
is X ×_R Spec(D/pⁿ⁺¹). This construction only needs smoothness over R and
a coefficient map R → D. -/
@[expose] def smoothLifting [Smooth f] (n : ℕ) : Situation07MW (T n) where
  isAffine := inferInstanceAs (IsAffine (Spec (CommRingCat.of (D ⧸ q n))))
  prime_nilpotent := by exact prime_nilpotent (D := D) p n
  Y := pullback f (base (q n))
  toBase := pullback.snd _ _
  isSmooth := inferInstanceAs (Smooth (pullback.snd f (base (q n))))
  toY := liftMap ρ f (red n)
  cartesian := lifting_cartesian p γ ρ f n

/-- The square of smooth liftings over the actual PD transition is cartesian
and restricts to the identity on Xₖ, for any two ordered precisions. -/
theorem smoothLifting_transition [Smooth f] {m n : ℕ} (h : m ≤ n) :
    let a := liftMap ρ f (Ideal.pow_le_pow_right (I := P) (Nat.succ_le_succ h))
    let b := pAdicLevelTransitionScheme P γ p.val (valid p γ m) (valid p γ n)
      (Nat.succ_le_succ h)
    IsPullback a (smoothLifting p γ ρ f m).toBase (smoothLifting p γ ρ f n).toBase b.hom ∧
      (smoothLifting p γ ρ f m).toY ≫ a = (smoothLifting p γ ρ f n).toY :=
  ⟨liftMap_cartesian ρ f _, liftMap_comp ρ f _ (red m)⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower
