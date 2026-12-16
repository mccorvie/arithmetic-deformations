module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Families
public import TauCeti.RingTheory.Prismatic.Orientation
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Bounded
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Regular
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceLocalization
import Masullo.PartII.Chapter3.PrimewiseComparison.RegularChart
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceCompletion
import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
import Masullo.PartII.Chapter3.PrimewiseComparison.TwistedPresentation

/-! Complete II.3.8.2.1, p. 208. Construct the ordinary and twisted
Čech rings by completed saturated division algebras over an oriented prism. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct

universe u

open MvPolynomial DeltaRing

section Flat
variable {p : ℕ} [Fact p.Prime] {T : Type u} [CommRing T] [DeltaRing p T]
    {P : Prism p T} (o : Prism.Orientation P)
    {I E : Type u} [Finite I] (g : E → MvPolynomial I T)
local notation "A" => FreeDeltaAlgebra p T (I ⊕ E)
local notation "K" => deltaSaturation p (algebraMap T A o.gen) (divisionRelations p o.gen g)
local notation "U" => A ⧸ K
local notation "y" => divisionCoordinates p o.gen g

private theorem regular_change {B : Type*} [CommRing B] {r s : Ideal B}
    [r.IsPrime] [s.IsPrime] (e : s = r) {L : Ideal B} {xs : List B}
    (h : sourceFibreRegularAt L r xs) : sourceFibreRegularAt L s xs := by
  subst s
  exact h

include o in
private theorem flat_local {Y : Type u} [CommRing Y] [Algebra (T ⧸ P.ideal) Y]
    [Algebra.Smooth (T ⧸ P.ideal) Y] (ε : MvPolynomial I T →+* Y)
    (hε : Function.Surjective ε)
    (hC : ∀ x, ε (C x) = algebraMap (T ⧸ P.ideal) Y (Ideal.Quotient.mk _ x))
    (hg : RingHom.ker ε = Ideal.span (Set.range g))
    (q : Ideal U) [q.IsPrime] (hp : (p : T) ∈ q.comap (algebraMap T U))
    (hd : o.gen ∈ q.comap (algebraMap T U)) :
    ((algebraMap U (Localization.AtPrime q)).comp (algebraMap T U)).Flat := by
  let r := q.comap (y).toRingHom
  have hpr : (p : U) ∈ q := by rw [← map_natCast (algebraMap T U)]; exact hp
  have hr : RingHom.ker ε ≤ r := hg.le.trans
    (le_sup_right.trans (divisionCoordinates_le_prime p o.gen g q hd))
  have ha : r.comap C = q.comap (algebraMap T U) :=
    (Ideal.comap_comap C (y).toRingHom).trans
      (congrArg (fun f : T →+* U => q.comap f) (y).comp_algebraMap)
  have hd' : C o.gen ∈ RingHom.ker ε := by
    rw [RingHom.mem_ker, hC, Ideal.Quotient.eq_zero_iff_mem.mpr
      o.gen_mem, map_zero]
  have he : Ideal.span {C o.gen} ⊔ Ideal.span (Set.range g) = RingHom.ker ε := by
    rw [← hg, sup_eq_right.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr hd')]
  obtain ⟨n, h, _, hh, hreg⟩ := exists_sourceRegularChart o.gen o.2 ε hε hC r hr
  rw [ha] at hreg
  obtain ⟨q', hq', hr', ha', e, _⟩ := divisionRelations_equiv_atPrime p o.gen g h q hpr
    ((congrArg (fun L => Ideal.map (algebraMap _ (Localization.AtPrime r)) L) he).trans hh.symm)
  have hf := orientedSourceJets_flatAt_of_regularFibre o h (List.finRange n) (List.nodup_finRange n)
    List.mem_finRange q' (ha'.symm ▸ hp) (ha'.symm ▸ hd)
    (regular_change hr' (ha'.symm ▸ hreg))
  rw [← IsScalarTower.algebraMap_eq T _ _] at hf ⊢
  rw [← e.symm.toAlgHom.comp_algebraMap]
  exact hf.comp (RingHom.Flat.of_bijective e.symm.bijective)

end Flat

section Presentation

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {I : Type u} (v : I → R) (ε : MvPolynomial I T →+* R)

private theorem formula (hC : ∀ b, ε (C b) = algebraMap (T ⧸ H) R (Ideal.Quotient.mk H b))
    (hX : ∀ i, ε (X i) = v i)
    {Q : CommAlgCat.{u} T} (Z : RelativeMark p R Q)
    (t : I → Q) (ht : ∀ i, Ideal.Quotient.mk _ (t i) = Z.mark (v i)) (z : MvPolynomial I T) :
    Z.mark (ε z) = Ideal.Quotient.mk _ (aeval t z) := by
  have e : Z.mark.comp ε = (Ideal.Quotient.mk (H.map (algebraMap T Q))).comp
      (aeval t : MvPolynomial I T →ₐ[T] Q).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, hC, Z.over_base, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C]
    · intro i
      simp only [RingHom.comp_apply, hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_X, ht]
  exact RingHom.congr_fun e z

private theorem represents (hε : Function.Surjective ε)
    (hC : ∀ b, ε (C b) = algebraMap (T ⧸ H) R (Ideal.Quotient.mk H b))
    (hX : ∀ i, ε (X i) = v i)
    (L : CommAlgCat.{u} T) [dL : DeltaRing p.val L]
    (D : Prism p.val L) (hb : D.IsBounded) (he : D.ideal = H.map (algebraMap T L))
    (hd : IsDeltaMap p.val (algebraMap T L)) (x : I → L)
    (hx : ∀ z ∈ RingHom.ker ε, aeval x z ∈ D.ideal)
    (hu : ∀ (Q : CommAlgCat.{u} T) (Z : RelativeMark p R Q) (t : I → Q),
      (∀ z ∈ RingHom.ker ε, aeval t z ∈ H.map (algebraMap T Q)) →
      ∃! f : L ⟶ Q, (∀ a, f.hom (dL.delta a) = Z.delta.delta (f.hom a)) ∧ ∀ i, f.hom (x i) = t i) :
    ∃ M : Model p v, M.ring = L := by
  let π := Ideal.Quotient.mk (H.map (algebraMap T L))
  let f := π.comp (aeval x : MvPolynomial I T →ₐ[T] L).toRingHom
  let q := Ideal.Quotient.lift (RingHom.ker ε) f
    (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (he ▸ hx z hz))
  let μ := q.comp (ε.quotientKerEquivOfSurjective hε).symm.toRingHom
  have hμ (z) : μ (ε z) = π (aeval x z) :=
    (congrArg q (RingHom.quotientKerEquivOfSurjective_symm_apply hε z)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  let Z₀ : RelativeMark p R L :=
    ⟨dL, D, hb, he, fun a => (hd.map_delta a).symm, μ, fun b => by
      rw [← hC, hμ, aeval_C]⟩
  have hr (i) : π (x i) = μ (v i) := by rw [← hX, hμ, aeval_X]
  refine ⟨⟨L, Z₀, x, hr, ?_⟩, rfl⟩
  intro Q Z t ht
  have hw := formula v ε hC hX Z t ht
  obtain ⟨g, ⟨hg, hgx⟩, hg'⟩ := hu Q Z t fun z hz => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hw, RingHom.mem_ker.mp hz, map_zero]
  refine ⟨g, ⟨⟨hg, ?_⟩, hgx⟩, fun k hk => hg' k ⟨hk.1.1, hk.2⟩⟩
  intro r y hy
  obtain ⟨z, rfl⟩ := hε r
  change μ (ε z) = π y at hy
  rw [hμ] at hy
  have heq : g.hom (aeval x z) = aeval t z := by
    rw [comp_aeval_apply, show (fun i => g.hom (x i)) = t from funext hgx]
  rw [hw, ← heq]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  have hm : (H.map (algebraMap T L)).map g.hom.toRingHom = H.map (algebraMap T Q) := by
    exact (Ideal.map_map _ _).trans (congrArg (fun m => H.map m) g.hom.comp_algebraMap)
  exact hm ▸ Ideal.mem_map_of_mem g.hom.toRingHom (Ideal.Quotient.eq.mp hy)

end Presentation

section Smooth

variable (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] {P : Prism p.val T} (o : Prism.Orientation P)
    {R : CommAlgCat.{u} (T ⧸ P.ideal)} [Algebra.Smooth (T ⧸ P.ideal) R]
    {I : Type u} [Finite I]

include o in
private theorem smooth_model (hb : P.IsBounded) (v : I → R)
    (hv : Algebra.adjoin (T ⧸ P.ideal) (Set.range v) = ⊤) :
    ∃ M : Model p v, (IsNoetherianRing T → Module.Flat T M.ring) ∧
      (Function.Bijective (DeltaRing.frobenius p.val T) → IsLeftRegular (p.val : M.ring)) := by
  let ε := (aeval (R := T ⧸ P.ideal) v).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk P.ideal))
  have hε : Function.Surjective ε :=
    ((aeval_surjective_iff_adjoin_range_eq_top v).mpr hv).comp
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  have hC (x) : ε (C x) = algebraMap (T ⧸ P.ideal) R (Ideal.Quotient.mk _ x) := by
    simp only [ε, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
  have hX (i) : ε (X i) = v i := by
    simp only [ε, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
  let g := fun i : RingHom.ker ε => i.val
  have hg : RingHom.ker ε = Ideal.span (Set.range g) := by
    exact le_antisymm (fun z hz => Ideal.subset_span (s := Set.range g) ⟨⟨z, hz⟩, rfl⟩)
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => i.property))
  let A := FreeDeltaAlgebra p.val T (I ⊕ RingHom.ker ε)
  let K := deltaSaturation p.val (algebraMap T A o.gen) (divisionRelations p.val o.gen g)
  let U := A ⧸ K
  let H := Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap T U o.gen}
  let L := AdicCompletion H U
  let := quotient K (delta_mem_deltaSaturation p.val _ (divisionRelations p.val o.gen g))
  let := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hf := flat_local o g ε hε hC hg
  have hδ : IsDeltaMap p.val (algebraMap T U) :=
    (isDeltaMap_quotient_mk (delta_mem_deltaSaturation p.val _ (divisionRelations p.val o.gen g))).comp
      FreeDeltaAlgebra.isDeltaMap_algebraMap
  obtain ⟨D, hD, he'⟩ := boundedPrism_completedFlatAt (U := U) P o.gen hb o.ideal_eq
    (divisionRelations_spec p.val o.gen g).1 hf hδ
  have hm := congrArg (fun J : Ideal T => J.map (algebraMap T L)) o.ideal_eq
  rw [Ideal.map_span, Set.image_singleton] at hm
  have he := he'.trans hm.symm
  have hd : IsDeltaMap p.val (algebraMap T L) := (completedDivision_spec p.val o.gen g).1
  let x := fun i : I => algebraMap U L (Ideal.Quotient.mk K (FreeDeltaAlgebra.X (Sum.inl i) 0))
  have hx (z : MvPolynomial I T) (hz : z ∈ RingHom.ker ε) : aeval x z ∈ D.ideal := by
    rw [he, hm, Ideal.mem_span_singleton]
    exact (completedDivision_spec p.val o.gen g).2 ⟨z, hz⟩
  suffices ∃ M : Model p v, M.ring = CommAlgCat.of T L by
    obtain ⟨M, hM⟩ := this
    refine ⟨M, ?_, ?_⟩
    · intro hT
      rw [hM]
      exact sourceCompletion_flat p.val o.gen hf
    · intro hp
      rw [hM]
      exact LaurentChart.regular_prime_of_flatAt hp o.gen hf
  apply represents v ε hε hC hX (CommAlgCat.of T L) D hD he hd x hx
  intro Q Z t ht
  let := Z.delta
  have heQ : Z.prism.ideal = Ideal.span {algebraMap T Q o.gen} := by
    rw [Z.ideal_eq, o.ideal_eq, Ideal.map_span, Set.image_singleton]
  have hdQ : IsDeltaMap p.val (algebraMap T Q) := ⟨fun a => (Z.delta_base a).symm⟩
  obtain ⟨f, ⟨hf, hfx⟩, hu⟩ := completedDivision_lift p.val o.gen g Z.prism Z.bounded
    heQ hdQ t (fun i => Z.ideal_eq.symm ▸ ht i i.property)
  exact ⟨CommAlgCat.ofHom f, ⟨hf.map_delta, hfx⟩,
    fun k hk => CommAlgCat.hom_ext (hu k.hom ⟨⟨hk.1⟩, hk.2⟩)⟩

include o in
private theorem general_family (hb : P.IsBounded) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R] :
    ∃ (s : Finset R) (D : Family p (fun i : s => i.val)),
      Algebra.adjoin (T ⧸ P.ideal) (s : Set R) = ⊤ ∧
      ∀ a, IsNoetherianRing T → Module.Flat T (D.atDeg a).ring := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType (T ⧸ P.ideal) R).out
  let v := fun i : s => i.val
  have hv (a : SimplexCategory) : Algebra.adjoin (T ⧸ P.ideal) (Set.range (copies v a)) = ⊤ := by
    have hr : Set.range (copies v a) = (s : Set R) :=
      Set.ext fun z => ⟨by rintro ⟨i, rfl⟩; exact i.2.property, fun h => ⟨(0, ⟨z, h⟩), rfl⟩⟩
    rw [hr, hs]
  choose M hM using fun a => smooth_model p o hb (copies v a) (hv a)
  exact ⟨s, ⟨M⟩, hs, fun a => (hM a).1⟩

include o in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The relative Čech diagram
exists for every smooth affine over a bounded oriented prism. The terms
are bounded prisms, even for non-Noetherian perfect targets. -/
theorem smooth_relativeCech (hb : P.IsBounded) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R] : Nonempty (RelativeCech p R) := by
  obtain ⟨s, D, hs, _⟩ := general_family p o hb R
  exact ⟨D.toCech hs⟩

private theorem regular_of_retraction {A B : CommAlgCat.{u} T} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 A) (n : ℕ) (hr : IsLeftRegular (n : B)) : IsLeftRegular (n : A) := by
  have hi : Function.Injective f.hom := Function.LeftInverse.injective (g := g.hom)
    (fun x => congrArg (fun z : A ⟶ A => z.hom x) h)
  intro x y he
  apply hi
  apply hr
  simpa only [map_mul, map_natCast] using congrArg f.hom he

include o in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Over a perfect prism every
term of every relative Čech presentation is p-torsion free. Compare its
universal family of coordinates with the completed smooth model. -/
theorem relative_prime_regular (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (D : RelativeCech p R) (a : SimplexCategory) : IsLeftRegular (p.val : D.rings.obj a) := by
  let v := fun i : Fin (a.len+1) × D.generators => i.2.val
  have hv : Algebra.adjoin (T ⧸ P.ideal) (Set.range v) = ⊤ := by
    have he : Set.range v = (D.generators : Set R) :=
      Set.ext fun z => ⟨by rintro ⟨i, rfl⟩; exact i.2.property, fun h => ⟨(0, ⟨z, h⟩), rfl⟩⟩
    rw [he, D.generates]
  obtain ⟨M, _, hr⟩ := smooth_model p o hb v hv
  obtain ⟨f, ⟨hf, hfx, hfm⟩⟩ := (D.universal a M.ring M.point M.x M.residue).exists
  obtain ⟨g, hg, hgx⟩ := (M.universal _ (D.point a) (D.lifts a) (D.residue a)).exists
  refine regular_of_retraction f g ?_ p.val (hr hp)
  have hh := Respects.comp (f := f) (X := D.point a) (Y := M.point) ⟨hf, hfm⟩ hg
  apply (D.universal a _ (D.point a) (D.lifts a) (D.residue a)).unique
  · exact ⟨hh.1, fun i => (congrArg g.hom (hfx i)).trans (hgx i), hh.2⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => h⟩

end Smooth

section SmoothFlat

variable (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] [IsNoetherianRing T] {P : Prism p.val T} (o : Prism.Orientation P)

include o in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every smooth algebra on
the residue of a bounded oriented Noetherian prism has a relative Čech
diagram with flat terms. The presentation uses all kernel equations and
uses local regular systems only to test flatness. -/
theorem smooth_family (hb : P.IsBounded) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R] :
    ∃ (s : Finset R) (D : Family p (fun i : s => i.val)),
      Algebra.adjoin (T ⧸ P.ideal) (s : Set R) = ⊤ ∧ ∀ a, Module.Flat T (D.atDeg a).ring := by
  obtain ⟨s, D, hs, hD⟩ := general_family p o hb R
  exact ⟨s, D, hs, fun a => hD a inferInstance⟩

end SmoothFlat
end Masullo.ADIV.Interpolation.CrystallinePullback
