module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Mathlib.RingTheory.Localization.Saturation

/-!
# The Laurent Čech diagram

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, Theorem II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`, lines 17453–17523).

Only degreewise pushouts are needed to construct the diagram. The universal
arrows are δ-maps, hence commute with Frobenius. Localizing at the entire
forward orbit of the generator lets Frobenius act before derived reduction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti
open scoped Simplicial

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
local instance laurentFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (T : PerfectTarget p N B') (D : MarkedDiagram N V p)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The bounded-prism pushout in one degree,
before any choice of substitutions or localization. -/
structure LaurentPushout (a : SimplexCategory) where
  obj : CommAlgCat.{u} B'
  stage : T.Stage obj
  fromChart : D.algebras.obj a →+* obj
  base (b : CompletedBase G p) :
    fromChart (algebraMap _ _ b) = algebraMap B' _ (algebraMap _ B' b)
  delta (x : D.algebras.obj a) :
    fromChart ((D.point a).delta.delta x) = stage.delta.delta (fromChart x)
  universal (Q : CommAlgCat.{u} B') (W : T.Stage Q) (g : D.algebras.obj a →+* Q)
      (hb : ∀ b : CompletedBase G p, g (algebraMap _ _ b) = algebraMap B' Q (algebraMap _ B' b))
      (hd : ∀ x, g ((D.point a).delta.delta x) = W.delta.delta (g x)) :
    ∃! k : obj ⟶ Q, k.hom.toRingHom.comp fromChart = g ∧
      ∀ x, k.hom (stage.delta.delta x) = W.delta.delta (k.hom x)

/-- The unlocalized pushout underlying a Laurent chart in one degree. -/
@[expose] def LaurentChart.pushout {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D) (a : SimplexCategory) : LaurentPushout T D a :=
  ⟨L.charts.obj a, L.stage a, L.fromChart a, L.base a, L.delta a, L.universal a⟩

namespace LaurentPushout

variable {T D} (P : (a : SimplexCategory) → LaurentPushout T D a)

section Substitutions

variable {a b : SimplexCategory}

private theorem unique_map (θ : a ⟶ b) :
    ∃! k : (P a).obj ⟶ (P b).obj,
      k.hom.toRingHom.comp (P a).fromChart =
        (P b).fromChart.comp (D.algebras.map θ).hom.toRingHom ∧
      ∀ x, k.hom ((P a).stage.delta.delta x) = (P b).stage.delta.delta (k.hom x) := by
  apply (P a).universal _ (P b).stage
  · intro t
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, (P b).base]
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, (D.compatible θ).1, (P b).delta]

/-- The substitution of pushouts induced by a simplex map. -/
def map (θ : a ⟶ b) : (P a).obj ⟶ (P b).obj :=
  (unique_map P θ).exists.choose

/-- The induced substitution agrees with the original substitution on chart elements. -/
theorem map_apply (θ : a ⟶ b) (x : D.algebras.obj a) :
    (map P θ).hom ((P a).fromChart x) = (P b).fromChart ((D.algebras.map θ).hom x) :=
  RingHom.congr_fun (unique_map P θ).exists.choose_spec.1 x

private theorem map_delta (θ : a ⟶ b) (x : (P a).obj) :
    (map P θ).hom ((P a).stage.delta.delta x) =
      (P b).stage.delta.delta ((map P θ).hom x) :=
  (unique_map P θ).exists.choose_spec.2 x

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The cosimplicial algebra of pushouts,
with substitution maps induced by the marked diagram. -/
@[expose] def charts : CosimplicialObject (CommAlgCat.{u} B') where
  obj a := (P a).obj
  map θ := map P θ
  map_id a := by
    apply (unique_map P (𝟙 a)).unique (unique_map P (𝟙 a)).exists.choose_spec
    rw [D.algebras.map_id]
    exact ⟨rfl, fun _ => rfl⟩
  map_comp {a b c} θ τ := by
    apply (unique_map P (θ ≫ τ)).unique (unique_map P (θ ≫ τ)).exists.choose_spec
    refine ⟨RingHom.ext fun x => ?_, fun x => ?_⟩
    · rw [D.algebras.map_comp]
      exact (congrArg (map P τ).hom (map_apply P θ x)).trans (map_apply P τ _)
    · exact (congrArg (map P τ).hom (map_delta P θ x)).trans (map_delta P τ _)

/-- The canonical substitutions agree with any given substitutions of
bounded prisms. Uniqueness is only applied to maps preserving δ. -/
theorem charts_map_eq (θ : a ⟶ b) (k : (P a).obj ⟶ (P b).obj)
    (hs : ∀ x, k.hom ((P a).fromChart x) = (P b).fromChart ((D.algebras.map θ).hom x))
    (hd : ∀ x, k.hom ((P a).stage.delta.delta x) = (P b).stage.delta.delta (k.hom x)) :
    (charts P).map θ = k :=
  (unique_map P θ).unique (unique_map P θ).exists.choose_spec ⟨RingHom.ext hs, hd⟩

end Substitutions

section Localization

local notation:max "φ" => @DeltaRing.frobenius p.val B' _ _ T.delta
local notation:max "F" a:arg => @DeltaRing.frobenius p.val (obj (P a)) _ _ (PerfectTarget.Stage.delta (stage (P a)))
local notation:max "M" a:arg => Submonoid.closure (Set.range (fun n : ℕ =>
  algebraMap B' (obj (P a)) (φ^[n] T.e)))
local notation:max "L" a:arg => Localization (M a)
local notation:max "ι" a:arg => algebraMap (obj (P a)) (L a)

variable {a b : SimplexCategory}

private theorem map_denominators (θ : a ⟶ b) :
    M a ≤ (M b).comap (map P θ).hom.toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  exact Submonoid.subset_closure ⟨n, ((map P θ).hom.commutes _).symm⟩

private theorem frob_denominators (a : SimplexCategory) :
    M a ≤ (M a).comap (F a) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  refine Submonoid.subset_closure ⟨n+1, ?_⟩
  simp only [Function.iterate_succ_apply']
  let := T.delta
  let := (P a).stage.delta
  exact DeltaRing.map_frobenius (algebraMap B' (P a).obj)
    (fun t => ((P a).stage.over t).symm) _

private def locMap (θ : a ⟶ b) : L a →+* L b :=
  IsLocalization.map (L b) (map P θ).hom.toRingHom (map_denominators P θ)

private theorem locMap_apply (θ : a ⟶ b) (x : (P a).obj) :
    locMap P θ (ι a x) = ι b ((map P θ).hom x) :=
  IsLocalization.map_eq _ _

private def localized : CosimplicialObject CommRingCat.{u} where
  obj a := CommRingCat.of (L a)
  map θ := CommRingCat.ofHom (locMap P θ)
  map_id a := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    have hi : map P (𝟙 a) = 𝟙 (P a).obj := (charts P).map_id a
    exact (locMap_apply P (𝟙 a) x).trans (by rw [hi]; rfl)
  map_comp {a b c} θ τ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    have hc : map P (θ ≫ τ) = map P θ ≫ map P τ := (charts P).map_comp θ τ
    change locMap P (θ ≫ τ) (ι a x) = locMap P τ (locMap P θ (ι a x))
    rw [locMap_apply, locMap_apply, locMap_apply, hc]
    rfl

private def locFrob (a : SimplexCategory) : L a →+* L a :=
  IsLocalization.map (L a) (F a) (frob_denominators P a)

private theorem locFrob_apply (a : SimplexCategory) (x : (P a).obj) :
    locFrob P a (ι a x) = ι a (F a x) :=
  IsLocalization.map_eq _ _

private def locFrobenius : localized P ⟶ localized P where
  app a := CommRingCat.ofHom (locFrob P a)
  naturality a b θ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    change locFrob P b (locMap P θ (ι a x)) = locMap P θ (locFrob P a (ι a x))
    rw [locMap_apply, locFrob_apply, locFrob_apply, locMap_apply]
    let := (P a).stage.delta
    let := (P b).stage.delta
    exact congrArg (ι b) (DeltaRing.map_frobenius (map P θ).hom (map_delta P θ) x).symm

private theorem localizes_orbit {S : Type u} [CommRing S] (s : Submonoid S) :
    letI := (algebraMap S (Localization s)).toAlgebra
    IsLocalization s (Localization s) := by
  rw [toAlgebra_algebraMap]
  infer_instance

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The full Laurent chart constructed by
localizing the degreewise pushouts at all forward iterates of e. -/
def laurentChart : LaurentChart T D where
  charts := charts P
  stage a := (P a).stage
  fromChart a := (P a).fromChart
  base a := (P a).base
  delta a := (P a).delta
  substitutes θ := map_apply P θ
  universal a := (P a).universal
  laurent := localized P
  loc a := ι a
  localizes a := localizes_orbit (M a)
  loc_natural θ := locMap_apply P θ
  frob := locFrobenius P
  frob_loc := locFrob_apply P

/-- The unlocalized diagram is preserved by the construction. -/
theorem laurentChart_charts : (laurentChart P).charts = charts P := by rfl

/-- Localization retains the specified stage, structure map and universal property. -/
theorem laurentChart_pushout (a : SimplexCategory) : (laurentChart P).pushout a = P a := by rfl

end Localization

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Reduction of the affine existence
assertion to prismatic base change for the unlocalized pushouts. -/
theorem laurentChart_exists_of_baseChange
    (h : let m := Ideal.span {(p.val : B'), T.e}
      Nonempty (affineComplex (charts P) ≅
        (completionFunctor m (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras)))) :
    let m := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor m (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) :=
  ⟨laurentChart P, h⟩

end LaurentPushout

section Generator

variable {T D} {x : B'}

private theorem orbit_saturation_le {S C : Type*} [CommRing S] [CommRing C]
    (φ : S →+* S) (f : S →+* C) {x y : S} (h : x ∣ y) :
    (Submonoid.closure (Set.range (fun n : ℕ => f (φ^[n] x)))).saturation ≤
    (Submonoid.closure (Set.range (fun n : ℕ => f (φ^[n] y)))).saturation := by
  apply Submonoid.saturation_le_of_le
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  refine Submonoid.mem_saturation_iff_exists_dvd.mpr
    ⟨_, Submonoid.subset_closure ⟨n, rfl⟩, map_dvd f ?_⟩
  obtain ⟨z, rfl⟩ := h
  exact ⟨φ^[n] z, iterate_map_mul φ n x z⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The same perfect prism with a different
generator of the Cartier ideal. -/
@[expose] def PerfectTarget.replaceGenerator (T : PerfectTarget p N B') (x : B')
    (h : Ideal.span {T.e} = Ideal.span {x}) : PerfectTarget p N B' :=
  { T with e := x, generated := T.generated.trans h }

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A change of generator leaves the
integral localization and its Frobenius unchanged. The two monoids
of denominators have the same saturation. -/
@[expose] def LaurentChart.replaceGenerator (L : LaurentChart T D) (x : B')
    (h : Ideal.span {T.e} = Ideal.span {x}) : LaurentChart (T.replaceGenerator x h) D where
  charts := L.charts
  stage a := ⟨(L.stage a).delta, (L.stage a).prism, (L.stage a).bounded,
    (L.stage a).ideal_eq.trans (by
      simpa only [PerfectTarget.replaceGenerator, Ideal.map_span, Set.image_singleton] using
        congrArg (Ideal.map (algebraMap B' (L.charts.obj a))) h), (L.stage a).over⟩
  fromChart := L.fromChart
  base := L.base
  delta := L.delta
  substitutes := L.substitutes
  universal a Q W := L.universal a Q
    ⟨W.delta, W.prism, W.bounded,
      W.ideal_eq.trans (by
        simpa only [PerfectTarget.replaceGenerator, Ideal.map_span, Set.image_singleton] using
          congrArg (Ideal.map (algebraMap B' Q)) h.symm), W.over⟩
  laurent := L.laurent
  loc := L.loc
  localizes a := by
    let φ := @DeltaRing.frobenius p.val B' _ _ T.delta
    let f := algebraMap B' (L.charts.obj a)
    let M := Submonoid.closure (Set.range (fun n : ℕ => f (φ^[n] T.e)))
    let := (L.loc a).toAlgebra
    have : IsLocalization M (L.laurent.obj a) := L.localizes a
    have hx : T.e ∣ x := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.mem_span_singleton_self x)
    have he : x ∣ T.e := Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_span_singleton_self T.e)
    exact IsLocalization.of_saturation_eq M _ (le_antisymm
      (orbit_saturation_le φ f hx) (orbit_saturation_le φ f he))
  loc_natural := L.loc_natural
  frob := L.frob
  frob_loc := L.frob_loc

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The fixed-point complex appearing in
the affine formula, with derived reduction modulo the given prime power. -/
@[expose] def LaurentChart.fixedPoints (L : LaurentChart T D) (r : ℕ) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  let K := (total.obj (L.laurent ⋙ U)).extend ComplexShape.embeddingUpNat
  let φ := HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U))
    ComplexShape.embeddingUpNat
  finiteFixedPoints K φ (p.val ^ r)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. With the same Laurent rings and Frobenius
the entire fixed-point complex is independent of the chosen generator. -/
theorem LaurentChart.fixedPoints_replaceGenerator (L : LaurentChart T D)
    (h : Ideal.span {T.e} = Ideal.span {x}) (r : ℕ) :
    (L.replaceGenerator x h).fixedPoints r = L.fixedPoints r := rfl

end Generator

end Masullo.ADIV.PrimeComparison
