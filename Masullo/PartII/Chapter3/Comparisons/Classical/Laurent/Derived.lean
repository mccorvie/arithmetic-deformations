module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent
public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Reduction
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Derived reduction of the Laurent diagram

ADIV v1, Equation (5.5.1), p. 32 (`eq:p-et`, lines 1816–1837).
Complete, Equation (II.3.8.4.4), p. 211 (`2:eq:p-etale-affine`, lines 17494–17513).

The comparison from inverting e to inverting its entire orbit becomes a
quasi-isomorphism on the very cones used in the definition of finite fixed
points. No regularity of p on the chart rings is required.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CochainComplex HomologicalComplex

universe u

section Cones

variable {X Y : CochainComplex AddCommGrpCat.{u} ℤ}

private def pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i) :
    (mappingCone f).X i :=
  (mappingCone.inl f).v j i (by omega) a + (mappingCone.inr f).f i b

private theorem pair_surj (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (v : (mappingCone f).X i) : ∃ (a : X.X j) (b : Y.X i), v = pair f h a b := by
  refine ⟨(mappingCone.fst f).val.v i j h v, (mappingCone.snd f).v i i (add_zero i) v, ?_⟩
  exact (congrArg (fun k : (mappingCone f).X i ⟶ (mappingCone f).X i => k v)
    (mappingCone.id_X f i j h)).symm

private theorem pair_zero (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (a : X.X j) (b : Y.X i)
    (he : pair f h a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · have e := congrArg ((mappingCone.fst f).val.v i j h) he
    rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, map_zero] at e
    exact (add_zero a).symm.trans e
  · have e := congrArg ((mappingCone.snd f).v i i (add_zero i)) he
    rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, map_zero] at e
    exact (zero_add b).symm.trans e

private theorem pair_d (f : X ⟶ Y) {i j k : ℤ} (h : i + 1 = j) (h' : j + 1 = k)
    (a : X.X j) (b : Y.X i) :
    (mappingCone f).d i j (pair f h a b) =
      pair f h' (-X.d j k a) (f.f j a + Y.d i j b) := by
  rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    mappingCone.inl_v_d f j i k _ (by omega), mappingCone.inr_f_d]
  rw [pair, map_neg, map_add]
  change (mappingCone.inr f).f j (f.f j a) - (mappingCone.inl f).v k j (by omega) (X.d j k a) +
    (mappingCone.inr f).f j (Y.d i j b) = _
  abel

private theorem pair_map (m : ℕ) (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : X.X i) :
    (mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)).f i
      (pair (m • 𝟙 X) h a b) = pair (m • 𝟙 Y) h (f.f j a) (f.f i b) := by
  rw [pair, map_add, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    mappingCone.map, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f]
  simp [pair]

private theorem pair_add (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a c : X.X j) (b d : Y.X i) :
    pair f h a b + pair f h c d = pair f h (a + c) (b + d) := by
  simp only [pair, map_add]
  abel

private theorem neg_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : Y.X i) : -pair f h a b = pair f h (-a) (-b) := by
  simp only [pair, map_neg]
  abel

private theorem scalar_apply (m : ℕ) (i : ℤ) (x : X.X i) :
    (m • 𝟙 X).f i x = m • x := by
  rw [nsmul_f_apply, id_f]
  rfl

private def exactMod (m : ℕ) {A B : AddCommGrpCat.{u}} (g : A ⟶ B) : Prop :=
  (∀ y : B, ∃ (b : A) (z : B), y = g b + m • z) ∧
  (∀ (b : A) (x : B), g b + m • x = 0 → ∃ s : A, m • s = -b ∧ g s = x) ∧
  (∀ b : A, m • b = 0 → g b = 0 → b = 0)

private theorem dd (X : CochainComplex AddCommGrpCat.{u} ℤ) (i j k : ℤ)
    (a : X.X i) : X.d j k (X.d i j a) = 0 := by
  rw [← AddCommGrpCat.comp_apply, d_comp_d]
  rfl

private theorem fd (f : X ⟶ Y) (i j : ℤ) (a : X.X i) :
    f.f j (X.d i j a) = Y.d i j (f.f i a) := by
  rw [← AddCommGrpCat.comp_apply, ← f.comm, AddCommGrpCat.comp_apply]

-- A cycle in the cone of the comparison is a boundary. The two
-- rightmost equations choose the primitive, the leftmost determines ds.
private theorem solve (m : ℕ) (f : X ⟶ Y) (hf : ∀ i, exactMod m (f.f i))
    {i j k : ℤ} (a : X.X k) (b : X.X j) (x : Y.X j) (y : Y.X i)
    (hb : m • a + X.d j k b = 0) (hx : f.f k a + -Y.d j k x = 0)
    (hy : f.f j b + (m • x + Y.d i j y) = 0) :
    ∃ (s : X.X j) (t : X.X i) (z : Y.X i), X.d j k s = a ∧
      -(m • s + X.d i j t) = b ∧ f.f j s + -Y.d i j z = x ∧ f.f i t + m • z = y := by
  obtain ⟨t, z, ht⟩ := (hf i).1 y
  have h : f.f j (b + X.d i j t) + m • (x + Y.d i j z) = 0 := by
    rw [ht, map_add, map_nsmul] at hy
    rw [map_add, fd, smul_add, add_add_add_comm, add_assoc]
    exact hy
  obtain ⟨s, hs, hs'⟩ := (hf j).2.1 _ _ h
  refine ⟨s, t, z, ?_, by rw [hs]; abel, by rw [hs']; abel, ht.symm⟩
  apply sub_eq_zero.mp
  apply (hf k).2.2
  · rw [smul_sub, ← map_nsmul, hs, map_neg, map_add, dd, add_zero,
      ← eq_neg_of_add_eq_zero_left hb, sub_self]
  · rw [map_sub, fd, hs', map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hx, neg_neg, sub_self]

private theorem scalar_comm (m : ℕ) (f : X ⟶ Y) :
    (m • 𝟙 X) ≫ f = f ≫ (m • 𝟙 Y) := by simp

private theorem quasiIso_mod (m : ℕ) (f : X ⟶ Y) (hf : ∀ i, exactMod m (f.f i)) :
    QuasiIso (mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)) := by
  let g := mappingCone.map (m • 𝟙 X) (m • 𝟙 Y) f f (by simp)
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  intro i
  rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp), ShortComplex.ab_exact_iff]
  intro v hv
  change (mappingCone g).d i (i+1) v = 0 at hv
  obtain ⟨ab, xy, rfl⟩ := pair_surj g (i := i) rfl v
  obtain ⟨a, b, rfl⟩ := pair_surj (m • 𝟙 X) (i := i+1) rfl ab
  obtain ⟨x, y, rfl⟩ := pair_surj (m • 𝟙 Y) (i := i) rfl xy
  rw [pair_d _ _ rfl] at hv
  obtain ⟨hab, hxy⟩ := pair_zero _ _ _ _ hv
  rw [neg_eq_zero, pair_d _ _ rfl, scalar_apply] at hab
  have hb := (pair_zero _ _ _ _ hab).2
  dsimp only [g] at hxy
  rw [pair_map, pair_d _ _ rfl, scalar_apply, pair_add] at hxy
  obtain ⟨hx, hy⟩ := pair_zero _ _ _ _ hxy
  obtain ⟨s, t, z, hs, ht, hz, he⟩ := solve m f hf a b x y hb hx hy
  have h : i - 1 + 1 = i := by omega
  refine ⟨pair g h (pair (m • 𝟙 X) rfl s t) (pair (m • 𝟙 Y) h z 0), ?_⟩
  change (mappingCone g).d (i-1) i _ = _
  rw [pair_d _ _ rfl, pair_d _ _ rfl, scalar_apply, neg_pair, neg_neg, hs, ht]
  dsimp only [g]
  rw [pair_map, pair_d _ _ rfl, scalar_apply, map_zero, add_zero, pair_add, hz, he]

private theorem exactMod_conjugate {A B A' B' : AddCommGrpCat.{u}} (m : ℕ)
    (e : A' ≅ A) (e' : B' ≅ B) (g : A ⟶ B) (h : exactMod m g) :
    exactMod m (e.hom ≫ g ≫ e'.inv) := by
  refine ⟨fun y => ?_, fun b x hx => ?_, fun b hb h0 => ?_⟩
  · obtain ⟨b, z, hz⟩ := h.1 (e'.hom y)
    refine ⟨e.inv b, e'.inv z, ?_⟩
    simpa [map_nsmul] using congrArg e'.inv hz
  · have eq : g (e.hom b) + m • e'.hom x = 0 := by
      simpa [map_nsmul] using congrArg e'.hom hx
    obtain ⟨s, hs, hs'⟩ := h.2.1 _ _ eq
    refine ⟨e.inv s, ?_, ?_⟩
    · simpa [map_nsmul] using congrArg e.inv hs
    · simpa using congrArg e'.inv hs'
  · have eq := h.2.2 (e.hom b) (by rw [← map_nsmul, hb, map_zero])
      (by simpa using congrArg e'.hom h0)
    simpa using congrArg e.inv eq

private theorem quasiIso_mod_extend {K L : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ)
    (f : K ⟶ L) (hf : ∀ i, exactMod m (f.f i)) :
    let g := extendMap f ComplexShape.embeddingUpNat
    QuasiIso (mappingCone.map (m • 𝟙 _) (m • 𝟙 _) g g (by simp)) := by
  let e := ComplexShape.embeddingUpNat
  apply quasiIso_mod
  intro i
  by_cases h : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := h
    rw [extendMap_f _ _ hn]
    exact exactMod_conjugate m _ _ _ (hf n)
  · have := AddCommGrpCat.subsingleton_of_isZero
      (K.isZero_extend_X e i (fun n hn => h ⟨n, hn⟩))
    have := AddCommGrpCat.subsingleton_of_isZero
      (L.isZero_extend_X e i (fun n hn => h ⟨n, hn⟩))
    exact ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩

end Cones

section Diagram

open scoped Simplicial

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local notation:max "C" a:arg => L.charts.obj a
local notation:max "d" a:arg => algebraMap B' (C a) T.e
local notation:max "U" a:arg => Localization.Away (d a)
local notation:max "ι" a:arg => algebraMap (C a) (U a)

variable {a b : SimplexCategory}

/-- The substitution on charts with only e inverted. -/
def awayMap (θ : a ⟶ b) : U a →+* U b :=
  IsLocalization.Away.lift (d a)
    (g := (ι b).comp (L.charts.map θ).hom.toRingHom) (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- The substitution lifts the original chart map. -/
theorem awayMap_apply (θ : a ⟶ b) (x : C a) :
    L.awayMap θ (ι a x) = ι b ((L.charts.map θ).hom x) := by
  rw [awayMap, IsLocalization.Away.lift_eq]
  rfl

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The diagram in which just the
equation of the Cartier ideal has been inverted. -/
@[expose] def away : CosimplicialObject CommRingCat.{u} where
  obj a := CommRingCat.of (U a)
  map θ := CommRingCat.ofHom (L.awayMap θ)
  map_id a := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := U a) (Submonoid.powers (d a)) (RingHom.ext fun x => ?_)
    change L.awayMap (𝟙 a) (ι a x) = ι a x
    rw [awayMap_apply, L.charts.map_id]
    rfl
  map_comp {a b c} θ τ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := U a) (Submonoid.powers (d a)) (RingHom.ext fun x => ?_)
    change L.awayMap (θ ≫ τ) (ι a x) = L.awayMap τ (L.awayMap θ (ι a x))
    rw [awayMap_apply, awayMap_apply, awayMap_apply, L.charts.map_comp]
    rfl

/-- The natural comparison of the two integral localizations. -/
@[expose] def comparison : L.away ⟶ L.laurent where
  app a := CommRingCat.ofHom (L.awayToLaurent a)
  naturality a b θ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := U a) (Submonoid.powers (d a)) (RingHom.ext fun x => ?_)
    change L.awayToLaurent b (L.awayMap θ (ι a x)) =
      (L.laurent.map θ).hom (L.awayToLaurent a (ι a x))
    rw [awayMap_apply, awayToLaurent_apply, awayToLaurent_apply, L.loc_natural]

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. On the actual alternating coface
complexes, the natural comparison becomes a quasi-isomorphism upon
derived reduction modulo pʳ. Its target is the inner cone in
`finiteFixedPoints` for the Laurent Frobenius. -/
theorem comparison_quasiIso_modPow (r : ℕ) :
    let forgetR := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
    let g := extendMap (total.map (Functor.whiskerRight L.comparison forgetR))
      ComplexShape.embeddingUpNat
    let m := p.val ^ r
    QuasiIso (mappingCone.map (m • 𝟙 _) (m • 𝟙 _) g g (by exact scalar_comm m g)) := by
  apply quasiIso_mod_extend
  intro n
  exact L.awayToLaurent_exact ⦋n⦌ r

section Fibres

open CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard

private theorem transport_fibre {X Y : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : X ⟶ Y) (hg : QuasiIso g) (φ : Y ⟶ Y) :
    ∃! ψ : Q.obj X ⟶ Q.obj X, ψ ≫ Q.map g = Q.map g ≫ Q.map φ ∧
      ∃ (i : Q.obj (mappingCocone (𝟙 Y - φ)) ⟶ Q.obj X)
        (j : Q.obj X ⟶ (Q.obj (mappingCocone (𝟙 Y - φ)))⟦(1 : ℤ)⟧),
        Triangle.mk i (𝟙 _ - ψ) j ∈ distTriang _ := by
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mpr hg
  let e := asIso (Q.map g)
  let ψ := e.hom ≫ Q.map φ ≫ e.inv
  let t := Q.mapTriangle.obj (mappingCocone.triangle (𝟙 Y - φ))
  have hψ : ψ ≫ e.hom = e.hom ≫ Q.map φ := by
    dsimp only [ψ]
    rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  refine ⟨ψ, ⟨hψ, t.mor₁ ≫ e.inv, e.hom ≫ t.mor₃, ?_⟩, ?_⟩
  · refine isomorphic_distinguished t (mappingCocone_triangle_distinguished _) _
      (Triangle.isoMk _ _ (Iso.refl _) e e ?_ ?_ ?_)
    · change (t.mor₁ ≫ e.inv) ≫ e.hom = 𝟙 _ ≫ t.mor₁
      erw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]
    · change (𝟙 _ - ψ) ≫ e.hom = e.hom ≫ Q.map (𝟙 Y - φ)
      rw [Preadditive.sub_comp, Category.id_comp, hψ, Functor.map_sub, CategoryTheory.Functor.map_id,
        Preadditive.comp_sub, Category.comp_id]
    · change (e.hom ≫ t.mor₃) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.hom ≫ t.mor₃
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
  · intro ψ' h
    exact (cancel_mono e.hom).mp (h.1.trans hψ.symm)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. On the derived reduction of the
diagram inverting just e, there is a unique Frobenius intertwining the
comparison with the Laurent Frobenius. The actual fixed-point complex
of the affine formula is a fibre of one minus this endomorphism. -/
theorem fixedPoints_isFibre (r : ℕ) :
    let forgetR := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
    let X := (total.obj (L.away ⋙ forgetR)).extend ComplexShape.embeddingUpNat
    let Y := (total.obj (L.laurent ⋙ forgetR)).extend ComplexShape.embeddingUpNat
    let g := extendMap (total.map (Functor.whiskerRight L.comparison forgetR)) ComplexShape.embeddingUpNat
    let φ := extendMap (total.map (Functor.whiskerRight L.frob forgetR)) ComplexShape.embeddingUpNat
    let s := (p.val ^ r) • 𝟙 X
    let t := (p.val ^ r) • 𝟙 Y
    let c := Q.map (mappingCone.map s t g g (by exact scalar_comm _ g))
    let F := Q.map (mappingCone.map t t φ φ (by exact scalar_comm _ φ))
    let Aₑ := Q.obj (mappingCone s)
    let Z := Q.obj (L.fixedPoints r)
    ∃! ψ : Aₑ ⟶ Aₑ, ψ ≫ c = c ≫ F ∧ ∃ (i : Z ⟶ Aₑ) (j : Aₑ ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 _ - ψ) j ∈ distTriang _ := by
  intro forgetR total X Y g φ s t c F Aₑ Z
  exact transport_fibre (mappingCone.map s t g g (by exact scalar_comm _ g))
    (L.comparison_quasiIso_modPow r) (mappingCone.map t t φ φ (by exact scalar_comm _ φ))

end Fibres

end Diagram

end Masullo.ADIV.PrimeComparison.LaurentChart
