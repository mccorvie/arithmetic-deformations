module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Comparison
public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Testing the two scalar cones on cochains

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

We can reduce the cone of the comparison modulo the regular equation e
by an ordinary quotient. For the next scalar we use the full two-term
complex, including its kernel. The argument works for unbounded complexes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex HomologicalComplex
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard

universe u
variable {S : Type u} [CommRing S]

/-- Exactness in all three positions of the square of multiplication by r
on the source and target of g, viewed as a three-term total complex. -/
@[expose] def ExactMod (r : S) {M N : ModuleCat.{u} S} (g : M ⟶ N) : Prop :=
  (∀ y : N, ∃ (b : M) (z : N), y = g b + r • z) ∧
  (∀ (b : M) (x : N), g b + r • x = 0 → ∃ s : M, r • s = -b ∧ g s = x) ∧
  (∀ b : M, r • b = 0 → g b = 0 → b = 0)

section Cone

variable {X Y : CochainComplex (ModuleCat.{u} S) ℤ}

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
    rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, map_zero] at e
    exact (add_zero a).symm.trans e
  · have e := congrArg ((mappingCone.snd f).v i i (add_zero i)) he
    rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, map_zero] at e
    exact (zero_add b).symm.trans e

private theorem pair_d (f : X ⟶ Y) {i j k : ℤ} (h : i + 1 = j) (h' : j + 1 = k)
    (a : X.X j) (b : Y.X i) :
    (mappingCone f).d i j (pair f h a b) =
      pair f h' (-X.d j k a) (f.f j a + Y.d i j b) := by
  rw [pair, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    mappingCone.inl_v_d f j i k _ (by omega), mappingCone.inr_f_d]
  rw [pair, map_neg, map_add]
  change (mappingCone.inr f).f j (f.f j a) - (mappingCone.inl f).v k j (by omega) (X.d j k a) +
    (mappingCone.inr f).f j (Y.d i j b) = _
  abel

private theorem pair_add (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a c : X.X j) (b d : Y.X i) :
    pair f h a b + pair f h c d = pair f h (a + c) (b + d) := by
  simp only [pair, map_add]
  abel

private theorem neg_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j)
    (a : X.X j) (b : Y.X i) : -pair f h a b = pair f h (-a) (-b) := by
  simp only [pair, map_neg]
  abel

private theorem scalar_pair (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) (r : S)
    (a : X.X j) (b : Y.X i) :
    (r • 𝟙 (mappingCone f)).f i (pair f h a b) = pair f h (r • a) (r • b) := by
  change r • pair f h a b = _
  rw [pair, pair, smul_add, map_smul, map_smul]

private theorem dd (X : CochainComplex (ModuleCat.{u} S) ℤ) (i j k : ℤ)
    (a : X.X i) : X.d j k (X.d i j a) = 0 := by
  rw [← ModuleCat.comp_apply, d_comp_d]
  rfl

private theorem fd (f : X ⟶ Y) (i j : ℤ) (a : X.X i) :
    f.f j (X.d i j a) = Y.d i j (f.f i a) := by
  rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]

private theorem primitive (r : S) (f : X ⟶ Y) (hf : ∀ i, ExactMod r (f.f i))
    {i j k : ℤ} (a : X.X k) (b : Y.X j) (x : X.X j) (y : Y.X i)
    (hb : f.f k a + Y.d j k b = 0) (hx : r • a + -X.d j k x = 0)
    (hy : r • b + (f.f j x + Y.d i j y) = 0) :
    ∃ (s : X.X j) (t : Y.X i) (z : X.X i), X.d j k s = a ∧
      -(f.f j s + Y.d i j t) = b ∧ r • s + -X.d i j z = x ∧ r • t + f.f i z = y := by
  obtain ⟨z, t, ht⟩ := (hf i).1 y
  have h : f.f j (x + X.d i j z) + r • (b + Y.d i j t) = 0 := by
    rw [ht, map_add, map_smul] at hy
    rw [map_add, fd, smul_add]
    exact (show _ = r • b + (f.f j x + (Y.d i j (f.f i z) + r • Y.d i j t)) by abel).trans hy
  obtain ⟨s, hs, hs'⟩ := (hf j).2.1 _ _ h
  refine ⟨-s, t, z, ?_, by rw [map_neg, hs']; abel, by rw [smul_neg, hs]; abel,
    (add_comm _ _).trans ht.symm⟩
  apply sub_eq_zero.mp
  apply (hf k).2.2
  · rw [smul_sub, ← map_smul, smul_neg, hs, neg_neg, map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hx, neg_neg, sub_self]
  · rw [map_sub, fd, map_neg, hs', map_neg, map_add, dd, add_zero,
      eq_neg_of_add_eq_zero_left hb, sub_self]

/-- Invert r on the cone by solving for a primitive in its second cone. -/
private theorem quasiIso_scalar_cone (r : S) (f : X ⟶ Y) (hf : ∀ i, ExactMod r (f.f i)) :
    QuasiIso (r • 𝟙 (mappingCone f)) := by
  let g := r • 𝟙 (mappingCone f)
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  intro i
  rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro v hv
  change (mappingCone g).d i (i+1) v = 0 at hv
  obtain ⟨ab, xy, rfl⟩ := pair_surj g (i := i) rfl v
  obtain ⟨a, b, rfl⟩ := pair_surj f (i := i+1) rfl ab
  obtain ⟨x, y, rfl⟩ := pair_surj f (i := i) rfl xy
  rw [pair_d _ _ rfl] at hv
  obtain ⟨hab, hxy⟩ := pair_zero _ _ _ _ hv
  rw [neg_eq_zero, pair_d _ _ rfl] at hab
  have hb := (pair_zero _ _ _ _ hab).2
  dsimp only [g] at hxy
  rw [scalar_pair, pair_d _ _ rfl, pair_add] at hxy
  obtain ⟨hx, hy⟩ := pair_zero _ _ _ _ hxy
  obtain ⟨s, t, z, hs, ht, hz, he⟩ := primitive r f hf a b x y hb hx hy
  have h : i - 1 + 1 = i := by omega
  refine ⟨pair g h (pair f rfl s t) (pair f h z 0), ?_⟩
  change (mappingCone g).d (i-1) i _ = _
  rw [pair_d _ _ rfl, pair_d _ _ rfl, neg_pair, neg_neg, hs, ht]
  dsimp only [g]
  rw [scalar_pair, pair_d _ _ rfl, pair_add, map_zero, add_zero, hz, he]

end Cone

section Reduction

open DerivedCategory

variable (e r : S)
local notation "F" => Functor.mapHomologicalComplex (scalarReduction e) (ComplexShape.up ℤ)

private def project (K : CochainComplex (ModuleCat.{u} S) ℤ) : K ⟶ (F).obj K where
  f i := ModuleCat.ofHom (e • (⊤ : Submodule S (K.X i))).mkQ
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem project_shortExact (K : CochainComplex (ModuleCat.{u} S) ℤ)
    (h : ∀ i, IsSMulRegular (K.X i) e) :
    ∃ w : (e • 𝟙 K) ≫ project e K = 0,
      (ShortComplex.mk (e • 𝟙 K) (project e K) w).ShortExact := by
  have hex (i : ℤ) : Function.Exact (fun x : K.X i => e • x) ((project e K).f i) := by
    intro x
    change (Submodule.Quotient.mk x : QuotSMulTop e (K.X i)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  have w : (e • 𝟙 K) ≫ project e K = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((hex i) _).mpr ⟨x, rfl⟩)
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  exact ModuleCat.shortComplex_shortExact _ (hex i) (h i)
    (e • (⊤ : Submodule S (K.X i))).mkQ_surjective

private theorem cone_regular {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) e) (hY : ∀ i, IsSMulRegular (Y.X i) e) (i : ℤ) :
    IsSMulRegular ((mappingCone f).X i) e := by
  let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  apply (a.toLinearEquiv.isSMulRegular_congr e).mpr
  exact fun _ _ h => Prod.ext (hX _ (congrArg Prod.fst h)) (hY _ (congrArg Prod.snd h))

/-- The two scalar tests can be checked degreewise when the first
scalar is injective on both terms. The second may have torsion. -/
theorem koszul_of_exactMod {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y)
    (hX : ∀ i, IsSMulRegular (X.X i) e) (hY : ∀ i, IsSMulRegular (Y.X i) e)
    (hf : ∀ i, ExactMod r ((scalarReduction e).map (f.f i))) :
    KoszulAcyclic e r (Q.map f) := by
  let K := mappingCone f
  obtain ⟨w, h⟩ := project_shortExact e K (cone_regular e f hX hY)
  let a := mappingCone.mapHomologicalComplexIso f (scalarReduction e)
  have hq : QuasiIso (r • 𝟙 ((F).obj K)) := by
    apply (quasiIso_iff_of_arrow_mk_iso _ (r • 𝟙 (mappingCone ((F).map f))) (Arrow.isoMk a a ?_)).mpr
    · exact quasiIso_scalar_cone r _ hf
    · change a.hom ≫ (r • 𝟙 _) = (r • 𝟙 _) ≫ a.hom
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let t := Q.mapTriangle.obj (mappingCone.triangle f)
  refine ⟨Q.obj K, t.mor₂, t.mor₃, mappingCone_triangle_distinguished f,
    Q.obj ((F).obj K), Q.map (project e K), triangleOfSESδ h, ?_, ?_⟩
  · rw [← Q.map_id K, ← Functor.map_smul]
    exact triangleOfSES_distinguished h
  · rw [← Q.map_id, ← Functor.map_smul]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr hq

end Reduction

section Transport

/-- Changing the source of the comparison by an isomorphism leaves
both cones of the test unchanged up to isomorphism. -/
theorem KoszulAcyclic.precomp_iso {e r : S} {X Y Z : DerivedCategory (ModuleCat.{u} S)}
    {f : Y ⟶ Z} (hf : KoszulAcyclic e r f) (u : X ⟶ Y) [IsIso u] :
    KoszulAcyclic e r (u ≫ f) := by
  obtain ⟨C, i, j, h, t⟩ := hf
  refine ⟨C, i, j ≫ (inv u)⟦(1 : ℤ)⟧', ?_, t⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (asIso u) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_)
  · simp
  · simp
  · simp

variable {M N M' N' : ModuleCat.{u} S} {r : S}

/-- Transport the three-term exactness condition across module isomorphisms. -/
theorem ExactMod.conjugate {g : M ⟶ N} (h : ExactMod r g) (a : M' ≅ M) (b : N' ≅ N) :
    ExactMod r (a.hom ≫ g ≫ b.inv) := by
  refine ⟨fun y => ?_, fun x y hy => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨x, z, hz⟩ := h.1 (b.hom y)
    refine ⟨a.inv x, b.inv z, ?_⟩
    simpa [map_smul] using congrArg b.inv hz
  · have eq : g (a.hom x) + r • b.hom y = 0 := by
      simpa [map_smul] using congrArg b.hom hy
    obtain ⟨s, hs, hs'⟩ := h.2.1 _ _ eq
    refine ⟨a.inv s, ?_, ?_⟩
    · simpa [map_smul] using congrArg a.inv hs
    · simpa using congrArg b.inv hs'
  · have eq := h.2.2 (a.hom x) (by rw [← map_smul, hx, map_zero])
      (by simpa using congrArg b.hom h0)
    simpa using congrArg a.inv eq

local notation "ι" => ComplexShape.embeddingUpNat

private theorem extend_regular (e : S) (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (h : ∀ i, IsSMulRegular (K.X i) e) (j : ℤ) : IsSMulRegular ((K.extend ι).X j) e := by
  by_cases hj : ∃ i, (ι).f i = j
  · obtain ⟨i, hi⟩ := hj
    exact ((K.extendXIso ι hi).toLinearEquiv.isSMulRegular_congr e).mpr (h i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι j (fun n hn => hj ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Pass the test on the nonnegative terms to the derived category,
retaining the kernel at the leftmost term. -/
theorem koszul_of_exactMod_extend (e r : S) {X Y : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : X ⟶ Y) (hX : ∀ i, IsSMulRegular (X.X i) e) (hY : ∀ i, IsSMulRegular (Y.X i) e)
    (hf : ∀ i, ExactMod r ((scalarReduction e).map (f.f i))) :
    KoszulAcyclic e r (DerivedCategory.Q.map (extendMap f ι)) := by
  apply koszul_of_exactMod e r _ (extend_regular e X hX) (extend_regular e Y hY)
  intro j
  let F := scalarReduction e
  by_cases hj : ∃ i, (ι).f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [extendMap_f _ _ hi, Functor.map_comp, Functor.map_comp]
    exact (hf i).conjugate (F.mapIso (X.extendXIso ι hi)) (F.mapIso (Y.extendXIso ι hi))
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (F.map_isZero (X.isZero_extend_X ι j (fun n hn => hj ⟨n, hn⟩)))
    have := ModuleCat.isZero_iff_subsingleton.mp
      (F.map_isZero (Y.isZero_extend_X ι j (fun n hn => hj ⟨n, hn⟩)))
    exact ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩

end Transport

end Masullo.ADIV.PrimeComparison.LaurentChart
