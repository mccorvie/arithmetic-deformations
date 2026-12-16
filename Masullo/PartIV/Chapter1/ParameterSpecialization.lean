module

public import Masullo.PartIV.Chapter1.ParameterIteration
import Masullo.PartIV.Chapter1.ParameterSpecialization_Imports

/-! Complete, Part IV, Chapter 1, Section IV.1.3.2 (pp. 384–385):
"Specializing to the order in the parameter — Division at one finite place".

This module and its public imports formalize:
1. Uniform analytic Tate tests (uniform affinoids and complete valued fields alike) over the
   local field `K = H_w` at a finite place `w` of `H` above a prime `p`, mapping to the
   punctured division tower `X` (`LocalTestOverX M w`), together with convergent evaluation of
   the formal logarithm `ℓ = idealLog c` on the open unit disc (`evalIdealLog`) and the locus
   `InvertibleLogTest M w` where `ℓ(h)` is invertible.
2. The uniform asymptotic estimates (eq. (IV.1.3.2.1) / `iv:log`, p. 384) along the iteration
   `x_j = [p]^j x`:
   `h(x_j) = p^j ℓ(h(x)) (1 + o(1))` and `h_n(x_j) = p^j ℓ(h(x)) n⁻¹ (1 + o(1))`,
   establishing that `(W, [p]^j x)_{j ≥ 0}` forms an admissible fixed-place family
   `pIterationFamily` whose test ring `R` receives `H` continuously and admits compatible
   `FamilyHom` maps for the shift `j ↦ j + 1` (inducing `h ↦ [p]_G(h)` on `R / I = H((h))`)
   and for general scalar actions `[a]`, `a ∈ D = Fˣ`.
3. Extension of the horizontal identification `e_T : Y_T ≃ T ×_H P_H` to a canonical
   `W`-algebra isomorphism `invertibleLogIso : W ⊗_H P_H ≃ₐ[W] Y(W)` on every test `W`
   (uniform affinoid or complete valued field) over `K` on which `ℓ(h)` is invertible
   (pp. 384–385), together with its `[p]^j`-pullback characterization, independence of `j`,
   naturality under restriction, `D`-equivariance, and uniqueness for the restriction of any
   global `D`-equivariant identification.
4. Sanity checks and joint witness statements. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.3.2 (part 3): Extension of `Y_T ≃ T ×_H P_H` to the invertible-log locus (pp. 384–385) -/

section InvertibleLogExtension

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Morphism `familyTestObj Fam ⟶ Fam.member i` in `TestOverX M` projecting onto the `i`-th
member of an admissible family. -/
@[expose] def familyTestProjHom {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {ρ : ℝ} (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    familyTestObj Fam ⟶ Fam.member i :=
  ⟨familyTestProj Fam i, (familyTestObj_spec Fam).1 i⟩

/-- Morphism `familyTestObj Fam ⟶ horizontalTestObj M` in `TestOverX M` reducing modulo `I`. -/
@[expose] def familyTestToHorizontalHom {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {ρ : ℝ} (Fam : AdmissibleFamily M ρ) :
    familyTestObj Fam ⟶ horizontalTestObj M :=
  ⟨familyTestToHorizontal Fam, (familyTestObj_spec Fam).2⟩

section

private def horizontalIsoApp {g : Ground F H} {c : CoherentGenerators g}
    {Y Z : EquivariantHorizontalCover c} (e : Y ≅ Z) :
    Z.alg.obj ≃ₐ[HorizontalField H] Y.alg.obj :=
  AlgEquiv.ofAlgHom e.hom.toAlgHom e.inv.toAlgHom
    (congrArg (fun f : Y ⟶ Y ↦ f.toAlgHom) e.hom_inv_id)
    (congrArg (fun f : Z ⟶ Z ↦ f.toAlgHom) e.inv_hom_id)

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem familyRing_ext (A : AdmissibleFamily M ρ) {f g : FamilyTestRing A}
    (h : ∀ i, (familyTestProj A i).toRingHom f = (familyTestProj A i).toRingHom g) :
    f = g :=
  Subtype.ext (Subtype.ext (funext h))

private theorem familyProduct_norm_le_iff (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) (C : ℝ) :
    BoundedProduct.norm Fam f ≤ C ↔ ∀ i, Fam.memberNorm i (f.val i) ≤ C := by
  obtain ⟨r, hr⟩ := f.property
  exact (csSup_le_iff ⟨r, Set.forall_mem_range.mpr hr⟩ (Set.range_nonempty _)).trans
    Set.forall_mem_range

open Filter Topology

private theorem familyRing_nhds_basis (Fam : AdmissibleFamily M ρ) :
    (𝓝 (0 : FamilyTestRing Fam)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {f | BoundedProduct.norm Fam f.val < ε}) := by
  let : MetricSpace (FamilyTestRing Fam) := inferInstanceAs (MetricSpace (familyTestSubring Fam))
  have h (ε : ℝ) : Metric.ball (0 : FamilyTestRing Fam) ε =
      {f | BoundedProduct.norm Fam f.val < ε} := by
    ext f
    change BoundedProduct.norm Fam (f.val - 0) < ε ↔ BoundedProduct.norm Fam f.val < ε
    rw [sub_zero]
  exact funext h ▸ Metric.nhds_basis_ball (x := (0 : FamilyTestRing Fam))

private theorem tailProj (A : AdmissibleFamily M ρ) (N i : ℕ) (f : FamilyTestRing A) :
    (familyTestProj (A.tail N) i).toRingHom (tailRingHom A N f) =
      (familyTestProj A (i + N)).toRingHom f :=
  (subfamilyRingHom_spec A (fun i ↦ i + N) _).1 f i

private theorem tailNorm_le (A : AdmissibleFamily M ρ) (N : ℕ) (f : FamilyTestRing A) :
    BoundedProduct.norm (A.tail N) (tailRingHom A N f).val ≤ BoundedProduct.norm A f.val := by
  refine (familyProduct_norm_le_iff _ _ _).mpr fun i ↦ ?_
  change A.memberNorm (i + N) ((familyTestProj (A.tail N) i).toRingHom (tailRingHom A N f)) ≤ _
  rw [tailProj]
  exact (familyProduct_norm_le_iff A f.val _).mp le_rfl (i + N)

-- Restriction to a tail preserves the plus ring and the horizontal boundary.
private def familyTailTestHom (A : AdmissibleFamily M ρ) (N : ℕ) :
    familyTestObj A ⟶ familyTestObj (A.tail N) where
  hom :=
    { toRingHom := tailRingHom A N
      continuous_toRingHom := by
        apply continuous_of_continuousAt_zero (tailRingHom A N).toAddMonoidHom
        change Tendsto (tailRingHom A N) (𝓝 0) (𝓝 (tailRingHom A N 0))
        rw [map_zero, (familyRing_nhds_basis A).tendsto_iff (familyRing_nhds_basis (A.tail N))]
        exact fun ε hε ↦ ⟨ε, hε, fun f hf ↦ (tailNorm_le A N f).trans_lt hf⟩
      map_mem_plus := by
        intro f hf
        obtain ⟨hn, hp⟩ := (mem_compatiblePlus_iff A f).mp hf
        refine (mem_compatiblePlus_iff (A.tail N) _).mpr ⟨(tailNorm_le A N f).trans hn, ?_⟩
        intro i
        change (familyTestProj (A.tail N) i).toRingHom (tailRingHom A N f) ∈ _
        exact (tailProj A N i f).symm ▸ hp (i + N)
      commutes := RingHom.ext fun b ↦ familyRing_ext _ fun i ↦
        tailProj A N i ((familyTest A).algebraMapB b) }
  map_pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ familyRing_ext _ fun i ↦ ?_)
    refine (tailProj A N i ((familyTestObj A).pt.coord n)).trans ?_
    exact (congrArg (fun x ↦ x.coord n) ((familyTestObj_spec A).1 (i + N))).trans
      (congrArg (fun x ↦ x.coord n) ((familyTestObj_spec (A.tail N)).1 i)).symm

-- Transport isomorphisms of constant covers through a change of test.
private def coverBaseChangeIso (Y : FiniteEtaleCover M) {U V : TestOverX M} (φ : U ⟶ V) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  AlgEquiv.ofBijective (baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ))
    (Y.isBaseChange φ)

private theorem coverBaseChangeIso_tmul (Y : FiniteEtaleCover M)
    {U V : TestOverX M} (φ : U ⟶ V) (a : V.test.carrier) (r : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    coverBaseChangeIso Y φ (a ⊗ₜ[U.test.carrier] r) =
      algebraMap V.test.carrier (Y.alg V).obj a * Y.pullbackMap φ r := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private def extendConstantIso (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) (P : Type u) [CommRing P] [Algebra H P]
    [Algebra H U.test.carrier] [Algebra H V.test.carrier]
    (hφ : ∀ a : H, φ.hom.toRingHom (algebraMap H U.test.carrier a) =
      algebraMap H V.test.carrier a) :
    let _ : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    ((V.test.carrier ⊗[U.test.carrier] (U.test.carrier ⊗[H] P)) ≃ₐ[V.test.carrier]
      (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj)) ≃
      ((V.test.carrier ⊗[H] P) ≃ₐ[V.test.carrier] (Y.alg V).obj) := by
  intro
  let : IsScalarTower H U.test.carrier V.test.carrier :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hφ a).symm
  exact (AlgEquiv.equivCongr
    (Algebra.TensorProduct.cancelBaseChange H U.test.carrier V.test.carrier V.test.carrier P)
    (coverBaseChangeIso Y φ))

private theorem extendConstantIso_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) (P : Type u) [CommRing P] [Algebra H P]
    [Algebra H U.test.carrier] [Algebra H V.test.carrier]
    (hφ : ∀ a : H, φ.hom.toRingHom (algebraMap H U.test.carrier a) =
      algebraMap H V.test.carrier a) :
    let _ : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    ∀ (θ : (V.test.carrier ⊗[U.test.carrier] (U.test.carrier ⊗[H] P)) ≃ₐ[V.test.carrier]
      (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj)) (b : V.test.carrier) (r : P),
      extendConstantIso Y φ P hφ θ (b ⊗ₜ[H] r) =
        coverBaseChangeIso Y φ (θ (b ⊗ₜ[U.test.carrier] (1 ⊗ₜ[H] r))) := by
  intro _ θ b r
  dsimp only [extendConstantIso, AlgEquiv.equivCongr, Equiv.coe_fn_mk, AlgEquiv.trans_apply]
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]

private theorem pull_change (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (φ : U ⟶ V) (ψ : U ⟶ W) (τ : V ⟶ W) (h : φ ≫ τ = ψ) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    letI : Algebra U.test.carrier W.test.carrier := ψ.hom.toRingHom.toAlgebra
    let π : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
      { τ.hom.toRingHom with
        commutes' := fun a ↦ congrArg (fun f : U ⟶ W ↦ f.hom.toRingHom a) h }
    ∀ x, Y.pullbackMap τ (coverBaseChangeIso Y φ x) = coverBaseChangeIso Y ψ
      (Algebra.TensorProduct.map π (AlgHom.id U.test.carrier (Y.alg U).obj) x) := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier W.test.carrier := ψ.hom.toRingHom.toAlgebra
  intro π x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [coverBaseChangeIso_tmul, map_mul, Algebra.TensorProduct.map_tmul,
      coverBaseChangeIso_tmul, AlgHom.id_apply]
    exact congrArg₂ (· * ·) (RingHom.congr_fun (Y.pullbackMap_algebraMap τ) a)
      (RingHom.congr_fun ((Y.pullbackMap_comp φ τ).symm.trans (congrArg _ h)) r)

private theorem pbComp (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (φ : U ⟶ V) (ψ : V ⟶ W) (x : (Y.alg U).obj) :
    Y.pullbackMap ψ (Y.pullbackMap φ x) = Y.pullbackMap (φ ≫ ψ) x :=
  RingHom.congr_fun (Y.pullbackMap_comp φ ψ).symm x

private theorem pbSmul (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) (b : U.test.carrier) (x : (Y.alg U).obj) :
    Y.pullbackMap φ (b • x) = φ.hom.toRingHom b • Y.pullbackMap φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (RingHom.congr_fun (Y.pullbackMap_algebraMap φ) b)

private theorem isoTensor {R S P D : Type u} [CommRing R] [CommRing S] [CommRing P]
    [CommRing D] [Algebra R S] [Algebra R P] [Algebra S D]
    (θ : (S ⊗[R] P) ≃ₐ[S] D) (s : S) (r : P) :
    θ (s ⊗ₜ[R] r) = s • θ (1 ⊗ₜ[R] r) :=
  (congrArg θ (TensorProduct.tmul_eq_smul_one_tmul s r)).trans (map_smul θ _ _)

private theorem isoExt {R S P D : Type u} [CommRing R] [CommRing S] [CommRing P]
    [CommRing D] [Algebra R S] [Algebra R P] [Algebra S D]
    {θ η : (S ⊗[R] P) ≃ₐ[S] D} (h : ∀ r, θ (1 ⊗ₜ[R] r) = η (1 ⊗ₜ[R] r)) :
    θ = η := by
  apply AlgEquiv.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s r => rw [isoTensor, isoTensor η, h]

private def pullIso (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) {P : Type u} [CommRing P] [Algebra H P]
    [Algebra H U.test.carrier] [Algebra H V.test.carrier]
    (hφ : ∀ a : H, φ.hom.toRingHom (algebraMap H U.test.carrier a) =
      algebraMap H V.test.carrier a)
    (θ : (U.test.carrier ⊗[H] P) ≃ₐ[U.test.carrier] (Y.alg U).obj) :
    (V.test.carrier ⊗[H] P) ≃ₐ[V.test.carrier] (Y.alg V).obj := by
  letI := φ.hom.toRingHom.toAlgebra
  exact extendConstantIso Y φ P hφ (Algebra.TensorProduct.congr (.refl) θ)

private theorem pullIso_one (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) {P : Type u} [CommRing P] [Algebra H P]
    [Algebra H U.test.carrier] [Algebra H V.test.carrier]
    (hφ : ∀ a : H, φ.hom.toRingHom (algebraMap H U.test.carrier a) =
      algebraMap H V.test.carrier a)
    (θ : (U.test.carrier ⊗[H] P) ≃ₐ[U.test.carrier] (Y.alg U).obj) (r : P) :
    pullIso Y φ hφ θ (1 ⊗ₜ[H] r) = Y.pullbackMap φ (θ (1 ⊗ₜ[H] r)) := by
  let := φ.hom.toRingHom.toAlgebra
  rw [pullIso, extendConstantIso_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, coverBaseChangeIso_tmul]
  change algebraMap V.test.carrier (Y.alg V).obj 1 * Y.pullbackMap φ (θ _) = _
  rw [map_one, one_mul]

private theorem tailBoundary (A : AdmissibleFamily M ρ) (n : ℕ) :
    familyTailTestHom A n ≫ familyTestToHorizontalHom (A.tail n) =
      familyTestToHorizontalHom A :=
  TestOverX.Hom.ext (UniformTateTest.Hom.ext (subfamilyRingHom_spec A (fun i ↦ i + n) _).2)

-- Represent the isomorphism functor and lift the resulting point by Lemma IV.1.3.1.1.
private theorem tailLift (A : AdmissibleFamily M ρ) (f : H →+* FamilyTestRing A)
    (hf : ∀ a, (familyTestToHorizontal A).toRingHom (f a) = algebraMap H (HorizontalField H) a)
    (Y : FiniteEtaleCover M) (P : Type u) [CommRing P] [Algebra H P]
    [Module.Finite H P] [Algebra.Etale H P] :
    letI : Algebra H (horizontalTestObj M).test.carrier :=
      inferInstanceAs (Algebra H (HorizontalField H))
    ∀ e : ((horizontalTestObj M).test.carrier ⊗[H] P) ≃ₐ[(horizontalTestObj M).test.carrier]
        (Y.alg (horizontalTestObj M)).obj,
    ∃ n : ℕ,
      letI : Algebra H (familyTestObj (A.tail n)).test.carrier :=
        ((tailRingHom A n).comp f).toAlgebra
      ∃ θ : ((familyTestObj (A.tail n)).test.carrier ⊗[H] P) ≃ₐ[(familyTestObj (A.tail n)).test.carrier]
          (Y.alg (familyTestObj (A.tail n))).obj, ∀ r : P,
        Y.pullbackMap (familyTestToHorizontalHom (A.tail n)) (θ (1 ⊗ₜ[H] r)) = e (1 ⊗ₜ[H] r) := by
  let U := familyTestObj A
  let : Algebra H U.test.carrier := f.toAlgebra
  let : Algebra H (horizontalTestObj M).test.carrier := inferInstanceAs (Algebra H (HorizontalField H))
  intro e
  let π := familyTestToHorizontalHom A
  let : Algebra U.test.carrier (horizontalTestObj M).test.carrier := π.hom.toRingHom.toAlgebra
  obtain ⟨I, iC, iA, iF, iE, rep, nat⟩ := finiteEtale_isom_representable
    (R := U.test.carrier) (U.test.carrier ⊗[H] P) (Y.alg U).obj
  let ξ := (extendConstantIso Y π P hf).symm e
  let x := (rep (horizontalTestObj M).test.carrier).symm ξ
  let : Algebra (FamilyTestRing A) I := iA
  have : Module.Finite (FamilyTestRing A) I := iF
  have : Algebra.Etale (FamilyTestRing A) I := iE
  obtain ⟨n, s, hs⟩ := tail_section_exists A I x
  let V := familyTestObj (A.tail n)
  let τ := familyTailTestHom A n
  let : Algebra U.test.carrier V.test.carrier := τ.hom.toRingHom.toAlgebra
  let : Algebra H V.test.carrier := ((tailRingHom A n).comp f).toAlgebra
  let θ := extendConstantIso Y τ P (fun _ ↦ rfl) (rep V.test.carrier s)
  refine ⟨n, θ, fun r ↦ ?_⟩
  let σ := familyTestToHorizontalHom (A.tail n)
  let ψ : V.test.carrier →ₐ[U.test.carrier] (horizontalTestObj M).test.carrier :=
    { σ.hom.toRingHom with
      commutes' := fun a ↦ congrArg (fun q : U ⟶ horizontalTestObj M ↦ q.hom.toRingHom a) (tailBoundary A n) }
  have hn := nat ψ s (1 ⊗ₜ[H] r)
  rw [show ψ.comp s = x from AlgHom.ext hs, Equiv.apply_symm_apply] at hn
  refine (congrArg (Y.pullbackMap σ) (extendConstantIso_tmul Y τ P
    (fun _ ↦ rfl) (rep V.test.carrier s) 1 r)).trans ?_
  refine (pull_change Y τ π σ (tailBoundary A n) _).trans ((congrArg (coverBaseChangeIso Y π) hn).trans ?_)
  exact (extendConstantIso_tmul Y π P hf ξ 1 r).symm.trans
    (congrArg (fun z ↦ z (1 ⊗ₜ[H] r)) ((extendConstantIso Y π P hf).apply_symm_apply e))

private theorem isoPoints {R E D : Type u} [CommRing R] [CommRing E] [CommRing D]
    [Algebra R E] [Algebra R D] [Module.Finite R E] [Algebra.Etale R E]
    [Module.Finite R D] [Algebra.Etale R D] (θ η : E ≃ₐ[R] D) :
    ∃ (I : Type u) (_ : CommRing I) (_ : Algebra R I), Module.Finite R I ∧ Algebra.Etale R I ∧
      ∃ s t : I →ₐ[R] R, ∀ (S : Type u) [CommRing S] [Algebra R S],
        (∀ i, algebraMap R S (s i) = algebraMap R S (t i)) ↔
          ∀ x, (1 : S) ⊗ₜ[R] θ x = (1 : S) ⊗ₜ[R] η x := by
  obtain ⟨I, cI, aI, hI, eI, rep, nat⟩ := finiteEtale_isom_representable (R := R) E D
  let point (e : E ≃ₐ[R] D) := (rep R).symm
    (((Algebra.TensorProduct.lid R E).trans e).trans (Algebra.TensorProduct.lid R D).symm)
  refine ⟨I, cI, aI, hI, eI, point θ, point η, ?_⟩
  intro S _ _
  let φ := Algebra.ofId R S
  have h (e : E ≃ₐ[R] D) (x : E) :
      rep S (φ.comp (point e)) (1 ⊗ₜ[R] x) = (1 : S) ⊗ₜ[R] e x := by
    rw [← nat]
    simp only [point, Equiv.apply_symm_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.lid_tmul,
      one_smul]
    change Algebra.TensorProduct.map φ (AlgHom.id R D) ((1 : R) ⊗ₜ[R] e x) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  constructor
  · intro he x
    rw [← h θ, ← h η, show φ.comp (point θ) = φ.comp (point η) from AlgHom.ext he]
  · intro he
    have hh : φ.comp (point θ) = φ.comp (point η) :=
      (rep S).injective (isoExt (fun x ↦ (h θ x).trans ((he x).trans (h η x).symm)))
    exact DFunLike.congr_fun hh

private theorem agreeAt (Y : FiniteEtaleCover M) {U V : TestOverX M} (φ : U ⟶ V)
    (x y : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    ((1 : V.test.carrier) ⊗ₜ[U.test.carrier] x = (1 : V.test.carrier) ⊗ₜ[U.test.carrier] y) ↔
      Y.pullbackMap φ x = Y.pullbackMap φ y := by
  let := φ.hom.toRingHom.toAlgebra
  rw [← (coverBaseChangeIso Y φ).injective.eq_iff, coverBaseChangeIso_tmul, coverBaseChangeIso_tmul,
    map_one, one_mul, one_mul]

-- Equality on the horizontal boundary implies equality on all sufficiently late members.
private theorem agreeTail (A : AdmissibleFamily M ρ) (Y : FiniteEtaleCover M)
    {P : Type u} [CommRing P] [Algebra H P] [Module.Finite H P] [Algebra.Etale H P]
    [Algebra H (familyTestObj A).test.carrier]
    (θ η : ((familyTestObj A).test.carrier ⊗[H] P) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.alg (familyTestObj A)).obj)
    (h : ∀ r : P, Y.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
      Y.pullbackMap (familyTestToHorizontalHom A) (η (1 ⊗ₜ[H] r))) :
    ∃ N, ∀ k : ℕ, N ≤ k → ∀ r : P,
      Y.pullbackMap (familyTestProjHom A k) (θ (1 ⊗ₜ[H] r)) =
      Y.pullbackMap (familyTestProjHom A k) (η (1 ⊗ₜ[H] r)) := by
  let U := familyTestObj A
  obtain ⟨I, cI, aI, hI, eI, s, t, eq⟩ := isoPoints θ η
  let : Algebra (FamilyTestRing A) I := aI
  have : Module.Finite (FamilyTestRing A) I := hI
  have : Algebra.Etale (FamilyTestRing A) I := eI
  let π := familyTestToHorizontalHom A
  let : Algebra U.test.carrier (horizontalTestObj M).test.carrier := π.hom.toRingHom.toAlgebra
  have he : ∀ i, (familyTestToHorizontal A).toRingHom (s i) =
      (familyTestToHorizontal A).toRingHom (t i) := by
    apply (eq (horizontalTestObj M).test.carrier).mpr
    intro x
    apply (agreeAt Y π _ _).mpr
    induction x using TensorProduct.inductionOn with
    | tmul b r => rw [isoTensor θ, isoTensor η, pbSmul, pbSmul, h r]
    | add x y hx hy => simp only [map_add, hx, hy]
  let : Algebra (FamilyTestRing A) (FamilyTestRing (A.tail 0)) := (tailRingHom A 0).toAlgebra
  let q := Algebra.ofId (FamilyTestRing A) (FamilyTestRing (A.tail 0))
  have hq (x : FamilyTestRing A) : (familyTestToHorizontal (A.tail 0)).toRingHom (q x) =
      (familyTestToHorizontal A).toRingHom x :=
    RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + 0) _).2 x
  obtain ⟨N, _, _, hN⟩ := tail_section_unique A I 0 0 (q.comp s) (q.comp t)
    (fun i ↦ (hq _).trans ((he i).trans (hq _).symm))
  refine ⟨N, fun k hk r ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let φ := familyTestProjHom A (j + N)
  let : Algebra U.test.carrier (A.member (j + N)).test.carrier := φ.hom.toRingHom.toAlgebra
  apply (agreeAt Y φ _ _).mp
  apply (eq (A.member (j + N)).test.carrier).mp
  intro i
  have hi := hN j i
  rw [cast_eq] at hi
  exact (tailProj A 0 (j + N) (s i)).symm.trans (hi.trans (tailProj A 0 (j + N) (t i)))

end

section

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

open Filter Topology Pointwise

private theorem continuous_of_plus {R : Type u} [CommRing R] {S T : UniformTateTest R}
    (f : S.carrier →+* T.carrier) (hp : ∀ x ∈ S.plus, f x ∈ T.plus)
    (hu : ∃ x : S.carrierˣ, IsTopologicallyNilpotent (f x)) : Continuous f := by
  obtain ⟨x, hx⟩ := hu
  apply continuous_of_continuousAt_zero f.toAddMonoidHom
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  intro s hs
  obtain ⟨n, hn⟩ := (Huber.IsUniform.isBounded_setOf_isPowerBounded (A := T.carrier)).exists_pow_mul_subset hx hs
  have ho := S.isOpen_plus.smul (x ^ n)
  have hz : (0 : S.carrier) ∈ (x ^ n) • (S.plus : Set S.carrier) :=
    ⟨0, S.plus.zero_mem, smul_zero _⟩
  apply mem_of_superset (ho.mem_nhds hz)
  rintro _ ⟨y, hy, rfl⟩
  change f ((x : S.carrier) ^ n * y) ∈ s
  rw [map_mul, map_pow]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) (Huber.mem_powerBoundedSubring.mp (T.le_powerBounded (hp _ hy))))

private theorem liftPlus {σ : ℝ} {A : AdmissibleFamily M ρ} {B : AdmissibleFamily M σ}
    (f : FamilyTestRing A →+* FamilyTestRing B)
    (h : ∀ i, ∃ φ : (A.member i).test ⟶ (B.member i).test, ∀ x,
      (familyTestProj B i).toRingHom (f x) = φ.toRingHom ((familyTestProj A i).toRingHom x))
    (x : FamilyTestRing A) (hx : x ∈ compatiblePlus A) : f x ∈ compatiblePlus B := by
  have hi (i : ℕ) : BoundedProduct.eval B i (f x).val ∈ (B.member i).test.plus := by
    obtain ⟨φ, hφ⟩ := h i
    exact (hφ x).symm ▸ φ.map_mem_plus _ (((mem_compatiblePlus_iff A _).mp hx).2 i)
  refine (mem_compatiblePlus_iff B _).mpr ⟨(familyProduct_norm_le_iff B _ _).mpr ?_, hi⟩
  exact fun i ↦ Real.iSup_le (fun v ↦ v.le_one_on_plus _ (hi i)) zero_le_one

-- Lift scalar translation from the member tests to the family ring. The projections
-- determine the point, and the inverse translation supplies a topologically nilpotent image.
private theorem scalarBridge (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (a : Fˣ)
    (A : AdmissibleFamily M ρ)
    (hA : ∀ i, A.member i = ⟨W.test, (pUnit F p hp ^ i) • (a • W.pt)⟩) :
    let B := pIterationFamily M w p hp hw W ρ A.hρ₀ A.hρ₁
    ∃ φ : familyTestObj A ⟶ (scalarEndo M a).obj (familyTestObj B),
      (φ ≫ scalarEndoMap M a (familyTestToHorizontalHom B) =
        familyTestToHorizontalHom A ≫ horizontalActionTestHom M a) ∧
      ∀ i, HEq ((φ ≫ scalarEndoMap M a (familyTestProjHom B i)).hom.toRingHom)
        (familyTestProj A i).toRingHom := by
  let B := pIterationFamily M w p hp hw W ρ A.hρ₀ A.hρ₁
  let C := pIterationFamily M w p hp hw (W.scalarAct a) ρ A.hρ₀ A.hρ₁
  have hAC : A = C := by
    have hm : A.member = C.member := funext hA
    clear hA
    generalize C = D at hm ⊢
    cases A
    cases D
    cases hm
    rfl
  suffices ∀ D : AdmissibleFamily M ρ, D = C →
      ∃ φ : familyTestObj D ⟶ (scalarEndo M a).obj (familyTestObj B),
        (φ ≫ scalarEndoMap M a (familyTestToHorizontalHom B) =
          familyTestToHorizontalHom D ≫ horizontalActionTestHom M a) ∧
        ∀ i, HEq ((φ ≫ scalarEndoMap M a (familyTestProjHom B i)).hom.toRingHom)
          (familyTestProj D i).toRingHom from this A hAC
  rintro _ rfl
  let Φ := pIterationScalarFamilyHom M w p hp hw W a ρ A.hρ₀ A.hρ₁
  obtain ⟨hi, hb, hu⟩ := pIterationScalarFamilyHom_spec M w p hp hw W a ρ A.hρ₀ A.hρ₁
  have hproj (i : ℕ) (x : FamilyTestRing C) :
      (familyTestProj B i).toRingHom (Φ.toRingHom x) = (familyTestProj C i).toRingHom x :=
    (Φ.proj_comm i x).trans (congrArg (fun ψ ↦ ψ.toRingHom ((familyTestProj C i).toRingHom x)) (hi i))
  have hplus := liftPlus Φ.toRingHom (fun i ↦ ⟨Φ.memberHom i, Φ.proj_comm i⟩)
  let ψ : familyTest C ⟶ familyTest B :=
    { toRingHom := Φ.toRingHom
      map_mem_plus := hplus
      continuous_toRingHom := by
        apply continuous_of_plus (S := familyTest C) (T := familyTest B) _ hplus
        obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := FamilyTestRing B)
        let e := RingEquiv.ofBijective Φ.toRingHom hu
        refine ⟨(ht.isUnit.map e.symm).unit, ?_⟩
        change IsTopologicallyNilpotent (e (e.symm t))
        rw [e.apply_symm_apply]
        exact ht.isTopologicallyNilpotent
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        hproj i ((familyTest C).algebraMapB b))) }
  have hpt : (familyTestObj C).pt.map ψ = a • (familyTestObj B).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ familyRing_ext _ fun i ↦ ?_)
    have hx : ((familyTestObj C).pt.map ψ).map (familyTestProj B i) =
        (a • (familyTestObj B).pt).map (familyTestProj B i) := by
      have e : ψ ≫ familyTestProj B i = familyTestProj C i :=
        UniformTateTest.Hom.ext (RingHom.ext (hproj i))
      refine (congrArg (fun z ↦ (familyTestObj C).pt.map z) e).trans
        (((familyTestObj_spec C).1 i).trans ?_)
      refine Eq.trans ?_ (scalarAct_map M (familyTestProj B i) a (familyTestObj B).pt).symm
      refine Eq.trans ?_ (congrArg (a • ·) ((familyTestObj_spec B).1 i)).symm
      change pUnit F p hp ^ i • (a • W.pt) = a • (pUnit F p hp ^ i • W.pt)
      rw [← mul_smul, mul_comm, mul_smul]
    exact congrArg (fun z ↦ z.coord n) hx
  refine ⟨⟨ψ, hpt⟩, TestOverX.Hom.ext (UniformTateTest.Hom.ext ?_),
    fun i ↦ heq_of_eq (RingHom.ext (hproj i))⟩
  have h : (horizontalActionTestHom M a).hom.toRingHom = (horizontalActionEquiv c a).toRingHom :=
    (congrArg UniformTateTest.Hom.toRingHom (horizontalActionTestHom_hom M a)).trans
      (horizontalActionHom_toRingHom c a)
  exact Φ.boundary_comm.trans
    (congrArg (fun f ↦ f.comp (familyTestToHorizontal C).toRingHom) (hb.trans h.symm))

private def actionEquiv (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (a : Fˣ) :
    P.V.unop.obj ≃ₐ[H] P.V.unop.obj :=
  let iso := (P.ρAut a).asIso.unop
  { iso.hom.hom.hom with
    invFun := iso.inv.hom.hom
    left_inv := fun x ↦ congrArg (fun f : P.V.unop ⟶ P.V.unop ↦ f.hom x) iso.hom_inv_id
    right_inv := fun x ↦ congrArg (fun f : P.V.unop ⟶ P.V.unop ↦ f.hom x) iso.inv_hom_id }

private theorem actionMul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (a b : Fˣ)
    (r : P.V.unop.obj) :
    actionEquiv P (a * b) r = actionEquiv P b (actionEquiv P a r) := by
  change ((P.ρ (a * b)).asHom.unop).hom.hom r = _
  rw [map_mul, End.mul_asHom]
  rfl

private theorem rescale (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P)
    {U : TestOverX M} (π : U ⟶ horizontalTestObj M)
    (A : AdmissibleFamily M ρ) (a : Fˣ)
    (φ : U ⟶ ⟨(familyTestObj A).test, a • (familyTestObj A).pt⟩)
    (hπ : φ ≫ scalarEndoMap M a (familyTestToHorizontalHom A) = π ≫ horizontalActionTestHom M a)
    [Algebra H U.test.carrier] [Algebra H (familyTestObj A).test.carrier]
    (hφ : ∀ b : H, φ.hom.toRingHom (algebraMap H U.test.carrier b) =
      algebraMap H (familyTestObj A).test.carrier b)
    (θ : (U.test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[U.test.carrier] (Y.cover.alg U).obj)
    (hθ : ∀ r, Y.cover.pullbackMap π (θ (1 ⊗ₜ[H] r)) = e.hom.toAlgHom (1 ⊗ₜ[H] r)) :
    ∃ η : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
          (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (η (1 ⊗ₜ[H] r)) =
         e.hom.toAlgHom (1 ⊗ₜ[H] r)) ∧
      ∀ k r, Y.act a (A.member k)
        (Y.cover.pullbackMap (φ ≫ scalarEndoMap M a (familyTestProjHom A k)) (θ (1 ⊗ₜ[H] r))) =
        Y.cover.pullbackMap (familyTestProjHom A k) (η (1 ⊗ₜ[H] actionEquiv P a r)) := by
  let V := familyTestObj A
  let ε := actionEquiv P a
  let η := (Algebra.TensorProduct.congr (AlgEquiv.refl : V.test.carrier ≃ₐ[V.test.carrier] V.test.carrier)
    ε.symm).trans ((pullIso Y.cover φ hφ θ).trans (Y.act a V))
  have he {D : TestOverX M} (q : V ⟶ D) (r : P.V.unop.obj) :
      Y.act a D (Y.cover.pullbackMap (φ ≫ scalarEndoMap M a q) (θ (1 ⊗ₜ[H] r))) =
        Y.cover.pullbackMap q (η (1 ⊗ₜ[H] ε r)) := by
    rw [← pbComp, Y.act_natural, ← pullIso_one Y.cover φ hφ θ]
    apply congrArg (Y.cover.pullbackMap q)
    simp only [η, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨η, ?_, fun k ↦ he (familyTestProjHom A k)⟩
  intro r
  obtain ⟨r, rfl⟩ := ε.surjective r
  rw [← he, hπ, ← pbComp, hθ]
  refine (e.hom.comm a _).trans (congrArg e.hom.toAlgHom ?_)
  exact (horizontalTensorAct_tmul c P a 1 r).trans (congrArg (· ⊗ₜ[H] ε r) (map_one _))

-- Use the action of pⁿ to identify a tail starting at n with a translate of the full family.
private theorem tailToFull (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P)
    (n : ℕ) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    let f := pIterationFromH M w p hp hw W ρ h₀ h₁
    letI : Algebra H (familyTestObj (A.tail n)).test.carrier := ((tailRingHom A n).comp f).toAlgebra
    letI : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
    ∀ θ : ((familyTestObj (A.tail n)).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj (A.tail n)).test.carrier]
        (Y.cover.alg (familyTestObj (A.tail n))).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom (A.tail n)) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ η : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
        (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (η (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) ∧
      ∀ k r, Y.act (pUnit F p hp ^ (k + n)) W.toTestOverX
          (Y.cover.pullbackMap (familyTestProjHom (A.tail n) k) (θ (1 ⊗ₜ[H] r))) =
        Y.act (pUnit F p hp ^ k) W.toTestOverX
          (Y.cover.pullbackMap (familyTestProjHom A k)
            (η (1 ⊗ₜ[H] actionEquiv P (pUnit F p hp ^ n) r))) := by
  intro A f θ hθ
  let : Algebra H (familyTestObj (A.tail n)).test.carrier := ((tailRingHom A n).comp f).toAlgebra
  let : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
  let a := pUnit F p hp
  obtain ⟨φ, hb, hs⟩ := scalarBridge w p hp hw W (a ^ n) (A.tail n) (fun i ↦ by
    apply congrArg (TestOverX.mk W.test)
    change a ^ (i + n) • W.pt = a ^ i • (a ^ n • W.pt)
    rw [pow_add, mul_smul])
  have hφ (b : H) : φ.hom.toRingHom (tailRingHom A n (f b)) = f b := by
    apply familyRing_ext A
    intro i
    exact (RingHom.congr_fun (eq_of_heq (hs i)) _).trans (tailProj A n i (f b))
  obtain ⟨η, hη, h⟩ := rescale Y P e _ A (a ^ n) φ hb hφ θ hθ
  refine ⟨η, hη, fun k r ↦ ?_⟩
  let q : familyTestObj (A.tail n) ⟶ (scalarEndo M (a ^ (k + n))).obj W.toTestOverX :=
    familyTestProjHom (A.tail n) k
  have aux (b : Fˣ) (t : b = a ^ n * a ^ k)
      (q : familyTestObj (A.tail n) ⟶ ⟨W.test, b • W.pt⟩)
      (hq : q.hom.toRingHom = (familyTestProj (A.tail n) k).toRingHom) :
      Y.act b W.toTestOverX (Y.cover.pullbackMap q (θ (1 ⊗ₜ[H] r))) =
        Y.act (a ^ k) W.toTestOverX
          (Y.cover.pullbackMap (familyTestProjHom A k) (η (1 ⊗ₜ[H] actionEquiv P (a ^ n) r))) := by
    subst b
    erw [Y.act_mul, pbComp]
    refine congrArg (Y.act (a ^ k) W.toTestOverX) (Eq.trans ?_ (h k r))
    exact congrArg (fun u ↦ Y.act (a ^ n) (A.member k) (Y.cover.pullbackMap u (θ (1 ⊗ₜ[H] r))))
      (TestOverX.Hom.ext (UniformTateTest.Hom.ext (hq.trans (eq_of_heq (hs k)).symm)))
  exact aux _ (by rw [pow_add, mul_comm]) q rfl

private theorem actStep (Y : EquivariantFiniteEtaleCover M) (W : TestOverX M)
    (a b d : Fˣ) (h : d = a * b)
    (φ : (⟨W.test, d • W.pt⟩ : TestOverX M) ⟶ ⟨W.test, a • b • W.pt⟩)
    (hφ : φ.hom = 𝟙 W.test)
    (x : (Y.cover.alg ⟨W.test, d • W.pt⟩).obj) :
    Y.act d W x = Y.act b W (Y.act a ⟨W.test, b • W.pt⟩ (Y.cover.pullbackMap φ x)) := by
  subst d
  rw [show φ = (scalarEndoMulIso M a b W).hom from TestOverX.Hom.ext hφ]
  exact Y.act_mul a b W x

private theorem fullExtension (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    letI : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
    ∃ θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj, ∀ r,
      Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r) := by
  intro A
  obtain ⟨n, θ, hθ⟩ := tailLift A (pIterationFromH M w p hp hw W ρ h₀ h₁)
    (pIterationFromH_boundary M w p hp hw W ρ h₀ h₁) Y.cover P.V.unop.obj (horizontalIsoApp e)
  obtain ⟨η, hη, _⟩ := tailToFull w p hp hw W h₀ h₁ Y P e n θ hθ
  exact ⟨η, hη⟩

private theorem restrictExtension (A : AdmissibleFamily M ρ) (f : H →+* FamilyTestRing A)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P)
    (n : ℕ) :
    letI : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
    letI : Algebra H (familyTestObj (A.tail n)).test.carrier := ((tailRingHom A n).comp f).toAlgebra
    ∀ θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ η : ((familyTestObj (A.tail n)).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj (A.tail n)).test.carrier]
        (Y.cover.alg (familyTestObj (A.tail n))).obj,
      (∀ b r, Y.cover.pullbackMap (familyTestToHorizontalHom (A.tail n)) (η (b ⊗ₜ[H] r)) =
        e.hom.toAlgHom ((familyTestToHorizontal (A.tail n)).toRingHom b ⊗ₜ[H] r)) ∧
      ∀ k r, Y.cover.pullbackMap (familyTestProjHom (A.tail n) k) (η (1 ⊗ₜ[H] r)) =
        Y.cover.pullbackMap (familyTestProjHom A (k + n)) (θ (1 ⊗ₜ[H] r)) := by
  intro θ hθ
  let : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
  let : Algebra H (familyTestObj (A.tail n)).test.carrier := ((tailRingHom A n).comp f).toAlgebra
  let τ := familyTailTestHom A n
  refine ⟨pullIso Y.cover τ (fun _ ↦ rfl) θ, fun b r ↦ ?_, fun k r ↦ ?_⟩
  · erw [isoTensor, pbSmul, pullIso_one, pbComp, tailBoundary, hθ]
    exact (isoTensor (horizontalIsoApp e) ((familyTestToHorizontal (A.tail n)).toRingHom b) r).symm
  · erw [pullIso_one, pbComp]
    exact congrArg (fun u ↦ Y.cover.pullbackMap u (θ (1 ⊗ₜ[H] r)))
      (TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext (tailProj A n k))))

-- Compare a full extension with its translate by one step, then use tail uniqueness.
private theorem stationary (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    let a := pUnit F p hp
    letI : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
    ∀ θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ N, ∀ k : ℕ, N ≤ k → ∀ r, Y.act (a ^ (k + 1)) W.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom A (k + 1)) (θ (1 ⊗ₜ[H] r))) =
      Y.act (a ^ k) W.toTestOverX (Y.cover.pullbackMap (familyTestProjHom A k)
        (θ (1 ⊗ₜ[H] actionEquiv P a r))) := by
  intro A a θ hθ
  let f := pIterationFromH M w p hp hw W ρ h₀ h₁
  let : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
  obtain ⟨ξ, hξ, hx⟩ := restrictExtension A f Y P e 1 θ hθ
  obtain ⟨η, hη, ht⟩ := tailToFull w p hp hw W h₀ h₁ Y P e 1 ξ (fun r ↦
    (hξ 1 r).trans (congrArg e.hom.toAlgHom (congrArg (· ⊗ₜ[H] r) (map_one _))))
  obtain ⟨N, hN⟩ := agreeTail A Y.cover η θ (fun r ↦ (hη r).trans (hθ r).symm)
  refine ⟨N, fun k hk r ↦ ?_⟩
  refine (congrArg (Y.act (a ^ (k + 1)) W.toTestOverX) (hx k r).symm).trans ((ht k r).trans ?_)
  rw [pow_one]
  exact congrArg (Y.act (a ^ k) W.toTestOverX) (hN k hk _)

end

/-- Paper: Complete IV.1.3.2, pp. 384–385. Applying Lemma IV.1.3.1.1 (`iv:tail`) to the finite
étale scheme of isomorphisms between `Y` and the pullback of `P_H` over the `[p]^j`-iteration
family `Fam`: there exists `j₀ : ℕ` and a tail isomorphism `θ_tail` over `Fam.tail j₀` reducing
modulo `I` to `e_T` whose restrictions to successive copies `[p]^j W` (`j ≥ j₀`) agree under the
action of `[p]`. The shift comparison is on the generators `1 ⊗ r` over the same base ring
`W`, so both restricted isomorphisms use the same base coefficients. -/
theorem pIteration_tail_iso_exists_and_shift_compat {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
    ∃ (j₀ : ℕ),
      letI : Algebra H (familyTestObj (Fam.tail j₀)).test.carrier :=
        ((tailRingHom Fam j₀).comp (pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁)).toAlgebra
      ∃ θ_tail :
        ((familyTestObj (Fam.tail j₀)).test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[(familyTestObj (Fam.tail j₀)).test.carrier]
          (Y.cover.alg (familyTestObj (Fam.tail j₀))).obj,
        (∀ (f : (familyTestObj (Fam.tail j₀)).test.carrier) (r : P_H.V.unop.obj),
          Y.cover.pullbackMap (familyTestToHorizontalHom (Fam.tail j₀)) (θ_tail (f ⊗ₜ[H] r)) =
            e_T.hom.toAlgHom
              ((familyTestToHorizontal (Fam.tail j₀)).toRingHom f ⊗ₜ[H] r)) ∧
        (∀ (k : ℕ) (r : P_H.V.unop.obj),
          let m_k : TestOverX M := (Fam.tail j₀).member k
          let m_succ : TestOverX M := (Fam.tail j₀).member (k + 1)
          let isoStep : m_succ ⟶ ⟨m_k.test, pUnit F p hp • m_k.pt⟩ :=
            ⟨𝟙 W.test, by
              change PuncturedTowerPoint.map (𝟙 W.test) ((pUnit F p hp ^ (k + 1 + j₀)) • W.pt) =
                pUnit F p hp • ((pUnit F p hp ^ (k + j₀)) • W.pt)
              rw [PuncturedTowerPoint.map_id, ← mul_smul, ← pow_succ']
              congr 2; omega⟩
          Y.act (pUnit F p hp) m_k
            (Y.cover.pullbackMap isoStep
              (Y.cover.pullbackMap (familyTestProjHom (Fam.tail j₀) (k + 1))
                (θ_tail (1 ⊗ₜ[H] r)))) =
            Y.cover.pullbackMap (familyTestProjHom (Fam.tail j₀) k)
              (θ_tail (1 ⊗ₜ[H] ((P_H.ρ (pUnit F p hp)).asHom.unop).hom.hom r))) := by
  intro A
  let a := pUnit F p hp
  let f := pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁
  let : Algebra H (familyTestObj A).test.carrier := f.toAlgebra
  obtain ⟨θ, hθ⟩ := fullExtension w p hp hp_w W hρ₀ hρ₁ Y P_H e_T
  obtain ⟨N, hN⟩ := stationary w p hp hp_w W hρ₀ hρ₁ Y P_H e_T θ hθ
  obtain ⟨η, hη, hx⟩ := restrictExtension A f Y P_H e_T N θ hθ
  refine ⟨N, η, hη, fun k r ↦ ?_⟩
  intro m s φ
  apply (Y.act (a ^ (k + N)) W.toTestOverX).injective
  refine (actStep Y W.toTestOverX a (a ^ (k + N)) (a ^ (k + 1 + N))
    (by rw [← pow_succ', show k + 1 + N = k + N + 1 by omega]) φ rfl _).symm.trans ?_
  have step (j : ℕ) (hj : j = k + N + 1) :
      Y.act (a ^ j) W.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom A j) (θ (1 ⊗ₜ[H] r))) =
      Y.act (a ^ (k + N)) W.toTestOverX (Y.cover.pullbackMap (familyTestProjHom A (k + N))
        (θ (1 ⊗ₜ[H] actionEquiv P_H a r))) := by
    subst j
    exact hN _ (Nat.le_add_left _ _) _
  exact (congrArg (Y.act (a ^ (k + 1 + N)) W.toTestOverX) (hx (k + 1) r)).trans
    ((step (k + 1 + N) (by omega)).trans (congrArg (Y.act (a ^ (k + N)) W.toTestOverX)
      (hx k (actionEquiv P_H a r)).symm))

section

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

open Filter Topology
variable {σ : ℝ}

private theorem familyMember_norm_nonneg (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a : (Fam.member i).test.carrier) : 0 ≤ Fam.memberNorm i a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem familyProduct_norm_nonneg (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) :
    0 ≤ BoundedProduct.norm Fam f :=
  (familyMember_norm_nonneg Fam 0 (f.val 0)).trans
    ((familyProduct_norm_le_iff Fam f _).mp le_rfl 0)

private theorem familyQuotient_norm_le (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) :
    quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) ≤ BoundedProduct.norm Fam f :=
  csInf_le ⟨0, fun _ ⟨g, _, hr⟩ ↦ hr.symm ▸ familyProduct_norm_nonneg Fam g⟩ ⟨f, rfl, rfl⟩

private theorem familyQuotient_exists_rep_lt (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) (ε : ℝ) (hx : quotientNorm Fam x < ε) :
    ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      BoundedProduct.norm Fam f < ε := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, ⟨f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (show {r : ℝ | ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      r = BoundedProduct.norm Fam f}.Nonempty from ⟨_, g, hg, rfl⟩) hx
  exact ⟨f, hf, hr⟩

private theorem familyProduct_norm_mul (Fam : AdmissibleFamily M ρ) (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f * g) ≤ BoundedProduct.norm Fam f * BoundedProduct.norm Fam g := by
  refine (familyProduct_norm_le_iff Fam _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul
    ((familyProduct_norm_le_iff Fam f _).mp le_rfl i)
    ((familyProduct_norm_le_iff Fam g _).mp le_rfl i) (familyMember_norm_nonneg Fam i _)
    (familyProduct_norm_nonneg Fam f))

-- When changing the normalizing radius, pull seminorms back with the reciprocal exponent.
private theorem memberMap_le (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (i : ℕ) (φ : A.member i ⟶ B.member i) {t : ℝ} (ht : 0 < t) (h : ρ ^ t = σ)
    (x : (A.member i).test.carrier) :
    B.memberNorm i (φ.hom.toRingHom x) ≤ A.memberNorm i x ^ t := by
  have ht' := inv_pos.mpr ht
  have hn := familyMember_norm_nonneg A i x
  refine Real.iSup_le (fun v ↦ ?_) (Real.rpow_nonneg hn _)
  let q := φ.hom.toRingHom
  let p : MulRingSeminorm (A.member i).test.carrier :=
    { toFun := fun y ↦ v.seminorm (q y) ^ t⁻¹
      map_zero' := by rw [map_zero, map_zero, Real.zero_rpow ht'.ne']
      map_one' := by rw [map_one, map_one, Real.one_rpow]
      map_mul' := fun y z ↦ by
        rw [map_mul, map_mul, Real.mul_rpow (apply_nonneg _ _) (apply_nonneg _ _)]
      neg' := fun y ↦ by rw [map_neg, map_neg_eq_map]
      add_le' := fun y z ↦ by
        rw [map_add]
        refine (Real.rpow_le_rpow (apply_nonneg _ _) (v.isNonarchimedean (q y) (q z)) ht'.le).trans ?_
        rcases le_total (v.seminorm (q y)) (v.seminorm (q z)) with he | he
        · rw [max_eq_right he]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (apply_nonneg _ _) _)
        · rw [max_eq_left he]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (apply_nonneg _ _) _) }
  have hpt : q ((A.member i).pt.coord 1) = (B.member i).pt.coord 1 :=
    congrArg (fun z ↦ z.coord 1) φ.map_pt
  let u : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ :=
    { seminorm := p
      continuous_seminorm := (v.continuous_seminorm.comp φ.hom.continuous_toRingHom).rpow_const
        (fun _ ↦ Or.inr ht'.le)
      le_one_on_plus := fun y hy ↦ Real.rpow_le_one (apply_nonneg _ _)
        (v.le_one_on_plus _ (φ.hom.map_mem_plus _ hy)) ht'.le
      normalized := by
        change v.seminorm (q _) ^ t⁻¹ = ρ
        rw [hpt, v.normalized, ← h, Real.rpow_rpow_inv A.hρ₀.le ht.ne'] }
  apply (Real.rpow_inv_le_iff_of_pos (apply_nonneg _ _) hn ht).mp
  exact le_csSup ((normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 x) (Set.mem_range_self u)

-- The bound on the quotient is sharp on nonzero horizontal elements by applying it to inverses.
private theorem boundaryIsometry (B : AdmissibleFamily M σ)
    (φ : HorizontalField H →+* (BoundedProduct B ⧸ vanishingIdeal B))
    (h : ∀ x, quotientNorm B (φ x) ≤ horizontalNorm H σ x) (x : HorizontalField H) :
    quotientNorm B (φ x) = horizontalNorm H σ x := by
  have h1 : quotientNorm B 1 = 1 := by
    simpa only [map_one, horizontalNorm, one_ne_zero, ite_false, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec B).2.2.1 1
  refine le_antisymm (h x) ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
  refine le_csInf ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  by_cases hx : x = 0
  · rw [horizontalNorm, ite_eq_left hx]
    exact familyProduct_norm_nonneg B g
  have hmul (f : BoundedProduct B) (hf : Ideal.Quotient.mk (vanishingIdeal B) f = φ x⁻¹) :
      1 ≤ BoundedProduct.norm B g * BoundedProduct.norm B f := by
    have hu := familyQuotient_norm_le B (g * f)
    rw [map_mul, hg, hf, ← map_mul, mul_inv_cancel₀ hx, map_one, h1] at hu
    exact hu.trans (familyProduct_norm_mul B g f)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ x⁻¹)
  have hg₀ : 0 < BoundedProduct.norm B g :=
    lt_of_le_of_ne (familyProduct_norm_nonneg B g) (fun he ↦ by
      have hu := hmul z hz
      rw [← he, zero_mul] at hu
      exact one_pos.not_ge hu)
  have hq : (BoundedProduct.norm B g)⁻¹ ≤ quotientNorm B (φ x⁻¹) := by
    refine le_csInf ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (inv_le_iff_one_le_mul₀ hg₀).mpr (by rw [mul_comm]; exact hmul f hf)
  have hnorm : horizontalNorm H σ x⁻¹ = (horizontalNorm H σ x)⁻¹ := by
    have hne : HorizontalField.toLaurentSeries H x ≠ 0 := (map_ne_zero _).mpr hx
    have horder := HahnSeries.order_mul (inv_ne_zero hne) hne
    rw [inv_mul_cancel₀ hne, HahnSeries.order_one] at horder
    rw [horizontalNorm, horizontalNorm, ite_eq_right (inv_ne_zero hx), ite_eq_right hx, map_inv₀,
      eq_neg_of_add_eq_zero_left horder.symm, zpow_neg]
  have h' := hq.trans (h x⁻¹)
  rw [hnorm] at h'
  exact (inv_le_inv₀ hg₀ (by rw [horizontalNorm, ite_eq_right hx]; exact zpow_pos B.hρ₀ _)).mp h'

private theorem memberMap_boundary (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (φ : ∀ i, A.member i ⟶ B.member i) {t : ℝ} (ht : 0 < t) (h : ρ ^ t = σ)
    (q : BoundedProduct A →+* BoundedProduct B)
    (hq : ∀ x i, (q x).val i = (φ i).hom.toRingHom (x.val i))
    (hqn : ∀ x, BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x ^ t)
    (x : FamilyTestRing A) :
    familyBoundaryMap B ((familyTestToHorizontal A).toRingHom x) =
      Ideal.Quotient.mk (vanishingIdeal B) (q x.val) := by
  have hi (y : BoundedProduct A) (hy : y ∈ vanishingIdeal A) : q y ∈ vanishingIdeal B := by
    have hl : Tendsto (fun i ↦ A.memberNorm i (y.val i)) cofinite (𝓝 0) := hy
    have hs := hl.rpow_const (p := t) (Or.inr ht.le)
    rw [Real.zero_rpow ht.ne'] at hs
    exact squeeze_zero' (Eventually.of_forall fun i ↦ familyMember_norm_nonneg B i ((q y).val i))
      (Eventually.of_forall fun i ↦ by rw [hq]; exact memberMap_le A B i (φ i) ht h _) hs
  let Q := Ideal.Quotient.lift (vanishingIdeal A) ((Ideal.Quotient.mk (vanishingIdeal B)).comp q)
    (fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hi y hy))
  have hm (y : BoundedProduct A) : Q (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (q y) :=
    Ideal.Quotient.lift_mk _ _ _
  let ψ := Q.comp (familyBoundaryMap A)
  have hle (y : HorizontalField H) : quotientNorm B (ψ y) ≤ horizontalNorm H σ y := by
    have he : horizontalNorm H σ y = horizontalNorm H ρ y ^ t := by
      by_cases hy : y = 0
      · rw [horizontalNorm, horizontalNorm, ite_eq_left hy, ite_eq_left hy, Real.zero_rpow ht.ne']
      rw [horizontalNorm, horizontalNorm, ite_eq_right hy, ite_eq_right hy, ← h,
        Real.rpow_zpow_comm A.hρ₀.le]
    rw [he]
    apply le_of_forall_gt
    intro b hb
    have h₀ : 0 ≤ horizontalNorm H ρ y := by
      unfold horizontalNorm
      split
      · exact le_rfl
      · exact (zpow_pos A.hρ₀ _).le
    have hb' := (Real.rpow_nonneg h₀ t).trans_lt hb
    have hlt := (Real.lt_rpow_inv_iff_of_pos h₀ hb'.le ht).mpr hb
    obtain ⟨f, hf, hf'⟩ := familyQuotient_exists_rep_lt A (familyBoundaryMap A y) _
      (((familyBoundaryMap_spec A).2.2.1 y).trans_lt hlt)
    change quotientNorm B (Q (familyBoundaryMap A y)) < b
    rw [← hf, hm]
    exact ((familyQuotient_norm_le B _).trans (hqn f)).trans_lt
      ((Real.lt_rpow_inv_iff_of_pos (familyProduct_norm_nonneg A _) hb'.le ht).mp hf')
  have he : ψ = familyBoundaryMap B := by
    refine (existsUnique_familyBoundaryMap B).unique ⟨?_, ?_, boundaryIsometry B ψ hle⟩
      ⟨(familyBoundaryMap_spec B).1, (familyBoundaryMap_spec B).2.1, (familyBoundaryMap_spec B).2.2.1⟩
    · dsimp only [ψ]
      rw [RingHom.comp_apply, (familyBoundaryMap_spec A).1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        (hq _ i).trans (congrArg (fun z ↦ z.coord 1) (φ i).map_pt)))
    · intro b
      dsimp only [ψ]
      rw [RingHom.comp_apply, (familyBoundaryMap_spec A).2.1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        (hq _ i).trans (RingHom.congr_fun (φ i).hom.commutes b)))
  rw [← he]
  exact (congrArg Q ((familyTestToHorizontal_spec A).1 x)).trans (hm _)

private theorem memberMap (A : AdmissibleFamily M ρ) (B : AdmissibleFamily M σ)
    (φ : ∀ i, A.member i ⟶ B.member i) :
    ∃ ψ : familyTestObj A ⟶ familyTestObj B,
      ψ ≫ familyTestToHorizontalHom B = familyTestToHorizontalHom A ∧
      ∀ i, ψ ≫ familyTestProjHom B i = familyTestProjHom A i ≫ φ i := by
  let t := Real.log σ / Real.log ρ
  have hr := Real.log_neg A.hρ₀ A.hρ₁
  have ht : 0 < t := div_pos_of_neg_of_neg (Real.log_neg B.hρ₀ B.hρ₁) hr
  have h : ρ ^ t = σ := by
    rw [Real.rpow_def_of_pos A.hρ₀, mul_div_cancel₀ _ hr.ne, Real.exp_log B.hρ₀]
  have hn (x : BoundedProduct A) (i : ℕ) :
      B.memberNorm i ((φ i).hom.toRingHom (x.val i)) ≤ BoundedProduct.norm A x ^ t :=
    (memberMap_le A B i (φ i) ht h _).trans (Real.rpow_le_rpow (familyMember_norm_nonneg A i _)
      ((familyProduct_norm_le_iff A x _).mp le_rfl i) ht.le)
  let q : BoundedProduct A →+* BoundedProduct B :=
    { toFun := fun x ↦ ⟨fun i ↦ (φ i).hom.toRingHom (x.val i), _, hn x⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (φ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (φ i).hom.toRingHom)
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (φ i).hom.toRingHom (x.val i) (y.val i))
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (φ i).hom.toRingHom (x.val i) (y.val i)) }
  have hq (x) : BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x ^ t :=
    (familyProduct_norm_le_iff B _ _).mpr (hn x)
  have he := memberMap_boundary A B φ ht h q (fun _ _ ↦ rfl) hq
  let f : FamilyTestRing A →+* FamilyTestRing B :=
    (q.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring B)
      (fun x ↦ ⟨_, he x⟩)
  let ψ : familyTest A ⟶ familyTest B :=
    { toRingHom := f
      map_mem_plus := liftPlus f (fun i ↦ ⟨(φ i).hom, fun _ ↦ rfl⟩)
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        RingHom.congr_fun (φ i).hom.commutes b))
      continuous_toRingHom := by
        apply continuous_of_continuousAt_zero f.toAddMonoidHom
        change Tendsto f (𝓝 0) (𝓝 (f 0))
        rw [map_zero, (familyRing_nhds_basis B).tendsto_right_iff]
        intro ε hε
        filter_upwards [(familyRing_nhds_basis A).mem_of_mem (Real.rpow_pos_of_pos hε t⁻¹)] with x hx
        exact (hq x.val).trans_lt ((Real.lt_rpow_inv_iff_of_pos
          (familyProduct_norm_nonneg A _) hε.le ht).mp hx) }
  have hpt : (familyTestObj A).pt.map ψ = (familyTestObj B).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ familyRing_ext _ fun i ↦ ?_)
    exact (congrArg (φ i).hom.toRingHom (congrArg (fun z ↦ z.coord n) ((familyTestObj_spec A).1 i))).trans
      ((congrArg (fun z ↦ z.coord n) (φ i).map_pt).trans
        (congrArg (fun z ↦ z.coord n) ((familyTestObj_spec B).1 i)).symm)
  refine ⟨⟨ψ, hpt⟩, TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun x ↦ ?_)),
    fun _ ↦ TestOverX.Hom.ext (UniformTateTest.Hom.ext rfl)⟩
  exact (familyBoundaryMap_spec B).2.2.2 (((familyTestToHorizontal_spec B).1 (f x)).trans (he x).symm)

-- Compare two extensions on a common family, allowing both the radius and the test to change.
private theorem compareLocal {σ : ℝ} (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) {W V : InvertibleLogTest M w}
    (φ : LocalTestOverX.Hom W.toLocalTestOverX V.toLocalTestOverX)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hs₀ : 0 < σ) (hs₁ : σ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    let B := pIterationFamily M w p hp hw V σ hs₀ hs₁
    letI : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
    letI : Algebra H (familyTestObj B).test.carrier := (pIterationFromH M w p hp hw V σ hs₀ hs₁).toAlgebra
    ∀ (θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj)
      (η : ((familyTestObj B).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj B).test.carrier]
      (Y.cover.alg (familyTestObj B)).obj),
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom B) (η (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ N, ∀ k : ℕ, N ≤ k → ∀ r, Y.cover.pullbackMap φ.toHom
      (Y.act (pUnit F p hp ^ k) W.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom A k) (θ (1 ⊗ₜ[H] r)))) =
      Y.act (pUnit F p hp ^ k) V.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom B k) (η (1 ⊗ₜ[H] r))) := by
  intro A B θ η hθ hη
  let : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
  let : Algebra H (familyTestObj B).test.carrier := (pIterationFromH M w p hp hw V σ hs₀ hs₁).toAlgebra
  let τ (i : ℕ) : A.member i ⟶ B.member i := scalarEndoMap M (pUnit F p hp ^ i) φ.toHom
  obtain ⟨ψ, hb, hi⟩ := memberMap A B τ
  have hψ (b : H) : ψ.hom.toRingHom (algebraMap H (familyTestObj A).test.carrier b) =
      algebraMap H (familyTestObj B).test.carrier b := by
    apply familyRing_ext B
    intro i
    exact (congrArg (fun z ↦ z.hom.toRingHom (algebraMap H (familyTestObj A).test.carrier b))
      (hi i)).trans (RingHom.congr_fun φ.comm_toK (algebraMap H (w.adicCompletion H) b))
  let ζ := pullIso Y.cover ψ hψ θ
  have hz (r) : Y.cover.pullbackMap (familyTestToHorizontalHom B) (ζ (1 ⊗ₜ[H] r)) =
      Y.cover.pullbackMap (familyTestToHorizontalHom B) (η (1 ⊗ₜ[H] r)) := by
    erw [pullIso_one, pbComp, hb, hθ, hη]
  obtain ⟨N, hN⟩ := agreeTail B Y.cover ζ η hz
  refine ⟨N, fun k hk r ↦ ?_⟩
  refine (Y.act_natural (pUnit F p hp ^ k) φ.toHom _).symm.trans ?_
  apply congrArg (Y.act (pUnit F p hp ^ k) V.toTestOverX)
  refine Eq.trans ?_ (hN k hk r)
  erw [pullIso_one, pbComp, pbComp, hi k]
  rfl

private theorem stableIso (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    let a := pUnit F p hp
    letI : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
    letI : Algebra H W.test.carrier := W.instAlgebraH
    ∀ θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ (η : (W.test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[W.test.carrier] (Y.cover.alg W.toTestOverX).obj)
      (N : ℕ), ∀ k, N ≤ k → ∀ r, Y.act (a ^ k) W.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom A k) (θ (1 ⊗ₜ[H] r))) =
      η (1 ⊗ₜ[H] actionEquiv P (a ^ k) r) := by
  intro A a θ hθ
  let : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
  let : Algebra H W.test.carrier := W.instAlgebraH
  obtain ⟨N, hN⟩ := stationary w p hp hw W h₀ h₁ Y P e θ hθ
  let ε := actionEquiv P (a ^ N)
  let π : familyTestObj A ⟶ (⟨W.test, (a ^ N) • W.pt⟩ : TestOverX M) := familyTestProjHom A N
  let η := (Algebra.TensorProduct.congr (AlgEquiv.refl : W.test.carrier ≃ₐ[W.test.carrier] W.test.carrier)
    ε.symm).trans ((pullIso Y.cover π (fun _ ↦ rfl) θ).trans (Y.act (a ^ N) W.toTestOverX))
  refine ⟨η, N, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro r
    refine (congrArg (Y.act (a ^ N) W.toTestOverX) (pullIso_one Y.cover π (fun _ ↦ rfl) θ r)).symm.trans ?_
    change _ = η (1 ⊗ₜ[H] ε r)
    simp only [η, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.symm_apply_apply]
  | succ k hk ih =>
    intro r
    refine (hN k hk r).trans ((ih _).trans ?_)
    rw [pow_succ' a k, actionMul]

end

/-- Paper: Complete IV.1.3.2, p. 385 ("We may therefore pull the isomorphism back to `W` by `[p]^j`
for any sufficiently large `j`. The result is independent of `j`"). Existence and uniqueness of the
canonical `W`-algebra isomorphism `W ⊗_H P_H ≃ₐ[W] Y(W)` on any uniform affinoid or complete valued
field `W` over `K = H_w` on which `ℓ(h)` is invertible. -/
theorem existsUnique_invertibleLogIso {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    ∃! θ_W :
      (W.test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[W.test.carrier]
        (Y.cover.alg W.toTestOverX).obj,
      ∀ (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1),
        let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
        ∀ (j₀ : ℕ),
          letI : Algebra H (familyTestObj (Fam.tail j₀)).test.carrier :=
            ((tailRingHom Fam j₀).comp (pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁)).toAlgebra
          ∀ (θ_tail :
              ((familyTestObj (Fam.tail j₀)).test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[(familyTestObj (Fam.tail j₀)).test.carrier]
                (Y.cover.alg (familyTestObj (Fam.tail j₀))).obj),
            (∀ (f : (familyTestObj (Fam.tail j₀)).test.carrier) (r : P_H.V.unop.obj),
              Y.cover.pullbackMap (familyTestToHorizontalHom (Fam.tail j₀)) (θ_tail (f ⊗ₜ[H] r)) =
                e_T.hom.toAlgHom
                  ((familyTestToHorizontal (Fam.tail j₀)).toRingHom f ⊗ₜ[H] r)) →
            ∃ N : ℕ, ∀ (k : ℕ), N ≤ k →
              ∀ (f : (familyTestObj (Fam.tail j₀)).test.carrier) (r : P_H.V.unop.obj),
                Y.act (pUnit F p hp ^ (k + j₀)) W.toTestOverX
                  (Y.cover.pullbackMap (familyTestProjHom (Fam.tail j₀) k) (θ_tail (f ⊗ₜ[H] r))) =
                  θ_W ((familyTestProj (Fam.tail j₀) k).toRingHom f ⊗ₜ[H]
                    ((P_H.ρ (pUnit F p hp ^ (k + j₀))).asHom.unop).hom.hom r) := by
  let : Algebra H W.test.carrier := W.instAlgebraH
  let a := pUnit F p hp
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1 : ℝ)/2 < 1 := by norm_num
  obtain ⟨θ, hθ⟩ := fullExtension w p hp hp_w W h₀ h₁ Y P_H e_T
  obtain ⟨η, N, hN⟩ := stableIso w p hp hp_w W h₀ h₁ Y P_H e_T θ hθ
  refine ⟨η, ?_, ?_⟩
  · intro ρ hρ₀ hρ₁ A n ξ hξ
    let : Algebra H (familyTestObj (A.tail n)).test.carrier :=
      ((tailRingHom A n).comp (pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁)).toAlgebra
    obtain ⟨ζ, hz, ht⟩ := tailToFull w p hp hp_w W hρ₀ hρ₁ Y P_H e_T n ξ (fun r ↦
      (hξ 1 r).trans (congrArg e_T.hom.toAlgHom (congrArg (· ⊗ₜ[H] r) (map_one _))))
    obtain ⟨J, hJ⟩ := compareLocal w p hp hp_w (W := W) (V := W) (𝟙 W.toLocalTestOverX)
      hρ₀ hρ₁ h₀ h₁ Y P_H e_T ζ θ hz hθ
    refine ⟨max J N, fun k hk f r ↦ ?_⟩
    have he := hJ k ((le_max_left _ _).trans hk) (actionEquiv P_H (a ^ n) r)
    erw [Y.cover.pullbackMap_id, RingHom.id_apply] at he
    have hu := (ht k r).trans (he.trans (hN k ((le_max_right _ _).trans hk) _))
    have ha : actionEquiv P_H (a ^ (k + n)) r =
        actionEquiv P_H (a ^ k) (actionEquiv P_H (a ^ n) r) := by
      rw [pow_add, mul_comm, actionMul]
    let d : W.test.carrier := (familyTestProj (A.tail n) k).toRingHom f
    erw [isoTensor ξ, pbSmul, map_smul (Y.act (a ^ (k + n)) W.toTestOverX) d, isoTensor η]
    exact congrArg (d • ·)
      (hu.trans (congrArg η (congrArg (fun y ↦ 1 ⊗ₜ[H] y) ha.symm)))
  · intro ξ hξ
    obtain ⟨ζ, hζ, hx⟩ := restrictExtension _ _ Y P_H e_T 0 θ hθ
    obtain ⟨J, hJ⟩ := hξ _ h₀ h₁ 0 ζ hζ
    let k := max J N
    apply isoExt
    intro r
    obtain ⟨s, rfl⟩ := (actionEquiv P_H (a ^ k)).surjective r
    have hu := hJ k (le_max_left _ _) 1 s
    erw [map_one] at hu
    exact hu.symm.trans ((congrArg (Y.act (a ^ k) W.toTestOverX) (hx k s)).trans
      (hN k (le_max_right _ _) s))

/-- Paper: Complete IV.1.3.2, p. 385. The canonical `W`-algebra isomorphism
`W ⊗_H P_H ≃ₐ[W] Y(W)` on any uniform affinoid or complete valued field `W` over `K = H_w`
in the locus where `ℓ(h)` is invertible, extending the horizontal identification `e_T`. -/
def invertibleLogIso {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    (W.test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[W.test.carrier]
      (Y.cover.alg W.toTestOverX).obj :=
  (existsUnique_invertibleLogIso M w p hp hp_w Y P_H e_T W).exists.choose

/-- Characterization of `invertibleLogIso` as the `[p]^j`-pullback of any tail isomorphism
extending `e_T` over `Fam = pIterationFamily`, independent of `j ≫ 0` and `ρ ∈ (0, 1)`. -/
theorem invertibleLogIso_spec {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (j₀ : ℕ) :
    let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra H (familyTestObj (Fam.tail j₀)).test.carrier :=
      ((tailRingHom Fam j₀).comp (pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁)).toAlgebra
    ∀ (θ_tail :
        ((familyTestObj (Fam.tail j₀)).test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[(familyTestObj (Fam.tail j₀)).test.carrier]
          (Y.cover.alg (familyTestObj (Fam.tail j₀))).obj),
      (∀ (f : (familyTestObj (Fam.tail j₀)).test.carrier) (r : P_H.V.unop.obj),
        Y.cover.pullbackMap (familyTestToHorizontalHom (Fam.tail j₀)) (θ_tail (f ⊗ₜ[H] r)) =
          e_T.hom.toAlgHom
            ((familyTestToHorizontal (Fam.tail j₀)).toRingHom f ⊗ₜ[H] r)) →
      ∃ N : ℕ, ∀ (k : ℕ), N ≤ k →
        ∀ (f : (familyTestObj (Fam.tail j₀)).test.carrier) (r : P_H.V.unop.obj),
          Y.act (pUnit F p hp ^ (k + j₀)) W.toTestOverX
            (Y.cover.pullbackMap (familyTestProjHom (Fam.tail j₀) k) (θ_tail (f ⊗ₜ[H] r))) =
            invertibleLogIso M w p hp hp_w Y P_H e_T W
              ((familyTestProj (Fam.tail j₀) k).toRingHom f ⊗ₜ[H]
                ((P_H.ρ (pUnit F p hp ^ (k + j₀))).asHom.unop).hom.hom r) :=
  (existsUnique_invertibleLogIso M w p hp hp_w Y P_H e_T W).exists.choose_spec ρ hρ₀ hρ₁ j₀

section

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem fullSpec (w : HeightOneSpectrum (𝓞 H)) (p : ℕ) (hp : p.Prime)
    (hw : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w)
    (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (Y : EquivariantFiniteEtaleCover M)
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P) :
    let A := pIterationFamily M w p hp hw W ρ h₀ h₁
    letI : Algebra H (familyTestObj A).test.carrier := (pIterationFromH M w p hp hw W ρ h₀ h₁).toAlgebra
    letI : Algebra H W.test.carrier := W.instAlgebraH
    ∀ θ : ((familyTestObj A).test.carrier ⊗[H] P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
      (Y.cover.alg (familyTestObj A)).obj,
      (∀ r, Y.cover.pullbackMap (familyTestToHorizontalHom A) (θ (1 ⊗ₜ[H] r)) =
        e.hom.toAlgHom (1 ⊗ₜ[H] r)) →
    ∃ N, ∀ k : ℕ, N ≤ k → ∀ r, Y.act (pUnit F p hp ^ k) W.toTestOverX
        (Y.cover.pullbackMap (familyTestProjHom A k) (θ (1 ⊗ₜ[H] r))) =
      invertibleLogIso M w p hp hw Y P e W (1 ⊗ₜ[H] actionEquiv P (pUnit F p hp ^ k) r) := by
  intro A θ hθ
  obtain ⟨ζ, hζ, hx⟩ := restrictExtension _ _ Y P e 0 θ hθ
  obtain ⟨N, hN⟩ := invertibleLogIso_spec M w p hp hw Y P e W ρ h₀ h₁ 0 ζ hζ
  refine ⟨N, fun k hk r ↦ ?_⟩
  have hu := hN k hk 1 r
  erw [map_one] at hu
  exact (congrArg (Y.act (pUnit F p hp ^ k) W.toTestOverX) (hx k r).symm).trans hu

private theorem actComm (Y : EquivariantFiniteEtaleCover M) (W : TestOverX M) (a b : Fˣ)
    {U : TestOverX M}
    (φ : U ⟶ ⟨W.test, b • a • W.pt⟩) (ψ : U ⟶ ⟨W.test, a • b • W.pt⟩)
    (h : φ.hom.toRingHom = ψ.hom.toRingHom) (x : (Y.cover.alg U).obj) :
    Y.act a W (Y.act b ⟨W.test, a • W.pt⟩ (Y.cover.pullbackMap φ x)) =
      Y.act b W (Y.act a ⟨W.test, b • W.pt⟩ (Y.cover.pullbackMap ψ x)) := by
  let q := φ ≫ (scalarEndoMulIso M b a W).inv
  let t : (⟨W.test, (b * a) • W.pt⟩ : TestOverX M) ⟶ ⟨W.test, a • b • W.pt⟩ :=
    ⟨𝟙 W.test, by rw [PuncturedTowerPoint.map_id, mul_comm, mul_smul]⟩
  have he := (actStep Y W b a (b*a) rfl (scalarEndoMulIso M b a W).hom rfl
    (Y.cover.pullbackMap q x)).symm.trans
      (actStep Y W a b (b*a) (mul_comm _ _) t rfl (Y.cover.pullbackMap q x))
  rw [pbComp, pbComp, show q ≫ (scalarEndoMulIso M b a W).hom = φ from
    TestOverX.Hom.ext (UniformTateTest.Hom.ext rfl),
    show q ≫ t = ψ from TestOverX.Hom.ext (UniformTateTest.Hom.ext h)] at he
  exact he

end

/-- Paper: Complete IV.1.3.2, p. 385 ("This construction commutes with restriction"). For any
morphism `φ : W₁ ⟶ W₂` of local tests over `K = H_w` in the invertible-log locus, `invertibleLogIso`
commutes with `Y.cover.pullbackMap φ.toHom`. -/
theorem invertibleLogIso_natural {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    {W₁ W₂ : InvertibleLogTest M w} (φ : LocalTestOverX.Hom W₁.toLocalTestOverX W₂.toLocalTestOverX)
    (b : W₁.test.carrier) (r : P_H.V.unop.obj) :
    letI : Algebra H W₁.test.carrier := W₁.instAlgebraH
    letI : Algebra H W₂.test.carrier := W₂.instAlgebraH
    Y.cover.pullbackMap φ.toHom
        (invertibleLogIso M w p hp hp_w Y P_H e_T W₁ (b ⊗ₜ[H] r)) =
      invertibleLogIso M w p hp hp_w Y P_H e_T W₂ (φ.hom.toRingHom b ⊗ₜ[H] r) := by
  let : Algebra H W₁.test.carrier := W₁.instAlgebraH
  let : Algebra H W₂.test.carrier := W₂.instAlgebraH
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1 : ℝ)/2 < 1 := by norm_num
  obtain ⟨θ, hθ⟩ := fullExtension w p hp hp_w W₁ h₀ h₁ Y P_H e_T
  obtain ⟨η, hη⟩ := fullExtension w p hp hp_w W₂ h₀ h₁ Y P_H e_T
  obtain ⟨N, hN⟩ := fullSpec w p hp hp_w W₁ h₀ h₁ Y P_H e_T θ hθ
  obtain ⟨J, hJ⟩ := fullSpec w p hp hp_w W₂ h₀ h₁ Y P_H e_T η hη
  obtain ⟨K, hK⟩ := compareLocal w p hp hp_w (W := W₁) (V := W₂) φ
    h₀ h₁ h₀ h₁ Y P_H e_T θ η hθ hη
  let k := max N (max J K)
  obtain ⟨s, rfl⟩ := (actionEquiv P_H (pUnit F p hp ^ k)).surjective r
  erw [isoTensor, pbSmul, isoTensor (invertibleLogIso M w p hp hp_w Y P_H e_T W₂)]
  exact congrArg (φ.hom.toRingHom b • ·)
    ((congrArg (Y.cover.pullbackMap φ.toHom) (hN k (le_max_left _ _) s).symm).trans
      ((hK k (by unfold k; omega) s).trans (hJ k (by unfold k; omega) s)))

/-- Paper: Complete IV.1.3.2, p. 385 ("It commutes also with `[a]`, `a ∈ D`, since replacing `x`
by `[a]x` multiplies the logarithm by `a`"). For every `a ∈ D = Fˣ`, `invertibleLogIso`
intertwines the `D`-action on `Y` with the `D`-action on `P_H`. -/
theorem invertibleLogIso_equivariant {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w) (a : Fˣ) (b : W.test.carrier) (r : P_H.V.unop.obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra H (W.scalarAct a).test.carrier := (W.scalarAct a).instAlgebraH
    Y.act a W.toTestOverX
        (invertibleLogIso M w p hp hp_w Y P_H e_T (W.scalarAct a)
          ((b : (W.scalarAct a).test.carrier) ⊗ₜ[H] r)) =
      invertibleLogIso M w p hp hp_w Y P_H e_T W
        (b ⊗ₜ[H] ((P_H.ρ a).asHom.unop).hom.hom r) := by
  let : Algebra H W.test.carrier := W.instAlgebraH
  let : Algebra H (W.scalarAct a).test.carrier := (W.scalarAct a).instAlgebraH
  have h₀ : (0 : ℝ) < 1/2 := by norm_num
  have h₁ : (1 : ℝ)/2 < 1 := by norm_num
  let A := pIterationFamily M w p hp hp_w (W.scalarAct a) (1/2) h₀ h₁
  let B := pIterationFamily M w p hp hp_w W (1/2) h₀ h₁
  let : Algebra H (familyTestObj A).test.carrier :=
    (pIterationFromH M w p hp hp_w (W.scalarAct a) (1/2) h₀ h₁).toAlgebra
  let : Algebra H (familyTestObj B).test.carrier :=
    (pIterationFromH M w p hp hp_w W (1/2) h₀ h₁).toAlgebra
  obtain ⟨θ, hθ⟩ := fullExtension w p hp hp_w (W.scalarAct a) h₀ h₁ Y P_H e_T
  obtain ⟨φ, hb, hi⟩ := scalarBridge w p hp hp_w W a A (fun _ ↦ rfl)
  have hφ (z : H) : φ.hom.toRingHom (algebraMap H (familyTestObj A).test.carrier z) =
      algebraMap H (familyTestObj B).test.carrier z := by
    apply familyRing_ext B
    exact fun i ↦ RingHom.congr_fun (eq_of_heq (hi i)) _
  obtain ⟨η, hη, ht⟩ := rescale Y P_H e_T _ B a φ hb hφ θ hθ
  obtain ⟨N, hN⟩ := fullSpec w p hp hp_w (W.scalarAct a) h₀ h₁ Y P_H e_T θ hθ
  obtain ⟨J, hJ⟩ := fullSpec w p hp hp_w W h₀ h₁ Y P_H e_T η hη
  let k := max N J
  let d := pUnit F p hp ^ k
  obtain ⟨s, rfl⟩ := (actionEquiv P_H d).surjective r
  have he := actComm Y W.toTestOverX a d (familyTestProjHom A k)
    (φ ≫ scalarEndoMap M a (familyTestProjHom B k)) (eq_of_heq (hi k)).symm (θ (1 ⊗ₜ[H] s))
  have ha : actionEquiv P_H d (actionEquiv P_H a s) =
      actionEquiv P_H a (actionEquiv P_H d s) := by
    rw [← actionMul, ← actionMul, mul_comm]
  erw [isoTensor, map_smul (Y.act a W.toTestOverX) b,
    isoTensor (invertibleLogIso M w p hp hp_w Y P_H e_T W)]
  refine congrArg (b • ·) ?_
  refine (congrArg (Y.act a W.toTestOverX) (hN k (le_max_left _ _) s).symm).trans (he.trans ?_)
  refine (congrArg (Y.act d W.toTestOverX) (ht k s)).trans ((hJ k (le_max_right _ _) _).trans ?_)
  exact congrArg (invertibleLogIso M w p hp hp_w Y P_H e_T W)
    (congrArg (fun x ↦ 1 ⊗ₜ[H] x) ha)

/-- Paper: Complete IV.1.3.2, p. 385. Over a subsingleton local test the two
algebras have a unique isomorphism, since both are algebras over the zero ring. -/
theorem subsingletonLocalTestIso {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (W : LocalTestOverX M w) (hW : Subsingleton W.test.carrier) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    ∃! _ : (W.test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[W.test.carrier]
        (Y.cover.alg W.toTestOverX).obj, True := by
  let : Algebra H W.test.carrier := W.instAlgebraH
  let : Subsingleton W.test.carrier := hW
  let : Subsingleton (W.test.carrier ⊗[H] P_H.V.unop.obj) :=
    Algebra.subsingleton W.test.carrier _
  let : Subsingleton (Y.cover.alg W.toTestOverX).obj :=
    Algebra.subsingleton W.test.carrier _
  let f : (W.test.carrier ⊗[H] P_H.V.unop.obj) →ₐ[W.test.carrier]
      (Y.cover.alg W.toTestOverX).obj :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  have hf : Function.Bijective f :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩
  exact ⟨AlgEquiv.ofBijective f hf, trivial, fun e _ ↦ AlgEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The zero-ring test lies in the invertible-log locus, where it has a unique
tower point and the logarithm is a unit. -/
theorem exists_subsingletonLocalLogTest {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H)) :
    ∃ W : LocalTestOverX M w, Subsingleton W.test.carrier ∧
      IsUnit (evalIdealLog W (W.pt.coord 1)) := by
  let zeroMap (R : Type u) [CommRing R] : R →+* PUnit.{u + 1} :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  let : Huber.IsTateRing PUnit.{u + 1} :=
    { exists_isPseudoUniformizer :=
        ⟨0, Huber.isPseudoUniformizer_iff.mpr
          ⟨Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ isUnit_one, IsTopologicallyNilpotent.zero⟩⟩ }
  let S : UniformTateTest (𝓞 H) :=
    { carrier := PUnit.{u + 1}
      plus := ⊤
      isOpen_plus := by rw [Subring.coe_top]; exact isOpen_univ
      le_powerBounded := fun x _ ↦ Subsingleton.elim (0 : PUnit.{u + 1}) x ▸
        (Huber.powerBoundedSubring PUnit.{u + 1}).zero_mem
      isIntegrallyClosed_plus := fun _ _ ↦ Subring.mem_top _
      algebraMapB := zeroMap (𝓞 H)
      map_mem_plus := fun _ ↦ Subring.mem_top _ }
  let x : PuncturedTowerPoint M.action S :=
    { coord := fun _ ↦ 0
      isTopologicallyNilpotent := fun _ ↦ IsTopologicallyNilpotent.zero
      compat := fun _ _ ↦ Subsingleton.elim _ _
      punctured := Subsingleton.elim _ _ }
  let W : LocalTestOverX M w :=
    { test := S
      pt := x
      toK := zeroMap (w.adicCompletion H)
      continuous_toK := continuous_const
      toK_map_plus := fun _ _ ↦ Subring.mem_top _
      toK_comp_algebraMapB := RingHom.ext fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨W, inferInstanceAs (Subsingleton PUnit.{u + 1}),
    Subsingleton.elim (1 : PUnit.{u + 1}) (evalIdealLog W (W.pt.coord 1)) ▸ isUnit_one⟩

/-- Paper: Complete IV.1.3.2, p. 385. The local identification on the
invertible-log locus, with the unique zero-ring isomorphism on an empty test. -/
def invertibleLogIsoOnLocalTest {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : LocalTestOverX M w) (hlog : IsUnit (evalIdealLog W (W.pt.coord 1))) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    (W.test.carrier ⊗[H] P_H.V.unop.obj) ≃ₐ[W.test.carrier]
      (Y.cover.alg W.toTestOverX).obj :=
  letI := Classical.propDecidable (Nontrivial W.test.carrier)
  if h : Nontrivial W.test.carrier then
    invertibleLogIso M w p hp hp_w Y P_H e_T ⟨W, h, hlog⟩
  else
    (subsingletonLocalTestIso Y P_H W (not_nontrivial_iff_subsingleton.mp h)).exists.choose

/-- On a nonempty invertible-log test, the local identification agrees with the one
constructed by specialization from the iteration family. -/
theorem invertibleLogIsoOnLocalTest_eq {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (W : InvertibleLogTest M w) :
    invertibleLogIsoOnLocalTest M w p hp hp_w Y P_H e_T W.toLocalTestOverX W.isUnit_log_h =
      invertibleLogIso M w p hp hp_w Y P_H e_T W := by
  rw [invertibleLogIsoOnLocalTest, dite_eq_left W.nontrivial]

section

private def globalIsoApp {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {Y Z : EquivariantFiniteEtaleCover M} (e : Y ≅ Z) (U : TestOverX M) :
    (Z.cover.alg U).obj ≃ₐ[U.test.carrier] (Y.cover.alg U).obj :=
  AlgEquiv.ofAlgHom (e.hom.toCoverHom.app U) (e.inv.toCoverHom.app U)
    (congrArg (fun f : Y ⟶ Y ↦ f.toCoverHom.app U) e.hom_inv_id)
    (congrArg (fun f : Z ⟶ Z ↦ f.toCoverHom.app U) e.inv_hom_id)

variable {R K A C : Type*} [CommRing R] [Field K] [CommRing A] [CommRing C]
variable [Algebra R K] [Algebra R A] [Algebra K C] [Algebra R C] [IsScalarTower R K C]

-- Descend the horizontal coefficient isomorphism by faithful flatness, then extend it to a family.
private def coefficientMap (S : Type*) [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower R K S] (ι : A →ₐ[R] C) :
    S ⊗[R] A →ₐ[S] S ⊗[K] C :=
  (Algebra.TensorProduct.lTensor S (AlgHom.liftEquiv R K A C ι)).comp
    (Algebra.TensorProduct.cancelBaseChange R K S S A).symm.toAlgHom

private theorem coefficientMap_tmul (S : Type*) [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower R K S] (ι : A →ₐ[R] C) (a : S) (r : A) :
    coefficientMap (K := K) S ι (a ⊗ₜ[R] r) = a ⊗ₜ[K] ι r := by
  rw [coefficientMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.liftEquiv_tmul, one_smul]

private theorem coefficientMap_reflects_bijective {L : Type*} [CommRing L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.FaithfullyFlat K L]
    (ι : A →ₐ[R] C) (h : Function.Bijective (coefficientMap (K := K) L ι)) :
    Function.Bijective (AlgHom.liftEquiv R K A C ι) := by
  let f : K ⊗[R] A →ₐ[K] C := AlgHom.liftEquiv R K A C ι
  apply (LinearMap.baseChange_bijective_iff (R := K) (A := L) (f := f.toLinearMap)).mp
  let cancel := Algebra.TensorProduct.cancelBaseChange R K L L A
  have hl := h.comp cancel.bijective
  convert hl using 1
  funext z
  change f.toLinearMap.baseChange L z = (Algebra.TensorProduct.lTensor L f) (cancel.symm (cancel z))
  rw [AlgEquiv.symm_apply_apply]
  rfl

private theorem coefficientMap_preserves_bijective (S : Type*) [CommRing S]
    [Algebra R S] [Algebra K S] [IsScalarTower R K S] (ι : A →ₐ[R] C)
    (h : Function.Bijective (AlgHom.liftEquiv R K A C ι)) :
    Function.Bijective (coefficientMap (K := K) S ι) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (AlgEquiv.ofBijective (AlgHom.liftEquiv R K A C ι) h)).bijective.comp
    (Algebra.TensorProduct.cancelBaseChange R K S S A).symm.bijective

end

/-- Paper: Complete IV.1.3.2, p. 385 ("It proves uniqueness for the restriction of any global
equivariant identification"). If `P_B` is a finite étale `B = 𝓞_H`-scheme with `D`-action whose
generic fibre over `H` is identified with `P_H` via `ι_H`, and `e : Y ≅ pullbackToQuotient P_B`
is any global `D`-equivariant isomorphism in `FEt(𝒳)` whose restriction to `T` agrees with `e_T`,
then on every local test in the invertible-log locus the restriction of `e`
coincides with the canonical local identification. -/
theorem invertibleLogIso_eq_global_restriction {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (Y : EquivariantFiniteEtaleCover M)
    (P_B : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ)
    (P_H : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (e_T : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P_H)
    (ι_H : P_B.V.unop.obj →+* P_H.V.unop.obj)
    (hι_alg : ∀ b : 𝓞 H,
      ι_H (algebraMap (𝓞 H) P_B.V.unop.obj b) =
        algebraMap H P_H.V.unop.obj (algebraMap (𝓞 H) H b))
    (hι_act : ∀ (a : Fˣ) (s : P_B.V.unop.obj),
      ι_H (((P_B.ρ a).asHom.unop).hom.hom s) = ((P_H.ρ a).asHom.unop).hom.hom (ι_H s))
    (e : Y ≅ (pullbackToQuotient M).obj P_B)
    (he_T : ∀ (f : (horizontalTestObj M).test.carrier) (s : P_B.V.unop.obj),
      e_T.hom.toAlgHom ((f : HorizontalField H) ⊗ₜ[H] ι_H s) =
        letI : Algebra (𝓞 H) (horizontalTestObj M).test.carrier :=
          (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (f ⊗ₜ[𝓞 H] s))
    (W : LocalTestOverX M w) (hlog : IsUnit (evalIdealLog W (W.pt.coord 1)))
    (b : W.test.carrier) (s : P_B.V.unop.obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI : Algebra (𝓞 H) W.toTestOverX.test.carrier := W.toTestOverX.test.algebraMapB.toAlgebra
    invertibleLogIsoOnLocalTest M w p hp hp_w Y P_H e_T W hlog (b ⊗ₜ[H] ι_H s) =
      e.hom.toCoverHom.app W.toTestOverX ((b : W.toTestOverX.test.carrier) ⊗ₜ[𝓞 H] s) := by
  let : Algebra H W.test.carrier := W.instAlgebraH
  let : Algebra (𝓞 H) W.toTestOverX.test.carrier := W.toTestOverX.test.algebraMapB.toAlgebra
  by_cases hW : Nontrivial W.test.carrier
  · let V : InvertibleLogTest M w := ⟨W, hW, hlog⟩
    have hV := invertibleLogIsoOnLocalTest_eq M w p hp hp_w Y P_H e_T V
    rw [show invertibleLogIsoOnLocalTest M w p hp hp_w Y P_H e_T W hlog =
      invertibleLogIso M w p hp hp_w Y P_H e_T V from hV]
    let PB := P_B.V.unop.obj
    let PH := P_H.V.unop.obj
    let L := HorizontalField H
    let : Algebra (𝓞 H) PH := ((algebraMap H PH).comp (algebraMap (𝓞 H) H)).toAlgebra
    let : IsScalarTower (𝓞 H) H PH := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let ι : PB →ₐ[𝓞 H] PH := { ι_H with commutes' := hι_alg }
    let T := horizontalTestObj M
    let : Algebra (𝓞 H) L := T.test.algebraMapB.toAlgebra
    let : IsScalarTower (𝓞 H) H L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let eL : (HorizontalField H ⊗[H] PH) ≃ₐ[HorizontalField H]
        ((restrictToHorizontal M).obj Y).alg.obj := horizontalIsoApp e_T
    let eB := globalIsoApp e (horizontalTestObj M)
    have hL : Function.Bijective (coefficientMap (K := H) L ι) := by
      have he : ∀ x : L ⊗[𝓞 H] PB, eL (coefficientMap (K := H) L ι x) = eB x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul f r =>
          rw [coefficientMap_tmul]
          exact he_T f r
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
          exact (map_add eB x y).symm
      exact ⟨fun x y h ↦ eB.injective ((he x).symm.trans ((congrArg eL h).trans (he y))),
        fun x ↦ by
          obtain ⟨y, hy⟩ := eB.surjective (eL x)
          exact ⟨y, eL.injective ((he y).trans hy)⟩⟩
    let ρ : ℝ := 1 / 2
    have hρ₀ : 0 < ρ := by norm_num [ρ]
    have hρ₁ : ρ < 1 := by norm_num [ρ]
    let A := pIterationFamily M w p hp hp_w V ρ hρ₀ hρ₁
    let U := familyTestObj (A.tail 0)
    let : Algebra (𝓞 H) U.test.carrier := U.test.algebraMapB.toAlgebra
    let fH := (tailRingHom A 0).comp (pIterationFromH M w p hp hp_w V ρ hρ₀ hρ₁)
    let : Algebra H U.test.carrier := fH.toAlgebra
    have hproj (i : ℕ) (h : H) :
        (familyTestProj (A.tail 0) i).toRingHom (fH h) = W.toH h :=
      (subfamilyRingHom_spec A (fun i ↦ i + 0) _).1 _ i
    let : IsScalarTower (𝓞 H) H U.test.carrier := IsScalarTower.of_algebraMap_eq fun d ↦ by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact ((hproj i (algebraMap (𝓞 H) H d)).trans
        (RingHom.congr_fun W.toH_comp_algebraMapB d)).symm
    let δ := AlgEquiv.ofBijective (coefficientMap (K := H) U.test.carrier ι)
      (coefficientMap_preserves_bijective U.test.carrier ι (coefficientMap_reflects_bijective ι hL))
    let θ := δ.symm.trans (globalIsoApp e U)
    have hδ (f : U.test.carrier) (s : PB) :
        δ (f ⊗ₜ[𝓞 H] s) = f ⊗ₜ[H] ι_H s := coefficientMap_tmul _ ι f s
    have hgen (f : U.test.carrier) (s : PB) :
        θ (f ⊗ₜ[H] ι_H s) = e.hom.toCoverHom.app U (f ⊗ₜ[𝓞 H] s) :=
      (congrArg θ (hδ f s).symm).trans (congrArg (globalIsoApp e U) (δ.symm_apply_apply _))
    let π : U.test.carrier →ₐ[H] L :=
      { (familyTestToHorizontal (A.tail 0)).toRingHom with
        commutes' := fun d ↦
          (RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + 0) _).2 _).trans
            (pIterationFromH_boundary M w p hp hp_w V ρ hρ₀ hρ₁ d) }
    have hθ (f : U.test.carrier) (r : PH) :
        Y.cover.pullbackMap (familyTestToHorizontalHom (A.tail 0)) (θ (f ⊗ₜ[H] r)) =
          e_T.hom.toAlgHom ((familyTestToHorizontal (A.tail 0)).toRingHom f ⊗ₜ[H] r) := by
      suffices he : ∀ x : U.test.carrier ⊗[𝓞 H] PB,
          Y.cover.pullbackMap (familyTestToHorizontalHom (A.tail 0)) (θ (δ x)) =
            eL (Algebra.TensorProduct.map π (AlgHom.id H PH) (δ x)) by
        obtain ⟨x, hx⟩ := δ.surjective (f ⊗ₜ[H] r)
        have h := he x
        rw [hx, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h
        exact h
      · intro x
        induction x using TensorProduct.inductionOn with
        | tmul f s =>
          rw [hδ, hgen, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          exact ((e.hom.toCoverHom.naturality (familyTestToHorizontalHom (A.tail 0))
            (f ⊗ₜ[𝓞 H] s)).symm).trans (he_T (π f) s).symm
        | add x y hx hy => simp only [map_add, hx, hy]; rfl
    obtain ⟨N, hN⟩ := invertibleLogIso_spec M w p hp hp_w Y P_H e_T V ρ hρ₀ hρ₁ 0 θ hθ
    let a := pUnit F p hp ^ (N + 0)
    let t := ((P_B.ρ a).asHom.unop).hom.hom
    have hs : Function.Surjective t := by
      let q := (P_B.ρAut a).asIso.unop
      exact fun x ↦ ⟨q.inv.hom.hom x,
        congrArg (fun f : P_B.V.unop ⟶ P_B.V.unop ↦ f.hom.hom x) q.inv_hom_id⟩
    obtain ⟨s, rfl⟩ := hs s
    let f := fH 1
    have hf : (familyTestProj (A.tail 0) N).toRingHom f = 1 := (hproj N 1).trans (map_one _)
    let : Algebra (𝓞 H) ((A.tail 0).member N).test.carrier :=
      ((A.tail 0).member N).test.algebraMapB.toAlgebra
    have hspec := hN N le_rfl f (ι_H s)
    have hstep := (e.hom.toCoverHom.naturality (familyTestProjHom (A.tail 0) N)
      (f ⊗ₜ[𝓞 H] s)).symm
    have hconst : ((pullbackToQuotient M).obj P_B).cover.pullbackMap
        (familyTestProjHom (A.tail 0) N) (f ⊗ₜ[𝓞 H] s) =
        ((familyTestProj (A.tail 0) N).toRingHom f ⊗ₜ[𝓞 H] s :
          (((pullbackToQuotient M).obj P_B).cover.alg ((A.tail 0).member N)).obj) := rfl
    have heact := e.hom.comm a W.toTestOverX
      (1 ⊗ₜ[𝓞 H] s : (((pullbackToQuotient M).obj P_B).cover.alg
        ⟨W.test, a • W.pt⟩).obj)
    have hprojection :
        Y.cover.pullbackMap (familyTestProjHom (A.tail 0) N) (θ (f ⊗ₜ[H] ι_H s)) =
          e.hom.toCoverHom.app ((A.tail 0).member N) (1 ⊗ₜ[𝓞 H] s) :=
      (congrArg (Y.cover.pullbackMap (familyTestProjHom (A.tail 0) N)) (hgen f s)).trans
        (hstep.trans (congrArg (e.hom.toCoverHom.app ((A.tail 0).member N))
          (hconst.trans (congrArg (fun x ↦ x ⊗ₜ[𝓞 H] s) hf))))
    have hOne : invertibleLogIso M w p hp hp_w Y P_H e_T V (1 ⊗ₜ[H] ι_H (t s)) =
        e.hom.toCoverHom.app W.toTestOverX (1 ⊗ₜ[𝓞 H] t s) := by
      calc
        _ = invertibleLogIso M w p hp hp_w Y P_H e_T V
              ((familyTestProj (A.tail 0) N).toRingHom f ⊗ₜ[H]
                ((P_H.ρ a).asHom.unop).hom.hom (ι_H s)) :=
          congrArg (invertibleLogIso M w p hp hp_w Y P_H e_T V)
            (congrArg₂ (fun x y ↦ x ⊗ₜ[H] y) hf.symm (hι_act a s))
        _ = _ := hspec.symm.trans ((congrArg (Y.act a W.toTestOverX) hprojection).trans heact)
    let eW : (W.test.carrier ⊗[𝓞 H] PB) →ₐ[W.test.carrier]
        (Y.cover.alg W.toTestOverX).obj := e.hom.toCoverHom.app W.toTestOverX
    let θW := invertibleLogIso M w p hp hp_w Y P_H e_T V
    show θW (b ⊗ₜ[H] ι_H (t s)) = eW (b ⊗ₜ[𝓞 H] t s)
    calc
      _ = b • θW (1 ⊗ₜ[H] ι_H (t s)) :=
        (congrArg θW (TensorProduct.tmul_eq_smul_one_tmul b _)).trans (map_smul θW _ _)
      _ = b • eW (1 ⊗ₜ[𝓞 H] t s) := congrArg (b • ·) hOne
      _ = _ := ((congrArg eW (TensorProduct.tmul_eq_smul_one_tmul b _)).trans
        (map_smul eW _ _)).symm
  · let : Subsingleton W.test.carrier := not_nontrivial_iff_subsingleton.mp hW
    let : Subsingleton (Y.cover.alg W.toTestOverX).obj := Algebra.subsingleton W.test.carrier _
    exact Subsingleton.elim _ _

end InvertibleLogExtension

/-! ### Sanity checks and joint witness statements -/

section NonVacuityWitness

section
open Filter

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

-- When n has norm one, the linear term of [n] dominates at hₙ.
private theorem primeToDivision (U : TestOverX M) (n : ℕ+)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (hn : x.seminorm n = 1) :
    x.seminorm (U.pt.coord n) ≤ ρ := by
  let y := U.pt.coord n
  have hy := U.pt.isTopologicallyNilpotent n
  have hρ := x.normalized
  have hnlt : x.seminorm y < 1 := by
    have h := (x.continuous_seminorm.tendsto 0).comp hy
    rw [map_zero] at h
    have hpow := h.congr (fun k ↦ map_pow x.seminorm y k)
    simpa only [abs_of_nonneg (apply_nonneg x.seminorm y)] using
      tendsto_pow_atTop_nhds_zero_iff.mp hpow
  rcases (apply_nonneg x.seminorm y).eq_or_lt with h | h
  · exact h.symm.trans_le (hρ ▸ apply_nonneg x.seminorm _)
  let a := M.action.act (n : 𝓞 ℚ)
  let f := fun k : ℕ ↦ U.test.algebraMapB (PowerSeries.coeff k a.toPowerSeries) * y ^ k
  have hc := U.pt.compat 1 n
  simp only [one_mul] at hc
  have hs : HasSum f (U.pt.coord 1) :=
    hc.symm ▸ U.test.hasSum_evalFormalEndo a y hy
  have h1 : x.seminorm (f 1) = x.seminorm y := by
    simp only [f, a, M.action.coeff_one_act, map_natCast, pow_one, map_mul, hn, one_mul]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (hρ ▸ (x.continuous_seminorm.tendsto _).comp hs) ?_
  filter_upwards [eventually_ge_atTop ({1} : Finset ℕ)] with s hs
  have hm : 1 ∈ s := hs (Finset.mem_singleton_self _)
  refine le_of_eq (h1.symm.trans (x.isNonarchimedean.apply_sum_eq_of_lt f
    (fun _ ↦ map_neg_eq_map _ _) hm ?_).symm)
  intro j _ hj
  rw [h1]
  by_cases hj₀ : j = 0
  · subst j
    simpa only [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, a.zero_constantCoeff,
      map_zero, zero_mul] using h
  simp only [f, map_mul, map_pow]
  exact (mul_le_of_le_one_left (pow_nonneg h.le _) (x.le_one_on_plus _ (U.test.map_mem_plus _))).trans_lt
    (pow_lt_self_of_lt_one₀ h hnlt (by omega))

private theorem normOfRankOne (A : AdmissibleFamily M ρ) (i : ℕ)
    (hn : Nontrivial (A.member i).test.carrier) (b : (A.member i).test.carrier) {r : ℝ}
    (h : ∀ x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ,
      x.seminorm b = r) : A.memberNorm i b = r := by
  let X := RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ
  have : Nonempty X := by
    by_contra! he
    have : IsEmpty X := he
    have hz := (normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
      ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨a⟩ := this
  have hr : (Set.range fun z : X ↦ z.seminorm b) = {r} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨a, h a⟩, by rintro _ ⟨z, rfl⟩; exact h z⟩
  exact (congrArg sSup hr).trans (csSup_singleton r)

private theorem constantsAwayFromPrime (p : ℕ → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (w : ℕ → HeightOneSpectrum (𝓞 ℚ))
    (hw : ∀ i, (p i : 𝓞 ℚ) ∈ (w i).asIdeal)
    (A : ℕ → AdmissibleFamily M ρ) (hA : ∀ i, IsFixedPlaceFamily (A i) (w i))
    (b : 𝓞 ℚ) (hb : b ≠ 0) :
    ∀ᶠ i in cofinite, ∀ x : RankOneSpectrum ((A i).member 0).test (((A i).member 0).pt.coord 1) ρ,
      x.seminorm (((A i).member 0).test.algebraMapB b) = 1 := by
  let n := (Algebra.norm ℤ b).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb)
  have hd : b ∣ (n : 𝓞 ℚ) := by
    dsimp only [n]
    rw [← Ideal.absNorm_span_singleton, ← Ideal.mem_span_singleton]
    exact Ideal.absNorm_mem _
  filter_upwards [(Set.Finite.preimage hinj.injOn (Set.finite_Iic n)).eventually_cofinite_notMem]
    with i hi x
  have hv : (w i).intValuation b = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro h
    let I := (w i).asIdeal
    have hp0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (hw i)
    have hn0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (I.mem_of_dvd hd h)
    rw [map_natCast] at hp0 hn0
    rw [ringChar.spec, CharP.ringChar_of_prime_eq_zero (hp i) hp0] at hn0
    exact hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hn0)
  obtain ⟨d, _, _, hx⟩ := hA i 0 x
  have he : (WithZero.unzero ((w i).intValuation_ne_zero b hb) : ℤ) = 0 :=
    (WithZero.toAdd_unzero_eq_iff _ _).mpr hv
  rw [hx b hb, he, neg_zero, zpow_zero]

private theorem uniformBound (f : ℕ → ℝ) (hf : ∀ j, f j < 1)
    {r : ℝ} (hr : r < 1) (h : ∀ᶠ j in Filter.atTop, f j ≤ r) : ∃ s < 1, ∀ j, f j ≤ s := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let s := insert r ((Finset.range N).image f)
  have hs : r ∈ s := Finset.mem_insert_self _ _
  refine ⟨s.max' ⟨r, hs⟩, (Finset.max'_lt_iff s ⟨r, hs⟩).mpr ?_, fun j ↦ ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hr
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact hf j
  · rcases le_or_gt N j with hNJ | hjN
    · exact (hN j hNJ).trans (s.le_max' r hs)
    · exact s.le_max' (f j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjN)))

-- Take the zeroth member at each prime. Only finitely many primes can divide a fixed n.
private theorem varyingFamily (p : ℕ → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (w : ℕ → HeightOneSpectrum (𝓞 ℚ))
    (hw : ∀ i, (p i : 𝓞 ℚ) ∈ (w i).asIdeal)
    (A : ℕ → AdmissibleFamily M ρ) (hA : ∀ i, IsFixedPlaceFamily (A i) (w i))
    (hn : ∀ i, Nontrivial ((A i).member 0).test.carrier)
    (hUnits : ∀ i b, b ≠ 0 → IsUnit (((A i).member 0).test.algebraMapB b)) :
    ∃ V : AdmissibleFamily M ρ, V.member = (fun i ↦ (A i).member 0) ∧ DistinctPlaces V := by
  have hconst := constantsAwayFromPrime p hinj hp w hw A hA
  refine ⟨⟨(A 0).hρ₀, (A 0).hρ₁, fun i ↦ (A i).member 0, fun i ↦ (A i).isUnit_h 0,
    ?_, ?_⟩, rfl, p, hinj, fun i ↦ ⟨hp i, ?_⟩⟩
  · intro b hb
    have hunit (i : ℕ) := hUnits i b hb
    refine ⟨Eventually.of_forall hunit, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [hconst b hb] with i h
      exact (normOfRankOne (A i) 0 (hn i) _ h).symm
    · filter_upwards [hconst b hb] with i h
      symm
      refine normOfRankOne (A i) 0 (hn i) _ (fun x ↦ ?_)
      have hx := congrArg x.seminorm (Ring.mul_inverse_cancel _ (hunit i))
      rwa [map_mul, map_one, h x, one_mul] at hx
  · intro n
    refine uniformBound _ (fun i ↦ ?_) (A 0).hρ₁ ?_
    · obtain ⟨r, hr, hb⟩ := (A i).cond_b n
      exact (hb 0).trans_lt hr
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hconst (n : 𝓞 ℚ) (Nat.cast_ne_zero.mpr n.ne_zero)] with i hi
    refine Real.iSup_le (fun x ↦ primeToDivision ((A i).member 0) n x ?_) (A i).hρ₀.le
    simpa only [map_natCast] using hi x
  · intro x
    obtain ⟨d, hd, hd', hx⟩ := hA i 0 x
    have hb : (p i : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
    have ht := (WithZero.log_lt_log ((w i).intValuation_ne_zero _ hb) one_ne_zero).mpr
      (((w i).intValuation_lt_one_iff_mem _).mpr (hw i))
    rw [WithZero.log_one] at ht
    have he : (WithZero.unzero ((w i).intValuation_ne_zero _ hb) : ℤ) =
        ((w i).intValuation (p i)).log := (WithZero.toAdd_unzero_eq_iff _ _).mpr
      (WithZero.exp_log ((w i).intValuation_ne_zero _ hb)).symm
    have hu := hx _ hb
    rw [map_natCast, he] at hu
    exact hu.trans_lt (zpow_lt_one₀ hd hd' (neg_pos.mpr ht))

section

variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

-- At 1 the product of all the linear factors has norm < 1.
private theorem principalRoot (a : K) (ha : ‖1 - a‖ < 1) (n : ℕ) :
    ∃ b : K, ‖1 - b‖ < 1 ∧ b ^ (n + 1) = a := by
  let f := Polynomial.X ^ (n + 1) - Polynomial.C a
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C a n.succ_ne_zero
  have h : (f.roots.map (fun b ↦ ‖1 - b‖)).prod < 1 := by
    have e : f.eval 1 = 1 - a := by
      dsimp only [f]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, Polynomial.eval_C]
    rw [← e, (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hm] at ha
    change NormedField.toMulRingNorm K _ < 1 at ha
    rw [← f.roots.prod_hom' (NormedField.toMulRingNorm K) (fun b ↦ 1 - b)] at ha
    exact ha
  by_contra! hn
  refine h.not_ge (Multiset.one_le_prod_map fun b hb ↦ le_of_not_gt fun hlt ↦ hn b hlt ?_)
  have he := Polynomial.isRoot_of_mem_roots hb
  simpa only [Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using he

private theorem smallPower {b : K} (hb : ‖1 - b‖ < 1) (n : ℕ) : ‖1 - b ^ n‖ < 1 := by
  have hb' : ‖b‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (1 : K) (-(1 - b))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_one, norm_neg] at h
    exact h.trans (max_le le_rfl hb.le)
  rw [← geom_sum_mul_neg, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hb
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦
    (norm_pow b i).trans_le (pow_le_one₀ (norm_nonneg _) hb')

-- Successive roots at factorial indices give compatible roots at all positive integers.
private theorem principalTower (a : K) (ha : ‖1 - a‖ < 1) :
    ∃ y : ℕ+ → K, y 1 = a ∧ (∀ n, ‖1 - y n‖ < 1) ∧
      ∀ n r, y n = y (n * r) ^ (r : ℕ) := by
  let U := {b : K // ‖1 - b‖ < 1}
  have step (n : ℕ) (b : U) : ∃ d : U, d.val ^ (n + 1) = b.val := by
    obtain ⟨d, hd, he⟩ := principalRoot b.val b.property n
    exact ⟨⟨d, hd⟩, he⟩
  let z : ℕ → U := Nat.rec ⟨a, ha⟩ (fun n b ↦ (step n b).choose)
  have hz (n : ℕ) : (z (n + 1)).val ^ (n + 1) = (z n).val := (step n (z n)).choose_spec
  -- The expression using m! is independent of m once m ≥ n.
  let y (n : ℕ+) := (z n).val ^ ((n : ℕ).factorial / n)
  have hy (n : ℕ+) (m : ℕ) (h : n.val ≤ m) : y n = (z m).val ^ (m.factorial / n) := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial n.pos h), pow_mul, hz, ih]
  refine ⟨y, ?_, fun n ↦ smallPower (z n).property _, fun n r ↦ ?_⟩
  · exact (show y 1 = (z 1).val ^ (0 + 1) by simp [y]).trans (hz 0)
  · have h : n.val ≤ (n * r).val := Nat.le_mul_of_pos_right _ r.pos
    rw [hy n _ h, hy (n * r) _ le_rfl, ← pow_mul]
    congr 1
    apply Nat.eq_of_mul_eq_mul_left n.pos
    rw [Nat.mul_div_cancel' (Nat.dvd_factorial n.pos h), mul_comm _ (r : ℕ), ← mul_assoc,
      ← PNat.mul_coe, Nat.mul_div_cancel' (Nat.dvd_factorial (n * r).pos le_rfl)]

end

section

-- Recover the integral law coefficientwise, then add the identity endomorphism repeatedly.
private theorem rationalActionSeries (M : IntegralModel c)
    (hlaw : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1) (n : ℕ) :
    (M.action.act (n : 𝓞 ℚ)).toPowerSeries = 1 - (1 - PowerSeries.X) ^ n := by
  have hl : M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    ext1 m
    apply IsFractionRing.injective (𝓞 ℚ) ℚ
    rw [← MvPowerSeries.coeff_map, ← MvPowerSeries.coeff_map, M.law_map, hlaw]
    apply congrArg (MvPowerSeries.coeff m)
    simp only [map_sub, map_add, map_mul, MvPowerSeries.map_X]
  induction n with
  | zero => rw [Nat.cast_zero, M.action.act_zero, pow_zero, sub_self]
  | succ n ih =>
    have hA : PowerSeries.HasSubst (M.action.act (n : 𝓞 ℚ)).toPowerSeries :=
      .of_constantCoeff_zero' (M.action.act _).zero_constantCoeff
    have hs := MvPowerSeries.hasSubst_finTwo hA PowerSeries.HasSubst.X'
    rw [Nat.cast_succ, M.action.act_add, M.action.act_one, FormalGroupHom.id_toPowerSeries,
      hl, MvPowerSeries.subst_sub hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ih]
    ring

private theorem rationalActionEval (M : IntegralModel c)
    (hlaw : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (S : UniformTateTest (𝓞 ℚ)) (n : ℕ) (x : S.carrier) (hx : IsTopologicallyNilpotent x) :
    S.evalFormalEndo (M.action.act (n : 𝓞 ℚ)) x hx = 1 - (1 - x) ^ n := by
  let _ : Algebra (𝓞 ℚ) S.plus := S.plusRingHom.toAlgebra
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let _ : UniformSpace (𝓞 ℚ) := ⊥
  have : DiscreteUniformity (𝓞 ℚ) := ⟨rfl⟩
  have hf : Continuous (algebraMap (𝓞 ℚ) S.plus) := continuous_of_discreteTopology
  have ha := S.isTopologicallyNilpotent_plus hx
  let E := PowerSeries.eval₂Hom hf ha
  have he : E PowerSeries.X = ⟨x, S.mem_plus_of_isTopologicallyNilpotent hx⟩ :=
    (congrFun (PowerSeries.coe_eval₂Hom hf ha) _).trans (PowerSeries.eval₂_X _ _)
  have h : S.evalFormalEndo (M.action.act (n : 𝓞 ℚ)) x hx =
      S.plus.subtype (E (M.action.act (n : 𝓞 ℚ)).toPowerSeries) := by
    let pt : M.law.TopNilpotentPoint S.plus :=
      ⟨⟨x, S.mem_plus_of_isTopologicallyNilpotent hx⟩, ha⟩
    exact congrArg S.plus.subtype
      (((M.action.act (n : 𝓞 ℚ)).val_toTopNilpotentPointHom pt).trans
        (congrFun (PowerSeries.coe_eval₂Hom hf ha) _).symm)
  rw [h, rationalActionSeries M hlaw]
  simp only [map_sub, map_one, map_pow, he]
  rfl

end

section

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.PairOfDefinition R} {J : Subring R} {E : CompleteSeparatedTopCommRingCat.{u}}

-- As in the empty-cover argument in FamilyTest, each presentation over ∅ has
-- zero completed localization. This gives a unique map to their limit.
private theorem fieldEmptyCompletion (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) (i : PresentationIndex (P := P) J ⊥) :
    Subsingleton i.pres.completionLocObj := by
  let p := i.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower
  have hempty : rationalSubset J p.num p.den = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact i.le_open (show (⟨v, rationalSubset_subset_spa _ _ _ hv⟩ : ↥(spa J)) ∈
      spaBasicOpen J p.num p.den from mem_spaBasicOpen.mpr hv)
  have h := isRingOfIntegralElements_completedPlusSubring P J (fun j _ ↦ hP j.property)
    (fun _ h ↦ mem_powerBoundedSubring.mp (hJ.le_powerBoundedSubring h))
    p.num p.den _ p.hasDenominatorPower
  have := (spa_eq_empty_iff_subsingleton _ h).mp
    (spa_completedPlusSubring_eq_empty_of_rationalSubset_eq_empty P J p.num p.den _
      p.hasDenominatorPower hempty)
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso
    p.completionLocObjCommRingCatIso.hom).1

private theorem fieldEmptyMaps (B : CompleteSeparatedTopCommRingCat.{u}) [Subsingleton B] :
    ∃! _z : E ⟶ B, True := by
  let f : E →+* B := { toFun := fun _ ↦ 0
                       map_zero' := rfl
                       map_one' := Subsingleton.elim _ _
                       map_mul' := fun _ _ ↦ Subsingleton.elim _ _
                       map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨ObjectProperty.homMk (⟨f, continuous_const⟩ : E.obj ⟶ B.obj), trivial, fun z _ ↦ ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

private theorem fieldEmptySection (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) :
    ∃! _z : E ⟶ (presentationLimitPresheaf P J).obj (op ⊥), True := by
  rw [presentationLimitPresheaf_obj]
  let app (i : PresentationIndex (P := P) J ⊥) : E ⟶ i.pres.completionLocObj :=
    have := fieldEmptyCompletion hJ hP i
    (fieldEmptyMaps _).choose
  have hu (i : PresentationIndex (P := P) J ⊥) (f g : E ⟶ i.pres.completionLocObj) : f = g :=
    have := fieldEmptyCompletion hJ hP i
    (fieldEmptyMaps _).unique (show True from trivial) (show True from trivial)
  have hn : ∀ {i j : PresentationIndex (P := P) J ⊥} (f : i ⟶ j),
      app i ≫ Presentation.restrictionHom f.le = app j := fun {_ j} _ ↦ hu j _ _
  refine ⟨eqToHom (presentationIndexCone_pt J ⊥ E app hn).symm ≫
    presentationLimitLift J ⊥ (presentationIndexCone J ⊥ E app hn), trivial, fun z _ ↦ ?_⟩
  exact presentationLimit_hom_ext_toPresentation fun i ↦ hu i _ _

-- A nonempty open in a one-point space has only the maximal covering sieve.
private theorem fieldSheaf [Subsingleton ↥(spa J)] (hJ : IsRingOfIntegralElements J) :
    IsSheafyWithIntegralElements J := by
  refine ⟨hJ, ?_⟩
  intro P hP E W S hS
  by_cases hw : W = ⊥
  · subst W
    obtain ⟨z, _, hu⟩ := fieldEmptySection (E := E) hJ hP
    intro s _
    refine ⟨z, ?_, fun y _ ↦ hu y trivial⟩
    intro V f hf
    have hv := eq_bot_iff.mpr f.le
    subst V
    exact (hu _ trivial).trans (hu (s f hf) trivial).symm
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ W := by
      by_contra! h
      exact hw (eq_bot_iff.mpr fun x hx ↦ (h x hx).elim)
    obtain ⟨V, f, hf, hv⟩ := hS x hx
    have h : W ≤ V := fun y _ ↦ (Subsingleton.elim x y) ▸ hv
    have ht : S = ⊤ := Sieve.id_mem_iff_eq_top.mp (by
      rw [Subsingleton.elim (𝟙 W) (homOfLE h ≫ f)]
      exact S.downward_closed hf _)
    rw [ht, Sieve.arrows_top]
    exact Presieve.isSheafFor_top _

variable {K : Type} [NormedField K] [IsUltrametricDist K]

-- The norm comparison of TauCeti.ValuationSpectrum.vle_iff_norm_le_of_mem_spa.
-- Continuity detects strict inequalities, and the unit ball detects weak inequalities.
private theorem fieldPointCompare (v : ↥(spa (powerBoundedSubring K))) (x y : K) :
    v.val.toValuativeRel.vle x y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← valuation_le_iff]
  constructor
  · intro h
    by_contra! hlt
    have hx := norm_pos_iff.mp ((norm_nonneg y).trans_lt hlt)
    have ht : IsTopologicallyNilpotent (y / x) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rwa [norm_div, div_lt_one (norm_pos_iff.mpr hx)])
    have hc := (isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
    have hn := hc.lt_one_of_isTopologicallyNilpotent ht
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx))] at hn
    exact hn.not_ge h
  · intro h
    rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero, norm_le_zero_iff] at h
      rw [h]
    have hu : x / y ∈ powerBoundedSubring K := by
      rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg y)
    have he := valuation_le_one_of_mem_spa v.property hu
    rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))] at he

private theorem fieldPlusSheafy (K : Type) [NormedField K] [IsUltrametricDist K]
    [IsHuberRing K] : normedFieldPlus K = powerBoundedSubring K ∧
      IsSheafyWithIntegralElements (normedFieldPlus K) := by
  have h : normedFieldPlus K = powerBoundedSubring K := by
    ext x
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    rfl
  have : Subsingleton ↥(spa (powerBoundedSubring K)) :=
    ⟨fun v w ↦ Subtype.ext (ValuationSpectrum.ext' fun x y ↦
      (fieldPointCompare v x y).trans (fieldPointCompare w x y).symm)⟩
  rw [h]
  exact ⟨rfl, fieldSheaf (isRingOfIntegralElements_powerBoundedSubring K)⟩

end

section

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

-- If p^a divides n then a < n, so the terms of degree ≥ 2 have norm at most ‖p‖³.
private theorem logTermBound (hpK : ‖(p : K)‖ < 1) (n : ℕ) (hn : 2 ≤ n) :
    ‖(n : K)⁻¹ * ((p : K) ^ 2) ^ n‖ ≤ ‖(p : K)‖ ^ 3 := by
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.out.ne_one
  have ha : a < n := calc
    a < 2 ^ a := Nat.lt_two_pow_self
    _ ≤ p ^ a := Nat.pow_le_pow_left hp.out.two_le _
    _ ≤ n := Nat.le_of_dvd (by omega) ⟨m, he⟩
  have hm' : ‖(m : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hm
  have hnorm : ‖(n : K)‖ = ‖(p : K)‖ ^ a := by
    rw [he, Nat.cast_mul, Nat.cast_pow, norm_mul, hm', mul_one, norm_pow]
  rw [norm_mul, norm_inv, ← pow_mul, norm_pow, ← div_eq_inv_mul,
    div_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))), hnorm, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg _) hpK.le (by omega)

private theorem logSumUnit
    (hlog : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (idealLog c) = (n : ℚ)⁻¹)
    (hpK : ‖(p : K)‖ < 1) (f : ℚ →+* K) (v : K)
    (hv : HasSum (fun n ↦ f (PowerSeries.coeff n (idealLog c)) * ((p : K) ^ 2) ^ n) v) :
    IsUnit v := by
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  have ht := (hasSum_nat_add_iff' 2).mpr hv
  rw [Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    idealLog_constantCoeff, map_zero, zero_mul, zero_add, hlog 1 one_pos, Nat.cast_one,
    inv_one, map_one, one_mul, pow_one, zero_sub] at ht
  have hb : ‖-((p : K) ^ 2)‖ ≤ ‖(p : K)‖ ^ 3 := by
    rw [← ht.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i ↦ ?_
    rw [hlog _ (by omega), map_inv₀, map_natCast]
    exact logTermBound hpK _ (by omega)
  rw [norm_neg, norm_pow] at hb
  exact (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    hpK (by decide : 2 < 3)).not_ge hb

end

section

private theorem padicTestMap (p : ℕ) [hp : Fact p.Prime] (K : Type)
    [NormedField K] [NormedAlgebra ℚ_[p] K] :
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (_ : (p : 𝓞 ℚ) ∈ w.asIdeal)
      (j : w.adicCompletion ℚ →+* K), Continuous j ∧
      ∀ v ∈ w.adicCompletionIntegers ℚ, ‖j v‖ ≤ 1 := by
  let q : Nat.Primes := ⟨p, hp.out⟩
  let w := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) |>.symm q
  have hw : (p : 𝓞 ℚ) ∈ w.asIdeal := by
    let e := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm
    have hm := Ideal.mem_map_of_mem e
      (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    rw [map_natCast] at hm
    exact hm
  let e := (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm
  let i : ℚ_[p] →+* K := algebraMap ℚ_[p] K
  refine ⟨w, hw, i.comp e.toAlgEquiv.toRingEquiv.toRingHom,
    (continuous_algebraMap ℚ_[p] K).comp e.continuous, ?_⟩
  intro v hv
  refine (norm_algebraMap' K (e v)).trans_le ?_
  exact (congrArg (fun x : ℚ_[p] ↦ ‖x‖)
    (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) q ⟨v, hv⟩)).symm.trans_le
      (PadicInt.norm_le_one _)

private theorem padicTowerTest (M : IntegralModel c)
    (hlog : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (idealLog c) = (n : ℚ)⁻¹)
    (hlaw : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (p : ℕ) [hp : Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [IsAlgClosed K] [NormedAlgebra ℚ_[p] K] :
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (_ : (p : 𝓞 ℚ) ∈ w.asIdeal) (W : InvertibleLogTest M w),
      W.pt.coord 1 = (p : W.test.carrier) ^ 2 ∧
        W.test.plus = Huber.powerBoundedSubring W.test.carrier ∧
        IsSheafyWithIntegralElements W.test.plus := by
  obtain ⟨w, hw, j, hj, hj'⟩ := padicTestMap p K
  have hpK : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let f := j.comp (algebraMap (𝓞 ℚ) (w.adicCompletion ℚ))
  have hf (b : 𝓞 ℚ) : ‖f b‖ ≤ 1 := by
    let e := Rat.ringOfIntegersEquiv
    have hb : (e b : 𝓞 ℚ) = b := e.injective ((map_intCast e (e b)).trans Int.cast_id)
    rw [← hb, map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one K _
  let S := normedFieldTest K (p : K) hpK hp0 f hf
  obtain ⟨y, hy, hsmall, hpow⟩ := principalTower (1 - (p : K) ^ 2) (by
    rw [sub_sub_cancel, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hpK (by decide))
  have he : 1 - y 1 = (p : K) ^ 2 := by rw [hy, sub_sub_cancel]
  have ht (n : ℕ+) : IsTopologicallyNilpotent (1 - y n) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hsmall n)
  let x : PuncturedTowerPoint M.action S :=
    { coord := fun n ↦ (1 - y n : K)
      isTopologicallyNilpotent := ht
      compat := fun n r ↦ by
        refine Eq.trans ?_ (rationalActionEval M hlaw S r _ (ht (n * r))).symm
        exact congrArg (fun t : K ↦ 1 - t)
          ((hpow n r).trans (congrArg (fun t : K ↦ t ^ (r : ℕ)) (sub_sub_cancel 1 _).symm))
      punctured := Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩)
        (isUnit_iff_ne_zero (G₀ := K) |>.mpr (fun h ↦ pow_ne_zero 2 hp0 (he.symm.trans h))) }
  let W : LocalTestOverX M w := ⟨⟨S, x⟩, j, hj, hj', rfl⟩
  have hu : IsUnit (evalIdealLog W (W.pt.coord 1)) := by
    have h : W.pt.coord 1 = ((p : K) ^ 2 : K) := he
    rw [h]
    exact logSumUnit hlog hpK W.toH _
      (evalIdealLog_hasSum W _ (h ▸ W.pt.isTopologicallyNilpotent 1))
  let := normedField_isTateRing K (p : K) hpK hp0
  exact ⟨w, hw, ⟨W, inferInstanceAs (Nontrivial K), hu⟩, he, fieldPlusSheafy K⟩

end

/-- Paper: Complete IV.1.3.1–2, pp. 383–385. Local input for the rational sanity check.
For the model of Example III.1.2.2.5, take a sheafy test over one prime with the full
power-bounded subring. The intended coordinates are 1 minus compatible principal-unit
roots of 1 − p², giving h₁ = 4 at 2. -/
private theorem rationalLocalTest (M : IntegralModel c)
    (hlog : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (idealLog c) = (n : ℚ)⁻¹)
    (hlaw : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1)
    (p : ℕ) (hp : p.Prime) :
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (_ : (p : 𝓞 ℚ) ∈ w.asIdeal) (W : InvertibleLogTest M w),
      (p = 2 → W.pt.coord 1 = 4) ∧ W.test.plus = Huber.powerBoundedSubring W.test.carrier ∧
        IsSheafyWithIntegralElements W.test.plus := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw, W, h, hs⟩ := padicTowerTest M hlog hlaw p ℂ_[p]
  refine ⟨w, hw, W, fun hp2 ↦ ?_, hs⟩
  rw [h, hp2]
  norm_num

-- The tuple supported at index zero with value h₁ has norm ρ and vanishes at the boundary.
private theorem nonzero_compatiblePlus_boundary_zero (A : AdmissibleFamily M ρ)
    (hn : Nontrivial (A.member 0).test.carrier) :
    ∃ f : FamilyTestRing A, f ≠ 0 ∧ f ∈ compatiblePlus A ∧
      (familyTestToHorizontal A).toRingHom f = 0 := by
  classical
  let x := (A.member 0).pt.coord 1
  let v : ∀ i, (A.member i).test.carrier := Pi.single 0 x
  have hv0 : v 0 = x := Pi.single_eq_same (M := fun i ↦ (A.member i).test.carrier) 0 x
  have hv' (i : ℕ) (hi : i ≠ 0) : v i = 0 := Pi.single_eq_of_ne (M := fun i ↦ (A.member i).test.carrier) hi x
  have hn0 (i : ℕ) : A.memberNorm i 0 = 0 :=
    le_antisymm (Real.iSup_le (fun z ↦ (map_zero z.seminorm).le) le_rfl) (familyMember_norm_nonneg A i _)
  have hbound (i : ℕ) : A.memberNorm i (v i) ≤ ρ := by
    by_cases hi : i = 0
    · subst i
      rw [hv0, normOfRankOne A 0 hn _ (fun x ↦ x.normalized)]
    · rw [hv' i hi, hn0 i]
      exact A.hρ₀.le
  let b : BoundedProduct A := ⟨v, ρ, hbound⟩
  have hI : b ∈ vanishingIdeal A :=
    tendsto_const_nhds.congr' <| (Filter.eventually_cofinite_ne 0).mono fun i hi ↦
      ((congrArg (A.memberNorm i) (hv' i hi)).trans (hn0 i)).symm
  let f : FamilyTestRing A := ⟨b, 0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hI).symm⟩
  have hf : f ≠ 0 := fun h ↦ (A.isUnit_h 0).ne_zero <| hv0.symm.trans
    (congrArg (fun z : FamilyTestRing A ↦ z.val.val 0) h)
  have hnorm : BoundedProduct.norm A f.val ≤ ρ := (familyProduct_norm_le_iff A f.val ρ).mpr hbound
  exact ⟨f, hf, mem_compatiblePlus_of_norm_lt_one A f (hnorm.trans_lt A.hρ₁),
    ((familyTestToHorizontal_spec A).2.2 f).mpr hI⟩

private theorem trivialHorizontal
    (X Y : EquivariantHorizontalCover c)
    (e : Y.alg.obj ≃ₐ[HorizontalField ℚ] X.alg.obj)
    (h : Function.Surjective (algebraMap (HorizontalField ℚ) Y.alg.obj)) :
    ∃ i : X ≅ Y, i.hom.toAlgHom = e.toAlgHom := by
  have hc (a : ℚˣ) (y : Y.alg.obj) : X.act a (e y) = e (Y.act a y) := by
    obtain ⟨f, rfl⟩ := h y
    rw [e.commutes, X.act_algebraMap, Y.act_algebraMap, e.commutes]
  refine ⟨⟨⟨e.toAlgHom, hc⟩, ⟨e.symm.toAlgHom, ?_⟩,
    EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun x ↦ e.apply_symm_apply x),
    EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun y ↦ e.symm_apply_apply y)⟩, rfl⟩
  intro a x
  apply e.injective
  exact (hc a (e.symm x)).symm.trans ((congrArg (X.act a) (e.apply_symm_apply x)).trans
    (e.apply_symm_apply _).symm)

end

/-- Paper: Complete IV.1.3.1–2, pp. 383–385. Over the rationals the same integral
model supports a nonempty invertible-log test at 2, its fixed-place iteration
family, a family of distinct residue characteristics, and a cover with its
horizontal base-change identification. -/
theorem jointFamily :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (2 : 𝓞 ℚ) ∈ w.asIdeal)
      (W : InvertibleLogTest M w) (V : AdmissibleFamily M (1 / 2))
      (B : Action (CommAlgCat.FiniteEtale.{0} (𝓞 ℚ))ᵒᵖ ℚˣ)
      (P : Action (CommAlgCat.FiniteEtale.{0} ℚ)ᵒᵖ ℚˣ)
      (ι : B.V.unop.obj →+* P.V.unop.obj),
      let Y := (pullbackToQuotient M).obj B
      ∃ e : (restrictToHorizontal M).obj Y ≅ (horizontalPullback c).obj P,
        (∀ b : 𝓞 ℚ, ι (algebraMap (𝓞 ℚ) B.V.unop.obj b) =
          algebraMap ℚ P.V.unop.obj (algebraMap (𝓞 ℚ) ℚ b)) ∧
        (∀ a s, ι (((B.ρ a).asHom.unop).hom.hom s) = ((P.ρ a).asHom.unop).hom.hom (ι s)) ∧
        (∀ (f : HorizontalField ℚ) (s : B.V.unop.obj),
          e.hom.toAlgHom (f ⊗ₜ[ℚ] ι s) =
            letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
            (f ⊗ₜ[𝓞 ℚ] s : (Y.cover.alg (horizontalTestObj M)).obj)) ∧
        let A := pIterationFamily M w 2 Nat.prime_two hw W (1 / 2) (by norm_num) (by norm_num)
        W.pt.coord 1 = 4 ∧ IsFixedPlaceFamily A w ∧ DistinctPlaces V ∧ IsVaryingResidueCharFamily V ∧
        (∀ i, (A.member i).test.plus = Huber.powerBoundedSubring (A.member i).test.carrier ∧
          IsSheafyWithIntegralElements (A.member i).test.plus) ∧
        (∀ i, (V.member i).test.plus = Huber.powerBoundedSubring (V.member i).test.carrier ∧
          IsSheafyWithIntegralElements (V.member i).test.plus) ∧
        A.memberNorm 0 (W.pt.coord 1) = 1 / 2 ∧
        Nontrivial (FamilyTestRing A) ∧ Nonempty (FamilyHom A A) ∧
        Nontrivial (Y.cover.alg W.toTestOverX).obj ∧
        ∃ f : FamilyTestRing A, f ≠ 0 ∧ f ∈ compatiblePlus A ∧
          (familyTestToHorizontal A).toRingHom f = 0 := by
  obtain ⟨g, c, _, _, _, _, hlog, hlaw⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  have h := rationalLocalTest M hlog hlaw
  obtain ⟨w, hw, W, h4, hs⟩ := h 2 Nat.prime_two
  have hw : (2 : 𝓞 ℚ) ∈ w.asIdeal := by simpa only [Nat.cast_ofNat] using hw
  let primes := Nat.infinite_setOfPred_prime.natEmbedding _
  let p := fun i ↦ (primes i).val
  have hp (i : ℕ) : (p i).Prime := (primes i).property
  choose v hv U hU using fun i ↦ h (p i) (hp i)
  let T i := pIterationFamily M (v i) (p i) (hp i) (hv i) (U i) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨V, hmem, hV⟩ := varyingFamily p (Subtype.val_injective.comp primes.injective) hp v hv T
    (fun i ↦ pIterationFamily_isFixedPlace _ _ _ _ _ _ _ _ _) (fun i ↦ (U i).nontrivial)
    (fun i b hb ↦ (pIteration_cond_a _ (hp i) (hv i) (U i) (1 / 2) (by norm_num)
      (by norm_num) b hb).1.exists.choose_spec)
  have hsV (i : ℕ) : (V.member i).test.plus = Huber.powerBoundedSubring (V.member i).test.carrier ∧
      IsSheafyWithIntegralElements (V.member i).test.plus := by
    rw [hmem]
    exact (hU i).2
  let B : Action (CommAlgCat.FiniteEtale.{0} (𝓞 ℚ))ᵒᵖ ℚˣ :=
    ⟨op (CommAlgCat.FiniteEtale.of (𝓞 ℚ) (𝓞 ℚ)), 1⟩
  let P : Action (CommAlgCat.FiniteEtale.{0} ℚ)ᵒᵖ ℚˣ :=
    ⟨op (CommAlgCat.FiniteEtale.of ℚ ℚ), 1⟩
  let Y := (pullbackToQuotient M).obj B
  let : Algebra (𝓞 ℚ) (HorizontalField ℚ) := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let e₁ := Algebra.TensorProduct.rid ℚ (HorizontalField ℚ) (HorizontalField ℚ)
  let e₂ := Algebra.TensorProduct.rid (𝓞 ℚ) (HorizontalField ℚ) (HorizontalField ℚ)
  obtain ⟨e, he⟩ := trivialHorizontal ((restrictToHorizontal M).obj Y)
    ((horizontalPullback c).obj P) (e₁.trans e₂.symm) e₁.symm.surjective
  let A := pIterationFamily M w 2 Nat.prime_two hw W (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨f, hf, hfplus, hf₀⟩ := nonzero_compatiblePlus_boundary_zero A W.nontrivial
  refine ⟨g, c, M, w, hw, W, V, B, P, algebraMap (𝓞 ℚ) ℚ, e, fun _ ↦ rfl,
    fun _ _ ↦ rfl, ?_, h4 rfl, pIterationFamily_isFixedPlace _ _ _ _ _ _ _ _ _, hV,
    distinct_eventual V hV, fun _ ↦ hs, hsV, ?_, ⟨⟨_, _, hf⟩⟩, ⟨FamilyHom.id A⟩, ?_,
    f, hf, hfplus, hf₀⟩
  · intro b s
    rw [he]
    change e₂.symm (e₁ (b ⊗ₜ[ℚ] algebraMap (𝓞 ℚ) ℚ s)) = b ⊗ₜ[𝓞 ℚ] s
    apply e₂.injective
    rw [e₂.apply_symm_apply, Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul]
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  · have h := normOfRankOne A 0 W.nontrivial _ (fun x ↦ x.normalized)
    change A.memberNorm 0 (((pUnit ℚ 2 Nat.prime_two ^ 0) • W.pt).coord 1) = 1 / 2 at h
    rw [pow_zero, one_smul] at h
    exact h
  · let : Algebra (𝓞 ℚ) W.test.carrier := W.test.algebraMapB.toAlgebra
    let : Nontrivial W.test.carrier := W.nontrivial
    exact (Algebra.TensorProduct.rid (𝓞 ℚ) W.test.carrier W.test.carrier).toEquiv.nontrivial

/-- Joint-hypothesis non-vacuity and sanity witness for §IV.1.3.2 (proved outright, standard axioms only):
1. Over `F = H = ℚ` and `p = 2`, there exists a finite place `w : HeightOneSpectrum (𝓞 ℚ)`
   above `2` (`(2 : 𝓞 ℚ) ∈ w.asIdeal`);
2. `pUnit ℚ 2 Nat.prime_two ≠ 1` in `ℚˣ` and `(pUnit ℚ 2 Nat.prime_two : ℚ) = 2`;
3. In the local field `K = w.adicCompletion ℚ`, `algebraMap ℚ K 2 ≠ 0`, lies in
   `w.adicCompletionIntegers ℚ`, and has `Valued.v (algebraMap ℚ K 2) < 1` (mixed characteristic
   `(0, 2)`). -/
theorem parameterSpecialization_nonvacuous :
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)),
      (2 : 𝓞 ℚ) ∈ w.asIdeal ∧
      pUnit ℚ 2 Nat.prime_two ≠ 1 ∧
      (pUnit ℚ 2 Nat.prime_two : ℚ) = 2 ∧
      algebraMap ℚ (w.adicCompletion ℚ) 2 ≠ 0 ∧
      algebraMap ℚ (w.adicCompletion ℚ) 2 ∈ w.adicCompletionIntegers ℚ ∧
      Valued.v (algebraMap ℚ (w.adicCompletion ℚ) 2) < 1 := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have h2_prime_int : Prime (2 : ℤ) := Int.prime_two
  have h2_eq : e (2 : 𝓞 ℚ) = (2 : ℤ) := map_ofNat e 2
  have h2_prime : Prime (2 : 𝓞 ℚ) := by
    refine ⟨fun h ↦ h2_prime_int.ne_zero (by rw [← h2_eq, h, map_zero]),
      fun hu ↦ h2_prime_int.not_isUnit (h2_eq ▸ hu.map e.toMonoidHom),
      fun a b ⟨k, hk⟩ ↦ ?_⟩
    have hdvd : (2 : ℤ) ∣ e a * e b := ⟨e k, by rw [← map_mul, hk, map_mul, h2_eq]⟩
    rcases h2_prime_int.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      refine ⟨e.symm c, ?_⟩
      apply e.injective
      rw [map_mul, h2_eq, e.apply_symm_apply, hc]
    · right
      refine ⟨e.symm c, ?_⟩
      apply e.injective
      rw [map_mul, h2_eq, e.apply_symm_apply, hc]
  have hspan_prime : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime :=
    Ideal.span_singleton_prime h2_prime.ne_zero |>.mpr h2_prime
  have hspan_ne_bot : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊥ := by
    intro hbot
    have hmem : (2 : 𝓞 ℚ) ∈ (⊥ : Ideal (𝓞 ℚ)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    exact h2_prime.ne_zero (Ideal.mem_bot.mp hmem)
  let w : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(2 : 𝓞 ℚ)}, hspan_prime, hspan_ne_bot⟩
  have h2_alg :
      algebraMap ℚ (w.adicCompletion ℚ) 2 =
        HeightOneSpectrum.adicCompletion.ofCompletion
          (↑(WithVal.toVal (w.valuation ℚ) (algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ))) :
            (w.valuation ℚ).Completion) := by
    have h1 : algebraMap ℚ (w.adicCompletion ℚ) 2 =
        algebraMap (𝓞 ℚ) (w.adicCompletion ℚ) (2 : 𝓞 ℚ) := by
      rw [map_ofNat, map_ofNat]
    rw [h1]
    exact congrFun
      (HeightOneSpectrum.algebraMap_adicCompletion (R := 𝓞 ℚ) (K := ℚ) (S := 𝓞 ℚ) w) (2 : 𝓞 ℚ)
  refine ⟨w, Ideal.subset_span (Set.mem_singleton _), ?_, rfl, ?_, ?_, ?_⟩
  · intro h
    have hval : (pUnit ℚ 2 Nat.prime_two : ℚ) = (1 : ℚ) := congrArg Units.val h
    norm_num [pUnit] at hval
  · exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℚ (w.adicCompletion ℚ))
      (RingHom.injective _) (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  · rw [h2_alg]
    exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 ℚ) ℚ w (2 : 𝓞 ℚ)
  · rw [h2_alg, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w (2 : 𝓞 ℚ)).mpr
      (Ideal.subset_span (Set.mem_singleton _))

/-- Sanity check for `LocalTestOverX`: every local test over `K = H_w` admits an identity morphism
and its structural map `W.toH` extends `W.test.algebraMapB`. -/
theorem localTestOverX_sanity
    {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {v : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M v) :
    Nonempty (LocalTestOverX.Hom W W) ∧
    W.toH.comp (algebraMap (𝓞 H) H) = W.test.algebraMapB :=
  ⟨⟨⟨⟨𝟙 W.test, rfl⟩, RingHom.id_comp _⟩⟩, W.toH_comp_algebraMapB⟩

end NonVacuityWitness

end Masullo.PartIV.Chapter1
