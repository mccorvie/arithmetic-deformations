module

public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Points
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Labels
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2938–2947, 3007–3038).
Complete, Theorem I.3.1.3.1, pp. 76–77 (1:eq:normal-algebra, lines 5638–5645,
1:eq:hab-cone and 1:eq:tangent-quotient, lines 5705–5730).

In every degree the differential of an equation pairs its conormal class
with a tuple of velocities. Smoothness splits the conormal injection. This
identifies the conormal with the full dual of the quotient by the diagonal
tangent space. The formula for the identification is independent of the split.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial TangentNerve
open _root_.Masullo.ADII.Affine
open scoped TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Duality

variable {B K M Q : Type} [CommRing B] [CommRing K]
  [AddCommGroup M] [Module B M] [AddCommGroup Q] [Module K Q] {d : ℕ}
local notation "V" => (Fin d → K)
local notation "ε" => Pi.basisFun K (Fin d)

private theorem pairing_expand (l : Module.Dual K V) (v : V) :
    ∑ i, l (ε i) * v i = l v := by
  have h := congrArg l ((ε).sum_repr v)
  simp only [map_sum, Pi.basisFun_repr, map_smul, smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

private theorem descend_pairing (e : B ≃+* K) (u : V →ₗ[K] Q) (hu : Function.Surjective u)
    (H : M →ₛₗ[(e : B →+* K)] Module.Dual K V)
    (hk : ∀ v w, u v = u w ↔ ∀ x, H x v = H x w) :
    ∃ F : M →ₛₗ[(e : B →+* K)] Module.Dual K Q, ∀ x v, F x (u v) = H x v := by
  have h (x : M) : LinearMap.ker u ≤ LinearMap.ker (H x) := by
    intro v hv
    exact LinearMap.mem_ker.mpr (((hk v 0).mp
      ((LinearMap.mem_ker.mp hv).trans (map_zero u).symm) x).trans (map_zero _))
  let F (x : M) := u.liftOfSurjective hu ⟨H x, h x⟩
  have hf (x : M) (v : V) : F x (u v) = H x v := LinearMap.equivOfSurjective_apply hu (h x)
  exact ⟨{ toFun := F
           map_add' := by
             intro x y
             apply LinearMap.ext
             intro z
             obtain ⟨v, rfl⟩ := hu z
             rw [LinearMap.add_apply, hf, hf, hf, map_add, LinearMap.add_apply]
           map_smul' := by
             intro a x
             apply LinearMap.ext
             intro z
             obtain ⟨v, rfl⟩ := hu z
             rw [LinearMap.smul_apply, hf, hf, map_smulₛₗ, LinearMap.smul_apply] }, hf⟩

private theorem duality (e : B ≃+* K) (u : V →ₗ[K] Q) (hu : Function.Surjective u)
    (H : M →ₛₗ[(e : B →+* K)] Module.Dual K V)
    (hk : ∀ v w, u v = u w ↔ ∀ x, H x v = H x w)
    (b : Fin d → M) (hb : ∀ x, ∑ i, e.symm (H x (ε i)) • b i = x) :
    ∃ F : M ≃ₛₗ[(e : B →+* K)] Module.Dual K Q, ∀ x v, F x (u v) = H x v := by
  obtain ⟨F, hf⟩ := descend_pairing e u hu H hk
  have eval (c : Fin d → K) (v : V) :
      H (∑ i, e.symm (c i) • b i) v = ∑ i, c i * H (b i) v := by
    simp only [map_sum, map_smulₛₗ, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have he (v : V) : u (fun i => H (b i) v) = u v := by
    apply (hk _ _).mpr
    intro x
    exact (pairing_expand (H x) _).symm.trans
      ((eval (fun i => H x (ε i)) v).symm.trans (congrArg (fun t => H t v) (hb x)))
  have inj : Function.Injective F := by
    intro x y h
    have h' : H x = H y := LinearMap.ext fun v =>
      (hf x v).symm.trans ((congrArg (fun l : Module.Dual K Q => l (u v)) h).trans (hf y v))
    exact (hb x).symm.trans (by rw [h', hb])
  have sur : Function.Surjective F := by
    intro l
    refine ⟨∑ i, e.symm (l (u (ε i))) • b i, LinearMap.ext fun z => ?_⟩
    obtain ⟨v, rfl⟩ := hu z
    rw [hf, eval (fun i => l (u (ε i)))]
    exact (pairing_expand (l.comp u) (fun i => H (b i) v)).trans (congrArg l (he v))
  exact ⟨LinearEquiv.ofBijective F ⟨inj, sur⟩, hf⟩

end Duality

section Presentation

variable {d : ℕ} {L K : Type} [CommRing L] [CommRing K]
local notation "P" => MvPolynomial (Fin d) L
variable (I : Ideal (MvPolynomial (Fin d) L))
local notation "B" => (P ⧸ I)
local notation "q" => Ideal.Quotient.mk I
local notation "lin" => SymmetricAlgebra.ι B (Ideal.Cotangent I)
local notation "V" => (Fin d → K)
local notation "ε" => Pi.basisFun K (Fin d)

open KaehlerDifferential in
private theorem gradient_split [Algebra.FormallySmooth L B] :
    ∃ b : Fin d → I.Cotangent, ∀ f : I,
      ∑ i, q (pderiv i f.val) • b i = I.toCotangent f := by
  have h : Function.Surjective (algebraMap P B) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := L) h).mp
    (inferInstanceAs (Algebra.FormallySmooth L B))
  have hI : RingHom.ker (algebraMap P B) = I := Ideal.mk_ker
  let φ := (Ideal.Cotangent.equivOfEq _ _ hI).toLinearMap.comp l
  let ψ := φ.comp (TensorProduct.mk P B _ 1)
  refine ⟨fun i => ψ (D L P (X i)), fun f => ?_⟩
  have hD := (mvPolynomialBasis L (Fin d)).sum_repr (D L P f.val)
  simp only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply] at hD
  have hψ := congrArg ψ hD
  simp only [map_sum, map_smul] at hψ
  have sm (p : P) (m : I.Cotangent) : q p • m = p • m :=
    IsScalarTower.algebraMap_smul B p m
  simp only [sm]
  refine hψ.trans ?_
  let g : RingHom.ker (algebraMap P B) := ⟨f.val, hI.symm ▸ f.property⟩
  have hg := LinearMap.congr_fun hl (Ideal.toCotangent _ g)
  rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, LinearMap.id_apply] at hg
  exact (congrArg (Ideal.Cotangent.equivOfEq _ _ hI) hg).trans
    (Ideal.Cotangent.equivOfEq_toCotangent _ _ hI g)

variable (e : (MvPolynomial (Fin d) L ⧸ I) ≃+* K)

private def pairing (x : I.Cotangent) (v : V) : K :=
  e (normalPoint I (e.symm ∘ v) (lin x))

private theorem pairing_apply (f : I) (v : V) :
    pairing I e (I.toCotangent f) v = ∑ i, e (q (pderiv i f.val)) * v i := by
  simp only [pairing, normalPoint_apply, RingHom.comp_apply, Algebra.algebraMap_self_apply,
    Function.comp_apply, map_sum, map_mul, RingEquiv.apply_symm_apply]

private theorem pairing_basis (f : I) (i : Fin d) :
    e.symm (pairing I e (I.toCotangent f) (ε i)) = q (pderiv i f.val) := by
  rw [pairing_apply, Finset.sum_eq_single i]
  · rw [Pi.basisFun_apply, Pi.single_eq_same, mul_one, RingEquiv.symm_apply_apply]
  · intro j _ h
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne h, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

private def covector (x : I.Cotangent) : Module.Dual K V where
  toFun := pairing I e x
  map_add' := by
    obtain ⟨f, rfl⟩ := I.toCotangent_surjective x
    intro v w
    simp only [pairing_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    obtain ⟨f, rfl⟩ := I.toCotangent_surjective x
    intro c v
    simp only [pairing_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private def gradient : I.Cotangent →ₛₗ[(e : B →+* K)] Module.Dual K V where
  toFun := covector I e
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    change pairing I e (x + y) v = pairing I e x v + pairing I e y v
    simp only [pairing, map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro v
    change pairing I e (c • x) v = e c * pairing I e x v
    simp only [pairing, map_smul, smul_eq_mul, map_mul]

private theorem gradient_eq_iff (v w : V) :
    (∀ x, gradient I e x v = gradient I e x w) ↔
      ∃ δ : Derivation L B B, ∀ i, e.symm (v i) - e.symm (w i) = δ (q (X i)) := by
  refine Iff.trans ?_ (normalPoint_eq_iff I (e.symm ∘ v) (e.symm ∘ w))
  constructor
  · intro he
    apply SymmetricAlgebra.algHom_ext
    exact LinearMap.ext fun x => e.injective (he x)
  · intro h x
    change pairing I e x v = pairing I e x w
    rw [pairing, pairing, h]


variable [Algebra L K]

private def conjugate {R T : Type} [CommRing R] [CommRing T] [Algebra L R] [Algebra L T]
    (a : R ≃ₐ[L] T) (δ : Derivation L R R) : Derivation L T T :=
  Derivation.mk' (a.toLinearMap.comp (δ.toLinearMap.comp a.symm.toLinearMap)) (by
    intro x y
    change a (δ (a.symm (x * y))) = x • a (δ (a.symm y)) + y • a (δ (a.symm x))
    rw [map_mul, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply])

private theorem conormal_duality [Algebra.FormallySmooth L B]
    {Q : Type} [AddCommGroup Q] [Module K Q] (a : B ≃ₐ[L] K)
    (u : V →ₗ[K] Q) (hu : Function.Surjective u)
    (hk : ∀ v w, u v = u w ↔
      ∃ δ : Derivation L K K, ∀ i, v i - w i = δ (a (q (X i)))) :
    ∃ F : I.Cotangent ≃ₛₗ[(a.toRingEquiv : B →+* K)] Module.Dual K Q,
      ∀ (f : I) (v : V), F (I.toCotangent f) (u v) =
        ∑ i, a (q (pderiv i f.val)) * v i := by
  have he (v w : V) : u v = u w ↔
      ∀ x, gradient I a.toRingEquiv x v = gradient I a.toRingEquiv x w := by
    rw [hk, gradient_eq_iff]
    constructor
    · rintro ⟨δ, h⟩
      refine ⟨conjugate a.symm δ, fun i => ?_⟩
      exact (map_sub a.symm _ _).symm.trans (congrArg a.symm (h i))
    · rintro ⟨δ, h⟩
      refine ⟨conjugate a δ, fun i => ?_⟩
      change _ = a (δ (a.symm (a _)))
      rw [AlgEquiv.symm_apply_apply, ← h]
      change _ = a (a.symm (v i) - a.symm (w i))
      rw [map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := gradient_split I
  have h (x : I.Cotangent) :
      ∑ i, a.toRingEquiv.symm (gradient I a.toRingEquiv x (ε i)) • b i = x := by
    obtain ⟨f, rfl⟩ := I.toCotangent_surjective x
    refine Eq.trans ?_ (hb f)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun c : B => c • b i) (pairing_basis I a.toRingEquiv f i)
  obtain ⟨F, hf⟩ := duality a.toRingEquiv u hu (gradient I a.toRingEquiv) he b h
  exact ⟨F, fun f v => (hf _ _).trans (pairing_apply I a.toRingEquiv f v)⟩

end Presentation

section ChainRule

variable {σ τ L K : Type} [Fintype σ] [Fintype τ] [CommRing L] [CommRing K] [Algebra L K]

-- The expansion is taken after substitution, so the same variable can be
-- used several times. A formula for injective renamings would not suffice.
private theorem sum_rename (a : σ → τ) (x : MvPolynomial τ L →ₐ[L] K) (v : τ → K)
    (f : MvPolynomial σ L) :
    ∑ i, x (pderiv i (rename a f)) * v i =
      ∑ j, x (rename a (pderiv j f)) * v (a j) := by
  let _ := x.toRingHom.toAlgebra
  have : IsScalarTower L (MvPolynomial τ L) K :=
    IsScalarTower.of_algebraMap_eq fun c => (x.commutes c).symm
  let D := mkDerivation L v
  let d := D.toLinearMap.toAddMonoidHom
  have hc (c : L) : d (C c) = 0 := derivation_C D c
  have hd (p q) : d (p * q) = x p * d q + x q * d p := by
    rw [show d (p * q) = p • d q + q • d p from D.leibniz p q,
      Algebra.smul_def, Algebra.smul_def]
    rfl
  have hx (i) : d (X i) = v i := mkDerivation_X L v i
  have h := derivative_expansion x.toRingHom d hc hd (rename a f)
  have h' := derivative_expansion (x.comp (rename a)).toRingHom
    (d.comp (rename a).toRingHom.toAddMonoidHom)
    (fun c => by change d (rename a (C c)) = 0; rw [rename_C, hc])
    (fun p q => by
      change d (rename a (p * q)) = _
      rw [map_mul]
      exact hd _ _) f
  change d (rename a f) = ∑ i, x (rename a (pderiv i f)) * d (rename a (X i)) at h'
  simp only [rename_X, hx] at h'
  simp only [hx] at h
  exact h.symm.trans h'

private theorem sum_X (x : MvPolynomial σ L →+* K) (v : σ → K) (i : σ) :
    ∑ j, x (pderiv j (X i)) * v j = v i := by
  classical
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, map_one, one_mul]
  · intro j _ h
    rw [pderiv_X_of_ne (Ne.symm h), map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

end ChainRule

section Blocks

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (L : Type) [CommRing L]
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)
local notation "ι[" n "]" => Fin (((n)+1)*Finset.card (Subtype.val W))
local notation "I[" n "]" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n))
local notation "B[" n "]" => (MvPolynomial ι[n] L ⧸ I[n])
local notation "E" => (Fin (Finset.card (Subtype.val W)) → K)
local notation "T" => (labelTangent L A W)
local notation "Q[" n "]" => ((Fin ((n)+1) → E) ⧸ diagonal T (n))
local notation "e[" n "]" => (coefficients A W L (n))

private def tupleClass (n : ℕ) : (ι[n] → K) →ₗ[K] Q[n] :=
  (diagonal T n).mkQ.comp (LinearMap.pi fun p => LinearMap.pi fun i => LinearMap.proj idx(p,i))

private theorem tupleClass_mk (n : ℕ) (y : Fin (n+1) → E) :
    tupleClass A W L n (Function.uncurry y ∘ finProdFinEquiv.symm) = (diagonal T n).mkQ y := by
  apply congrArg (diagonal T n).mkQ
  funext p i
  change Function.uncurry y (finProdFinEquiv.symm idx(p,i)) = y p i
  rw [Equiv.symm_apply_apply]
  rfl

private theorem tupleClass_surjective (n : ℕ) : Function.Surjective (tupleClass A W L n) := by
  intro z
  obtain ⟨y, rfl⟩ := (diagonal T n).mkQ_surjective z
  exact ⟨_, tupleClass_mk A W L n y⟩

private theorem tupleClass_eq (n : ℕ) (v w : ι[n] → K) :
    tupleClass A W L n v = tupleClass A W L n w ↔
      ∃ δ : Derivation L K K, ∀ i, v i - w i =
        δ (e[n] (Ideal.Quotient.mk I[n] (X i))) := by
  rw [tupleClass, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t.compDer (KaehlerDifferential.D L K), fun i => ?_⟩
    obtain ⟨⟨p, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [coefficients_X]
    have ht : T t j = v idx(p,j) - w idx(p,j) := congrFun (congrFun h p) j
    rw [labelTangent, tangent_apply] at ht
    exact ht.symm
  · rintro ⟨δ, h⟩
    refine ⟨δ.liftKaehlerDifferential, ?_⟩
    funext p j
    change T δ.liftKaehlerDifferential j = v idx(p,j) - w idx(p,j)
    rw [labelTangent, tangent_apply, cotangentLabel, Derivation.liftKaehlerDifferential_comp_D,
      h, coefficients_X, label]

private theorem conormal_exists (n : ℕ) :
    ∃ F : I[n].Cotangent ≃ₛₗ[(e[n].toRingEquiv : B[n] →+* K)] Module.Dual K Q[n],
      ∀ (f : I[n]) (y : Fin (n+1) → E), F (I[n].toCotangent f) ((diagonal T n).mkQ y) =
        ∑ i, e[n] (Ideal.Quotient.mk I[n] (pderiv i f.val)) * Function.uncurry y
          (finProdFinEquiv.symm i) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth L B[n] := Algebra.Smooth.of_equiv e[n].symm
  obtain ⟨F, hf⟩ := conormal_duality I[n] e[n] (tupleClass A W L n)
    (tupleClass_surjective A W L n) (tupleClass_eq A W L n)
  refine ⟨F, fun f y => ?_⟩
  rw [← tupleClass_mk, hf]
  rfl

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77, (1:eq:tangent-quotient).
In every degree, the conormal of the presentation is the dual of the ambient
tuples modulo simultaneous translation by a tangent vector. Scalars are
identified by the canonical coefficient isomorphism. -/
def conormalEquiv (n : ℕ) :
    I[n].Cotangent ≃ₛₗ[(e[n].toRingEquiv : B[n] →+* K)] Module.Dual K Q[n] :=
  (conormal_exists A W L n).choose

/-- The covector of an equation is its differential, evaluated at any lift
of the tuple class. -/
theorem conormalEquiv_apply {n : ℕ} (f : I[n]) (y : Fin (n+1) → E) :
    conormalEquiv A W L n (I[n].toCotangent f) ((diagonal T n).mkQ y) =
      ∑ i, e[n] (Ideal.Quotient.mk I[n] (pderiv i f.val)) * Function.uncurry y
        (finProdFinEquiv.symm i) :=
  (conormal_exists A W L n).choose_spec f y

open ToricPresentation (blockIndex)

variable {n l : ℕ}

/-- Relabelling preserves the presentation ideal over any coefficient ring. -/
theorem blockRelations_le_comap (α : Fin (n+1) → Fin (l+1)) :
    I[n] ≤ I[l].comap (rename (blockIndex α)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  change rename (blockIndex α) (MvPolynomial.map (algebraMap ℤ L) f) ∈ I[l]
  rw [← map_rename]
  exact Ideal.mem_map_of_mem _ (relations_map A W α hf)

private theorem coefficients_rename (α : Fin (n+1) → Fin (l+1)) (f : MvPolynomial ι[n] L) :
    e[l] (Ideal.Quotient.mk I[l] (rename (blockIndex α) f)) = e[n] (Ideal.Quotient.mk I[n] f) := by
  let ev (j : ℕ) := e[j].toAlgHom.comp (Ideal.Quotient.mkₐ L I[j])
  suffices (ev l).comp (rename (blockIndex α)) = ev n from AlgHom.congr_fun this f
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨⟨p, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [AlgHom.comp_apply, rename_X, blockIndex, Equiv.symm_apply_apply]
  exact (coefficients_X A W L (α p) j).trans (coefficients_X A W L p j).symm

/-- The conormal of any vertex substitution is dual to selection of the
vertices in the quotient. No condition is imposed on the initial vertex. -/
theorem conormalEquiv_reindex (α : Fin (n+1) → Fin (l+1)) (x : I[n].Cotangent) :
    conormalEquiv A W L l (Ideal.mapCotangent I[n] I[l] (rename (blockIndex α))
      (blockRelations_le_comap A W L α) x) =
      (select T α).dualMap (conormalEquiv A W L n x) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal T l).mkQ_surjective z
  obtain ⟨f, rfl⟩ := I[n].toCotangent_surjective x
  rw [Ideal.mapCotangent_toCotangent, conormalEquiv_apply, LinearMap.dualMap_apply,
    select_mk, conormalEquiv_apply]
  let ev := e[l].toAlgHom.comp (Ideal.Quotient.mkₐ L I[l])
  refine (sum_rename (blockIndex α) ev (Function.uncurry y ∘ finProdFinEquiv.symm)
    f.val).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (· * ·)
  · exact coefficients_rename A W L α _
  · simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply]
    rfl

/-- A difference of coordinates gives the corresponding difference of
velocities, including when the two endpoints coincide. -/
theorem conormalEquiv_difference (p q : Fin (n+1)) (i : Fin W.val.card)
    (h : X idx(q,i) - X idx(p,i) ∈ I[n]) (y : Fin (n+1) → E) :
    conormalEquiv A W L n (I[n].toCotangent ⟨X idx(q,i) - X idx(p,i), h⟩)
      ((diagonal T n).mkQ y) = y q i - y p i := by
  let ev := e[n].toRingEquiv.toRingHom.comp (Ideal.Quotient.mk I[n])
  let v := Function.uncurry y ∘ finProdFinEquiv.symm
  rw [conormalEquiv_apply]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  refine (congrArg₂ (· - ·) (sum_X ev v idx(q,i)) (sum_X ev v idx(p,i))).trans ?_
  simp only [v, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end Blocks

end Masullo.ADII.Hab.PowerDescent.NormalCone
