module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The GB component operators descend to the closed chart. In order to
obtain divisibility by n! at the first level we apply quasi-nilpotence
at level n and then use the transition maps. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris
open scoped AlgebraicGeometry TensorProduct
universe u

section Basis

-- The étale basis construction of GB §6, specialized below to a coefficient module.
private def etaleKaehlerBasis {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    Module.Basis (Fin d) R (KaehlerDifferential A R) :=
  letI : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  haveI : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  ((KaehlerDifferential.mvPolynomialBasis A (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin d) A) R)

private theorem etaleKaehlerBasis_apply {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    etaleKaehlerBasis t ht j = KaehlerDifferential.D A R (t j) := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  dsimp only [etaleKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  show KaehlerDifferential.D A R (MvPolynomial.aeval (R := A) t (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X]

private theorem extract {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (N : ModuleCat.{u} R) {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    ∃ p : Fin d → (N ⊗[R] KaehlerDifferential A R →+ N),
      ∀ i (m : Fin d → N), p i (∑ j, m j ⊗ₜ[R] KaehlerDifferential.D A R (t j)) = m i := by
  let b := etaleKaehlerBasis t ht
  let p (i : Fin d) := (TensorProduct.rid R N).toLinearMap.comp ((b.coord i).lTensor N)
  refine ⟨fun i => (p i).toAddMonoidHom, ?_⟩
  intro i m
  rw [map_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ h
    change (TensorProduct.rid R N) (((b.coord i).lTensor N) (m j ⊗ₜ[R] KaehlerDifferential.D A R (t j))) = 0
    rw [LinearMap.lTensor_tmul, ← etaleKaehlerBasis_apply t ht j, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right h, TensorProduct.tmul_zero, map_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim
  · change (TensorProduct.rid R N) (((b.coord i).lTensor N) (m i ⊗ₜ[R] KaehlerDifferential.D A R (t i))) = m i
    rw [LinearMap.lTensor_tmul, ← etaleKaehlerBasis_apply t ht i, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, TensorProduct.rid_tmul, one_smul]

end Basis

section Operators

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {P : CrystalPresentation S} {q : P.Frame}

private theorem descend_multiple (M : P.ModuleSystem) (m : M.limit) (n : ℕ) (r : ℕ)
    (h : ∃ y : M.level r, M.proj r m = n • y) : ∃ y : M.level 0, M.proj 0 m = n • y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨y, hy⟩ := h
    exact ih ⟨M.step r y, (M.compat r m).symm.trans
      ((congrArg (M.step r) hy).trans (map_nsmul _ _ _))⟩

private theorem descend_operators (K : CrystalMIC q) {N : Type u} [AddCommGroup N]
    (e : K.system.level 0 ≃+ N) (θ : Fin q.dim → N →+ N)
    (h : ∀ i m, θ i (e (K.system.proj 0 m)) =
      e (K.system.proj 0 (K.connection.component q i m))) :
    (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
      ∀ (n : ℕ+) j m, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ y : N, ((θ j)^[k]) m = (n : ℕ).factorial • y := by
  have hs : Function.Surjective (fun m => e (K.system.proj 0 m)) :=
    e.surjective.comp (K.system.proj_surjective 0)
  constructor
  · intro i j m
    obtain ⟨x, rfl⟩ := hs m
    rw [h, h, h, h, (K.connection.isIntegrable_iff_commute q).mp K.integrable i j x]
  · intro n j m
    obtain ⟨x, rfl⟩ := hs m
    have sc : Function.Semiconj (fun z => e (K.system.proj 0 z)) (K.connection.component q j)
        (θ j) := fun z => (h j z).symm
    obtain ⟨k₀, hk⟩ := K.quasiNilpotent.2 x (n.val - 1) j
    refine ⟨k₀, fun k hle => ?_⟩
    obtain ⟨y, hy⟩ := descend_multiple K.system _ _ _ (hk k hle)
    rw [Nat.sub_add_cancel n.pos] at hy
    exact ⟨e y, (sc.iterate_right k x).symm.trans ((congrArg e hy).trans (map_nsmul e _ _))⟩

private theorem parameter (P : CrystalPresentation S) (p : P.P) :
    (P.fiber 0).augmentation (P.parameterMap 0 p) = P.π p :=
  DFunLike.congr_fun (Cris.presentation_augmentation S P.π P.surjective 1 1).choose_spec.1 p

end Operators

section Closed

variable {H : Situation.{u}} [Smooth H.f] {G : GlobalCris.Crystal H} {M : H.X.Modules}
  {s : ClosedSections G M}

attribute [local instance] chart_finiteType

private theorem coordinates (u : Glued s) (c : Chart H) (d : ℕ) (t : Fin d → c.base.R)
    (ht : letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R) :
    ∃ θ, InCoordinates u.conn c t θ ∧ (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
      ∀ (n : ℕ+) j m, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ y : c.sections M,
        ((θ j)^[k]) m = (n : ℕ).factorial • y := by
  have : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  let P : CrystalPresentation c.base := { P := c.base.R, π := AlgHom.id _ _, surjective := Function.surjective_id }
  let q : P.Frame := ⟨d, t, ht⟩
  let E := fixedCrystal G c
  obtain ⟨Φ, v, _, hv, _⟩ := crystals_equiv_integrable_connections P q
  let K := Φ.functor.obj E
  let T : GlobalCris.Object H := ⟨c, P.fiber 0⟩
  let a : E.value (P.fiber 0) ≃+ c.sections M := s.value T (level_zero P)
  let e : K.system.level 0 ≃+ c.sections M := (v E 0).toAddEquiv.trans a
  let p := fun m => e (K.system.proj 0 m)
  obtain ⟨k, hk, hc⟩ := u.compare T (level_zero P)
  have hexp (m : K.system.limit) : u.conn.nabla c (p m) =
      ∑ j : Fin d, p (K.connection.component q j m) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j) := by
    refine (hc (v E 0 (K.system.proj 0 m))).symm.trans ((congrArg k (hv E 0 m).symm).trans ?_)
    refine (congrArg (fun z => k ((v E 0).toLinearMap.rTensor (P.fiber 0).Omega z))
      (K.connection.eval_eq_sum q 0 m)).trans ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.rTensor_tmul]
    refine (hk _ _).trans ?_
    exact congrArg (p (K.connection.component q j m) ⊗ₜ[c.base.R] ·)
      (congrArg (KaehlerDifferential.D c.A c.base.R) (parameter P (q.coord j)))
  obtain ⟨l, hl⟩ := extract (c.sections M) t ht
  let θ (j : Fin d) := (l j).comp (u.conn.nabla c).toAddMonoidHom
  have he (j : Fin d) (m : K.system.limit) :
      θ j (p m) = p (K.connection.component q j m) :=
    (congrArg (l j) (hexp m)).trans (hl j (fun i => p (K.connection.component q i m)))
  refine ⟨θ, ?_, descend_operators K e θ he⟩
  intro m
  have hs : Function.Surjective p := e.surjective.comp (K.system.proj_surjective 0)
  obtain ⟨x, rfl⟩ := hs m
  exact (hexp x).trans (Finset.sum_congr rfl fun j _ =>
    congrArg (· ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j)) (he j x).symm)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The descended connection is integrable
and quasi-nilpotent in every étale coordinate frame. -/
theorem Glued.properties (u : Glued s) :
    Integrable u.conn ∧ QuasiNilpotent M u.conn := by
  constructor
  · intro c d t ht
    obtain ⟨θ, he, hc, _⟩ := coordinates u c d t ht
    exact ⟨θ, he, hc⟩
  · intro c d t ht
    obtain ⟨θ, he, _, hn⟩ := coordinates u c d t ht
    exact ⟨θ, he, hn⟩

end Closed
end Masullo.ADIV.FibreConnection
