module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Crystal
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal

/-! Glue the actual first-order connections once the underlying module
on the closed affines is realized by a sheaf. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u

section Closed

private theorem pd_morphism_of_bot {B C : DividedPowerRing.{u}} (f : B →+* C)
    (h : B.ideal = ⊥) : B.dividedPowers.IsDPMorphism C.dividedPowers f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

/-- The closed affine itself, with zero PD ideal, as in GB §5. -/
@[expose] def trivialThickening {A : DividedPowerRing.{u}} (T : CrisBase A) : Cris T where
  B := .of T.R ⊥ (dividedPowersBot T.R)
  alg := T.alg
  compatible := by
    obtain ⟨δ, hδ⟩ := T.extends_pd
    generalize hI : A.ideal.map (algebraMap A T.R) = J at δ hδ
    have heq : (⊥ : Ideal T.R) + A.ideal.map (algebraMap A T.R) = J := by
      rw [Ideal.add_eq_sup, bot_sup_eq, hI]
    clear hI
    subst J
    exact ⟨δ, hδ, pd_morphism_of_bot (B := .of T.R ⊥ (dividedPowersBot T.R))
      (C := .of T.R _ δ) (RingHom.id T.R) rfl⟩
  augmentation := AlgHom.id _ _
  surjective := Function.surjective_id
  ker_eq := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  bounded := ⟨1, 1, by
    dsimp only
    rw [PNat.one_coe, DividedPowers.pdFiltration_one]
    exact Submodule.smul_bot' _⟩

variable {H : Situation.{u}}

/-- The canonical object with zero thickening ideal on a chart. -/
@[expose] def closed (c : Chart H) : GlobalCris.Object H := ⟨c, trivialThickening c.base⟩

private theorem closed_map {a : Chart H} {Y : GlobalCris.Object H}
    (h : a.U.1 ≤ Y.chart.U.1) (hv : a.V.1 ≤ Y.chart.V.1)
    (hY : Function.Bijective Y.D.augmentation) :
    ∃ f : closed a ⟶ Y, ∀ x, f.ring x = H.X.presheaf.map (homOfLE h).op (Y.D.augmentation x) := by
  let w : Y.chart.base.R →+* a.base.R := (H.X.presheaf.map (homOfLE h).op).hom
  let v : Y.chart.A →+* a.A := (H.S.scheme.presheaf.map (homOfLE hv).op).hom
  let u : Y.D.B →+* (closed a).D.B := w.comp Y.D.augmentation.toRingHom
  have ht : Y.D.B.ideal = ⊥ := Y.D.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot Y.D.augmentation.toRingHom).mp hY.1)
  have e : (algebraMap a.A a.base.R).comp v = w.comp (algebraMap Y.chart.A Y.chart.base.R) :=
    congrArg CommRingCat.Hom.hom ((H.f.map_appLE a.over (homOfLE hv).op).trans
      (H.f.appLE_map Y.chart.over (homOfLE h).op).symm)
  exact ⟨⟨hv, h, u, pd_morphism_of_bot u ht, fun x =>
    (congrArg w (Y.D.augmentation.commutes x)).trans (RingHom.congr_fun e x).symm,
    fun _ => rfl⟩, fun _ => rfl⟩

/-- Evaluation on a closed affine, before taking any connection. -/
@[expose] def moduleAt (G : GlobalCris.Crystal H) (T : GlobalCris.Object H) : ModuleCat.{u} T.D.B :=
  ((coefficients H).obj G).obj (op T)

/-- The underlying module descent problem. No connections, forms or
coordinate operators occur in these data. -/
structure ClosedSections (G : GlobalCris.Crystal H) (M : H.X.Modules) where
  value (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) :
    moduleAt G T ≃+ T.chart.sections M
  scalar (T : GlobalCris.Object H) (hT : Function.Bijective T.D.augmentation) (b : T.D.B) m :
    value T hT (b • m) = T.D.augmentation b • value T hT m
  natural {X Y : GlobalCris.Object H} (hX : Function.Bijective X.D.augmentation)
    (hY : Function.Bijective Y.D.augmentation) (f : X ⟶ Y) (m : moduleAt G Y) :
    value X hX (((coefficients H).obj G).map f.op m) =
      M.val.map (homOfLE f.openLE).op (value Y hY m)

end Closed

section Gluing

variable {H : Situation.{u}} [Smooth H.f] {G : GlobalCris.Crystal H} {M : H.X.Modules}

/-- Finite type on an affine chart of a smooth situation. -/
theorem chart_finiteType (c : Chart H) : Algebra.FiniteType c.A c.base.R :=
  H.f.finiteType_appLE c.V.2 c.U.2 c.over

attribute [local instance] chart_finiteType

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On every affine, express the first-order
connection in terms of Kähler differentials on the closed open. -/
theorem ClosedSections.local_connection (s : ClosedSections G M) (c : Chart H) :
    letI := chart_finiteType c
    let T := trivialThickening c.base
    let E := fixedCrystal G c
    let a : E.value T ≃+ c.sections M := s.value (closed c) Function.bijective_id
    ∃ (conn : TauCeti.ModuleConnection (KaehlerDifferential.D c.A c.base.R) (c.sections M))
      (forms : E.value T ⊗[T.B] T.Omega ≃+ c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R),
      (∀ m b, forms (m ⊗ₜ[T.B] T.d b) = a m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R b) ∧
      ∀ m, forms (E.connection T m) = conn (a m) :=
  closed_connection (trivialThickening c.base) (fixedCrystal G c) Function.bijective_id
    (c.sections M) (s.value (closed c) Function.bijective_id) (s.scalar (closed c) Function.bijective_id)

/-- The augmentation at the first factorial level has zero kernel. -/
theorem level_zero {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (P : CrystalPresentation S) : Function.Bijective (P.fiber 0).augmentation := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((P.fiber 0).ker_eq.trans ?_),
    (P.fiber 0).surjective⟩
  have h : ((1 : ℕ) : (P.fiber 0).B) • (P.fiber 0).B.dividedPowers.pdFiltration 1 = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A P.P)
      (RingHom.ker P.π.toRingHom) 1 1
  rwa [Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at h

/-- A connection on the sheaf with its comparison on every closed evaluation. -/
structure Glued (s : ClosedSections G M) where
  conn : ZariskiConnection (H := H) M
  compare (Y : GlobalCris.Object H) (hY : Function.Bijective Y.D.augmentation) :
    letI := chart_finiteType Y.chart
    let T := Y.D
    let E := fixedCrystal G Y.chart
    let a : E.value T ≃+ Y.chart.sections M := s.value Y hY
    ∃ k : E.value T ⊗[T.B] T.Omega →+
          Y.chart.sections M ⊗[Y.chart.base.R] KaehlerDifferential Y.chart.A Y.chart.base.R,
      (∀ m b, k (m ⊗ₜ[T.B] T.d b) = a m ⊗ₜ[Y.chart.base.R]
        KaehlerDifferential.D Y.chart.A Y.chart.base.R (T.augmentation b)) ∧
      ∀ m, k (E.connection T m) = conn.nabla Y.chart (a m)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The comparison on the first level is
the GB association between the original crystal and this connection. -/
def Glued.association {s : ClosedSections G M} (u : Glued s) :
    Association G M u.conn where
  value c := s.value (c.level 0) (level_zero c.P)
  laws := {
    scalar := fun c => s.scalar (c.level 0) (level_zero c.P)
    restrict := fun {a b} => s.natural (X := a.level 0) (Y := b.level 0)
      (level_zero a.P) (level_zero b.P)
    connection := fun c => u.compare (c.level 0) (level_zero c.P) }

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Glue the connections by restriction
to the trivial thickening of each smaller affine open. The input is only
the underlying module with its natural identifications of sections. -/
theorem ClosedSections.glue (s : ClosedSections G M) : Nonempty (Glued s) := by
  choose nabla forms hd hm using s.local_connection
  let D : ZariskiConnection.Data (H := H) M := ⟨nabla⟩
  have comp (Y : GlobalCris.Object H) (hY : Function.Bijective Y.D.augmentation)
      (a : Chart H) (h : a.U.1 ≤ Y.chart.U.1) (hv : a.V.1 ≤ Y.chart.V.1) :
      letI := chart_finiteType Y.chart
      let E := fixedCrystal G Y.chart
      let r : E.value Y.D → a.sections M := fun m => M.val.map (homOfLE h).op (s.value Y hY m)
      ∃ k : E.value Y.D ⊗[Y.D.B] Y.D.Omega →+
          a.sections M ⊗[a.base.R] KaehlerDifferential a.A a.base.R,
        (∀ m b, k (m ⊗ₜ[Y.D.B] Y.D.d b) = r m ⊗ₜ[a.base.R] KaehlerDifferential.D a.A a.base.R
          (H.X.presheaf.map (homOfLE h).op (Y.D.augmentation b))) ∧
        ∀ m, k (E.connection Y.D m) = nabla a (r m) := by
    intro E r
    obtain ⟨f, hf⟩ := closed_map h hv hY
    have : Algebra.FiniteType (closed a).chart.A (closed a).chart.base.R := chart_finiteType a
    obtain ⟨k, hk, hc⟩ := restrict_connection G f
    refine ⟨(forms a).toAddMonoidHom.comp k, ?_, ?_⟩
    · intro m b
      refine (congrArg (forms a) (hk m b)).trans ((hd a _ _).trans ?_)
      exact congrArg₂ (TensorProduct.tmul a.base.R)
        (s.natural Function.bijective_id hY f m)
        (congrArg (KaehlerDifferential.D a.A a.base.R) (hf b))
    · intro m
      exact (congrArg (forms a) (hc m)).trans ((hm a _).trans
        (congrArg (nabla a) (s.natural Function.bijective_id hY f m)))
  have laws : ZariskiConnection.Laws M D := by
    constructor
    intro a b h hv
    obtain ⟨k, hk, hc⟩ := comp (closed b) Function.bijective_id a h hv
    refine ⟨k.comp (forms b).symm.toAddMonoidHom, ?_, ?_⟩
    · intro m x
      obtain ⟨z, rfl⟩ := (s.value (closed b) Function.bijective_id).surjective m
      exact (congrArg k ((forms b).symm_apply_eq.mpr (hd b z x).symm)).trans (hk z x)
    · intro m
      obtain ⟨z, rfl⟩ := (s.value (closed b) Function.bijective_id).surjective m
      exact (congrArg k ((forms b).symm_apply_eq.mpr (hm b z).symm)).trans (hc z)
  refine ⟨⟨⟨D, laws⟩, ?_⟩⟩
  intro Y hY T E a
  obtain ⟨k, hk, hc⟩ := comp Y hY Y.chart le_rfl le_rfl
  have he (m : E.value T) : M.val.map (homOfLE (le_refl Y.chart.U.1)).op (a m) = a m :=
    M.val.map_id_apply _ _
  refine ⟨k, ?_, fun m => (hc m).trans (congrArg (nabla Y.chart) (he m))⟩
  intro m b
  exact (hk m b).trans (congrArg₂ (TensorProduct.tmul Y.chart.base.R) (he m)
    (congrArg (KaehlerDifferential.D Y.chart.A Y.chart.base.R)
      (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op Y.chart.U.1)) (T.augmentation b))))

end Gluing
end Masullo.ADIV.FibreConnection
