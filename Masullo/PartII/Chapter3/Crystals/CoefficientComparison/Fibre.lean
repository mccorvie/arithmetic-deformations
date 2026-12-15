module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Connection
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Match
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms

/-! Recover the connection on the special fibre on all affine evaluations. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
local notation "Sp" => specialFibreSituation B
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "c" => specialFibreChart B C
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
attribute [local instance] chart_finiteType specialFibre_smooth

section Affine

variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]
  {P : Presentation B} {G : GlobalCris.Crystal (specialFibreSituation B)}
  {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)} {E : Crystal S}

private theorem closed_horizontal (v : Evaluation P F G)
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (d : AffineReduction (C := C) (S := S) F ρ E)
    (T : Cris S) (hT : Function.Bijective T.augmentation) :
    let Y := trivialThickening (c).base
    let L := GlobalCris.fixedCrystal G (c)
    ∃ (a : E.value T ≃+ L.value Y) (k : E.value T ⊗[T.B] T.Omega →+ L.value Y ⊗[Y.B] Y.Omega),
      (∀ (b : T.B) m, a (b • m) = (show Y.B from ρ (T.augmentation b)) • a m) ∧
      (∀ m b, k (m ⊗ₜ[T.B] T.d b) = a m ⊗ₜ[Y.B] Y.d (ρ (T.augmentation b))) ∧
      ∀ m, k (E.connection T m) = L.connection Y (a m) := by
  intro Y L
  obtain ⟨q, q', τ, hd, hf⟩ := identify hρ T hT
  obtain ⟨n, l, r, hx⟩ := paired_lists hρ T T.firstOrder (face T)
  obtain ⟨A⟩ := compare_list l v d q
  obtain ⟨D⟩ := compare_list r v d q'
  let α : E.value T →ₛₗ[q.ring.toRingHom] L.value Y :=
    { A.e.toAddMonoidHom with map_smul' := A.scalar }
  let k := tensorSemilinearAddHom α τ
  have hk (m : E.value T) (x : T.B) : k (m ⊗ₜ[T.B] T.d x) = A.e m ⊗ₜ[Y.B] Y.d (q.ring x) :=
    congrArg (α m ⊗ₜ[Y.B] ·) (hd x)
  have hq (x : T.B) : q.ring x = (show Y.B from ρ (T.augmentation x)) := q.aug x
  refine ⟨A.e, k, ?_, ?_, horizontal E T L Y q.ring.toRingHom q'.ring.toRingHom
    A.e.toAddMonoidHom D.e.toAddMonoidHom D.scalar hf ?_ k hk⟩
  · intro b m
    exact (A.scalar b m).trans (congrArg (· • (show L.value Y from A.e m)) (hq b))
  · intro m b
    exact (hk m b).trans (congrArg (fun t : Y.B => α m ⊗ₜ[Y.B] Y.d t) (hq b))
  · intro i m
    exact Comparison.natural l r A D (pick i) (face T i) (face Y i) (hx i) (hf i) m

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The descended connection identifies
with every prescribed affine realization on every trivial thickening. -/
theorem Evaluation.affine (v : Evaluation P F G)
    {M : (Sp).X.Modules} {s : ClosedSections G M} (u : Glued s)
    (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (d : AffineReduction (C := C) (S := S) F ρ E)
    (T : Cris S) (hT : Function.Bijective T.augmentation) :
    let q := ρ.toRingHom.comp T.augmentation.toRingHom
    ∃ (e : E.value T ≃+ (c).sections M)
      (forms : E.value T ⊗[T.B] T.Omega ≃+
        (c).sections M ⊗[(c).base.R] KaehlerDifferential (c).A (c).base.R),
      (∀ (b : T.B) m, e (b • m) = (show (c).base.R from q b) • e m) ∧
      (∀ m b, forms (m ⊗ₜ[T.B] T.d b) =
        e m ⊗ₜ[(c).base.R] KaehlerDifferential.D (c).A (c).base.R (q b)) ∧
      ∀ m, forms (E.connection T m) = u.conn.nabla (c) (e m) := by
  intro q
  obtain ⟨a, k, ha, hk, hc⟩ := closed_horizontal v hρ d T hT
  let X := closed (c)
  let b := s.value X Function.bijective_id
  let e : E.value T ≃+ (c).sections M := a.trans b
  have he (z : T.B) (m : E.value T) : e (z • m) = (show (c).base.R from q z) • e m :=
    (congrArg b (ha z m)).trans (s.scalar X Function.bijective_id (q z) (a m))
  obtain ⟨forms, _, hd⟩ := forms_equiv C ρ hρ E T hT ((c).sections M) e he
  obtain ⟨j, hj, hn⟩ := u.compare X Function.bijective_id
  have h : forms.toAddMonoidHom = j.comp k := by
    apply tensor_addHom_ext_of_span T.d (d_span T)
    intro m z
    exact (hd m z).trans (((congrArg j (hk m z)).trans (hj _ _)).symm)
  exact ⟨e, forms, he, hd, fun m => (DFunLike.congr_fun h _).trans
    ((congrArg j (hc m)).trans (hn (a m)))⟩

end Affine
end Masullo.ADIV.FibreConnection
