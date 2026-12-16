module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Cochains
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Completion
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat

/-! Complete II.3.8.2.1, p. 208. The twisted relative complex and the
derived specialization of the Adams diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open AlgebraicTopology HomologicalComplex CochainComplex.DerivedExtensionScalars
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
local notation "ι" => ComplexShape.embeddingUpNat

section Scalar

variable {T U : Type u} [CommRing T] [CommRing U]

/-- Flat scalar maps compute the total derived functor on every complex. -/
theorem flat_comparison (f : T →+* U) (hf : f.Flat) (L : CochainComplex (ModuleCat.{u} T) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} f).comparison.app L) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{u,u,u} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  have h : (quasiIso (ModuleCat.{u} T) (.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} f) := by
    intro X Y g hg
    have : QuasiIso g := hg
    change IsIso (DerivedCategory.Q.map
      (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map g))
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    exact quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars f)
  let E := totalDerivedExtensionScalars.{u,u,0} f
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts E.functor E.comparison h
  exact NatIso.isIso_app_of_isIso E.comparison L

private theorem principal (I : Ideal T) (hI : I = ⊥ ∨ ∃ d, IsRegular d ∧ I = Ideal.span {d})
    (D : CosimplicialObject (CommAlgCat.{u} T)) (hD : ∀ a, Module.Flat T (D.obj a)) :
    Nonempty ((extensionOfScalarsComplexGeneral.{u,0,u} (Ideal.Quotient.mk I)).obj
        (((affineCochains T).obj D).extend ι) ≅
      (scalarExtension (Ideal.Quotient.mk I)).obj (affineComplex D)) := by
  let L := (affineCochains T).obj D
  let f := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app (L.extend ι)
  have hf : IsIso f := by
    rcases hI with hI | ⟨d, hd, hI⟩
    · exact flat_comparison _ (RingHom.Flat.of_bijective
        ((Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hI)) _
    apply isIso_quotientComparison_of_regular I d hI hd (L.extend ι)
    intro i
    by_cases hi : ∃ n, (ι).f n = i
    · obtain ⟨n, hn⟩ := hi
      have := hD ⦋n⦌
      exact ((L.extendXIso ι hn).toLinearEquiv.isSMulRegular_congr d).mpr
        (Module.Flat.isSMulRegular_of_isRegular (M := D.obj ⦋n⦌) hd)
    · have : Subsingleton ((L.extend ι).X i) := ModuleCat.isZero_iff_subsingleton.mp
        (L.isZero_extend_X ι i (fun n h => hi ⟨n, h⟩))
      exact fun _ _ _ => Subsingleton.elim _ _
  exact ⟨(@asIso _ _ _ _ f hf).symm⟩

end Scalar

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes} [Fact p.val.Prime]

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "q" => Ideal.Quotient.mk IB
local notation "S" => B ⧸ IB
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "k" => S ⧸ pI S
local notation "Y" => adamsPullback G R p

local notation "pc" => completionFunctor (pI S) (Submodule.fg_span_singleton _)
local notation:max "coord" V:arg => fun i : Chart.generators V => pullbackCoordinate G R p i.val

section Original

variable [δ : DeltaRing p.val (CompletedBase G p)]

private theorem as_family (Z : MarkedDiagram N V p) (hZ : Z.IsCechAlexander)
    (hδ : ∀ b : B, δ.delta b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))) :
    ∃ D : Family (R := Y) p (coord V), (∀ a, Module.Flat B (D.atDeg a).ring) ∧
      Nonempty (D.rings ≅ Z.algebras) := by
  let X (a : SimplexCategory) : RelativeMark p Y (Z.algebras.obj a) :=
    { delta := (Z.point a).delta
      prism := (Z.point a).prism
      bounded := (Z.point a).bounded
      ideal_eq := (Z.point a).ideal_eq
      delta_base := fun b => ((Z.point a).base_delta b).trans
        (congrArg (algebraMap B _) (hδ b).symm)
      mark := (Z.point a).mark
      over_base := (Z.point a).over }
  let M (a : SimplexCategory) : Model (R := Y) p (copies (coord V) a) :=
    { ring := Z.algebras.obj a
      point := X a
      x := Z.lift a
      residue := Z.residue a
      universal := fun Q W t ht => by
        let W' : Marking (R := R) N p Q :=
          { delta := W.delta
            prism := W.prism
            bounded := W.bounded
            ideal_eq := W.ideal_eq
            base_delta := fun b => (W.delta_base b).trans (congrArg (algebraMap B Q) (hδ b))
            mark := W.mark
            over := W.over_base }
        exact hZ a Q W' t ht }
  let D : Family (R := Y) p (coord V) := ⟨M⟩
  refine ⟨D, cechAlexander_flat_completedBase Z hZ, ⟨NatIso.ofComponents
    (fun a => Iso.refl (Z.algebras.obj a)) ?_⟩⟩
  intro a c θ
  have h : D.rings.map θ = Z.algebras.map θ :=
    (D.step θ).unique (D.step_spec θ) ⟨Z.compatible θ, Z.substitution θ⟩
  exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

end Original

private theorem evaluation_iso (Z D : MarkedDiagram N V p) (hZ : Z.IsCechAlexander)
    (hD : D.IsAdamsDiagonal) : Nonempty (affineComplex Z.algebras ≅ affineComplex D.algebras) := by
  obtain ⟨α, hα⟩ := (evaluation_existsUnique Z D hZ).exists
  let f := extendMap ((affineCochains B).map α) ι
  have hf : QuasiIso f := (quasiIso_extendMap_iff _ _).mpr (p_comparison Z D hZ hD α hα)
  have h : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Q.map f) h⟩

private theorem principal_IB (N : Normalization G) :
    IB = ⊥ ∨ ∃ d, IsRegular d ∧ IB = Ideal.span {d} := by
  rcases N.principal with hi | ⟨a, ha, hi⟩
  · left
    rw [hi, Ideal.map_bot]
  let := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  refine .inr ⟨toCompletedBase G p a, isLeftRegular_iff_isRegular.mp
    (ha.isSMulRegular.of_flat («S» := B)), ?_⟩
  rw [hi, Ideal.map_span, Set.image_singleton]

private theorem adams_complete (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal) :
    let L := (scalarExtension q).obj (affineComplex D.algebras)
    Nonempty ((pc).obj L ≅ L) := by
  intro L
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  let K := (affineCochains S).obj (CrystallineFibre.diagram N W V)
  have ht (n : ℕ) : IsAdicComplete (pI S) (K.X n) ∧ IsSMulRegular (K.X n) (p.val : S) :=
    crystallineChart_terms W D hD ⦋n⦌
  obtain ⟨i, _⟩ := derivedCompletion_of_reduction (p.val : S) (𝟙 K) (fun n => (ht n).2)
    (fun n => (ht n).2) (fun n => (ht n).1) (by infer_instance)
  let e := crystallineEnvelopeIso W D hD
  exact ⟨(pc).mapIso e ≪≫ i ≪≫ e.symm⟩

local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S))
  (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
local notation "ψ" => Exists.choose (ExistsUnique.exists (dividedPowerResidue_existsUnique p
  (pI S) (crystallineBasePowers p N) (Ideal.mem_span_singleton_self _)))
/-- The residue algebra with coefficients changed along a specified map. -/
@[expose] def fibre {C L : Type u} [CommRing C] [CommRing L] (f : C →+* L)
    (U : Type u) [CommRing U] [Algebra C U] : CommAlgCat.{u} L :=
  letI := f.toAlgebra
  CommAlgCat.of L (L ⊗[C] U)

local notation "tw" => fibre (RingHom.comp ψ κ) R

variable [δS : DeltaRing p.val (CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I)]

private theorem quotient_change (hφ : ∀ b, q (completedFrobenius p N b) =
    DeltaRing.frobenius p.val S (q b)) :
    letI := (completedBase_delta N p).choose
    Nonempty (Change p q (adamsPullback G R p) tw) := by
  let := (completedBase_delta N p).choose
  have hd : DeltaRing.IsDeltaMap p.val q := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius
      (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N)) _).mpr
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hφ]
    apply congrArg q
    let := G.completedDeltaRing p (N.bounded p)
    let e := completedBaseEquiv G p
    change DeltaRing.frobenius p.val B x = e.symm (DeltaRing.frobenius p.val _ (e x))
    rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast, e.symm_apply_apply, (completedBase_delta N p).choose_spec]
  have hi : (J).map q = pI S :=
    crystallineBase_ideal N p q (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨e, _⟩ := crystallineBase_adamsPullback p N R
  exact Change.of_tensor hd hi (crystalline_square p N).exists.choose
    (RingHom.congr_fun (crystalline_square p N).exists.choose_spec.1) Y tw e

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every universal family
over the Frobenius twist computes the uncompleted derived specialization
of the specified Adams diagonal. The PD envelope comparison removes the
additional derived completion from prismatic base change. -/
theorem adams_comparison [IsNoetherianRing (CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I)]
    (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal)
    (P : Prism p.val S) (hb : P.IsBounded) (hP : P.ideal = pI S)
    (hφ : ∀ b, q (completedFrobenius p N b) = DeltaRing.frobenius p.val S (q b))
    {I : Type u} {w : I → tw} (L : Family (R := tw) p w) :
    Nonempty (affineComplex L.rings ≅ (scalarExtension q).obj (affineComplex D.algebras)) := by
  let := (completedBase_delta N p).choose
  obtain ⟨F⟩ := quotient_change (R := R) hφ
  obtain ⟨Z, _, hZ, _⟩ := resolutions_exist N V p
  obtain ⟨E, hE, ⟨e⟩⟩ := as_family Z hZ (completedBase_delta N p).choose_spec
  obtain ⟨i⟩ := F.comparison E P hb hP rfl hE L
  obtain ⟨j⟩ := principal IB (principal_IB N) E.rings hE
  obtain ⟨a⟩ := evaluation_iso Z D hZ hD
  let t := (affineComplexFunctor B).mapIso e ≪≫ a
  obtain ⟨u⟩ := adams_complete D hD
  exact ⟨i.symm ≪≫ (pc).mapIso (j ≪≫ (scalarExtension q).mapIso t) ≪≫ u⟩

local notation "r₀" => Ideal.Quotient.mk (pI S)
local notation "red" => CochainComplex.extendScalars r₀
local notation "bc(" f ")" => CochainComplex.extendScalars f
local notation "C(" T "," L ")" => HomologicalComplex.extend (Functor.obj (affineCochains T) L) ι

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On the closed fibre
compare the two termwise extensions into the twisted chart. This
comparison precedes passage to derived scalar extension. -/
theorem adams_reduced [IsNoetherianRing (CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I)]
    (V : Chart G R) (P : Prism p.val S) (hb : P.IsBounded) (hP : P.ideal = pI S)
    (hφ : ∀ b, q (completedFrobenius p N b) = DeltaRing.frobenius p.val S (q b))
    {U : CommAlgCat.{u} k} {I : Type u} {w : I → U} (L : Family p w)
    (hL : ∀ a, Module.Flat S (L.atDeg a).ring)
    (F : Change p (DeltaRing.frobenius p.val S) U tw) :
    ∃ Z : MarkedDiagram N V p, Z.IsCechAlexander ∧
      ∃ g : (red).obj ((bc(DeltaRing.frobenius p.val S)).obj (C(S,L.rings))) ⟶
        (red).obj ((bc(q)).obj (C(B,Z.algebras))), QuasiIso g := by
  let := (completedBase_delta N p).choose
  obtain ⟨G'⟩ := quotient_change (R := R) hφ
  obtain ⟨Z, _, hZ, _⟩ := resolutions_exist N V p
  obtain ⟨E, hE, ⟨e⟩⟩ := as_family Z hZ (completedBase_delta N p).choose_spec
  obtain ⟨L', ⟨i⟩⟩ := F.reduced_iso L P hb hP rfl hL
  obtain ⟨E', ⟨j⟩⟩ := G'.reduced_iso E P hb hP rfl hE
  obtain ⟨g, hg⟩ := Change.reduced_independent L' E' rfl
  let a := ((ι).extendFunctor _).mapIso ((affineCochains B).mapIso e)
  let c := j.symm ≪≫ (red).mapIso ((bc(q)).mapIso a)
  exact ⟨Z, hZ, i.hom ≫ g ≫ c.hom,
    (quasiIso_iff_comp_left _ _).mpr ((quasiIso_iff_comp_right _ _).mpr hg)⟩

end Masullo.ADIV.Interpolation.CrystallinePullback
