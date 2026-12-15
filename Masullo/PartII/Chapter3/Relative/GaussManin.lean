module

public import Masullo.PartII.Chapter3.Relative.DirectImage
public import Masullo.PartII.Chapter3.Crystals.Examples
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison
public import Masullo.PartII.Chapter2.Crystals.StratificationTransport
public import Masullo.PartII.Chapter3.Relative.DeRhamAugmentation
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.DualNumber
import Masullo.PartII.Chapter3.Relative.GaussManin_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2. Infinitesimal transport, sections and locally free direct images. -/

public section
noncomputable section
namespace Masullo.ADIV.RelativeDiagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) (N : Normalization G)
variable (C : DiagonalChart g) (a : SimplexCategory)
local notation:max "Tests " C:arg => (ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory
local notation:max "B₀ " C:arg a:arg => DiagonalChart.completedEnvelope C (SimplexCategory.len a) N

section Scalars
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (j : ℤ)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. On the free rank-one complex in degree j,
the unit of scalar extension is normalized by multiplication on scalars. -/
theorem classUnit_exists :
    let M := ModuleCat.of R R
    let T := ModuleCat.of S S
    let F := ModuleCat.extendScalars.{u} φ
    letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
    let L := totalDerivedExtensionScalars.{u,u,0} φ
    ∃! η : (DerivedCategory.singleFunctor _ j).obj T ⟶
        L.functor.obj ((DerivedCategory.singleFunctor _ j).obj M),
      ∃ μ : F.obj M ⟶ T,
        (∀ r : R, ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M T μ) r = φ r) ∧
        η ≫ L.comparison.app ((CochainComplex.singleFunctor _ j).obj M) ≫
          DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).hom.app M) ≫
          (DerivedCategory.singleFunctor _ j).map μ = 𝟙 _ := by
  dsimp only
  let := φ.toAlgebra
  let M := ModuleCat.of R R
  let T := ModuleCat.of S S
  let F := ModuleCat.extendScalars.{u} φ
  let e : F.obj M ≅ T :=
    (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  have he (r : R) : ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M T e.hom) r = φ r := by
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
    exact mul_one (φ r)
  let K := (CochainComplex.singleFunctor _ j).obj M
  let L := totalDerivedExtensionScalars.{u,u,0} φ
  let : Projective M := inferInstanceAs (Projective (ModuleCat.of R R))
  let : ∀ n, Projective (K.X n) := fun n =>
    inferInstanceAs (Projective (((HomologicalComplex.single _ (.up ℤ) j).obj M).X n))
  let : K.IsStrictlyLE j := inferInstanceAs
    (((CochainComplex.singleFunctor _ j).obj M).IsStrictlyLE j)
  have hL : IsIso (L.comparison.app K) := L.comparison_isIso_of_projective K j
  let c := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).app M
  have hc : IsIso (DerivedCategory.Q.map c.hom) := Functor.map_isIso _ _
  have he' : IsIso ((DerivedCategory.singleFunctor _ j).map e.hom) := Functor.map_isIso _ _
  let h := L.comparison.app K ≫
    DerivedCategory.Q.map c.hom ≫
    (DerivedCategory.singleFunctor _ j).map e.hom
  let : IsIso h := IsIso.comp_isIso' hL (IsIso.comp_isIso' hc he')
  refine ⟨inv h, ⟨e.hom, he, ?_⟩, ?_⟩
  · exact IsIso.inv_hom_id h
  · rintro η ⟨μ, hμ, hη⟩
    have hm : μ = e.hom := by
      apply ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M T).injective
      exact ModuleCat.hom_ext (LinearMap.ext fun r => (hμ r).trans (he r).symm)
    subst μ
    apply (cancel_mono h).mp
    rw [IsIso.inv_hom_id]
    exact hη

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Pullback of a cohomology class, written as a
map from the shifted rank-one module. This gives the canonical map on classes
even when scalar extension fails to commute with cohomology. -/
def pullClass {K : DerivedCategory (ModuleCat.{u} R)}
    (x : (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ K) :
    (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of S S) ⟶
      (totalDerivedExtensionScalars.{u,u,0} φ).functor.obj K :=
  (classUnit_exists φ j).exists.choose ≫ (totalDerivedExtensionScalars.{u,u,0} φ).functor.map x

end Scalars

section Infinitesimal
variable {a}
local notation "Zar" => ObjectProperty.FullSubcategory (above g f C)
local notation "Z₀" => SimplexCategory.mk 0
local notation "Z₁" => SimplexCategory.mk 1

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. A short exact sequence presenting a
directional boundary, with its maps from absolute and to relative forms. -/
structure KatzOdaSequence {J : Type u} [Category.{u} J]
    (absolute relative : CochainComplex (J ⥤ AddCommGrpCat.{u}) ℤ) where
  seq : ShortComplex (CochainComplex (J ⥤ AddCommGrpCat.{u}) ℤ)
  exact : seq.ShortExact
  left : seq.X₁⟦(1 : ℤ)⟧ ≅ relative
  right : seq.X₃ ≅ relative
  lift : absolute ⟶ seq.X₂

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The Katz–Oda short exact sequence after
contraction with a base derivation v. The map from absolute forms projects
simple wedges to relative wedges. A leading db from the base lands in the
kernel as v(b) times the relative wedge. These relations kill F² and specify
the pushout of F¹/F² along contraction, including its sign. -/
@[expose] def KatzOdaExtension
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) :=
  { E : KatzOdaSequence ((formsOnBasis f C (f ≫ g)).extend ComplexShape.embeddingUpNat)
      ((formsOnBasis f C f).extend ComplexShape.embeddingUpNat) //
    (∀ (W : Zar) (n : ℕ) (z : Γ(X, W.obj.U)) (x : Fin n → Γ(X, W.obj.U)),
    let source := (formsOnBasis f C (f ≫ g)).extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let target := (formsOnBasis f C f).extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    (source.inv ≫ (E.lift ≫ E.seq.g ≫ E.right.hom).f _ ≫ target.hom).app W (simpleForm f C (f ≫ g) W n z x) =
      simpleForm f C f W n z x) ∧
    ∀ (W : Zar) (n : ℕ) (b : Γ(Y, C.U)) (z : Γ(X, W.obj.U)) (x : Fin n → Γ(X, W.obj.U)),
    let s := f.appLE C.U W.obj.U W.property
    let source := (formsOnBasis f C (f ≫ g)).extendXIso ComplexShape.embeddingUpNat (i := n+1) rfl
    let target := (formsOnBasis f C f).extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let shift := CochainComplex.shiftFunctorObjXIso E.seq.X₁ (1 : ℤ) (n : ℤ) ((n+1 : ℕ) : ℤ) rfl
    (source.inv ≫ E.lift.f _).app W
        (simpleForm f C (f ≫ g) W (n+1) z (Fin.cons (s b) x)) =
      (target.inv ≫ E.left.inv.f _ ≫ shift.hom ≫ E.seq.f.f _).app W
        (simpleForm f C f W n (s (v b) * z) x) }

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Pushing out the sequence of forms modulo F²
along contraction constructs the Katz–Oda extension for every derivation. -/
theorem katzOdaExtension_exists [Smooth g] [Smooth f]
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) : Nonempty (KatzOdaExtension f C v) := by sorry

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The directional Gauss–Manin operator is the
boundary morphism of the contracted sequence, hence acts on hypercohomology
by composition. -/
def katzOdaBoundary
    {v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)} (E : KatzOdaExtension f C v) :
    let K := DerivedCategory.Q.obj ((formsOnBasis f C f).extend ComplexShape.embeddingUpNat)
    K ⟶ K :=
  DerivedCategory.Q.map E.1.right.inv ≫ DerivedCategory.triangleOfSESδ E.1.exact ≫
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app E.1.seq.X₁ ≫ DerivedCategory.Q.map E.1.left.hom

section SquareZeroEnvelope

open Crystalline DividedPowers

private theorem liftEnvelopeFromTrivialBase {P Q : Type u} [CommRing P] [CommRing Q]
    {a : P →+* Q} {J : Ideal Q} {hJ : (botDPRing P).ideal.map a ≤ J}
    (D : DividedPowerEnvelope (botDPRing P) a J hJ) (T : DividedPowerRing.{u})
    (b : Q →+* T) (hb : J.map b ≤ T.ideal) :
    ∃ l : DPMorphism D.object.dividedPowers T.dividedPowers,
      l.toRingHom.comp D.algebraMap.toRingHom = b := by
  have hab : IsDPMorphism (botDPRing P).dividedPowers T.dividedPowers (b.comp a) := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm
    · exact fun x hx => (Set.notMem_empty x hx).elim
    · exact fun {_} x hx => (Set.notMem_empty x hx).elim
  let ab := DPMorphism.mk' hab
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom a hJ) (IdealPair.Hom.ofDPMorphism ab) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let l := (D.homEquiv T ab).symm t
  refine ⟨l.val, ?_⟩
  have h := congrArg Subtype.val ((D.homEquiv T ab).apply_symm_apply t)
  rw [D.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem envelope_ext_of_killsHigherPowers {P Q T : Type u}
    [CommRing P] [CommRing Q] [CommRing T]
    {a : P →+* Q} {J : Ideal Q} {hJ : (botDPRing P).ideal.map a ≤ J}
    (D : DividedPowerEnvelope (botDPRing P) a J hJ) {l r : D.object →+* T}
    (hl : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.object.ideal, l (D.object.dividedPowers.dpow n x) = 0)
    (hr : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.object.ideal, r (D.object.dividedPowers.dpow n x) = 0)
    (h : l.comp D.algebraMap.toRingHom = r.comp D.algebraMap.toRingHom) : l = r := by
  let S := l.eqLocus r
  let γ := D.object.dividedPowers
  have hS (n : ℕ) (x : D.object) (hx : x ∈ S) (hxJ : x ∈ D.object.ideal) :
      γ.dpow n x ∈ S := by
    show l (γ.dpow n x) = r (γ.dpow n x)
    rcases n with _ | _ | n
    · rw [γ.dpow_zero hxJ, map_one, map_one]
    · rw [γ.dpow_one hxJ]
      exact hx
    · rw [hl _ (by omega) x hxJ, hr _ (by omega) x hxJ]
  let δ := DividedPowerRing.restrictDividedPowers D.object.ideal γ S hS
  let U := DividedPowerRing.of S (D.object.ideal.comap S.subtype) δ
  let inc : DPMorphism U.dividedPowers γ :=
    { toRingHom := S.subtype
      ideal_comp := Ideal.map_comap_le
      dpow_comp := fun {n} x hx => by
        show γ.dpow n x.val = (δ.dpow n x).val
        dsimp only [δ, DividedPowerRing.restrictDividedPowers]
        rw [dite_eq_left hx] }
  let b : Q →+* U := D.algebraMap.toRingHom.codRestrict S (RingHom.congr_fun h)
  have hb : J.map b ≤ U.ideal := Ideal.map_le_iff_le_comap.mpr
    fun x hx => D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
  obtain ⟨s, hs⟩ := liftEnvelopeFromTrivialBase D U b hb
  have hcomp : (inc.comp s).toRingHom.comp D.algebraMap.toRingHom = D.algebraMap.toRingHom := by
    rw [DPMorphism.comp_toRingHom, RingHom.comp_assoc, hs]
    rfl
  have hi : inc.comp s = DPMorphism.id γ := by
    apply envelopeHom_ext D D.object
    · apply DPMorphism.ext
      funext x
      change (inc.comp s).toRingHom (D.structureMap.toRingHom x) = D.structureMap.toRingHom x
      rw [← D.algebraMap_comp]
      exact RingHom.congr_fun hcomp (a x)
    · exact hcomp
  apply RingHom.ext
  intro x
  have hx : (s x).val = x := congrArg (fun m : DPMorphism γ γ => m.toRingHom x) hi
  exact hx ▸ (s x).property

private theorem factorialProjection_isDPMorphism (n : ℕ+) :
    let D := (C.pdEnvelope a.len).object
    let k := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
    IsDPMorphism D.dividedPowers (factorialPDBase C a n).dividedPowers (Ideal.Quotient.mk k) := by
  intro D k
  have h := truncationIdeal_isSubDPIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  exact DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

end SquareZeroEnvelope

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The point of the double PD diagonal attached
to v has coordinates x and x+εv(x) and trivial higher powers on (ε). -/
theorem dualPoint_exists [Smooth g]
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) :
    let D := C.pdEnvelope 1
    let k := truncationIdeal D.object ⟨2, by decide⟩ 2
    ∃! t : factorialPDBase C Z₁ 2 →+* DualNumber Γ(Y, C.U),
      (∀ (n : ℕ) (hn : 2 ≤ n) (x : factorialPDBase C Z₁ 2), x ∈ (factorialPDBase C Z₁ 2).ideal →
        t ((factorialPDBase C Z₁ 2).dividedPowers.dpow n x) = 0) ∧
      (t.comp (Ideal.Quotient.mk k)).comp D.algebraMap.toRingHom =
        MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom Γ(Y, C.U) Γ(Y, C.U)).comp (openScalars g C.U))
          (fun i => if i.1 = 0 then TrivSqZeroExt.inl i.2.val else
            TrivSqZeroExt.inl i.2.val + TrivSqZeroExt.inr (v i.2.val)) := by
  classical
  intro D k
  let R := Γ(Y, C.U)
  let J := TrivSqZeroExt.kerIdeal R R
  have hJ : J ^ 2 = 0 := (TrivSqZeroExt.kerIdeal_sq R R).trans Ideal.zero_eq_bot.symm
  let T := DividedPowerRing.of (DualNumber R) J (DividedPowers.OfSquareZero.dividedPowers hJ)
  let b := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom R R).comp (openScalars g C.U))
    (fun i : Fin 2 × C.V => if i.1 = 0 then TrivSqZeroExt.inl i.2.val else
        TrivSqZeroExt.inl i.2.val + TrivSqZeroExt.inr (v i.2.val))
  let e := (TrivSqZeroExt.fstHom R R R).toRingHom
  let ev := MvPolynomial.eval₂Hom (openScalars g C.U) (fun i : Fin 2 × C.V => i.2.val)
  have he : e.comp b = ev := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [e, b, ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
    · intro i
      simp only [e, b, ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, TrivSqZeroExt.fstHom_apply]
      split <;> simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
  have hb : (RingHom.ker ev).map b ≤ T.ideal :=
    Ideal.map_le_iff_le_comap.mpr fun x hx =>
      RingHom.mem_ker.mpr (congrArg (fun s : _ →+* R => s x) he |>.trans (RingHom.mem_ker.mp hx))
  obtain ⟨l, hl⟩ := liftEnvelopeFromTrivialBase D T b hb
  have hlevel : (pdSystem T.dividedPowers).level 2 = ⊥ := by
    open scoped Pointwise in
    change (2 : DualNumber R) • (DividedPowers.OfSquareZero.dividedPowers hJ).pdFiltration 2 = ⊥
    rw [DividedPowers.OfSquareZero.pdFiltration_eq_bot hJ le_rfl, Submodule.smul_bot']
  have hk : k ≤ RingHom.ker l.toRingHom := by
    have h := pd_le l.isDPMorphism 2
    rw [hlevel] at h
    exact h
  let Q := factorialPDBase C Z₁ 2
  let q : D.object →+* Q := Ideal.Quotient.mk k
  let t : Q →+* DualNumber R := Ideal.Quotient.lift k l.toRingHom fun x hx => RingHom.mem_ker.mp (hk hx)
  have ht : t.comp q = l.toRingHom := rfl
  have hq : DividedPowers.IsDPMorphism D.object.dividedPowers Q.dividedPowers q :=
    factorialProjection_isDPMorphism (a := Z₁) C 2
  refine ⟨t, ⟨?_, (congrArg (·.comp D.algebraMap.toRingHom) ht).trans hl⟩, ?_⟩
  · intro n hn x hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hx
    exact (congrArg t (hq.map_dpow hy)).symm.trans
      ((l.isDPMorphism.map_dpow hy).trans (DividedPowers.OfSquareZero.dpow_of_two_le hJ hn _))
  · rintro r ⟨hr, hcomp⟩
    have hh : r.comp q = l.toRingHom :=
      envelope_ext_of_killsHigherPowers D
        (fun n hn x hx => (congrArg r (hq.map_dpow hx)).trans
          (hr n hn _ (hq.ideal_comp (Ideal.mem_map_of_mem q hx))))
        (fun n hn x hx => (l.isDPMorphism.map_dpow hx).trans
          (DividedPowers.OfSquareZero.dpow_of_two_le hJ hn _))
        (hcomp.trans hl.symm)
    exact (RingHom.cancel_right Ideal.Quotient.mk_surjective).mp (hh.trans ht.symm)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. A base derivation determines the two
square-zero maps by their constant and linear coefficients. -/
theorem infinitesimalVertex_exists {R S : Type u} [CommRing R] [CommRing S] [Algebra S R]
    (v : Derivation S R R) (i : Fin 2) :
    ∃! φ : R →+* DualNumber R, ∀ x, φ x =
      TrivSqZeroExt.inl x + TrivSqZeroExt.inr (if i = 0 then 0 else v x) := by
  let d : Derivation S R R := if i = 0 then 0 else v
  let φ : R →+* DualNumber R :=
    { toFun := fun x => ⟨x, d x⟩
      map_one' := TrivSqZeroExt.ext rfl d.map_one_eq_zero
      map_mul' := fun x y => TrivSqZeroExt.ext rfl (by
        change d (x * y) = x • d y + MulOpposite.op y • d x
        rw [op_smul_eq_smul, d.leibniz])
      map_zero' := TrivSqZeroExt.ext rfl d.map_zero
      map_add' := fun x y => TrivSqZeroExt.ext rfl (d.map_add x y) }
  have h (x : R) : φ x =
      TrivSqZeroExt.inl x + TrivSqZeroExt.inr (if i = 0 then 0 else v x) := by
    have hd : d x = (if i = 0 then 0 else v x) := by
      by_cases hi : i = 0
      · simp only [d, ite_eq_left hi, zero_apply]
      · simp only [d, ite_eq_right hi]
    rw [← hd]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq (φ x)).symm
  exact ⟨φ, h, fun ψ hψ => RingHom.ext fun x => (hψ x).trans (h x).symm⟩

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Vertex zero sends x to x and vertex one
sends x to x + εv(x). -/
def infinitesimalVertex {R S : Type u} [CommRing R] [CommRing S] [Algebra S R]
    (v : Derivation S R R) (i : Fin 2) : R →+* DualNumber R :=
  (infinitesimalVertex_exists v i).exists.choose

section EnvelopeVertices

private def finitePDQuotient (a : SimplexCategory) (n : ℕ+) :
    (C.pdEnvelope a.len).object →+* factorialPDBase C a n :=
  Ideal.Quotient.mk (truncationIdeal _ ⟨n.val.factorial, Nat.factorial_pos _⟩ n)

private theorem vertexEvaluation_onPolynomials
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) (i : Fin 2)
    (hv : letI := (openScalars g C.U).toAlgebra
      ∀ x : Γ(Y, C.U), infinitesimalVertex v i x =
        TrivSqZeroExt.inl x + TrivSqZeroExt.inr (if i = 0 then 0 else v x)) :
    let record := openScalars g C.U
    letI := record.toAlgebra
    let rename := MvPolynomial.rename (R := A ⧸ G.I)
      (fun z : Fin 1 × C.V => (i, z.2))
    (infinitesimalVertex v i).comp (MvPolynomial.eval₂Hom record (fun z : Fin 1 × C.V => z.2.val)) =
      (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom Γ(Y, C.U) Γ(Y, C.U)).comp record)
        (fun z : Fin 2 × C.V => if z.1 = 0 then TrivSqZeroExt.inl z.2.val else
          TrivSqZeroExt.inl z.2.val + TrivSqZeroExt.inr (v z.2.val))).comp rename.toRingHom := by
  let := (openScalars g C.U).toAlgebra
  dsimp only
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_C, TrivSqZeroExt.inlHom_apply]
    rw [show infinitesimalVertex v i (openScalars g C.U x) = _ from hv _,
      show v (openScalars g C.U x) = 0 from v.map_algebraMap x, ite_self,
      TrivSqZeroExt.inr_zero, add_zero]
  · intro z
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X]
    rw [show infinitesimalVertex v i z.2.val = _ from hv _]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi, TrivSqZeroExt.inr_zero, add_zero]
    · simp only [ite_eq_right hi]

private theorem infinitesimalVertex_onEnvelope [Smooth g]
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) (i : Fin 2)
    (hv : letI := (openScalars g C.U).toAlgebra
      ∀ x : Γ(Y, C.U), infinitesimalVertex v i x =
        TrivSqZeroExt.inl x + TrivSqZeroExt.inr (if i = 0 then 0 else v x)) :
    letI := (openScalars g C.U).toAlgebra
    let θ := SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) i
    let k := (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose
    let t₀ := (pdAugmentation_exists C (SimplexCategory.mk 0) 1).exists.choose
    let t₁ := (dualPoint_exists C v).exists.choose
    (infinitesimalVertex v i).comp (t₀.comp (finitePDQuotient C (SimplexCategory.mk 0) 1)) =
      (t₁.comp (finitePDQuotient C (SimplexCategory.mk 1) 2)).comp k := by
  intro θ k t₀ t₁
  let := (openScalars g C.U).toAlgebra
  let q₀ := finitePDQuotient C (SimplexCategory.mk 0) 1
  let q₁ := finitePDQuotient C (SimplexCategory.mk 1) 2
  let l := (infinitesimalVertex v i).comp (t₀.comp q₀)
  let r := (t₁.comp q₁).comp k
  let D₀ := C.pdEnvelope 0
  let D₁ := C.pdEnvelope 1
  have h₀ := (pdAugmentation_exists C (SimplexCategory.mk 0) 1).exists.choose_spec
  have h₁ := (dualPoint_exists C v).exists.choose_spec
  have hk := (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec
  have hq₀ := factorialProjection_isDPMorphism (a := (SimplexCategory.mk 0)) C 1
  have hq₁ := factorialProjection_isDPMorphism (a := (SimplexCategory.mk 1)) C 2
  apply envelope_ext_of_killsHigherPowers D₀ (l := l) (r := r)
  · intro n hn x hx
    have hh := hq₀.ideal_comp (Ideal.mem_map_of_mem q₀
      (D₀.object.dividedPowers.dpow_mem (show n ≠ 0 by omega) hx))
    have hzero : t₀ (q₀ (D₀.object.dividedPowers.dpow n x)) = 0 :=
      RingHom.mem_ker.mp (h₀.1.symm ▸ hh)
    exact (congrArg (infinitesimalVertex v i) hzero).trans (map_zero _)
  · intro n hn x hx
    have hd := hq₁.comp _ hk.1
    exact (congrArg t₁ (hd.map_dpow hx)).trans (h₁.1 n hn _
      (hd.ideal_comp (Ideal.mem_map_of_mem (q₁.comp k) hx)))
  · let rename := MvPolynomial.rename (R := A ⧸ G.I) (fun z : Fin 1 × C.V => (i, z.2))
    have hrename : k.comp D₀.algebraMap.toRingHom = D₁.algebraMap.toRingHom.comp rename.toRingHom := by
      refine hk.2.trans (congrArg (D₁.algebraMap.toRingHom.comp ·) ?_)
      congr 1
      apply congrArg (MvPolynomial.rename (R := A ⧸ G.I))
      funext z
      refine Prod.ext rfl ?_
      apply Subtype.ext
      have hid : (homOfLE C.refines_refl.subset).op = 𝟙 (op C.U) := rfl
      exact congrArg (fun f : Γ(Y, C.U) ⟶ Γ(Y, C.U) => f z.2.val)
        ((congrArg Y.presheaf.map hid).trans (Y.presheaf.map_id _))
    exact (congrArg (infinitesimalVertex v i |>.comp ·) h₀.2).trans
      ((vertexEvaluation_onPolynomials C v i hv).trans
        ((congrArg (·.comp rename.toRingHom) h₁.2).symm.trans
          (congrArg ((t₁.comp q₁).comp ·) hrename).symm))

end EnvelopeVertices

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The two vertices of the first-order PD point
factor through the augmentation by the square-zero maps of the derivation. -/
theorem infinitesimalPoint_square [Smooth g]
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) (i : Fin 2) :
    letI := (openScalars g C.U).toAlgebra
    let α := (dualPoint_exists C v).exists.choose.comp ((pdProjection C Z₁ 2).comp (C.completedReduction 1 N))
    (infinitesimalVertex v i).comp (zeroAugmentation N C) =
      α.comp (DiagonalChart.completedMap N C.refines_refl (SimplexCategory.const Z₀ Z₁ i)) := by
  intro α
  letI := (openScalars g C.U).toAlgebra
  have hv : ∀ x : Γ(Y, C.U), infinitesimalVertex v i x =
        TrivSqZeroExt.inl x + TrivSqZeroExt.inr (if i = 0 then 0 else v x) :=
    (infinitesimalVertex_exists v i).exists.choose_spec
  have projection_zero (y : C.completedPD 0) :
      pdProjection C (SimplexCategory.mk 0) 1 y = y.val 1 := by
    rw [pdProjection_def]
    rfl
  have projection_one (y : C.completedPD 1) :
      pdProjection C (SimplexCategory.mk 1) 2 y = y.val 2 := by
    rw [pdProjection_def]
    rfl
  have augmentation_apply (x : C.completedEnvelope 0 N) :
      zeroAugmentation N C x = (pdAugmentation_exists C (SimplexCategory.mk 0) 1).exists.choose
        (pdProjection C (SimplexCategory.mk 0) 1 (C.completedReduction 0 N x)) := by
    rw [zeroAugmentation_def]
    rfl
  let := (openScalars g C.U).toAlgebra
  let θ := SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) i
  let k := (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose
  let q₀ := finitePDQuotient C (SimplexCategory.mk 0) 1
  let q₁ := finitePDQuotient C (SimplexCategory.mk 1) 2
  let t₀ := (pdAugmentation_exists C (SimplexCategory.mk 0) 1).exists.choose
  let t₁ := (dualPoint_exists C v).exists.choose
  let vertex := infinitesimalVertex v i
  let p := DiagonalChart.completedPDMap C.refines_refl θ
  let F := pdSystem (C.pdEnvelope 0).object.dividedPowers
  apply RingHom.ext
  intro x
  let y : F.limit := C.completedReduction 0 N x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (y.val 2)
  have hz₀ : pdProjection C (SimplexCategory.mk 0) 1 y = q₀ z := by
    let step := Ideal.Quotient.factor (F.anti (show 1 ≤ 2 by decide))
    exact (projection_zero y).trans ((F.compat y (show 1 ≤ 2 by decide)).symm.trans
      ((congrArg (fun w => step w) hz.symm).trans (Ideal.Quotient.factor_mk _ _)))
  have hz₁ : pdProjection C (SimplexCategory.mk 1) 2 (p y) = q₁ (k z) := by
    let step := Ideal.quotientMap _ k (pd_le (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.1 2)
    have hmap : (p y).val 2 = step (y.val 2) := rfl
    exact (projection_one (p y)).trans (hmap.trans
      ((congrArg (fun w => step w) hz.symm).trans Ideal.quotientMap_mk))
  have hnat := RingHom.congr_fun (DiagonalChart.completedReduction_natural N C.refines_refl θ) x
  calc
    _ = vertex (t₀ (pdProjection C (SimplexCategory.mk 0) 1 y)) := congrArg vertex (augmentation_apply x)
    _ = vertex (t₀ (q₀ z)) := congrArg (vertex ∘ t₀) hz₀
    _ = t₁ (q₁ (k z)) := RingHom.congr_fun (infinitesimalVertex_onEnvelope C v i hv) z
    _ = t₁ (pdProjection C (SimplexCategory.mk 1) 2 (p y)) := congrArg t₁ hz₁.symm
    _ = _ := congrArg (t₁ ∘ pdProjection C (SimplexCategory.mk 1) 2) hnat


/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Evaluate a vertex comparison at the
square-zero point. Both sides use derived scalar extension. -/
def vertexComparison [Smooth f] [Smooth g]
    (v : letI := (openScalars g C.U).toAlgebra
         Derivation (A ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) (i : Fin 2) :
    letI := (openScalars g C.U).toAlgebra
    let q := zeroAugmentation N C
    let α := (dualPoint_exists C v).exists.choose.comp ((pdProjection C Z₁ 2).comp (C.completedReduction 1 N))
    (totalDerivedExtensionScalars.{u,u,0} (infinitesimalVertex v i)).functor.obj
        ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (relativeComplex f N C Z₀)) ⟶
      (totalDerivedExtensionScalars.{u,u,0} α).functor.obj (relativeComplex f N C Z₁) :=
  letI := (openScalars g C.U).toAlgebra
  let q := zeroAugmentation N C
  let α := (dualPoint_exists C v).exists.choose.comp ((pdProjection C Z₁ 2).comp (C.completedReduction 1 N))
  let θ := SimplexCategory.const Z₀ Z₁ i
  let p := DiagonalChart.completedMap N C.refines_refl θ
  let K := relativeComplex f N C Z₀
  (totalDerivedExtensionScalarsComp.{u,0} q (infinitesimalVertex v i)).hom.app K ≫
    eqToHom (congrArg (fun k => (totalDerivedExtensionScalars.{u,u,0} k).functor.obj K) (infinitesimalPoint_square N C v i)) ≫
    (totalDerivedExtensionScalarsComp.{u,0} p α).inv.app K ≫
    (totalDerivedExtensionScalars.{u,u,0} α).functor.map (baseChange f N C.refines_refl θ)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Under the relative de Rham identification
the difference of the second and first vertex pullbacks is epsilon times the
Katz–Oda connecting class. A single identification works for every base
derivation. Hypercohomology on the affine basis is represented by maps from
the constant integer diagram placed in degree j. -/
theorem gaussManin [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) (j : ℤ) :
    let R := Γ(Y, C.U)
    let K := (totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).functor.obj (relativeComplex f N C Z₀)
    let unit := (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R)
    let p := morphismRestrict f C.U ≫ C.affine.isoSpec.hom
    ∀ (Φ : K ≅ affineDeRham p), IsAugmentationComparison f N C _hc Φ →
      letI := (deRhamClasses f C j).choose
      let e := (Linear.homCongr R (Iso.refl unit) Φ).trans (deRhamClasses f C j).choose_spec.choose
      letI := (openScalars g C.U).toAlgebra
      ∀ (v : Derivation (A ⧸ G.I) R R) (E : KatzOdaExtension f C v) (x : unit ⟶ K),
        let vertex := fun (i : Fin 2) (y : unit ⟶ K) =>
          pullClass (infinitesimalVertex v i) j y ≫ vertexComparison f N C v i
        let ε := (DerivedCategory.singleFunctor _ j).map
          (ModuleCat.ofHom (LinearMap.mulLeft (DualNumber R) (DualNumber.eps : DualNumber R)))
        vertex 1 x - vertex 0 x = ε ≫ vertex 0 (e.symm (e x ≫ katzOdaBoundary f C E)) := by sorry

end Infinitesimal

/-- Paper: Complete Corollary II.3.5.2.3, p. 191. Sections of the relative crystal over
each open compute prismatic cohomology of its inverse image. The product
replacement totalizes both the base and the fibre. -/
theorem relative_sections [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (U : Y.Opens) :
    (∃ D, IsSectionsDiagram (N.family g f) U D) ∧
      ∀ D, IsSectionsDiagram (N.family g f) U D → ∀ L : LimitCochains D,
    Nonempty (DerivedCategory.Q.obj L.complex ≅
      (PrismaticOpen.derivedSections (f ≫ g) N).obj (op (f ⁻¹ᵁ U))) := by sorry

section Cohomology

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The ring of a completed open together
with the scalar map from the original completed chart. -/
structure BasicRing (B : CommRingCat.{u}) where
  ring : CommRingCat.{u}
  scalar : B →+* ring

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. A completed basic open above s is the
inverse limit of the finite chart rings localized at the residues of s.
Its scalar map and transitions are prescribed on each finite quotient. -/
@[expose] def CompletedBasic {R : CommRingCat.{u}} (F : System R) (s : F.limit) :=
  { V : BasicRing (CommRingCat.of F.limit) //
    ∃ (step : ∀ n : ℕ, Localization.Away (s.val (n+1)) →+* Localization.Away (s.val n))
      (e : V.ring ≃+* TauCeti.ringTowerLimit (A := fun n : ℕ => Localization.Away (s.val n)) step),
      (∀ (n : ℕ) (z : R ⧸ F.level (n+1)),
        step n (algebraMap _ (Localization.Away (s.val (n+1))) z) =
          algebraMap _ (Localization.Away (s.val n)) (F.step n z)) ∧
        ∀ (x : F.limit) (n : ℕ), (e (V.scalar x)).val n =
          algebraMap _ (Localization.Away (s.val n)) (x.val n) }

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. On each completed basic open where reduced cohomology is
finite projective and every class lifts, the integral cohomology is finite
projective and commutes with scalar extension (also to finite precision).
The open ring is the inverse limit of the localizations of the finite
chart rings at the residues of s. Taking s = 1 includes whole charts. -/
theorem locallyFree_directImages [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (s : B₀ C a) :
    Nonempty (CompletedBasic (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) s) ∧ ∀ V : CompletedBasic (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) s,
        let B := V.1.ring
        let K := (totalDerivedExtensionScalars.{u,u,0} V.1.scalar).functor.obj (relativeComplex f N C a)
        let I := (G.I.map (algebraMap A (B₀ C a))).map V.1.scalar
        let q := Ideal.Quotient.mk I
        let H := fun j => (DerivedCategory.homologyFunctor _ j).obj
          ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj K)
        (∀ j, Module.Finite (B ⧸ I) (H j) ∧ Module.Projective (B ⧸ I) (H j)) →
        (∀ j, Function.Surjective (pullClass q j (K := K))) →
        ∀ j, let M := (DerivedCategory.homologyFunctor _ j).obj K
          Module.Finite B M ∧ Module.Projective B M ∧
          ∀ (T : CommRingCat.{u}) (φ : B →+* T),
            let Hφ := (DerivedCategory.homologyFunctor (ModuleCat.{u} T) j).obj
              ((totalDerivedExtensionScalars.{u,u,0} φ).functor.obj K)
            ∃ e : (ModuleCat.extendScalars φ).obj M ≅ Hφ,
              ∀ x : (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of B B) ⟶ K,
                let unitB := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) j).inv.app (ModuleCat.of B B)
                let unitT := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} T) j).inv.app (ModuleCat.of T T)
                ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom)
                  ((unitB ≫ (DerivedCategory.homologyFunctor _ j).map x) (1 : B)) =
                    (unitT ≫ (DerivedCategory.homologyFunctor _ j).map (pullClass φ j x)) (1 : T) := by sorry

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. If the reduced cohomology is finite
projective and concentrated in even degrees, every reduction map on classes
is surjective. -/
theorem even_classes_lift [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (s : B₀ C a) (V : CompletedBasic (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) s) :
        let B := V.1.ring
        let K := (totalDerivedExtensionScalars.{u,u,0} V.1.scalar).functor.obj (relativeComplex f N C a)
        let I := (G.I.map (algebraMap A (B₀ C a))).map V.1.scalar
        let q := Ideal.Quotient.mk I
        let H := fun j => (DerivedCategory.homologyFunctor _ j).obj
          ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj K)
        (∀ j, Module.Finite (B ⧸ I) (H j) ∧
          Module.Projective (B ⧸ I) (H j)) →
        (∀ j, Odd j → IsZero (H j)) → ∀ j, Function.Surjective (pullClass q j (K := K)) := by sorry

end Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. For the two-term free complex given
by multiplication by h on ℚ[[h]], both terms of the fibre have zero
differential. Its degree-zero classes do not all lift. Its degree-one
cohomology upstairs is the nonprojective quotient by h. -/
theorem powerSeries_twoTerm_example :
    let A := PowerSeries ℚ
    let h : A := PowerSeries.X
    let I : Ideal A := Ideal.span {h}
    let q := Ideal.Quotient.mk I
    let d := LinearMap.mulLeft A h
    let d₀ := LinearMap.mulLeft (A ⧸ I) (q h)
    d₀ = 0 ∧ LinearMap.ker d = ⊥ ∧
      (∃ z ∈ LinearMap.ker d₀, ¬ ∃ x ∈ LinearMap.ker d, q x = z) ∧
      Nonempty ((A ⧸ LinearMap.range d) ≃ₗ[A] (A ⧸ I)) ∧
      ¬ Module.Projective A (A ⧸ LinearMap.range d) := by
  intro A h I q d d₀
  have hh : h ≠ 0 := PowerSeries.X_ne_zero
  have hI : h ∈ I := Ideal.mem_span_singleton_self _
  have hqh : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI
  have hd₀ : d₀ = 0 := by
    exact (congrArg (LinearMap.mulLeft (A ⧸ I)) hqh).trans
      (LinearMap.mulLeft_zero_eq_zero (A ⧸ I) (A ⧸ I))
  have hker : LinearMap.ker d = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun _ _ hxy => mul_left_cancel₀ hh hxy)
  have hrange : LinearMap.range d = I := by
    apply SetLike.ext
    intro x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  have h1 : (1 : A) ∉ I := by
    intro hmem
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    have hcoeff := congrArg (PowerSeries.constantCoeff (R := ℚ)) hy
    simp only [h, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, one_ne_zero] at hcoeff
  let P := LinearMap.range d
  refine ⟨hd₀, hker, ⟨q 1, hd₀.symm ▸ LinearMap.mem_ker.mpr rfl, ?_⟩,
    ⟨Submodule.quotEquivOfEq _ _ hrange⟩, ?_⟩
  · rintro ⟨x, hx, heq⟩
    have hx0 : x = 0 := Ideal.mem_bot.mp (hker ▸ hx)
    apply h1
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← heq, hx0, map_zero]
  · intro hp
    let : Module.Projective A (A ⧸ P) := hp
    obtain ⟨t, ht⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
    let c := P.mkQ (1 : A)
    have hc : h • c = 0 := by
      dsimp only [c]
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      show h ∈ LinearMap.range d
      rwa [hrange]
    have htc : h * t c = 0 := by rw [← smul_eq_mul, ← map_smul, hc, map_zero]
    have htc0 := (mul_eq_zero.mp htc).resolve_left hh
    have hc0 : c = 0 := by
      rw [← LinearMap.id_apply (R := A) c, ← ht, LinearMap.comp_apply, htc0, map_zero]
    have hcP : (Submodule.Quotient.mk (1 : A) : A ⧸ P) = 0 := hc0
    rw [Submodule.Quotient.mk_eq_zero] at hcP
    exact h1 (hrange ▸ (show (1 : A) ∈ LinearMap.range d from hcP))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. On the empty-list chart over the
2-adic integers a smooth proper family can have a nonzero class killed by 2
in its second direct image. Its torsion group is cyclic of order two.
The geometric example in the text is the surface
of Bhatt–Morrow–Scholze, Theorem 2.1(ii). -/
theorem twoAdic_torsion_example :
    ∃ (G : GlobalPrism (PadicInt 2)) (N : Normalization G),
      G.I = ⊥ ∧ G.IsICrystalline ∧
      (∀ p : Nat.Primes, G.J p = Ideal.span {(p.val : PadicInt 2)} ∧ G.phi p = RingHom.id _) ∧
      let Y := Spec (CommRingCat.of (PadicInt 2 ⧸ G.I))
      let g := 𝟙 Y
      ∃ (X : Scheme.{0}) (f : X ⟶ Y) (hs : Smooth f), letI := hs
        IsProper f ∧ SmoothOfRelativeDimension 2 f ∧ ∃ C : DiagonalChart g, C.U = ⊤ ∧ C.V = ∅ ∧
          let H := (DerivedCategory.homologyFunctor _ (2 : ℤ)).obj
            (relativeComplex f N C (SimplexCategory.mk 0))
          (∃ x : H, x ≠ 0 ∧ (2 : ℕ) • x = 0) ∧ ¬ Module.Projective (C.completedEnvelope 0 N) H ∧
            ∃ e : ZMod 2 →+ H, Function.Injective e ∧
              ∀ x : H, (∃ n : ℕ+, n.val • x = 0) ↔ x ∈ Set.range e := by sorry

section LaurentDecomposition

private theorem laurentForm_decompose (R : Type u) [CommRing R] (ω : AddMonoidAlgebra R ℤ) :
    let mon := fun (n : ℤ) (r : R) => AddMonoidAlgebra.single n r
    let onU := fun p : Polynomial R => p.sum (fun n r => mon (n : ℤ) r)
    let onV := fun p : Polynomial R => p.sum (fun n r => mon (-(n : ℤ)-2) (-r))
    ∃ (r : R) (p q : Polynomial R), ω = mon (-1) r + onU p + onV q := by
  intro mon onU onV
  have hu (p q : Polynomial R) : onU (p + q) = onU p + onU q :=
    Polynomial.sum_add_index _ _ _ (fun _ => AddMonoidAlgebra.single_zero _)
      (fun _ _ _ => AddMonoidAlgebra.single_add _ _ _)
  have hv (p q : Polynomial R) : onV (p + q) = onV p + onV q :=
    Polynomial.sum_add_index _ _ _ (fun _ => by simp only [mon, neg_zero, AddMonoidAlgebra.single_zero])
      (fun _ _ _ => by simp only [mon, neg_add, AddMonoidAlgebra.single_add])
  induction ω using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, 0, by simp only [mon, onU, onV, AddMonoidAlgebra.single_zero,
      Polynomial.sum_zero_index, add_zero]⟩
  | add x y hx hy =>
    obtain ⟨r, p, q, hx⟩ := hx
    obtain ⟨s, p', q', hy⟩ := hy
    refine ⟨r + s, p + p', q + q', ?_⟩
    rw [hx, hy, hu, hv]
    simp only [mon, AddMonoidAlgebra.single_add]
    ac_rfl
  | single n r =>
    by_cases hn : n = -1
    · exact ⟨r, 0, 0, by simp only [hn, mon, onU, onV, Polynomial.sum_zero_index, add_zero]⟩
    by_cases hnonneg : 0 ≤ n
    · have hm : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnonneg
      exact ⟨0, Polynomial.monomial n.toNat r, 0, by
        simp only [mon, onU, onV, Polynomial.sum_monomial_index, Polynomial.sum_zero_index,
          AddMonoidAlgebra.single_zero, hm, zero_add, add_zero]⟩
    · have hm : -(((-n - 2).toNat : ℕ) : ℤ) - 2 = n := by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ -n - 2)]
        omega
      exact ⟨0, 0, Polynomial.monomial (-n - 2).toNat (-r), by
        simp only [mon, onU, onV, Polynomial.sum_monomial_index, Polynomial.sum_zero_index,
          AddMonoidAlgebra.single_zero, neg_zero, neg_neg, hm, zero_add, add_zero]⟩

end LaurentDecomposition

/-- Paper: Complete Example II.3.5.2.5, p. 192. On the standard cover of the projective
line over a base chart R, degree-two Čech–de Rham boundaries are sums of
regular one-forms from the two patches and exact forms on their overlap.
The class of dlog T, the logarithmic differential of the transition of
O(1), is a basis. Its coefficient is the Laurent residue. -/
theorem projectiveLine_cech_generator (R : Type u) [CommRing R] :
    let mon := fun (n : ℤ) (r : R) => AddMonoidAlgebra.single n r
    let onU := fun p : Polynomial R => p.sum (fun n r => mon (n : ℤ) r)
    let onV := fun p : Polynomial R => p.sum (fun n r => mon (-(n : ℤ)-2) (-r))
    let d := fun f : AddMonoidAlgebra R ℤ => f.coeff.sum (fun n r => mon (n-1) (n * r))
    (∀ (p q : Polynomial R) (f : AddMonoidAlgebra R ℤ),
      (onU p + onV q + d f).coeff (-1) = 0) ∧
      ∀ ω : AddMonoidAlgebra R ℤ, ∃! r : R,
        ∃ (p q : Polynomial R) (f : AddMonoidAlgebra R ℤ),
          ω = mon (-1) r + onU p + onV q + d f := by
  intro mon onU onV d
  let residue : AddMonoidAlgebra R ℤ →+ R :=
    (Finsupp.applyAddHom (-1)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hmon (n : ℤ) (r : R) : residue (mon n r) = if n = -1 then r else 0 :=
    Finsupp.single_apply
  have hu (n : ℕ) (r : R) : residue (mon (n : ℤ) r) = 0 := by
    rw [hmon, ite_eq_right (by omega)]
  have hv (n : ℕ) (r : R) : residue (mon (-(n : ℤ) - 2) (-r)) = 0 := by
    rw [hmon, ite_eq_right (by omega)]
  have hd (n : ℤ) (r : R) : residue (mon (n - 1) (n * r)) = 0 := by
    rw [hmon]
    split
    · have hn : n = 0 := by omega
      simp only [hn, Int.cast_zero, zero_mul]
    · rfl
  have hres (p q : Polynomial R) (f : AddMonoidAlgebra R ℤ) :
      residue (onU p + onV q + d f) = 0 := by
    simp only [onU, onV, d, Polynomial.sum_def, Finsupp.sum, map_add, map_sum, hu, hv, hd,
      Finset.sum_const_zero, add_zero]
  refine ⟨hres, fun ω => ?_⟩
  obtain ⟨r, p, q, h⟩ := laurentForm_decompose R ω
  have hvalue (s : R) (p q : Polynomial R) (f : AddMonoidAlgebra R ℤ)
      (hω : ω = mon (-1) s + onU p + onV q + d f) : residue ω = s := by
    rw [hω, add_assoc, add_assoc, ← add_assoc (onU p), map_add, hmon, ite_eq_left rfl,
      hres, add_zero]
  have h₀ : ω = mon (-1) r + onU p + onV q + d 0 := by
    simpa only [d, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index, add_zero] using h
  exact ⟨r, ⟨p, q, 0, h₀⟩, fun s ⟨p', q', f, hs⟩ =>
    (hvalue s p' q' f hs).symm.trans (hvalue r p q 0 h₀)⟩

/-- Paper: Complete Example II.3.5.2.5, p. 192. For the projective line over Y the relative
complex has free rank-one cohomology in degrees zero and two and vanishing
cohomology in every other degree. The projective line is the base change of
the Proj of the two-variable polynomial ring over the integers. Over the
augmentation, both free lines have a generator fixed by infinitesimal transport. -/
theorem projectiveLine_cohomology [Smooth g] (_hc : G.IsICrystalline) :
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
    let p := pullback.fst (terminal.from Y) (terminal.from P)
    ∃ hs : Smooth p, letI := hs
      IsProper p ∧ (∀ j : ℤ, let B := B₀ C a
        let H := (DerivedCategory.homologyFunctor _ j).obj (relativeComplex p N C a)
        ((j = 0 ∨ j = 2) → Nonempty (H ≅ ModuleCat.of B B)) ∧
          (j ≠ 0 → j ≠ 2 → IsZero H)) ∧
      ∀ j : ℤ, j = 0 ∨ j = 2 →
        let R := Γ(Y, C.U)
        let K := (totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).functor.obj
          (relativeComplex p N C (SimplexCategory.mk 0))
        let L := (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R)
        ∃ x : L ⟶ K, (∀ y : L ⟶ K, ∃! r : R,
          (DerivedCategory.singleFunctor _ j).map (ModuleCat.ofHom (LinearMap.mulLeft R r)) ≫ x = y) ∧
          letI := (openScalars g C.U).toAlgebra
          ∀ (v : Derivation (A ⧸ G.I) R R),
            pullClass (infinitesimalVertex v 1) j x ≫ vertexComparison p N C v 1 =
              pullClass (infinitesimalVertex v 0) j x ≫ vertexComparison p N C v 0 := by sorry

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The relative unit is the degree-zero
cochain with value one on every mixed chart. -/
theorem relativeUnit_exists [Smooth g] [Smooth f] :
    let B := C.completedEnvelope 0 N
    let V := ModuleCat.of B B
    let L := chartCochains f N C (SimplexCategory.mk 0)
    ∃! k : (CochainComplex.singleFunctor _ 0).obj V ⟶ L.complex,
      ∀ σ, L.evaluate 0 (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv ≫ k.f 0) (1 : B)) σ = 1 := by
  intro B V L
  let z := (L.evaluate 0).symm 1
  have hz (σ : Fin (0 + 1) ⥤ Tests C) : L.evaluate 0 z σ = 1 := by
    simp only [z, LinearEquiv.apply_symm_apply, Pi.one_apply]
  have hd : L.complex.d 0 1 z = 0 := by
    apply (L.evaluate 1).injective
    funext σ
    refine (L.differential 0 z σ).trans ?_
    simp only [hz, map_one, map_zero, Pi.zero_apply]
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • (1 : _)) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel]
  let m : V ⟶ L.complex.X 0 := ModuleCat.ofHom
    ((LinearMap.id : B →ₗ[B] B).smulRight z)
  have hm (j : ℤ) (hj : (ComplexShape.up ℤ).Rel 0 j) : m ≫ L.complex.d 0 j = 0 := by
    have h : (0 : ℤ) + 1 = j := hj
    rw [← h, zero_add]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change L.complex.d 0 1 (b • z) = 0
    rw [map_smul, hd, smul_zero]
  let k := HomologicalComplex.mkHomFromSingle m hm
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 V
  have hk (σ) : L.evaluate 0 ((e.inv ≫ k.f 0) (1 : B)) σ = 1 := by
    have h : e.inv ≫ k.f 0 = m := by
      simp only [k, HomologicalComplex.mkHomFromSingle_f, e, Iso.inv_hom_id_assoc]
    rw [h, show m (1 : B) = z from one_smul B z]
    exact hz σ
  refine ⟨k, hk, fun l hl => ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi e.inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  apply (L.evaluate 0).injective
  exact funext fun σ => (hl σ).trans (hk σ).symm

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. On the identity family of the rational affine
line the proper smooth hypotheses hold jointly. Differentiating a coordinate
gives one. With the constant cochain one as generator, the vertex
difference on the coordinate class is positive epsilon times this generator.
Its double is nonzero, so reversing the sign changes the result. -/
theorem relative_line_witness :
    ∃ (G : GlobalPrism ℚ) (N : Normalization G) (e : (ℚ ⧸ G.I) ≃+* ℚ),
      G.I = ⊥ ∧ G.IsICrystalline ∧
      let Y := Spec (CommRingCat.of (Polynomial ℚ))
      let g := Spec.map (CommRingCat.ofHom ((Polynomial.C : ℚ →+* Polynomial ℚ).comp e.toRingHom))
      let f := 𝟙 Y
      ∃ hs : Smooth g, letI := hs
        ∃ C : DiagonalChart g, C.U = ⊤ ∧ IsProper f ∧ Nonempty (SmoothSite g N) ∧
          (∃ D, IsPDResolution f C (SimplexCategory.mk 1) D) ∧
          (∃ D, IsSectionsDiagram (N.family g f) ⊤ D) ∧
          StacksDraft.Perfect.IsPerfect (relativeComplex f N C (SimplexCategory.mk 0)) ∧
          (let a := SimplexCategory.mk 0
           let B := C.completedEnvelope a.len N
           let K := relativeComplex f N C a
           let q := Ideal.Quotient.mk (G.I.map (algebraMap ℚ B))
           (∃ V : CompletedBasic (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) 1,
             Nontrivial V.1.ring) ∧ ∀ j,
             let L := (DerivedCategory.homologyFunctor _ j).obj
               ((totalDerivedExtensionScalars.{0,0,0} q).functor.obj K)
             Module.Finite (B ⧸ G.I.map (algebraMap ℚ B)) L ∧
               Module.Projective (B ⧸ G.I.map (algebraMap ℚ B)) L ∧
               (Odd j → IsZero L) ∧ Function.Surjective (pullClass q j (K := K))) ∧
          letI := (openScalars g C.U).toAlgebra
          ∃ (v : Derivation (ℚ ⧸ G.I) Γ(Y, C.U) Γ(Y, C.U)) (b : Γ(Y, C.U)),
            b = Y.presheaf.map (homOfLE (show C.U ≤ ⊤ from le_top)).op
              ((Scheme.ΓSpecIso _).inv (Polynomial.X : Polynomial ℚ)) ∧
            v b = 1 ∧ Nontrivial Γ(Y, C.U) ∧ infinitesimalVertex v 1 b ≠ infinitesimalVertex v 0 b ∧
              (let R := Γ(Y, C.U)
               let u := (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app _ ≫
                 DerivedCategory.Q.map (relativeUnit_exists f N C).exists.choose
               let x₀ := pullClass (zeroAugmentation N C) 0 u
               let x := (DerivedCategory.singleFunctor _ 0).map (ModuleCat.ofHom (LinearMap.mulLeft R b)) ≫ x₀
               let vertex := fun (i : Fin 2) (y : _ ⟶ _) =>
                 pullClass (infinitesimalVertex v i) 0 y ≫ vertexComparison f N C v i
               let ε := (DerivedCategory.singleFunctor _ 0).map
                 (ModuleCat.ofHom (LinearMap.mulLeft (DualNumber R) (DualNumber.eps : DualNumber R)))
               let dx := ε ≫ vertex 0 x₀
               vertex 1 x - vertex 0 x = dx ∧ dx ≠ -dx) ∧
              ∃ E : KatzOdaExtension f C v,
                let Z := (Functor.const (above g f C).FullSubcategory).obj (AddCommGrpCat.of ℤ)
                ∃ x : (DerivedCategory.singleFunctor _ 0).obj Z ⟶
                    DerivedCategory.Q.obj ((formsOnBasis f C f).extend ComplexShape.embeddingUpNat),
                  x ≫ katzOdaBoundary f C E ≠ 0 := by sorry

end Masullo.ADIV.RelativeDiagonal
