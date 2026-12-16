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

section Reduction

private theorem tower_unit {R : ℕ → Type u} [∀ n, CommRing (R n)]
    (step : ∀ n, R (n+1) →+* R n) (x : TauCeti.ringTowerLimit step)
    (h : ∀ n, IsUnit (x.val n)) : IsUnit x := by
  let y : TauCeti.ringTowerLimit step :=
    ⟨fun i => ↑(h i).unit⁻¹, TauCeti.mem_ringTowerLimit.mpr fun i => by
      refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
      have hw : step i (x.val (i+1)) = x.val i := TauCeti.mem_ringTowerLimit.mp x.property i
      rw [IsUnit.unit_spec, ← hw, ← map_mul, IsUnit.val_inv_mul, map_one]⟩
  exact isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext (funext fun i => (h i).mul_val_inv)⟩

private theorem basic_scalar_unit {B : CommRingCat.{u}} {F : System B} {s : F.limit}
    (V : CompletedBasic F s) (z : F.limit) (h : ∀ n, (z.val n) ^ (n+1) = 0)
    (y : V.1.ring) : IsUnit (V.1.scalar z * y + 1) := by
  obtain ⟨step, e, -, he⟩ := V.property
  apply isUnit_of_map_unit e
  rw [map_add, map_mul, map_one]
  apply tower_unit
  intro n
  refine (IsNilpotent.isUnit_add_one (r := (e (V.1.scalar z)).val n * (e y).val n)) ?_
  refine ⟨n+1, ?_⟩
  rw [mul_pow, he, ← map_pow, h, map_zero, zero_mul]

private theorem completedBasic_jacobson (s : B₀ C a)
    (V : CompletedBasic (R := CommRingCat.of (C.envelope a.len N))
      (C.precisionSystem a.len N) s) :
    (G.I.map (algebraMap A (B₀ C a))).map V.1.scalar ≤ Ring.jacobson V.1.ring := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  refine (Ring.mem_jacobson_iff (x := V.1.scalar (algebraMap A (B₀ C a) x))).mpr ?_
  intro y
  refine basic_scalar_unit V (algebraMap A (B₀ C a) x) (fun n => ?_) y
  let q := Ideal.Quotient.mk ((C.precisionSystem a.len N).level n)
  change (q (algebraMap A (C.envelope a.len N) x)) ^ (n+1) = 0
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx _))

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem lift_reduced_map {M L : ModuleCat.{u} R} [Projective M]
    (w : (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).obj M ⟶ (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).obj L) : ∃ t : M ⟶ L, (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).map t = w := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk I)
  have : Epi (adj.unit.app L) := by
    rw [ModuleCat.epi_iff_surjective]
    let e := TensorProduct.quotTensorEquivQuotSMul L I
    intro z
    obtain ⟨x, hx⟩ := (I • (⊤ : Submodule R L)).mkQ_surjective (e z)
    exact ⟨x, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x).trans hx)⟩
  let t := Projective.factorThru (adj.homEquiv _ _ w) (adj.unit.app L)
  refine ⟨t, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_unit]
  exact (adj.unit.naturality t).symm.trans (Projective.factorThru_comp _ _)

private theorem iso_of_reduced_id (hI : I ≤ Ring.jacobson R)
    {M : ModuleCat.{u} R} [Module.Finite R M] (t : M ⟶ M) (ht : (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).map t = 𝟙 _) :
    IsIso t := by
  apply (ConcreteCategory.isIso_iff_bijective t).mpr
  apply OrzechProperty.bijective_of_surjective_endomorphism t.hom
  apply LinearMap.surjective_of_surjective_comp_mkQ _ I hI
  intro z
  obtain ⟨x, rfl⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective z
  refine ⟨x, ?_⟩
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  have h := congrArg (fun b : (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).obj M ⟶ (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).obj M =>
    e (b ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit.app M x))) ht
  exact (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I (t x)).symm.trans
    (h.trans (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x))

end Reduction

section Splittings

variable {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ)

-- Projectivity splits cycles modulo boundaries. Together with the given partial
-- inverse of the outgoing differential this splits the incoming differential.
private theorem split_step (i j : ℤ) (hij : i + 1 = j)
    [Projective (P.X j)] [Projective (P.homology j)]
    (t : P.X (j+1) ⟶ P.X j) (ht : P.d j (j+1) ≫ t ≫ P.d j (j+1) = P.d j (j+1)) :
    ∃ b : P.X j ⟶ P.X i, P.d i j ≫ b ≫ P.d i j = P.d i j ∧
      (IsZero (P.homology j) → P.d j (j+1) ≫ t + b ≫ P.d i j = 𝟙 _) := by
  let p := 𝟙 (P.X j) - P.d j (j+1) ≫ t
  have hp : p ≫ P.d j (j+1) = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, sub_self]
  let r := P.liftCycles' p (j+1) rfl hp
  let s := Projective.factorThru (𝟙 _) (P.homologyπ j)
  let w := r - r ≫ P.homologyπ j ≫ s
  have hw : w ≫ P.homologyπ j = 0 := by
    simp only [w, s, Preadditive.sub_comp, Category.assoc, Projective.factorThru_comp,
      Category.comp_id, sub_self]
  let S := ShortComplex.mk (P.toCycles i j) (P.homologyπ j) (P.toCycles_comp_homologyπ i j)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel (P.homologyIsCokernel i j
      (ComplexShape.prev_eq' (c := ComplexShape.up ℤ) hij))
  let b := hS.liftFromProjective w hw
  have hb : b ≫ P.d i j = w ≫ P.iCycles j := by
    rw [← P.toCycles_i i j, ← Category.assoc, show b ≫ P.toCycles i j = w from
      hS.liftFromProjective_comp w hw]
  have hr : P.d i j ≫ r = P.toCycles i j := by
    apply (cancel_mono (P.iCycles j)).mp
    simp only [r, P.toCycles_i, Category.assoc, P.liftCycles_i, p, Preadditive.comp_sub,
      Category.comp_id, P.d_comp_d_assoc, zero_comp, sub_zero]
  refine ⟨b, ?_, fun h => ?_⟩
  · rw [hb, ← Category.assoc]
    simp only [w, Preadditive.comp_sub, hr, ← Category.assoc, P.toCycles_comp_homologyπ,
      zero_comp, sub_zero, P.toCycles_i]
  · rw [hb, show w = r by simp only [w,
        h.eq_of_tgt (P.homologyπ j) 0, zero_comp, comp_zero, sub_zero]]
    simp only [r, HomologicalComplex.liftCycles', P.liftCycles_i, p, add_sub_cancel]

private theorem split_differentials (m : ℤ) [P.IsStrictlyLE m]
    [∀ j, Projective (P.X j)] [∀ j, Projective (P.homology j)] (i : ℤ) :
    ∃ t : P.X (i+1) ⟶ P.X i, P.d i (i+1) ≫ t ≫ P.d i (i+1) = P.d i (i+1) := by
  suffices h : ∀ n : ℕ, ∀ j : ℤ, m - n ≤ j →
      ∃ t : P.X (j+1) ⟶ P.X j, P.d j (j+1) ≫ t ≫ P.d j (j+1) = P.d j (j+1) from
    h (m-i).toNat i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    exact ⟨0, (P.isZero_of_isStrictlyLE m (j+1) (by omega)).eq_of_tgt _ _⟩
  | succ n ih =>
    intro j hj
    obtain ⟨t, ht⟩ := ih (j+1) (by omega)
    obtain ⟨b, hb, -⟩ := split_step P j (j+1) rfl t ht
    exact ⟨b, hb⟩

-- The induced surjection on the image of d is injective by finiteness.
private theorem inverse_preserves_cycles {L M T : ModuleCat.{u} R} [Module.Finite R M]
    (d : M ⟶ T) (t : T ⟶ M) (e : M ⟶ M) [IsIso e] (he : e ≫ d = d ≫ t ≫ d)
    (k : L ⟶ M) (hk : k ≫ d = 0) : k ≫ inv e ≫ d = 0 := by
  let p := d.hom.rangeRestrict
  let a := p.comp (t.hom.comp (LinearMap.range d.hom).subtype)
  have ha (x : M) : a (p x) = p (e x) :=
    Subtype.ext (congrArg (fun g : M ⟶ T => g x) he.symm)
  have hs : Function.Surjective a := by
    intro z
    obtain ⟨x, rfl⟩ := LinearMap.surjective_rangeRestrict d.hom z
    refine ⟨p (inv e x), (ha _).trans ?_⟩
    exact congrArg p (congrArg (fun g : M ⟶ M => g x) (IsIso.inv_hom_id e))
  have : Module.Finite R (LinearMap.range d.hom) :=
    Module.Finite.of_surjective p (LinearMap.surjective_rangeRestrict d.hom)
  have hi := OrzechProperty.injective_of_surjective_endomorphism a hs
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : p (inv e (k x)) = 0 := by
    apply hi
    rw [ha, map_zero]
    have h' : e (inv e (k x)) = k x :=
      congrArg (fun g : M ⟶ M => g (k x)) (IsIso.inv_hom_id e)
    rw [h']
    exact Subtype.ext (congrArg (fun g : L ⟶ T => g x) hk)
  exact congrArg Subtype.val h

-- Lift the two homotopy components at an odd degree. Their sum with the
-- differentials reduces to the identity, so Nakayama makes it invertible.
private theorem odd_contraction {L M T : ModuleCat.{u} R}
    [Module.Finite R M] [Projective M] [Projective T] (I : Ideal R)
    (hI : I ≤ Ring.jacobson R) (d : L ⟶ M) (g' : M ⟶ T) (h : d ≫ g' = 0)
    (t : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj T ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M)
    (b : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj L)
    (he : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map g' ≫ t +
      b ≫ (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map d = 𝟙 _) :
    (∃ v : M ⟶ L, d ≫ v ≫ d = d) ∧ (∃ v : T ⟶ M, g' ≫ v ≫ g' = g') := by
  obtain ⟨u, rfl⟩ := lift_reduced_map I t
  obtain ⟨v, rfl⟩ := lift_reduced_map I b
  let : (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (by change PreservesFiniteColimits _; infer_instance)
  let e := g' ≫ u + v ≫ d
  have : IsIso e := iso_of_reduced_id I hI e (by
    let F := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
    exact (F.map_add (f := g' ≫ u) (g := v ≫ d)).trans
      ((congrArg₂ (· + ·) (F.map_comp g' u) (F.map_comp v d)).trans he))
  have he' : e ≫ g' = g' ≫ u ≫ g' := by
    simp only [e, Preadditive.add_comp, Category.assoc, h, comp_zero, add_zero]
  have hd := inverse_preserves_cycles g' u e he' d h
  refine ⟨⟨inv e ≫ v, ?_⟩, ⟨u ≫ inv e, ?_⟩⟩
  · have hh : d ≫ inv e ≫ (g' ≫ u + v ≫ d) = d := by
      exact (congrArg (d ≫ ·) (IsIso.inv_hom_id e)).trans (Category.comp_id d)
    rw [Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc (inv e) g',
      ← Category.assoc d, hd, zero_comp, zero_add] at hh
    rwa [Category.assoc]
  · have hh : (g' ≫ u + v ≫ d) ≫ inv e ≫ g' = g' := IsIso.hom_inv_id_assoc e g'
    rw [Preadditive.add_comp, Category.assoc, Category.assoc v, hd, comp_zero, add_zero] at hh
    rwa [Category.assoc]

end Splittings

section Representatives

variable {R : Type u} [CommRing R]

private theorem class_representative (j : ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (z : (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ DerivedCategory.Q.obj L) :
    ∃ x : (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ L,
      DerivedCategory.Q.map x = z := by
  let M := ModuleCat.of R R
  let P := (CochainComplex.singleFunctor _ j).obj M
  let F := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let α := DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)
  have (i : ℤ) : Projective (P.X i) :=
    inferInstanceAs (Projective (((HomologicalComplex.single _ (.up ℤ) j).obj M).X i))
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P j
  obtain ⟨w, hw⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (F.obj L)).surjective
    (α.hom.app P ≫ z ≫ α.inv.app L)
  obtain ⟨x, rfl⟩ := F.map_surjective w
  refine ⟨x, ?_⟩
  apply (cancel_epi (α.hom.app P)).mp
  have hn : DerivedCategory.Qh.map (F.map x) ≫ α.hom.app L = α.hom.app P ≫ DerivedCategory.Q.map x :=
    α.hom.naturality x
  rw [← hn, hw, Category.assoc, Category.assoc, α.inv_hom_id_app, Category.comp_id]

end Representatives

section Classes

variable {R : Type u} [CommRing R] (I : Ideal R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ)

private theorem lift_single_map (j : ℤ)
    (v : P.X (j+1) ⟶ P.X j) (hv : P.d j (j+1) ≫ v ≫ P.d j (j+1) = P.d j (j+1)) :
    let F := ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)
    let E := F.mapHomologicalComplex (.up ℤ)
    let M := (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R)
    ∀ w : E.obj M ⟶ E.obj P, ∃ x : M ⟶ P, E.map x = w := by
  intro F E M w
  let : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).isLeftAdjoint
  let : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits _; infer_instance)
  have : Projective (M.X j) := inferInstanceAs
    (Projective (((HomologicalComplex.single _ (.up ℤ) j).obj (ModuleCat.of R R)).X j))
  obtain ⟨a, ha⟩ := lift_reduced_map I (M := M.X j) (L := P.X j) (w.f j)
  let d := P.d j (j+1)
  let b := a - a ≫ d ≫ v
  have hb : b ≫ d = 0 := by
    simp only [b, d, Preadditive.sub_comp, Category.assoc, hv, sub_self]
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) j (ModuleCat.of R R)
  have hc (k : ℤ) (h : (ComplexShape.up ℤ).Rel j k) : (e.inv ≫ b) ≫ P.d j k = 0 := by
    rw [← (show j + 1 = k from h), Category.assoc, hb, comp_zero]
  refine ⟨HomologicalComplex.mkHomFromSingle (e.inv ≫ b) hc, ?_⟩
  apply HomologicalComplex.Hom.ext
  funext k
  by_cases h : k = j
  · subst k
    have hw : w.f j ≫ F.map d = 0 := by
      refine (w.comm j (j+1)).trans ?_
      have hz : M.d j (j+1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
      exact (congrArg (· ≫ w.f (j+1)) ((congrArg F.map hz).trans (F.map_zero _ _))).trans
        zero_comp
    change F.map ((HomologicalComplex.mkHomFromSingle (e.inv ≫ b) hc).f j) = _
    rw [HomologicalComplex.mkHomFromSingle_f, show _ ≫ e.inv ≫ b = b from e.hom_inv_id_assoc b]
    have ha' : F.map a = w.f j := ha
    simp only [b, Functor.map_sub, Functor.map_comp, ha', ← Category.assoc, hw, zero_comp, sub_zero]
  · exact (F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) j (ModuleCat.of R R) k h)).eq_of_src _ _

end Classes

section ReductionClasses

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem cancel_class_unit {D : Type*} [Category* D] {U V W X Y : D}
    (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X) (t : X ⟶ U) (z : U ⟶ Y)
    (h : a ≫ b ≫ c ≫ t = 𝟙 _) : a ≫ b ≫ c ≫ t ≫ z = z := by
  simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ z) h

private theorem surj_of_split (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    [P.IsStrictlyLE m] [∀ j, Projective (P.X j)] (j : ℤ)
    (v : P.X (j+1) ⟶ P.X j) (hv : P.d j (j+1) ≫ v ≫ P.d j (j+1) = P.d j (j+1)) :
    Function.Surjective (pullClass (Ideal.Quotient.mk I) j (K := DerivedCategory.Q.obj P)) := by
  let q := Ideal.Quotient.mk I
  let F := ModuleCat.extendScalars.{u} q
  let E := F.mapHomologicalComplex (.up ℤ)
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let M := ModuleCat.of R R
  let A := (CochainComplex.singleFunctor _ j).obj M
  let c := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).hom.app M
  let η := (classUnit_exists q j).exists.choose
  obtain ⟨μ, -, hμ⟩ := (classUnit_exists q j).exists.choose_spec
  let t := (CochainComplex.singleFunctor _ j).map μ
  have hη : η ≫ D.comparison.app A ≫ DerivedCategory.Q.map c ≫ DerivedCategory.Q.map t = 𝟙 _ := hμ
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P m
  intro y
  obtain ⟨z, hz⟩ := class_representative j (E.obj P) (y ≫ D.comparison.app P)
  obtain ⟨x, hx⟩ := lift_single_map I P j v hv (c ≫ t ≫ z)
  refine ⟨DerivedCategory.Q.map x, ?_⟩
  apply (cancel_mono (D.comparison.app P)).mp
  have hn : D.functor.map (DerivedCategory.Q.map x) ≫ D.comparison.app P =
      D.comparison.app A ≫ DerivedCategory.Q.map (E.map x) := D.comparison.naturality x
  change (η ≫ D.functor.map (DerivedCategory.Q.map x)) ≫ D.comparison.app P = _
  have hx' : E.map x = c ≫ t ≫ z := hx
  rw [Category.assoc, hn, hx', Functor.map_comp, Functor.map_comp]
  exact (cancel_class_unit η (D.comparison.app A) (DerivedCategory.Q.map c)
    (DerivedCategory.Q.map t) (DerivedCategory.Q.map z) hη).trans hz

private theorem split_of_even (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    [P.IsStrictlyLE m] [∀ j, Module.Finite R (P.X j)] [∀ j, Module.Projective R (P.X j)]
    (hI : I ≤ Ring.jacobson R) :
    let F := ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)
    let B := (F.mapHomologicalComplex (.up ℤ)).obj P
    (∀ j, Projective (B.homology j)) → (∀ j, Odd j → IsZero (B.homology j)) →
    ∀ j, ∃ v : P.X (j+1) ⟶ P.X j, P.d j (j+1) ≫ v ≫ P.d j (j+1) = P.d j (j+1) := by
  intro F B hH hZ j
  have : ∀ i, Projective (B.X i) := fun i =>
    (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).map_projective _ (inferInstanceAs
      (Projective (P.X i)))
  have : CochainComplex.IsStrictlyLE B m :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
      F.map_isZero (P.isZero_of_isStrictlyLE m i hi)
  have pair (i k : ℤ) (hik : i + 1 = k) (hk : Odd k) :
      (∃ v : P.X k ⟶ P.X i, P.d i k ≫ v ≫ P.d i k = P.d i k) ∧
      ∃ v : P.X (k+1) ⟶ P.X k, P.d k (k+1) ≫ v ≫ P.d k (k+1) = P.d k (k+1) := by
    obtain ⟨t, ht⟩ := split_differentials B m k
    obtain ⟨b, -, hb⟩ := split_step B i k hik t ht
    exact odd_contraction I hI (P.d i k) (P.d k (k+1)) (P.d_comp_d _ _ _)
      t b (hb (hZ k hk))
  by_cases hj : Odd j
  · exact (pair (j-1) j (sub_add_cancel _ _) hj).2
  · obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hj
    exact (pair j (j+1) rfl ⟨k, by omega⟩).1

end ReductionClasses

section EvenPerfect

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem even_perfect_surj (hI : I ≤ Ring.jacobson R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : StacksDraft.Perfect.IsPerfect K) :
    let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
    let H := fun j => (DerivedCategory.homologyFunctor _ j).obj (D.functor.obj K)
    (∀ j, Module.Finite (R ⧸ I) (H j) ∧ Module.Projective (R ⧸ I) (H j)) →
    (∀ j, Odd j → IsZero (H j)) →
    ∀ j, Function.Surjective (pullClass (Ideal.Quotient.mk I) j (K := K)) := by
  intro D H hH hZ j
  obtain ⟨P, _, m, -, hle, hf, hp, ⟨e⟩⟩ := hK
  let F := ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)
  let B := (F.mapHomologicalComplex (.up ℤ)).obj P
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P m
  let w (i : ℤ) : H i ≅ B.homology i :=
    (DerivedCategory.homologyFunctor _ i).mapIso (D.functor.mapIso e ≪≫ asIso (D.comparison.app P)) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app B
  have hB (i : ℤ) : Projective (B.homology i) := by
    have := (hH i).2
    exact Projective.of_iso (w i) (ModuleCat.projective_of_categoryTheory_projective (H i))
  obtain ⟨v, hv⟩ := split_of_even I P m hI hB (fun i hi => (hZ i hi).of_iso (w i).symm) j
  intro y
  obtain ⟨x, hx⟩ := surj_of_split I P m j v hv (y ≫ D.functor.map e.hom)
  refine ⟨x ≫ e.inv, ?_⟩
  let η := (classUnit_exists (Ideal.Quotient.mk I) j).exists.choose
  have h : η ≫ D.functor.map x = y ≫ D.functor.map e.hom := hx
  change η ≫ D.functor.map (x ≫ e.inv) = y
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    D.functor.map_id, Category.comp_id]

end EvenPerfect

section Evaluate

open HomologicalComplex

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (j : ℤ)

private theorem eval_cycles (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (x : (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ P) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) j
    let M := ModuleCat.of R R
    let U := (DerivedCategory.singleFunctorCompHomologyFunctorIso _ j).inv.app M
    let w := (DerivedCategory.homologyFunctorFactors _ j).hom.app P
    (U ≫ H.map (DerivedCategory.Q.map x)) ≫ w ≫ P.homologyι j =
      ((singleObjXSelf (.up ℤ) j M).inv ≫ x.f j) ≫ P.pOpcycles j := by
  intro H M U w
  let A := (CochainComplex.singleFunctor _ j).obj M
  let α := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j
  have h : U ≫ α.hom.app A = (singleObjHomologySelfIso (.up ℤ) j M).inv := by
    change ((singleObjHomologySelfIso (.up ℤ) j M).inv ≫ α.inv.app A ≫ 𝟙 _ ≫ H.map (𝟙 _)) ≫ α.hom.app A = _
    erw [Category.id_comp, H.map_id, Category.comp_id, Category.assoc, α.inv_hom_id_app, Category.comp_id]
  have hn : H.map (DerivedCategory.Q.map x) ≫ w = α.hom.app A ≫ homologyMap x j :=
    α.hom.naturality x
  erw [Category.assoc, ← Category.assoc (H.map _), hn, Category.assoc (α.hom.app A),
    ← Category.assoc U, h, homologyι_naturality, ← Category.assoc,
    singleObjHomologySelfIso_inv_homologyι, singleObjOpcyclesSelfIso_hom,
    Category.assoc, p_opcyclesMap, Category.assoc]
  rfl

private theorem scalar_unit :
    let M := ModuleCat.of R R
    let T := ModuleCat.of S S
    let F := ModuleCat.extendScalars.{u} φ
    let D := totalDerivedExtensionScalars.{u,u,0} φ
    let A := (CochainComplex.singleFunctor _ j).obj M
    let c := (singleMapHomologicalComplex F (.up ℤ) j).hom.app M
    ∃ μ : T ⟶ F.obj M, μ (1 : S) = (ModuleCat.extendRestrictScalarsAdj φ).unit.app M (1 : R) ∧
      (classUnit_exists φ j).exists.choose ≫ D.comparison.app A ≫ DerivedCategory.Q.map c =
        (DerivedCategory.singleFunctor _ j).map μ := by
  intro M T F D A c
  let := φ.toAlgebra
  let e : F.obj M ≅ T := (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  obtain ⟨ν, hν, h⟩ := (classUnit_exists φ j).exists.choose_spec
  have hn : ν = e.hom := by
    apply ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M T).injective
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun r => (hν r).trans (mul_one (φ r)).symm
  refine ⟨e.inv, rfl, ?_⟩
  apply (cancel_mono ((DerivedCategory.singleFunctor _ j).map e.hom)).mp
  erw [← Functor.map_comp, e.inv_hom_id, (DerivedCategory.singleFunctor _ j).map_id,
    Category.assoc, Category.assoc, ← hn]
  exact h

private theorem eval_extension (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (x : (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ P) :
    let F := ModuleCat.extendScalars.{u} φ
    let D := totalDerivedExtensionScalars.{u,u,0} φ
    let B := (F.mapHomologicalComplex (.up ℤ)).obj P
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) j
    let T := ModuleCat.of S S
    let U := (DerivedCategory.singleFunctorCompHomologyFunctorIso _ j).inv.app T
    let w := (DerivedCategory.homologyFunctorFactors _ j).hom.app B
    let z := ((singleObjXSelf (.up ℤ) j (ModuleCat.of R R)).inv ≫ x.f j) (1 : R)
    ((U ≫ H.map (pullClass φ j (DerivedCategory.Q.map x) ≫ D.comparison.app P)) ≫
        w ≫ B.homologyι j) (1 : S) =
      B.pOpcycles j ((ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X j) z) := by
  intro F D B H T U w z
  let A := (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R)
  let c := (singleMapHomologicalComplex F (.up ℤ) j).app (ModuleCat.of R R)
  let E := F.mapHomologicalComplex (.up ℤ)
  obtain ⟨μ, hμ, hη⟩ := scalar_unit φ j
  let t := (single _ (.up ℤ) j).map μ
  let y : (CochainComplex.singleFunctor _ j).obj T ⟶ B := t ≫ c.inv ≫ E.map x
  have hy : pullClass φ j (DerivedCategory.Q.map x) ≫ D.comparison.app P =
      DerivedCategory.Q.map y := by
    let η := (classUnit_exists φ j).exists.choose
    have hn : D.functor.map (DerivedCategory.Q.map x) ≫ D.comparison.app P =
        D.comparison.app A ≫ DerivedCategory.Q.map (E.map x) := D.comparison.naturality x
    have hu : η ≫ D.comparison.app A = DerivedCategory.Q.map t ≫ DerivedCategory.Q.map c.inv := by
      apply (cancel_mono (DerivedCategory.Q.map c.hom)).mp
      erw [Category.assoc, Category.assoc, ← Functor.map_comp, c.inv_hom_id,
        DerivedCategory.Q.map_id, Category.comp_id]
      exact hη
    change (η ≫ D.functor.map (DerivedCategory.Q.map x)) ≫ D.comparison.app P = _
    erw [Category.assoc, hn, ← Category.assoc, hu, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
  rw [hy]
  refine (congrArg (fun a : T ⟶ B.opcycles j => a (1 : S)) (eval_cycles j B y)).trans ?_
  have he : (singleObjXSelf (.up ℤ) j T).inv ≫ y.f j =
      μ ≫ F.map ((singleObjXSelf (.up ℤ) j (ModuleCat.of R R)).inv ≫ x.f j) := by
    have hc : c.inv.f j = (singleObjXSelf (.up ℤ) j (F.obj (ModuleCat.of R R))).hom ≫
        F.map (singleObjXSelf (.up ℤ) j (ModuleCat.of R R)).inv :=
      singleMapHomologicalComplex_inv_app_self F (.up ℤ) j (ModuleCat.of R R)
    simp only [y, t, E, T, comp_f, single_map_f_self, hc, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp, Category.assoc]
    erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rw [he, ModuleCat.comp_apply, ModuleCat.comp_apply, hμ]
  rfl

end Evaluate

section LiftCycles

open HomologicalComplex

variable {R : Type u} [CommRing R] (I : Ideal R) (P : CochainComplex (ModuleCat.{u} R) ℤ)

private theorem lifted_representative (m : ℤ) [P.IsStrictlyLE m] [∀ j, Projective (P.X j)]
    (j : ℤ) (hs : Function.Surjective (pullClass (Ideal.Quotient.mk I) j
      (K := DerivedCategory.Q.obj P))) :
    let φ := Ideal.Quotient.mk I
    let B := ((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj P
    let u := (ModuleCat.extendRestrictScalarsAdj φ).unit
    ∀ y : ModuleCat.of (R ⧸ I) (R ⧸ I) ⟶ B.X j, y ≫ B.d j (j+1) = 0 →
      ∃ z : P.cycles j, B.pOpcycles j (u.app (P.X j) (P.iCycles j z)) =
        B.pOpcycles j (y (1 : R ⧸ I)) := by
  intro φ B u y hy
  let D := totalDerivedExtensionScalars.{u,u,0} φ
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P m
  have hy' (k : ℤ) (hk : (ComplexShape.up ℤ).Rel j k) : y ≫ B.d j k = 0 := by
    rw [← (show j + 1 = k from hk)]
    exact hy
  let a := mkHomFromSingle y hy'
  let c := asIso (D.comparison.app P)
  obtain ⟨w, hw⟩ := hs (DerivedCategory.Q.map a ≫ c.inv)
  obtain ⟨x, rfl⟩ := class_representative j P w
  let e := singleObjXSelf (.up ℤ) j (ModuleCat.of R R)
  have hx : (e.inv ≫ x.f j) ≫ P.d j (j+1) = 0 := by
    rw [Category.assoc, x.comm]
    erw [single_obj_d, zero_comp, comp_zero]
  let z := P.liftCycles' (e.inv ≫ x.f j) (j+1) rfl hx
  refine ⟨z (1 : R), ?_⟩
  have hz : P.iCycles j (z (1 : R)) = (e.inv ≫ x.f j) (1 : R) :=
    congrArg (fun k : ModuleCat.of R R ⟶ P.X j => k (1 : R)) (P.liftCycles_i _ _ _ hx)
  have he := eval_extension φ j P x
  have h : pullClass φ j (DerivedCategory.Q.map x) ≫ D.comparison.app P =
      DerivedCategory.Q.map a := by
    rw [hw]
    exact (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map a ≫ ·) c.inv_hom_id).trans
      (Category.comp_id _))
  dsimp only at he
  erw [h, eval_cycles j B a] at he
  rw [hz]
  refine he.symm.trans ?_
  simp only [a, mkHomFromSingle_f, Iso.inv_hom_id_assoc, ModuleCat.comp_apply]

private theorem generator_map {A : Type u} [CommRing A] (M : ModuleCat.{u} A) (x : M) :
    ∃ t : ModuleCat.of A A ⟶ M, t (1 : A) = x :=
  ⟨ModuleCat.ofHom ((LinearMap.id : A →ₗ[A] A).smulRight x), one_smul A x⟩

private theorem lift_all_cycles (m : ℤ) [P.IsStrictlyLE m] [∀ j, Projective (P.X j)]
    (j : ℤ) (hs : Function.Surjective (pullClass (Ideal.Quotient.mk I) j
      (K := DerivedCategory.Q.obj P))) :
    let φ := Ideal.Quotient.mk I
    let B := ((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj P
    let u := (ModuleCat.extendRestrictScalarsAdj φ).unit
    ∀ y : B.cycles j, ∃ z : P.cycles j, u.app (P.X j) (P.iCycles j z) = B.iCycles j y := by
  intro φ B u y
  let M := ModuleCat.of (R ⧸ I) (R ⧸ I)
  let t : M ⟶ B.cycles j := ModuleCat.ofHom ((LinearMap.id : (R ⧸ I) →ₗ[R ⧸ I] (R ⧸ I)).smulRight y)
  have ht : t (1 : R ⧸ I) = y := one_smul _ _
  obtain ⟨z, hz⟩ := lifted_representative I P m j hs (t ≫ B.iCycles j)
    (by rw [Category.assoc, iCycles_d, comp_zero])
  let i := j-1
  let S := ShortComplex.mk (B.d i j) (B.pOpcycles j) (B.d_pOpcycles i j)
  have hS : S.Exact := S.exact_of_g_is_cokernel (B.opcyclesIsCokernel i j (by simp [i]))
  obtain ⟨b, hb⟩ := generator_map (B.X j) (u.app (P.X j) (P.iCycles j z))
  have hk : (b - t ≫ B.iCycles j) ≫ B.pOpcycles j = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (congrArg (B.pOpcycles j) hb).trans hz
  let l := hS.liftFromProjective _ hk
  have hl : l ≫ B.d i j = b - t ≫ B.iCycles j := hS.liftFromProjective_comp _ hk
  let e := TensorProduct.quotTensorEquivQuotSMul (P.X i) I
  obtain ⟨r, hr⟩ := (I • (⊤ : Submodule R (P.X i))).mkQ_surjective (e (l (1 : R ⧸ I)))
  have hru : u.app (P.X i) r = l (1 : R ⧸ I) :=
    e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I r).trans hr)
  refine ⟨z - P.toCycles i j r, ?_⟩
  have hcomp : P.iCycles j (P.toCycles i j r) = P.d i j r :=
    congrArg (fun k : P.X i ⟶ P.X j => k r) (P.toCycles_i i j)
  have he : u.app (P.X j) (P.d i j r) = B.d i j (u.app (P.X i) r) := rfl
  rw [map_sub, map_sub, hcomp, he, hru]
  have hl' : B.d i j (l (1 : R ⧸ I)) = b (1 : R ⧸ I) - B.iCycles j (t (1 : R ⧸ I)) :=
    congrArg (fun k : M ⟶ B.X j => k (1 : R ⧸ I)) hl
  rw [ht] at hl'
  rw [hb] at hl'
  exact (congrArg (fun x : B.X j => (show B.X j from u.app (P.X j) (P.iCycles j z)) - x) hl').trans
    (sub_sub_cancel _ _)

end LiftCycles

section Ascend
open HomologicalComplex
variable {R : Type u} [CommRing R] (I : Ideal R) (P : CochainComplex (ModuleCat.{u} R) ℤ)

private theorem cycles_endomorphism (m : ℤ) [P.IsStrictlyLE m] [∀ j, Projective (P.X j)]
    (j : ℤ) (hs : Function.Surjective (pullClass (Ideal.Quotient.mk I) j
      (K := DerivedCategory.Q.obj P))) :
    let φ := Ideal.Quotient.mk I
    let F := ModuleCat.extendScalars.{u} φ
    let B := (F.mapHomologicalComplex (.up ℤ)).obj P
    ∀ b : B.X j ⟶ B.X j, b ≫ B.d j (j+1) = 0 →
      ∃ z : P.X j ⟶ P.X j, z ≫ P.d j (j+1) = 0 ∧ F.map z = b := by
  intro φ F B b hb
  let D := ModuleCat.restrictScalars.{u} φ
  let a := ModuleCat.extendRestrictScalarsAdj.{u} φ
  let W := (D.mapHomologicalComplex (.up ℤ)).obj B
  let h := P.iCycles j ≫ a.unit.app (P.X j)
  have hh : h ≫ W.d j (j+1) = 0 := by
    have hn : a.unit.app (P.X j) ≫ W.d j (j+1) =
        P.d j (j+1) ≫ a.unit.app (P.X (j+1)) := (a.unit.naturality _).symm
    rw [Category.assoc, hn, ← Category.assoc, iCycles_d, zero_comp]
  let t := W.liftCycles' h (j+1) rfl hh
  have ht : t ≫ W.iCycles j = h := W.liftCycles_i _ _ _ _
  have : Epi t := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    let v : B.X j := W.iCycles j y
    have hv : B.d j (j+1) v = 0 :=
      congrArg (fun k : W.cycles j ⟶ W.X (j+1) => k y) (W.iCycles_d j (j+1))
    obtain ⟨l,hl⟩ := generator_map (B.X j) v
    have hl' : l ≫ B.d j (j+1) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact (congrArg (B.d j (j+1)) hl).trans hv
    let b' := B.liftCycles' l (j+1) rfl hl'
    obtain ⟨z,hz⟩ := lift_all_cycles I P m j hs (b' (1 : R ⧸ I))
    have hy : B.iCycles j (b' (1 : R ⧸ I)) = v :=
      (congrArg (fun k : ModuleCat.of (R ⧸ I) (R ⧸ I) ⟶ B.X j =>
        k (1 : R ⧸ I)) (B.liftCycles_i _ _ _ hl')).trans hl
    refine ⟨z, (ModuleCat.mono_iff_injective (W.iCycles j)).mp inferInstance ?_⟩
    exact (congrArg (fun k : P.cycles j ⟶ W.X j => k z) ht).trans (hz.trans hy)
  let k := a.homEquiv (P.X j) (B.X j) b
  have hk : k ≫ W.d j (j+1) = 0 := by
    change k ≫ D.map (B.d j (j+1)) = 0
    dsimp only [k, D]
    erw [a.homEquiv_unit, Category.assoc, ← Functor.map_comp, hb, Functor.map_zero, comp_zero]
  let s := W.liftCycles' k (j+1) rfl hk
  let l := Projective.factorThru s t
  refine ⟨l ≫ P.iCycles j, by rw [Category.assoc, iCycles_d, comp_zero], (a.homEquiv _ _).injective ?_⟩
  rw [a.homEquiv_unit]
  refine (a.unit.naturality _).symm.trans ?_
  change (l ≫ P.iCycles j) ≫ a.unit.app (P.X j) = k
  rw [Category.assoc]
  change l ≫ h = k
  rw [← ht, ← Category.assoc, show l ≫ t = s from Projective.factorThru_comp _ _]
  exact W.liftCycles_i _ _ _ _

private theorem split_of_lift (m : ℤ) [P.IsStrictlyLE m] [∀ j, Projective (P.X j)]
    [∀ j, Module.Finite R (P.X j)] (hI : I ≤ Ring.jacobson R) (j : ℤ)
    (hs : Function.Surjective (pullClass (Ideal.Quotient.mk I) j (K := DerivedCategory.Q.obj P))) :
    let F := ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)
    let d := P.d j (j+1)
    (∃ b, F.map d ≫ b ≫ F.map d = F.map d) → ∃ v, d ≫ v ≫ d = d := by
  intro F d h
  obtain ⟨b, hb⟩ := h
  let : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).isLeftAdjoint
  let : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits _; infer_instance)
  have hw : (𝟙 _ - F.map d ≫ b) ≫ F.map d = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb, sub_self]
  obtain ⟨z, hz, hz'⟩ := cycles_endomorphism I P m j hs _ hw
  obtain ⟨t, ht⟩ := lift_reduced_map I b
  let e := d ≫ t + z
  have hh : F.map t = b := ht
  have hz'' : F.map z = 𝟙 _ - F.map d ≫ b := hz'
  have : IsIso e := iso_of_reduced_id I hI e (by
    change F.map (d ≫ t + z) = _
    rw [Functor.map_add, Functor.map_comp, hh, hz'', add_sub_cancel])
  have he : e ≫ d = d ≫ t ≫ d := by
    rw [show e = d ≫ t + z from rfl, Preadditive.add_comp, Category.assoc, hz, add_zero]
  have hd := inverse_preserves_cycles d t e he z hz
  have hr : (d ≫ t + z) ≫ inv e ≫ d = d := IsIso.hom_inv_id_assoc e d
  rw [Preadditive.add_comp, Category.assoc, hd, add_zero] at hr
  exact ⟨t ≫ inv e, by rwa [Category.assoc]⟩

end Ascend

section SplitModel
open HomologicalComplex
variable {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ)

private theorem finite_projective_homology [∀ j, Projective (P.X j)]
    [∀ j, Module.Finite R (P.X j)]
    (hs : ∀ j, ∃ v, P.d j (j+1) ≫ v ≫ P.d j (j+1) = P.d j (j+1)) (j : ℤ) :
    Module.Finite R (P.homology j) ∧ Projective (P.homology j) := by
  obtain ⟨t, ht⟩ := hs j
  have hg : ∃ v, P.d (j-1) j ≫ v ≫ P.d (j-1) j = P.d (j-1) j := by
    have h := hs (j-1)
    rw [show j - 1 + 1 = j by omega] at h
    exact h
  obtain ⟨b, hb⟩ := hg
  let p := 𝟙 (P.X j) - P.d j (j+1) ≫ t
  have hp : p ≫ P.d j (j+1) = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, sub_self]
  let r := P.liftCycles' p (j+1) rfl hp
  have hr : P.iCycles j ≫ r = 𝟙 _ := by
    apply (cancel_mono (P.iCycles j)).mp
    rw [Category.assoc, show r ≫ P.iCycles j = p from P.liftCycles_i _ _ _ hp, Category.id_comp]
    simp only [p, Preadditive.comp_sub, Category.comp_id, iCycles_d_assoc, zero_comp, sub_zero]
  let z := 𝟙 (P.cycles j) - P.iCycles j ≫ b ≫ P.toCycles (j-1) j
  have hz : P.toCycles (j-1) j ≫ z = 0 := by
    apply (cancel_mono (P.iCycles j)).mp
    simp only [z, Category.assoc, Preadditive.sub_comp, Category.id_comp, toCycles_i,
      Preadditive.comp_sub, ← Category.assoc (P.toCycles (j-1) j) (P.iCycles j), hb, sub_self,
      zero_comp]
  let c := P.homologyIsCokernel (j-1) j (by simp)
  let s : P.homology j ⟶ P.cycles j := c.desc (CokernelCofork.ofπ z hz)
  have hsz : P.homologyπ j ≫ s = z := c.fac _ WalkingParallelPair.one
  have hsp : s ≫ P.homologyπ j = 𝟙 _ := by
    apply (cancel_epi (P.homologyπ j)).mp
    rw [← Category.assoc, hsz]
    simp only [z, Preadditive.sub_comp, Category.assoc, toCycles_comp_homologyπ,
      comp_zero, sub_zero, Category.id_comp, Category.comp_id]
  let a : Retract (P.homology j) (P.X j) :=
    ⟨s ≫ P.iCycles j, r ≫ P.homologyπ j, by
      rw [Category.assoc, ← Category.assoc (P.iCycles j), hr, Category.id_comp, hsp]⟩
  have : Epi a.r := epi_of_epi_fac a.retract
  exact ⟨Module.Finite.of_surjective a.r.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance),
    a.projective⟩

private theorem zero_model (m : ℤ) [P.IsStrictlyLE m]
    (hp : ∀ j, Module.Finite R (P.homology j) ∧ Projective (P.homology j)) :
    ∃ Z : CochainComplex (ModuleCat.{u} R) ℤ, Z.IsStrictlyLE m ∧
      (∀ j, Module.Finite R (Z.X j)) ∧ (∀ j, Projective (Z.X j)) ∧ (∀ j k, Z.d j k = 0) ∧
      Nonempty (DerivedCategory.Q.obj Z ≅ DerivedCategory.Q.obj P) := by
  let Z : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := fun i => P.homology i
      d := fun _ _ => 0 }
  have : ∀ j, Projective (P.homology j) := fun j => (hp j).2
  let s := fun j => Projective.factorThru (𝟙 _) (P.homologyπ j)
  let u : Z ⟶ P :=
    { f := fun j => s j ≫ P.iCycles j
      comm' := fun i j _ => by
        rw [Category.assoc, iCycles_d, comp_zero]
        exact (zero_comp).symm }
  have : QuasiIso u := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (Z.homologyπ j) := Z.isIso_homologyπ (j-1) j (by simp) rfl
    have : IsIso (Z.iCycles j) := Z.isIso_iCycles j (j+1) (by simp) rfl
    have hc : cyclesMap u j = Z.iCycles j ≫ s j := by
      rw [← cancel_mono (P.iCycles j), cyclesMap_i, Category.assoc]
    have hk : Z.homologyπ j ≫ homologyMap u j = Z.iCycles j := by
      rw [homologyπ_naturality, hc, Category.assoc]
      exact (congrArg (Z.iCycles j ≫ ·) (Projective.factorThru_comp (𝟙 _) (P.homologyπ j))).trans (Category.comp_id _)
    have : IsIso (Z.homologyπ j ≫ homologyMap u j) := by rw [hk]; infer_instance
    exact IsIso.of_isIso_comp_left (Z.homologyπ j) _
  exact ⟨Z, (Z.isStrictlyLE_iff m).mpr (fun j hj =>
    ShortComplex.isZero_homology_of_isZero_X₂ (P.sc j) (P.isZero_of_isStrictlyLE m j hj)),
    fun j => (hp j).1, fun j => (hp j).2, fun _ _ => rfl, ⟨asIso (DerivedCategory.Q.map u)⟩⟩

end SplitModel

section FlatModel
variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem model_of_surjective (hI : I ≤ Ring.jacobson R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : StacksDraft.Perfect.IsPerfect K) :
    let q := Ideal.Quotient.mk I
    let D := totalDerivedExtensionScalars.{u,u,0} q
    let H := fun j => (DerivedCategory.homologyFunctor _ j).obj (D.functor.obj K)
    (∀ j, Module.Finite (R ⧸ I) (H j) ∧ Module.Projective (R ⧸ I) (H j)) →
    (∀ j, Function.Surjective (pullClass q j (K := K))) →
    ∃ (Z : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ), Z.IsStrictlyLE m ∧
      (∀ j, Module.Finite R (Z.X j)) ∧ (∀ j, Projective (Z.X j)) ∧ (∀ j k, Z.d j k = 0) ∧
      Nonempty (DerivedCategory.Q.obj Z ≅ K) := by
  intro q D H hH hs
  obtain ⟨P, _, m, -, hle, hf, hp, ⟨e⟩⟩ := hK
  let F := ModuleCat.extendScalars.{u} q
  let B := (F.mapHomologicalComplex (.up ℤ)).obj P
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P m
  let w (i : ℤ) : H i ≅ B.homology i :=
    (DerivedCategory.homologyFunctor _ i).mapIso (D.functor.mapIso e ≪≫ asIso (D.comparison.app P)) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app B
  have hB (i : ℤ) : Projective (B.homology i) := by
    have := (hH i).2
    exact Projective.of_iso (w i) (ModuleCat.projective_of_categoryTheory_projective (H i))
  have : ∀ i, Projective (B.X i) := fun i =>
    (ModuleCat.extendRestrictScalarsAdj q).map_projective _ (inferInstanceAs (Projective (P.X i)))
  have : CochainComplex.IsStrictlyLE B m :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
      F.map_isZero (P.isZero_of_isStrictlyLE m i hi)
  have hs' (j : ℤ) : Function.Surjective (pullClass q j (K := DerivedCategory.Q.obj P)) := by
    intro y
    obtain ⟨x,hx⟩ := hs j (y ≫ D.functor.map e.inv)
    refine ⟨x ≫ e.hom, ?_⟩
    let η := (classUnit_exists q j).exists.choose
    have h : η ≫ D.functor.map x = y ≫ D.functor.map e.inv := hx
    change η ≫ D.functor.map (x ≫ e.hom) = y
    rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
      D.functor.map_id, Category.comp_id]
  have hproj := finite_projective_homology P fun j =>
    split_of_lift I P m hI j (hs' j) (split_differentials B m j)
  obtain ⟨Z,h1,h2,h3,h4,⟨a⟩⟩ := zero_model P m hproj
  exact ⟨Z,m,h1,h2,h3,h4,⟨a ≪≫ e.symm⟩⟩

end FlatModel

section ZeroChange

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (j : ℤ)

private def termIso (P : CochainComplex (ModuleCat.{u} R) ℤ) (hd : ∀ i k, P.d i k = 0) :
    (DerivedCategory.homologyFunctor _ j).obj (DerivedCategory.Q.obj P) ≅ P.X j :=
  (DerivedCategory.homologyFunctorFactors _ j).app P ≪≫ P.isoHomologyι j _ rfl (hd _ _) ≪≫
    (P.pOpcyclesIso _ j rfl (hd _ _)).symm

private theorem termIso_eval (P : CochainComplex (ModuleCat.{u} R) ℤ) (hd : ∀ i k, P.d i k = 0)
    (x : (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ DerivedCategory.Q.obj P) :
    let F := ModuleCat.extendScalars.{u} φ
    let B := (F.mapHomologicalComplex (.up ℤ)).obj P
    let D := totalDerivedExtensionScalars.{u,u,0} φ
    let U := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) j).inv.app (ModuleCat.of R R)
    let V := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} S) j).inv.app (ModuleCat.of S S)
    let a := (U ≫ (DerivedCategory.homologyFunctor _ j).map x) (1 : R)
    let b := (V ≫ (DerivedCategory.homologyFunctor _ j).map (pullClass φ j x)) (1 : S)
    ∀ hd' : ∀ i k, B.d i k = 0,
      (termIso j B hd').hom ((DerivedCategory.homologyFunctor _ j).map (D.comparison.app P) b) =
        (ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X j) ((termIso j P hd).hom a) := by
  obtain ⟨y, rfl⟩ := class_representative j P x
  intro F B D U V a b hd'
  let z := ((HomologicalComplex.singleObjXSelf (.up ℤ) j (ModuleCat.of R R)).inv ≫ y.f j) (1 : R)
  have hz : (termIso j P hd).hom a = z := by
    let e := P.pOpcyclesIso _ j rfl (hd _ _)
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    have h := congrArg (fun t : ModuleCat.of R R ⟶ P.opcycles j => t (1 : R)) (eval_cycles j P y)
    change e.hom (e.inv _) = _
    rw [← ModuleCat.comp_apply, e.inv_hom_id]
    exact h
  rw [hz]
  let e := B.pOpcyclesIso _ j rfl (hd' _ _)
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have h := eval_extension φ j P y
  dsimp only at h
  rw [Functor.map_comp] at h
  change e.hom (e.inv _) = _
  rw [← ModuleCat.comp_apply, e.inv_hom_id]
  exact h

end ZeroChange

section Finish

private theorem basic_nonempty {R : CommRingCat.{u}} (F : System R) (s : F.limit) :
    Nonempty (CompletedBasic F s) := by
  let B := fun n => Localization.Away (s.val n)
  let p (n : ℕ) := algebraMap (R ⧸ F.level n) (B n)
  have hu (n : ℕ) : IsUnit (((p n).comp (F.step n)) (s.val (n+1))) := by
    rw [RingHom.comp_apply, show F.step n (s.val (n+1)) = s.val n from
      TauCeti.mem_ringTowerLimit.mp s.property n]
    exact IsLocalization.Away.algebraMap_isUnit _
  let d : ∀ n, B (n+1) →+* B n := fun n => IsLocalization.Away.lift _ (hu n)
  have hd (n : ℕ) (x : R ⧸ F.level (n+1)) :
      d n (p (n+1) x) = p n (F.step n x) := IsLocalization.Away.lift_eq _ (hu n) x
  let f := RingHom.pi fun n => (p n).comp
    ((Pi.evalRingHom (fun i => R ⧸ F.level i) n).comp F.limit.subtype)
  let a := f.codRestrict (TauCeti.ringTowerLimit d) fun x =>
    TauCeti.mem_ringTowerLimit.mpr fun n =>
      (hd n (x.val (n+1))).trans (congrArg (p n) (TauCeti.mem_ringTowerLimit.mp x.property n))
  exact ⟨⟨⟨CommRingCat.of _, a⟩, d, RingEquiv.refl _, hd, fun _ _ => rfl⟩⟩

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem free_perfect (hI : I ≤ Ring.jacobson R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : StacksDraft.Perfect.IsPerfect K) :
    let q := Ideal.Quotient.mk I
    let H := fun j => (DerivedCategory.homologyFunctor _ j).obj
      ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj K)
    (∀ j, Module.Finite (R ⧸ I) (H j) ∧ Module.Projective (R ⧸ I) (H j)) →
    (∀ j, Function.Surjective (pullClass q j (K := K))) →
    ∀ j, let M := (DerivedCategory.homologyFunctor _ j).obj K
      Module.Finite R M ∧ Module.Projective R M ∧
      ∀ (T : CommRingCat.{u}) (φ : R →+* T),
        let Hφ := (DerivedCategory.homologyFunctor (ModuleCat.{u} T) j).obj
          ((totalDerivedExtensionScalars.{u,u,0} φ).functor.obj K)
        ∃ e : (ModuleCat.extendScalars φ).obj M ≅ Hφ,
          ∀ x : (DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ K,
            let unitB := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) j).inv.app (ModuleCat.of R R)
            let unitT := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} T) j).inv.app (ModuleCat.of T T)
            ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom)
              ((unitB ≫ (DerivedCategory.homologyFunctor _ j).map x) (1 : R)) =
                (unitT ≫ (DerivedCategory.homologyFunctor _ j).map (pullClass φ j x)) (1 : T) := by
  intro q H hH hs j M
  obtain ⟨Z,m,hle,hf,hp,hd,⟨e⟩⟩ := model_of_surjective I hI K hK hH hs
  let A := DerivedCategory.homologyFunctor (ModuleCat.{u} R) j
  let a : M ≅ Z.X j := A.mapIso e.symm ≪≫ termIso j Z hd
  have := hf j
  have := hp j
  refine ⟨Module.Finite.equiv a.symm.toLinearEquiv,
    Module.Projective.of_equiv a.symm.toLinearEquiv, ?_⟩
  intro T φ Hφ
  let F := ModuleCat.extendScalars.{u} φ
  let D := totalDerivedExtensionScalars.{u,u,0} φ
  let B := (F.mapHomologicalComplex (.up ℤ)).obj Z
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} T) j
  have hd' (i k) : B.d i k = 0 := (congrArg F.map (hd i k)).trans (F.map_zero _ _)
  have : IsIso (D.comparison.app Z) := D.comparison_isIso_of_projective Z m
  let b : Hφ ≅ F.obj (Z.X j) :=
    J.mapIso (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app Z)) ≪≫ termIso j B hd'
  refine ⟨F.mapIso a ≪≫ b.symm, ?_⟩
  intro x U V
  let u := (U ≫ A.map x) (1 : R)
  let v := (V ≫ J.map (pullClass φ j x)) (1 : T)
  have h := termIso_eval φ j Z hd (x ≫ e.inv) hd'
  have hx : pullClass φ j (x ≫ e.inv) = pullClass φ j x ≫ D.functor.map e.inv := by
    simp only [pullClass, D, Functor.map_comp, Category.assoc]
  have hh : b.hom v = F.map a.hom ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M u) := by
    dsimp only at h
    rw [hx, Functor.map_comp, Functor.map_comp] at h
    have hb : b.hom = J.map (D.functor.map e.inv ≫ D.comparison.app Z) ≫
        (termIso j B hd').hom := rfl
    rw [hb, J.map_comp]
    simp only [v, u, ModuleCat.comp_apply]
    simp only [ModuleCat.comp_apply] at h
    exact h
  exact (congrArg (fun z => b.inv z) hh.symm).trans
    (congrArg (fun t : Hφ ⟶ Hφ => t v) b.hom_inv_id)

end Finish

section OpenPerfect

private theorem completedBasic_perfect [Smooth g] [Smooth f] [IsProper f] (hc : G.IsICrystalline)
    (s : B₀ C a)
    (V : CompletedBasic (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) s) :
    StacksDraft.Perfect.IsPerfect
      ((totalDerivedExtensionScalars.{u,u,0} V.1.scalar).functor.obj (relativeComplex f N C a)) :=
  StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u,u,0} V.1.scalar _
    (relative_perfect f N C a hc)

end OpenPerfect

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
                    (unitT ≫ (DerivedCategory.homologyFunctor _ j).map (pullClass φ j x)) (1 : T) := by
  refine ⟨basic_nonempty (R := CommRingCat.of (C.envelope a.len N)) (C.precisionSystem a.len N) s, ?_⟩
  intro V
  have hp := completedBasic_perfect f N C a _hc s V
  have hj := completedBasic_jacobson N C a s V
  -- Keep the localization tower out of the comparison of derived functors.
  generalize V.1 = T at hp hj ⊢
  intro B K I q H
  exact free_perfect I hj K hp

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
        (∀ j, Odd j → IsZero (H j)) → ∀ j, Function.Surjective (pullClass q j (K := K)) := by
  have hp := completedBasic_perfect f N C a _hc s V
  have hj := completedBasic_jacobson N C a s V
  generalize V.1 = T at hp hj ⊢
  intro B K I q H
  exact even_perfect_surj I hj K hp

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
