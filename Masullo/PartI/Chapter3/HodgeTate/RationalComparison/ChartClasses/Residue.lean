module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartClasses.Cochains
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2926–2947, 2996–3005).
Complete, Theorem I.3.1.3.1, pp. 76–77 (1:eq:normal-algebra, lines 5626–5645,
5696–5703).

Relate the quotient description of the reduced chart to the scalar extension
of the downstairs complex used in power descent. The comparison is on
cochains and sends the class of a lift to the corresponding pure tensor.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open CategoryTheory AlgebraicTopology
open _root_.Masullo.ADII.Affine
open scoped Simplicial TensorProduct ChangeOfRings

attribute [local instance] rootPrime
attribute [local instance high] Ring.toIntAlgebra

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]

local notation "S" => _root_.Polynomial ℤ
local notation "F" => FractionRing S
local notation "V" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "t" => (algebraMap S V (cycl m))
local notation "s" => (algebraMap S F (cycl m))
local notation "L" => (CyclotomicField m ℚ)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "D" => (chart V A W s)
local notation "J[" n "]" => (Ideal.span {algebraMap V (PolynomialNerve.ring D n) t})
local notation "R[" n "]" => (PolynomialNerve.ring D n ⧸ J[n])
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])

local notation "C" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat K))
  (reducedDiagram A W m))
local notation "H[" n "]" => (HomologicalComplex.homology C (n) : ModuleCat K)

local notation "P" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat V))
  (PolynomialNerve.modules D))
local notation "G" => (ModuleCat.restrictScalars (algebraMap L K))
local notation "U" => (Functor.obj (Functor.mapHomologicalComplex G (ComplexShape.up ℕ)) C)
local notation "E" => (ModuleCat.extendScalars (residue m))
local notation "Y" => (Functor.obj (Functor.mapHomologicalComplex E (ComplexShape.up ℕ)) P)


section Terms

private theorem tensorTerm {R k B Q : Type} [CommRing R] [CommRing k] [CommRing B] [CommRing Q]
    [Algebra R B] (f : R →+* k) (g : k →+* Q) (hf : Function.Surjective f)
    (c : R) (hc : RingHom.ker f = Ideal.span {c})
    (b : Q →+* (B ⧸ Ideal.span {algebraMap R B c}))
    (hb : ∀ v, b (g (f v)) = Ideal.Quotient.mk _ (algebraMap R B v)) :
    letI := b.toAlgebra
    ∃ e : (ModuleCat.restrictScalars g).obj
        (ModuleCat.of Q (B ⧸ Ideal.span {algebraMap R B c})) ≅
          (ModuleCat.extendScalars f).obj (ModuleCat.of R B),
      ∀ x : B, e.hom (Ideal.Quotient.mk _ x) = (1 : k) ⊗ₜ[R,f] x := by
  let := f.toAlgebra
  let := b.toAlgebra
  let := (b.comp g).toAlgebra
  let I := RingHom.ker f
  let J := Ideal.span {algebraMap R B c}
  have hJ : J = I.map (algebraMap R B) := by
    rw [show I = Ideal.span {c} from hc, Ideal.map_span, Set.image_singleton]
  let h : (R ⧸ I) ≃ₐ[R] k :=
    AlgEquiv.ofCommutes (RingHom.quotientKerEquivOfSurjective hf) (fun _ => rfl)
  let e := ((Ideal.quotEquivOfEq hJ).trans
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv).trans
        (Algebra.TensorProduct.congr h (AlgEquiv.refl : B ≃ₐ[R] B)).toRingEquiv
  have he (x : B) : e (Ideal.Quotient.mk J x) = (1 : k) ⊗ₜ[R] x := by
    change Algebra.TensorProduct.congr h (AlgEquiv.refl : B ≃ₐ[R] B)
      ((1 : R ⧸ I) ⊗ₜ[R] x) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hg (v : k) : e (algebraMap k (B ⧸ J) v) = algebraMap k (k ⊗[R] B) v := by
    obtain ⟨r, rfl⟩ := hf v
    change e (b (g (f r))) = _
    rw [hb, he]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := k) (B := B) r).symm
  exact ⟨(AlgEquiv.ofCommutes e hg).toLinearEquiv.toModuleIso, he⟩

private theorem residueTerm (n : ℕ) :
    ∃ e : (U).X n ≅ (Y).X n, ∀ x : (D).ring n, e.hom (red[n] x) =
      (1 : L) ⊗ₜ[V,residue m] x :=
  tensorTerm (residue m) (algebraMap L K) (residue_surjective m) t (residue_ker m)
    (stageBase A W m n) (fun v => (stageBase_scalar A W m n _).trans
      (fibreScalar_residue A W m n v))

end Terms

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Compare the
alternating cochains on the quotient with those on the downstairs nerve
extended along the cyclotomic residue homomorphism. -/
def chartResidueIso : U ≅ Y :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (residueTerm A W m n).choose) (by
    rintro n _ (rfl : n+1 = _)
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := J[n]) z
    let e (r : ℕ) := (residueTerm A W m r).choose
    have he (r : ℕ) (a : (D).ring r) : (e r).hom (red[r] a) = (1 : L) ⊗ₜ[V,residue m] a :=
      (residueTerm A W m r).choose_spec a
    change (Y).d n (n+1) ((e n).hom (red[n] x)) = (e (n+1)).hom ((C).d n (n+1) (red[n] x))
    rw [he, reducedDiagram_d_mk]
    exact (ModuleCat.ExtendScalars.map_tmul (residue m) ((P).d n (n+1)) 1 x).trans
      (he (n+1) ((P).d n (n+1) x)).symm)

/-- The cochain comparison is the quotient-to-tensor map on every representative. -/
theorem chartResidueIso_mk {n : ℕ} (x : (D).ring n) :
    (chartResidueIso A W m).hom.f n (red[n] x) = (1 : L) ⊗ₜ[V,residue m] x :=
  (residueTerm A W m n).choose_spec x

section Homology

open HomologicalComplex

private theorem compare {k B : Type} [CommRing k] [CommRing B] (g : k →+* B)
    (X : CochainComplex (ModuleCat.{0} B) ℕ) (Z : CochainComplex (ModuleCat.{0} k) ℕ)
    (e : ((ModuleCat.restrictScalars g).mapHomologicalComplex (.up ℕ)).obj X ≅ Z) (n : ℕ) :
    ∃ q : (ModuleCat.restrictScalars g).obj (X.homology n) ≃ₗ[k] Z.homology n,
      ∀ (a : X.homology n) (z : X.X n), X.homologyι n a = X.pOpcycles n z →
        Z.homologyι n (q a) = Z.pOpcycles n (e.hom.f n z) := by
  let R := ModuleCat.restrictScalars g
  let M := (R.mapHomologicalComplex (.up ℕ)).obj X
  let h := (ShortComplex.RightHomologyData.canonical (X.sc n)).map R
  let p : R.obj (X.homology n) ≅ M.homology n := h.homologyIso.symm
  refine ⟨(p ≪≫ homologyMapIso e n).toLinearEquiv, ?_⟩
  intro a z ha
  have hp : p.hom ≫ M.homologyι n = R.map (X.homologyι n) ≫ h.opcyclesIso.inv :=
    ShortComplex.RightHomologyData.homologyIso_inv_comp_homologyι _ h
  have hx : M.homologyι n (p.hom a) = M.pOpcycles n z := by
    refine (ConcreteCategory.congr_hom hp a).trans (Eq.trans ?_
      (ConcreteCategory.congr_hom h.p_comp_opcyclesIso_inv z))
    exact congrArg h.opcyclesIso.inv ha
  change Z.homologyι n (homologyMap e.hom n (p.hom a)) = _
  refine (ConcreteCategory.congr_hom (homologyι_naturality e.hom n) (p.hom a)).trans ?_
  exact (congrArg (opcyclesMap e.hom n) hx).trans
    (ConcreteCategory.congr_hom (p_opcyclesMap e.hom n) z)

end Homology

/-- Cyclotomic cohomology of the quotient and the termwise base change
of the downstairs complex agree. -/
def chartResidueEquiv (n : ℕ) : (G).obj H[n] ≃ₗ[L] (Y).homology n :=
  (compare (algebraMap L K) C Y (chartResidueIso A W m) n).choose

/-- If the reduction of a cochain is closed, its class corresponds to the
class of the pure tensor with that cochain. -/
theorem chartResidueEquiv_mk {n : ℕ} (x : (D).ring n)
    (hx : reducedCoboundary A W m n (red[n] x) = 0) :
    ∃ hz : (Y).d n (n+1) ((1 : L) ⊗ₜ[V,residue m] x) = 0,
      chartResidueEquiv A W m n (reducedClass A W m _ hx) = Coface.cls Y n _ hz := by
  let e := chartResidueIso A W m
  have hz : (Y).d n (n+1) ((1 : L) ⊗ₜ[V,residue m] x) = 0 := by
    refine (congrArg ((Y).d n (n+1)) (chartResidueIso_mk A W m x).symm).trans ?_
    refine (ConcreteCategory.congr_hom (e.hom.comm n (n+1)) (red[n] x)).trans ?_
    exact (congrArg (e.hom.f (n+1)) ((reducedDiagram_d A W m _).trans hx)).trans (map_zero _)
  refine ⟨hz, ?_⟩
  apply (ModuleCat.mono_iff_injective ((Y).homologyι n)).mp inferInstance
  refine ((compare (algebraMap L K) C Y e n).choose_spec _ _ (ι_reducedClass A W m _ hx)).trans ?_
  exact (congrArg ((Y).pOpcycles n) (chartResidueIso_mk A W m x)).trans (Coface.ι_cls Y _ hz).symm

end Masullo.ADII.Hab.PowerDescent.NormalCone
