module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Affine
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Forms

/-!
ADIV §5.3, pp. 30–31. A comparison on all divided powers can be tested on
products of vertex polynomials before reducing the target.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (C : DiagonalChart f)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "D" n:arg => DividedPowerEnvelope.object (C.pdEnvelope n)
/-- Polynomial inclusion with coefficients displayed as the original base. -/
@[expose] public def polyIn (n : ℕ) : MvPolynomial (Fin (n+1) × C.V) A₀ →+* D n :=
  (C.pdEnvelope n).algebraMap.toRingHom
local notation:max "j" n:arg => polyIn C n

open MvPolynomial

local notation "Pol" => MvPolynomial C.V A₀

/-- Evaluation of one vertex in the affine ring. -/
@[expose] public def evaluate : Pol →+* sections C :=
  eval₂Hom (openScalars f C.U) Subtype.val

private theorem evaluate_C (x : A₀) : evaluate C (MvPolynomial.C x) = algebraMap A₀ (sections C) x :=
  eval₂Hom_C (openScalars f C.U) (Subtype.val : C.V → Γ(X, C.U)) x

private theorem evaluate_X (x : C.V) : evaluate C (MvPolynomial.X x) = x.val :=
  eval₂Hom_X' (openScalars f C.U) (Subtype.val : C.V → Γ(X, C.U)) x

/-- A product of polynomials at the vertices in the *original* PD diagonal. -/
@[expose] public def word {n : ℕ} (a : Fin (n+1) → Pol) : D n :=
  ∏ i, j n (mvPolynomialCoprojection A₀ i (a i))

section Test

variable {n : ℕ}

private theorem mul_word (i : Fin (n+1)) (z : Pol) (a : Fin (n+1) → Pol) :
    j n (mvPolynomialCoprojection A₀ i z) * word C a =
      word C (Function.update a i (z * a i)) := by
  change j n (mvPolynomialCoprojection A₀ i z) *
      (∏ k, j n (mvPolynomialCoprojection A₀ k (a k))) = ∏ k,
        j n (mvPolynomialCoprojection A₀ k (Function.update a i (z * a i) k))
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _),
    map_mul, mul_assoc]

/-- Additive maps to a torsion-free module agree on the entire envelope
if they agree on every ordered product. -/
public theorem word_ext {Z : Type u} [AddCommGroup Z] (hZ : ∀ k : ℕ, k ≠ 0 →
    Function.Injective (fun z : Z => k • z)) {g h : D n →+ Z}
    (hw : ∀ a : Fin (n+1) → Pol, g (word C a) = h (word C a)) (x : D n) : g x = h x := by
  obtain ⟨k,hk,z,hz⟩ := crystallineEnvelope_multiple (C.pdEnvelope n) x
  apply hZ k hk
  refine (map_nsmul g k x).symm.trans (Eq.trans ?_ (map_nsmul h k x))
  refine (congrArg g hz.symm).trans (Eq.trans ?_ (congrArg h hz))
  have aux (b : MvPolynomial (Fin (n+1) × C.V) A₀) (a : Fin (n+1) → Pol) :
      g (j n b * word C a) = h (j n b * word C a) := by
    induction b using MvPolynomial.induction_on generalizing a with
    | C r =>
      have ht := mul_word C 0 (MvPolynomial.C r) a
      rw [mvPolynomialCoprojection, rename_C] at ht
      exact (congrArg g ht).trans ((hw _).trans (congrArg h ht.symm))
    | add b c hb hc =>
      erw [map_add (j n), add_mul, map_add g, map_add h, hb, hc]
    | mul_X b i ih =>
      obtain ⟨i,y⟩ := i
      have ht := mul_word C i (MvPolynomial.X y) a
      rw [mvPolynomialCoprojection, rename_X] at ht
      erw [map_mul (j n), mul_assoc, ht]
      exact ih _
  have hone : word C (fun _ : Fin (n+1) => 1) = 1 := by
    simp only [word, map_one, Finset.prod_const_one]
  have ha := aux z (fun _ => 1)
  rw [hone, mul_one] at ha
  exact ha

end Test

section Refine

variable {C} {C' : DiagonalChart f}

/-- Restrict the sections of one chart to the underlying open of a refinement. -/
@[expose] public def restriction (g : C ⟶ C') : sections C →ₐ[A₀] sections C' where
  toRingHom := (X.presheaf.map (homOfLE (show C.Refines C' from leOfHom g).subset).op).hom
  commutes' x := by
    change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE (show C.Refines C' from leOfHom g).subset).op) x = _
    rw [← X.presheaf.map_comp]
    rfl

private def relabel (g : C ⟶ C') (t : C.V) : C'.V :=
  ⟨X.presheaf.map (homOfLE (show C.Refines C' from leOfHom g).subset).op t.val, (show C.Refines C' from leOfHom g).members _ t.property⟩

/-- A refinement restricts the functions at the vertices. Both the PD
substitution and the change of ordinary coefficients use this same family. -/
public theorem restrict_word (g : C ⟶ C') {n : ℕ} (a : Fin (n+1) → Pol) :
    ∃ b : Fin (n+1) → MvPolynomial C'.V A₀,
      ordinaryPDMap (leOfHom g) (𝟙 ⦋n⦌) (word C a) = word C' b ∧
      ∀ i, evaluate C' (b i) = restriction g (evaluate C (a i)) := by
  refine ⟨fun i => rename (relabel g) (a i), ?_, fun i => ?_⟩
  · unfold word
    erw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := RingHom.congr_fun (DiagonalChart.pdMap_exists (leOfHom g)
      (𝟙 ⦋n⦌)).exists.choose_spec.2 (mvPolynomialCoprojection A₀ i (a i))
    refine h.trans ?_
    refine (congrArg (C'.pdEnvelope n).algebraMap.toRingHom
      (rename_rename (fun t => (i,t)) (fun t => (t.1,relabel g t.2)) (a i))).trans ?_
    exact congrArg (C'.pdEnvelope n).algebraMap.toRingHom
      (rename_rename (relabel g) (fun t => (i,t)) (a i)).symm
  · have h : (evaluate C').comp (rename (relabel g)).toRingHom =
        (restriction g).toRingHom.comp (evaluate C) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_C, evaluate_C]
        exact ((restriction g).commutes x).symm
      · intro t
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_X, evaluate_X]
        rfl
    exact RingHom.congr_fun h (a i)

end Refine

variable [Smooth f]
local notation "V" => chart N C
local notation "W" => fibre p N C
local notation "s₀" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "hf" => CrystallineFibre.presentation_surjective N W V
local notation "ΔC" => chartDiagram p N C
local notation:max "T" n:arg => pAdicCompletedTensorPowerEnvelope s₀ ε hf n
local notation:max "J" n:arg => tensorPowerEnvelopeMap s₀ ε hf n

local notation "L" => TensorProduct A₀ S (sections C)
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "x₀" => fun t : C.V => ((1 : S) ⊗ₜ[A₀] (t.val : sections C) : L)
local notation "ev" => aeval («R» := S) (x₀)

private theorem toEnvelope_vertex {n : ℕ} (i : Fin (n+1)) (a : Pol) :
    toEnvelope p N C n (j n (mvPolynomialCoprojection A₀ i a)) =
      J n (mvPolynomialCoprojection S i (MvPolynomial.map ρ a)) := by
  let u : Pol →+* (ΔC).obj ⦋n⦌ := (toEnvelope p N C n).comp
    ((j n).comp (mvPolynomialCoprojection A₀ i).toRingHom)
  let v : Pol →+* (ΔC).obj ⦋n⦌ :=
    (J n).comp ((mvPolynomialCoprojection S i).toRingHom.comp (MvPolynomial.map ρ))
  suffices u = v from RingHom.congr_fun this a
  apply MvPolynomial.ringHom_ext
  · intro r
    change toEnvelope p N C n (j n (rename (fun y => (i,y)) (MvPolynomial.C r))) =
      J n (rename (fun y => (i,y)) (MvPolynomial.map ρ (MvPolynomial.C r)))
    erw [rename_C, map_C, rename_C]
    refine (congrArg (toEnvelope p N C n) (RingHom.congr_fun
      (C.pdEnvelope n).algebraMap_comp r)).trans ((toEnvelope_scalar p N C n r).trans ?_)
    exact (congrArg (algebraMap (tensorPowerEnvelope s₀ ε n).object (T n))
      (RingHom.congr_fun (tensorPowerEnvelope s₀ ε n).algebraMap_comp (ρ r))).symm
  · intro t
    change toEnvelope p N C n (j n (rename (fun y => (i,y)) (MvPolynomial.X t))) =
      J n (rename (fun y => (i,y)) (MvPolynomial.map ρ (MvPolynomial.X t)))
    erw [rename_X, map_X, rename_X]
    exact toEnvelope_variable p N C n (i,t)

private theorem eval_base (a : Pol) :
    letI := (ρ).toAlgebra
    ev (MvPolynomial.map ρ a) = (1 : S) ⊗ₜ[A₀] evaluate C a := by
  let := (ρ).toAlgebra
  let r : sections C →ₐ[A₀] L := Algebra.TensorProduct.includeRight
  have h : (ev).toRingHom.comp (MvPolynomial.map ρ) = r.toRingHom.comp (evaluate C) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_C, aeval_C, evaluate_C]
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S) («B» := sections C) t
    · intro t
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_X, aeval_X, evaluate_X]
      rfl
  exact RingHom.congr_fun h a

/-- Evaluation on ordinary words. The zeroth slot contributes the
coefficient and the other slots contribute the ordered differentials. -/
public theorem completedValue_word {n : ℕ} (a : Fin (n+1) → Pol) :
    letI := (ρ).toAlgebra
    completedValue p N C n (word C a) = AdicCompletion.of (pI S) ((ΩL).X n)
      (wedge S (fun i => (1 : S) ⊗ₜ[A₀] evaluate C (a i))) := by
  let := (ρ).toAlgebra
  let b : Fin (n+1) → MvPolynomial C.V S := fun i => MvPolynomial.map ρ (a i)
  let E := (tensorPowerEnvelope s₀ ε n).object
  have hw : toEnvelope p N C n (word C a) =
      algebraMap E (T n) (crystallineWord s₀ ε b) := by
    unfold word crystallineWord
    erw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => toEnvelope_vertex p N C i (a i)
  refine (congrArg ((crystallineForms N W V).f n) hw).trans ?_
  refine (crystallineForms_word N W V n b).trans ?_
  exact congrArg (fun z : Fin (n+1) → L => AdicCompletion.of (pI S) ((ΩL).X n)
    (wedge S z)) (funext fun i => eval_base p C (a i))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
