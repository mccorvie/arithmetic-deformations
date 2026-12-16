module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Filtration
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Kernel
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Surjective

/-! ADII (9.3.1), Complete (I.3.5.5.2), lines 8467–8474. Apply the
filtration to the comparison, naturally over every smooth algebra. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

variable (R) in
/-- The rational scalars in the finite coefficient algebra. -/
@[expose] def rational (m : ℕ) : ℚ →+* B[m] :=
  Algebra.TensorProduct.includeRight.toRingHom

variable (R) in
theorem parameter_nilpotent (m : ℕ) : IsNilpotent ((f[m]) hA) :=
  ⟨m, (map_pow (f[m]) hA m).symm.trans (nil_pow hA m)⟩

/-- Paper: ADII (9.3.1), p. 27. The left leg when the intermediate diagram
is the de Rham diagram itself. -/
@[expose] def finiteComparison (m : ℕ) :
    relativeComplex F ⋙ extC(f[m]) ⟶ relDeRham R ⋙ extC(g[m]) :=
  comparison F (f[m]) (rational R m) (parameter_nilpotent R m)

variable (R) in
private theorem maps_eq :
    ratPrecMap R = fun m => (algebraMap ((A) ⧸ (Ideal.span {hA} ^ m)) (B[m])).comp
      (Ideal.Quotient.mk (Ideal.span {hA} ^ m)) := by
  funext m
  exact RingHom.ext fun _ => rfl

variable (E)

theorem finite_surjective (m i : ℕ) :
    Function.Surjective (((finiteComparison F m).app E).f i) :=
  degree_surjective F E (f[m]) (rational R m) (parameter_nilpotent R m) i

section
variable (m n : ℕ)
local notation "L[" i "]" => HomologicalComplex.X (K) i
local notation "T[" i "]" => HomologicalComplex.X (W) i
local notation "lo(" b "," e ")" => lower (f[m]) b (f[n]) e
local notation "co(" b "," e ")" => lower (g[m]) b (g[n])
  (congrArg (fun a => RingHom.comp a (constIncl R)) e)

theorem finite_square (b : B[m] →+* B[n]) (e : b.comp (f[m]) = f[n]) (i : ℕ)
    (x : ↥(M[f[m],L[i]])) :
    co(b,e) T[i] (((finiteComparison F m).app E).f i x) =
      ((finiteComparison F n).app E).f i (lo(b,e) L[i] x) := by
  induction x using gen_induction (f[m]) L[i] with
  | ht r x =>
    rw [map_smul, down_smul, down_smul, down_gen, map_smul]
    exact congrArg (b r • ·) (transition_comparison F E (f[m]) (rational R m) b (f[n])
      (rational R n) (parameter_nilpotent R m) (parameter_nilpotent R n) e i x)
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Reduction of the two complexes in a common square with the actual
Taylor comparison. -/
private def towerReduction (b : B[m] →+* B[n]) (e : b.comp (f[m]) = f[n]) :
    Reduction ((finiteComparison F m).app E) ((finiteComparison F n).app E) ((f[m]) (hA ^ n)) where
  left i := lo(b,e) L[i]
  right i := co(b,e) T[i]
  square := finite_square F E m n b e
  diff i j x := ConcreteCategory.congr_hom ((down (f[m]) b (f[n]) e).naturality ((K).d i j)) x
  surj i := (filtration hA (constIncl R) (ratPrecMap R) (maps_eq R) m n b e L[i] T[i]).1
  kerL i := (filtration hA (constIncl R) (ratPrecMap R) (maps_eq R) m n b e L[i] T[i]).2.1
  kerR i := (filtration hA (constIncl R) (ratPrecMap R) (maps_eq R) m n b e L[i] T[i]).2.2

end

private theorem zero_exact : KernelExact ((finiteComparison F 0).app E) := by
  have he : (1 : B[0]) = 0 := by
    have h0 : (f[0]) (hA ^ 0) = 0 := nil_pow hA 0
    exact (map_one (f[0])).symm.trans ((congrArg (f[0]) (pow_zero hA).symm).trans h0)
  intro i x _ _
  have hx : x = 0 := by
    exact (one_smul (B[0]) x).symm.trans
      ((congrArg (· • x) he).trans (zero_smul _ _))
  exact ⟨0, map_zero _, (map_zero _).trans hx.symm⟩

private theorem induction_step (n m : ℕ) (h1 : KernelExactAt ((finiteComparison F 1).app E) n)
    (hm : KernelExactAt ((finiteComparison F m).app E) n) :
    KernelExactAt ((finiteComparison F (m+1)).app E) n := by
  let b : B[m+1] →+* B[1] := (Algebra.TensorProduct.map
    ((Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_pos m))).toIntAlgHom)
    (AlgHom.id ℤ ℚ)).toRingHom
  have e : b.comp (f[m+1]) = f[1] := RingHom.ext fun _ => rfl
  refine kernel_step_at (finite_surjective F E (m+1))
    (towerReduction F E (m+1) m (ratPrecRed R m) (ratPrecRed_comp_ratPrecMap R m))
    (towerReduction F E (m+1) 1 b e) ?_ ?_ n hm h1
  · intro i
    exact (annihilators hA (constIncl R) (ratPrecMap R) (maps_eq R) m b e ((K).X i) ((W).X i)
      (parameter_regular R) (relativeComplex_regular F E i) (forms_flat E i)).1
  · intro i
    exact (annihilators hA (constIncl R) (ratPrecMap R) (maps_eq R) m b e ((K).X i) ((W).X i)
      (parameter_regular R) (relativeComplex_regular F E i) (forms_flat E i)).2

/-- Paper: Complete I.3.5.5.1, p. 108. Induction on the h-grading.
Exactness in the kernel at precision one suffices at every precision. -/
theorem finite_kernel_at (n : ℕ) (h1 : KernelExactAt ((finiteComparison F 1).app E) n)
    (m : ℕ) : KernelExactAt ((finiteComparison F m).app E) n := by
  induction m with
  | zero => exact zero_exact F E n
  | succ m ih => exact induction_step F E n m h1 ih

theorem finite_kernel (h1 : KernelExact ((finiteComparison F 1).app E)) (m : ℕ) :
    KernelExact ((finiteComparison F m).app E) :=
  fun n => finite_kernel_at F E n (h1 n) m

theorem finite_quasi (h1 : QuasiIso ((finiteComparison F 1).app E)) (m : ℕ) :
    QuasiIso ((finiteComparison F m).app E) :=
  (quasi_iff_kernel _ (finite_surjective F E m)).mpr
    (finite_kernel F E ((quasi_iff_kernel _ (finite_surjective F E 1)).mp h1) m)

end Masullo.ADII.Scholze.RelativeTotal.Precision
