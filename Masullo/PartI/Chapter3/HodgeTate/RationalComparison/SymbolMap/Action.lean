module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap.Labels

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

First-vertex multiplication acts on the Bockstein quotient. Every coface
moves a lift by a multiple of `t`, so a double commutator with the alternating
differential is divisible by `t²`. After division the commutator is linear in
the cohomology argument over the algebra of coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct Simplicial ChangeOfRings

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "C[" ν "," A "," n "]" =>
  (Functor.obj (Masullo.ADII.Hab.common (enlargedData ν) A) ⦋n⦌ : CommAlgCat Habiro)
local notation "tₘ[" m "]" => (algebraMap S Habiro (cycl m))
local notation "kₘ[" m "]" => (CyclotomicField m ℚ)

local notation "W[" ν "," A "," hm "]" =>
  (bockstein (algebraMap S Habiro (cycl _)) E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl _)))
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "H[" ν "," A "," m "," hm "]" => (Functor.obj G[m] W[ν,A,hm] :
  CochainComplex (ModuleCat kₘ[m]) ℤ)

section Quotient

variable {R : Type} [CommRing R] (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
local notation "Z[" n "]" => (decalageCycles t K (n : ℕ))
local notation "Q[" n "]" => (Z[n] ⧸ bocksteinRel t K (n : ℕ))
local notation "d[" n "]" => (ModuleCat.Hom.hom (K.d (n : ℕ) (↑((n : ℕ)+1) : ℤ)))

private theorem eq_mk (n : ℕ) (x y : Z[n]) (h : ∃ w, t • w = x.val - y.val) :
    Submodule.Quotient.mk (p := bocksteinRel t K n) x = Submodule.Quotient.mk y :=
  (Submodule.Quotient.eq _).mpr (Submodule.mem_comap.mpr (Submodule.mem_sup_left h))

private def Compatible (L : ∀ n : ℕ, Module.End R (K.X n)) : Prop :=
  ∀ (n : ℕ) (x : K.X n), ∃ w, t • w = d[n] (L n x) - L (n+1) (d[n] x)

private def onCycles (L : ∀ n : ℕ, Module.End R (K.X n))
    (hL : Compatible t K L) (n : ℕ) : Module.End R Z[n] :=
  (L n).restrict fun x hx => by
    obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t K n x).mp hx
    obtain ⟨w, hw⟩ := hL n x
    refine (mem_decalageCycles_iff t K n _).mpr ⟨w + L (n+1) y, ?_⟩
    change t • (w + L (n+1) y) = d[n] (L n x)
    rw [smul_add, hw, ← map_smul, hy]
    exact sub_add_cancel _ _

private theorem onRel (L : ∀ n : ℕ, Module.End R (K.X n))
    (hn : Subsingleton (K.X (-1))) (hL : Compatible t K L) (n : ℕ) :
    bocksteinRel t K n ≤ (bocksteinRel t K n).comap (onCycles t K L hL n) := by
  let B := LinearMap.range (LinearMap.lsmul R (K.X n) t) ⊔
    ⨆ j : ℤ, LinearMap.range (K.d j n).hom
  suffices h : B ≤ B.comap (L n) from fun _ hx => h hx
  refine sup_le ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_left ⟨L n z, (map_smul (L n) t z).symm⟩
  rintro _ ⟨z, rfl⟩
  by_cases hj : j + 1 = (n : ℤ)
  · cases n with
    | zero =>
      have : j = -1 := by omega
      subst j
      rw [Subsingleton.elim z 0, map_zero]
      exact Submodule.zero_mem _
    | succ n =>
      have : j = n := by omega
      subst j
      obtain ⟨w, hw⟩ := hL n z
      change L (n+1) (d[n] z) ∈ B
      rw [← sub_sub_cancel (d[n] (L n z)) (L (n+1) (d[n] z)), ← hw]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (n : ℤ) ⟨L n z, rfl⟩)) (Submodule.mem_sup_left ⟨w, rfl⟩)
  · rw [K.shape j n hj]
    exact Submodule.zero_mem _

private def onQ (L : ∀ n : ℕ, Module.End R (K.X n))
    (hn : Subsingleton (K.X (-1))) (hL : Compatible t K L) (n : ℕ) :
    Module.End R Q[n] :=
  (bocksteinRel t K n).mapQ _ (onCycles t K L hL n) (onRel t K L hn hL n)

variable {B : Type} [CommRing B]

private def onQRing (T : B → ∀ n : ℕ, Module.End R (K.X n))
    (hn : Subsingleton (K.X (-1))) (hL : ∀ a, Compatible t K (T a))
    (n : ℕ)
    (h1 : ∀ x, ∃ w, t • w = T 1 n x - x)
    (ha : ∀ a b x, ∃ w, t • w = T (a + b) n x - (T a n x + T b n x))
    (hm : ∀ a b x, ∃ w, t • w = T (a * b) n x - T a n (T b n x)) :
    B →+* Module.End R Q[n] where
  toFun a := onQ t K (T a) hn (hL a) n
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact eq_mk t K n (onCycles t K (T 1) (hL 1) n x) x (h1 x.val)
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact eq_mk t K n (onCycles t K _ (hL (a*b)) n x)
      (onCycles t K _ (hL a) n (onCycles t K _ (hL b) n x)) (hm a b x.val)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact eq_mk t K n (onCycles t K _ (hL (a+b)) n x)
      (onCycles t K _ (hL a) n x + onCycles t K _ (hL b) n x) (ha a b x.val)
  map_zero' := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨w, hw⟩ := ha 0 0 x.val
    rw [zero_add, sub_add_cancel_left] at hw
    exact eq_mk t K n (onCycles t K _ (hL 0) n x) 0
      ⟨-w, by rw [smul_neg, hw, neg_neg]; exact (sub_zero _).symm⟩

private theorem onQ_first (T : B → ∀ n : ℕ, Module.End R (K.X n))
    (hn : Subsingleton (K.X (-1))) (hL : ∀ a, Compatible t K (T a))
    (reg : ∀ i, IsSMulRegular (K.X i) t) (n : ℕ) (a b : B)
    (h2 : ∀ x : K.X n, ∃ w, t • t • w =
      (d[n] (T a n (T b n x)) - T a (n+1) (d[n] (T b n x))) -
        T b (n+1) (d[n] (T a n x) - T a (n+1) (d[n] x))) (x : Q[n]) :
    let F := fun c => onQ t K (T c) hn (hL c)
    let D : Q[n] →ₗ[R] Q[n+1] := bocksteinD t K reg n
    D (F a n (F b n x)) - F a (n+1) (D (F b n x)) =
      F b (n+1) (D (F a n x) - F a (n+1) (D x)) := by
  intro F D
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let G := fun c => onCycles t K (T c) (hL c)
  let δ : Z[n] →ₗ[R] Z[n+1] := decalageD t K reg n
  have aux (y : Z[n]) :
      t • (δ (G a n y) - G a (n+1) (δ y)).val =
        d[n] (T a n y.val) - T a (n+1) (d[n] y.val) := by
    have hδ (z : Z[n]) : t • (δ z).val = d[n] z.val := smul_decalageDiv t K reg n z
    change t • ((δ (G a n y)).val - T a (n+1) (δ y).val) = _
    rw [smul_sub, ← map_smul, hδ, hδ]
    rfl
  refine eq_mk t K (n+1) (δ (G a n (G b n z)) - G a (n+1) (δ (G b n z)))
    (G b (n+1) (δ (G a n z) - G a (n+1) (δ z))) ?_
  obtain ⟨w, hw⟩ := h2 z.val
  refine ⟨w, reg (↑(n+1 : ℕ)) ?_⟩
  change t • t • w = t • (_ - T b (n+1) (δ (G a n z) - G a (n+1) (δ z)).val)
  rw [smul_sub, aux, ← map_smul, aux]
  exact hw

end Quotient

section Cochains

open AlgebraicTopology SimplexCategory

variable (ν : Enlargement) (A : SmoothZ)

/-- Read a term of the common nerve as an integer-indexed cochain. -/
@[expose] def symbolCochainEquiv (n : ℕ) : C[ν,A,n] ≃ₗ[Habiro] E[ν,A].X n :=
  ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).symm.toLinearEquiv

private def mult (m : ℕ) (a : A.obj) (n : ℕ) : Module.End Habiro (E[ν,A].X n) :=
  (symbolCochainEquiv ν A n).conj (LinearMap.mul Habiro C[ν,A,n] (symbolLift ν A m n 0 a))

private theorem mult_send (m : ℕ) (a : A.obj) (n : ℕ) (x : C[ν,A,n]) :
    mult ν A m a n (symbolCochainEquiv ν A n x) =
      symbolCochainEquiv ν A n (symbolLift ν A m n 0 a * x) := by
  simp only [mult, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rfl

private theorem extend_d (K : CochainComplex (ModuleCat.{0} Habiro) ℕ)
    (n : ℕ) (x : K.X n) :
    ((K.extend ComplexShape.embeddingUpNat).d n ((n+1 : ℕ) : ℤ)).hom
        ((K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv x) =
      (K.extendXIso ComplexShape.embeddingUpNat (i := n+1) (i' := (↑(n+1 : ℕ) : ℤ)) rfl).inv
        ((K.d n (n+1)).hom x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.extend_d_eq _
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
      (ComplexShape.embeddingUpNat_f (n+1)), Iso.inv_hom_id_assoc]
  rfl

/-- Under the term identification the differential is the alternating sum of cofaces. -/
theorem symbolCochainEquiv_d (n : ℕ) (x : C[ν,A,n]) :
    (E[ν,A].d n (↑(n+1 : ℕ) : ℤ)).hom (symbolCochainEquiv ν A n x) =
      symbolCochainEquiv ν A (n+1) (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val •
        ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ k)).hom x) := by
  let K := totalComplex (enlargedData ν) A
  let X := cosimplicialModule (enlargedData ν) A
  have hd : K.d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  have hh : (E[ν,A].d n (↑(n+1 : ℕ) : ℤ)).hom (symbolCochainEquiv ν A n x) =
      symbolCochainEquiv ν A (n+1) ((K.d n (n+1)).hom x) := extend_d K n x
  refine hh.trans (congrArg (symbolCochainEquiv ν A (n+1)) ?_)
  rw [hd]
  have alt (y : X.obj ⦋n⦌) : (AlternatingCofaceMapComplex.objD X n).hom y =
      ∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (X.δ k).hom y := by
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
  exact alt x

private theorem commutator_sum {D : Type} [CommRing D] (n : ℕ) (x : Fin (n+2) → D)
    (Y : Fin (n+2) → D) :
    (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (Y (k.succAbove 0) * x k)) -
      Y 0 * (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • x k) = (Y 1 - Y 0) * x 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun k : Fin (n+2) => (-1 : ℤ) ^ k.val • x k),
    mul_add, Finset.mul_sum]
  simp only [Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.val_zero, pow_zero, one_smul,
    mul_smul_comm, add_sub_add_right_eq_sub, sub_mul]
  rfl

private theorem commutator {m : ℕ} (a : A.obj) (n : ℕ) (x : C[ν,A,n]) :
    let D := (E[ν,A].d n (↑(n+1 : ℕ) : ℤ)).hom
    let Y := symbolLift ν A m (n+1)
    let F := ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ (0 : Fin (n+2)))).hom
    D (mult ν A m a n (symbolCochainEquiv ν A n x)) -
        mult ν A m a (n+1) (D (symbolCochainEquiv ν A n x)) =
      symbolCochainEquiv ν A (n+1) ((Y 1 a - Y 0 a) * F x) := by
  intro D Y F
  dsimp only [D]
  rw [mult_send, symbolCochainEquiv_d, symbolCochainEquiv_d, mult_send, ← map_sub]
  simp only [map_mul, symbolLift_face]
  exact congrArg (symbolCochainEquiv ν A (n+1)) (commutator_sum n
    (fun k => ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ k)).hom x)
    (fun b => Y b a))

private theorem mult_compatible {m : ℕ} (hm : 1 < m) (a : A.obj) :
    Compatible tₘ[m] E[ν,A] (mult ν A m a) := by
  intro n z
  obtain ⟨x, rfl⟩ := (symbolCochainEquiv ν A n).surjective z
  obtain ⟨u, hu⟩ := symbolLift_sub ν A hm (n+1) 1 0 a
  rw [commutator, ← hu, smul_mul_assoc, map_smul]
  exact ⟨_, rfl⟩

private theorem double_commutator {m : ℕ} (hm : 1 < m) (a b : A.obj) (n : ℕ)
    (z : E[ν,A].X n) :
    let D := (E[ν,A].d n (↑(n+1 : ℕ) : ℤ)).hom
    let T := mult ν A m
    ∃ w, tₘ[m] • tₘ[m] • w =
      (D (T a n (T b n z)) - T a (n+1) (D (T b n z))) -
        T b (n+1) (D (T a n z) - T a (n+1) (D z)) := by
  intro D T
  obtain ⟨x, rfl⟩ := (symbolCochainEquiv ν A n).surjective z
  obtain ⟨u, hu⟩ := symbolLift_sub ν A hm (n+1) 1 0 a
  obtain ⟨v, hv⟩ := symbolLift_sub ν A hm (n+1) 1 0 b
  dsimp only [T, D]
  rw [mult_send, commutator, commutator, mult_send, ← map_sub, map_mul, symbolLift_face]
  let y := ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ (0 : Fin (n+2)))).hom x
  refine ⟨symbolCochainEquiv ν A (n+1) (u * (v * y)), ?_⟩
  rw [← map_smul, ← map_smul, ← mul_smul_comm, ← smul_mul_assoc tₘ[m] u, hu,
    ← smul_mul_assoc tₘ[m] v, hv]
  apply congrArg (symbolCochainEquiv ν A (n+1))
  rw [sub_mul (symbolLift ν A m (n+1) 1 b), mul_sub, mul_left_comm _ (symbolLift ν A m (n+1) 0 b)]
  rfl

private theorem neg_subsingleton : Subsingleton (E[ν,A].X (-1)) :=
  ModuleCat.subsingleton_of_isZero ((totalComplex (enlargedData ν) A).isZero_extend_X
    ComplexShape.embeddingUpNat (-1) (fun n hn => by
      rw [ComplexShape.embeddingUpNat_f] at hn
      omega))

variable {m : ℕ}

private def actionZ (hm : 1 < m) (n : ℕ) : A.obj →+* Module.End Habiro (W[ν,A,hm].X n) :=
  onQRing tₘ[m] E[ν,A] (mult ν A m) (neg_subsingleton ν A) (mult_compatible ν A hm) n
    (by
      intro z
      obtain ⟨x, rfl⟩ := (symbolCochainEquiv ν A n).surjective z
      obtain ⟨w, hw⟩ := (symbolLift_relations ν A hm n 1 1).1
      refine ⟨symbolCochainEquiv ν A n (w * x), ?_⟩
      rw [mult_send, ← map_sub, ← map_smul, ← smul_mul_assoc, hw, sub_mul, one_mul])
    (by
      intro a b z
      obtain ⟨x, rfl⟩ := (symbolCochainEquiv ν A n).surjective z
      obtain ⟨w, hw⟩ := (symbolLift_relations ν A hm n a b).2.1
      refine ⟨symbolCochainEquiv ν A n (w * x), ?_⟩
      rw [mult_send, mult_send, mult_send, ← map_add, ← map_sub, ← map_smul, ← smul_mul_assoc,
        hw, sub_mul, add_mul])
    (by
      intro a b z
      obtain ⟨x, rfl⟩ := (symbolCochainEquiv ν A n).surjective z
      obtain ⟨w, hw⟩ := (symbolLift_relations ν A hm n a b).2.2
      refine ⟨symbolCochainEquiv ν A n (w * x), ?_⟩
      rw [mult_send, mult_send, mult_send, ← map_sub, ← map_smul, ← smul_mul_assoc,
        hw, sub_mul, mul_assoc])

private theorem actionZ_first (hm : 1 < m) (n : ℕ) (a b : A.obj) (x : W[ν,A,hm].X n) :
    let F := actionZ ν A hm
    let D := (W[ν,A,hm].d n (↑(n+1 : ℕ) : ℤ)).hom
    D (F n a (F n b x)) - F (n+1) a (D (F n b x)) =
      F (n+1) b (D (F n a x) - F (n+1) a (D x)) := by
  intro F D
  let reg := nerve_regular ν A hm (isCyclOrQInt_cycl m)
  have hD : D = bocksteinD tₘ[m] E[ν,A] reg n :=
    congrArg ModuleCat.Hom.hom (bockstein_d tₘ[m] E[ν,A] reg n)
  rw [hD]
  exact onQ_first tₘ[m] E[ν,A] (mult ν A m) (neg_subsingleton ν A) (mult_compatible ν A hm)
    reg n a b (double_commutator ν A hm a b n) x

private theorem mult_stage (V : generatingSets A.obj) (n : ℕ) (i : Fin V.val.card)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord))
    (z : (((stage A V).blocks n).GνSystem ν).limit) :
    mult ν A m (V.val.equivFin.symm i).val n (stageClass ν A V n z) =
      stageClass ν A V n (labelPower ν A V n e 0 i * z) := by
  let f := ((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom
  refine (mult_send ν A m _ n (f z)).trans ?_
  rw [symbolLift_label ν A he]
  exact congrArg (symbolCochainEquiv ν A n) (map_mul f _ _).symm

end Cochains

section Extension

variable {R k B : Type} [CommRing R] [CommRing k] [CommRing B]
    (f : R →+* k) {M N : ModuleCat.{0} R}

private def liftInt {T : Type} [Ring T] [Algebra k T] (g : B →+* T) :
    k ⊗[ℤ] B →ₐ[k] T :=
  Algebra.TensorProduct.lift (Algebra.ofId k T) g.toIntAlgHom
    (fun x y => Algebra.commutes x (g y))

private theorem liftInt_label {T : Type} [Ring T] [Algebra k T] (g : B →+* T) (a : B) :
    liftInt (k := k) g (1 ⊗ₜ[ℤ] a) = g a := by
  change algebraMap k T 1 * g a = g a
  rw [map_one, one_mul]

private def extendAction (F : B →+* Module.End R M) :
    k ⊗[ℤ] B →ₐ[k] Module.End k ((ModuleCat.extendScalars f).obj M) := by
  letI := ((algebraMap k k).comp f).toAlgebra
  exact liftInt ((Module.End.baseChangeHom R k M).toRingHom.comp F)

private theorem extendAction_label (F : B →+* Module.End R M) (a : B) :
    extendAction f F ((1 : k) ⊗ₜ[ℤ] a) =
      ((ModuleCat.extendScalars f).map (ModuleCat.ofHom (F a))).hom := by
  let := ((algebraMap k k).comp f).toAlgebra
  let g : B →+* Module.End k ((ModuleCat.extendScalars f).obj M) :=
    (Module.End.baseChangeHom R k M).toRingHom.comp F
  exact liftInt_label (k := k) g a

private theorem tensor_induction {P : k ⊗[ℤ] B → Prop} (z : k ⊗[ℤ] B)
    (h : ∀ a, P ((1 : k) ⊗ₜ[ℤ] a)) (hs : ∀ c : k, ∀ x, P x → P (c • x))
    (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hs c _ (h a)
  | add x y hx hy => exact ha x y hx hy

private theorem tensor_first {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (F : k ⊗[ℤ] B →ₐ[k] Module.End k X)
    (G : k ⊗[ℤ] B →ₐ[k] Module.End k Y) (D : X →ₗ[k] Y)
    (h : ∀ a b x,
      D (F (1 ⊗ₜ[ℤ] a) (F (1 ⊗ₜ[ℤ] b) x)) - G (1 ⊗ₜ[ℤ] a) (D (F (1 ⊗ₜ[ℤ] b) x)) =
        G (1 ⊗ₜ[ℤ] b) (D (F (1 ⊗ₜ[ℤ] a) x) - G (1 ⊗ₜ[ℤ] a) (D x)))
    (a b : k ⊗[ℤ] B) (x : X) :
    D (F a (F b x)) - G a (D (F b x)) = G b (D (F a x) - G a (D x)) := by
  induction a using tensor_induction with
  | h a =>
    induction b using tensor_induction with
    | h b => exact h a b x
    | hs c b hb =>
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub, hb]
    | ha a b ha hb =>
      simp only [map_add, LinearMap.add_apply]
      rw [add_sub_add_comm, ha, hb]
  | hs c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_sub, ha]
  | ha c d hc hd =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_sub_add_comm, hc, hd, add_sub_add_comm, map_add]

private theorem extend_first (F : B →+* Module.End R M) (G : B →+* Module.End R N)
    (D : M ⟶ N)
    (h : ∀ a b x, D (F a (F b x)) - G a (D (F b x)) = G b (D (F a x) - G a (D x)))
    (a b : k ⊗[ℤ] B) (x : (ModuleCat.extendScalars f).obj M) :
    let F' := extendAction f F
    let G' := extendAction f G
    let D' := ((ModuleCat.extendScalars f).map D).hom
    D' (F' a (F' b x)) - G' a (D' (F' b x)) = G' b (D' (F' a x) - G' a (D' x)) := by
  intro F' G' D'
  refine tensor_first F' G' D' ?_ a b x
  intro c d y
  dsimp only [F', G']
  rw [extendAction_label, extendAction_label, extendAction_label, extendAction_label]
  have hh : (D.hom ∘ₗ F c - G c ∘ₗ D.hom) ∘ₗ F d = G d ∘ₗ (D.hom ∘ₗ F c - G c ∘ₗ D.hom) :=
    LinearMap.ext (h c d)
  let := ((algebraMap k k).comp f).toAlgebra
  have he := congrArg (LinearMap.baseChange k) hh
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_sub] at he
  exact DFunLike.congr_fun he y

end Extension

section Action

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The coefficient algebra
acts by first-vertex multiplication on the specialized Bockstein terms. -/
def symbolAction (hm : 1 < m) (n : ℕ) :
    kₘ[m] ⊗[ℤ] A.obj →ₐ[kₘ[m]] Module.End kₘ[m] (H[ν,A,m,hm].X n) :=
  extendAction (zetaHom m) (actionZ ν A hm n)

/-- The commutator of the Bockstein with a coefficient is linear over the
coefficient algebra. This gives Leibniz on all terms, including degree zero. -/
theorem symbolAction_firstOrder (hm : 1 < m) (n : ℕ) (a b : kₘ[m] ⊗[ℤ] A.obj)
    (x : H[ν,A,m,hm].X n) :
    let F := symbolAction ν A hm
    let D := (H[ν,A,m,hm].d n (↑(n+1 : ℕ) : ℤ)).hom
    D (F n a (F n b x)) - F (n+1) a (D (F n b x)) =
      F (n+1) b (D (F n a x) - F (n+1) a (D x)) :=
  extend_first (zetaHom m) (actionZ ν A hm n) (actionZ ν A hm (n+1))
    (W[ν,A,hm].d n (↑(n+1 : ℕ) : ℤ)) (actionZ_first ν A hm n) a b x

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. On a class represented in
stage `V`, a coefficient from `V` inserts its powered label at vertex zero. -/
theorem symbolAction_mk (hm : 1 < m) (V : generatingSets A.obj) (n : ℕ) (i : Fin V.val.card)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord))
    (z : (((stage A V).blocks n).GνSystem ν).limit)
    (x : decalageCycles tₘ[m] E[ν,A] n) (hx : x.val = stageClass ν A V n z) :
    ∃ y : decalageCycles tₘ[m] E[ν,A] n,
      y.val = stageClass ν A V n (labelPower ν A V n e 0 i * z) ∧
      symbolAction ν A hm n ((1 : kₘ[m]) ⊗ₜ[ℤ] (V.val.equivFin.symm i).val)
          ((1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x)) =
        (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) y) := by
  let a := (V.val.equivFin.symm i).val
  refine ⟨onCycles tₘ[m] E[ν,A] (mult ν A m a) (mult_compatible ν A hm a) n x, ?_, ?_⟩
  · exact (congrArg (mult ν A m a n) hx).trans (mult_stage ν A V n i he z)
  · exact congrArg (fun f : Module.End kₘ[m] (H[ν,A,m,hm].X n) =>
      f ((1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x)))
      (extendAction_label (zetaHom m) (actionZ ν A hm n) a)

private theorem d_one :
    (E[ν,A].d 0 1).hom (symbolCochainEquiv ν A 0 1) = 0 := by
  refine (symbolCochainEquiv_d ν A 0 1).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, pow_zero, pow_one, one_smul, neg_smul,
    map_one, add_neg_cancel, map_zero]

private def oneCycle (m : ℕ) : decalageCycles tₘ[m] E[ν,A] 0 :=
  ⟨symbolCochainEquiv ν A 0 1,
    (mem_decalageCycles_iff _ _ _ _).mpr ⟨0, (smul_zero _).trans (d_one ν A).symm⟩⟩

/-- The class of the constant unit on the raw fibre. -/
def symbolUnit (hm : 1 < m) : H[ν,A,m,hm].X 0 :=
  (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
    (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] 0) (oneCycle ν A m))

/-- Every generating set represents the unit by the constant cochain. -/
theorem symbolUnit_mk (hm : 1 < m) (V : generatingSets A.obj) :
    ∃ x : decalageCycles tₘ[m] E[ν,A] 0, x.val = stageClass ν A V 0 1 ∧
      symbolUnit ν A hm = (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] 0) x) :=
  ⟨oneCycle ν A m, congrArg (symbolCochainEquiv ν A 0)
    (map_one ((colimit.ι (stages (enlargedData ν) A) V).app ⦋0⦌).hom).symm, rfl⟩

private theorem d_oneCycle (hm : 1 < m) :
    (W[ν,A,hm].d 0 1).hom (Submodule.Quotient.mk (oneCycle ν A m)) = 0 := by
  let reg := nerve_regular ν A hm (isCyclOrQInt_cycl m)
  have h : decalageD tₘ[m] E[ν,A] reg 0 (oneCycle ν A m) = 0 := by
    apply Subtype.ext
    apply reg 1
    exact (smul_decalageDiv tₘ[m] E[ν,A] reg 0 (oneCycle ν A m)).trans
      ((d_one ν A).trans (smul_zero _).symm)
  refine (bockstein_d_mk tₘ[m] E[ν,A] reg 0 (oneCycle ν A m)).trans ?_
  rw [h, Submodule.Quotient.mk_zero]
  rfl

/-- The Bockstein vanishes on the unit. -/
theorem symbolUnit_d (hm : 1 < m) :
    (H[ν,A,m,hm].d 0 1).hom (symbolUnit ν A hm) = 0 := by
  let η := (ModuleCat.extendRestrictScalarsAdj (zetaHom m)).unit.app (W[ν,A,hm].X 1)
  exact (congrArg η.hom (d_oneCycle ν A hm)).trans (map_zero η.hom)

end Action

end Masullo.ADII.Hab
