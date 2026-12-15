module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Effective descent over the tower of powers of the base ideal. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

namespace DiagonalChart
open scoped TensorProduct

/-- The cartesian adjoint gives the scalar extension isomorphism on pure tensors. -/
theorem scalar_extension_tmul {S T : Type u} [CommRing S] [CommRing T]
    (φ : S →+* T) {P : ModuleCat.{u} S} {Q : ModuleCat.{u} T}
    (t : P ⟶ (ModuleCat.restrictScalars φ).obj Q)
    (h : IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm t)) :
    letI := φ.toAlgebra
    ∃ e : TensorProduct S T P ≃ₗ[T] Q, ∀ r x, e (r ⊗ₜ[S] x) = r • t x := by
  let _ := φ.toAlgebra
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv P Q
  let e := asIso (adj.symm t)
  let e' : TensorProduct S T P ≃ₗ[T] Q := e.toLinearEquiv
  have h₁ (x : P) : e' ((1 : T) ⊗ₜ[S] x) = t x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (adj.apply_symm_apply t)) x
  refine ⟨e', fun r x => ?_⟩
  have he : r • ((1 : T) ⊗ₜ[S] x) = r ⊗ₜ[S] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← he, map_smul e', h₁]
  rfl

end DiagonalChart

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

namespace AdicDiagram
section
variable {S : Type u} [CommRing S]

/-- A strict tower limit is complete for any finitely generated ideal
which acts nilpotently at each stage. -/
private theorem complete_limit (F : Masullo.System S) (I : Ideal F.limit) (hi : I.FG)
    (h : ∀ i, ∃ k, ∀ x ∈ I ^ k, (x : F.limit).val i = 0) : IsAdicComplete I F.limit := by
  apply (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hi).mpr
  constructor
  · apply TauCeti.isDerivedComplete_iff.mpr
    intro a ha
    have tel {V : Type u} [CommRing V] (z : V) : ⇑(TauCeti.telescope V z) =
        (fun t : ℕ → V => fun k => t k - z * t (k + 1)) :=
      funext fun t => funext fun k => TauCeti.telescope_apply z t k
    rw [tel]
    let B := fun i => S ⧸ F.level i
    let p (i : ℕ) := a.val i
    let d (i : ℕ) := fun z : ℕ → B i => fun k => z k - p i * z (k + 1)
    have hd (i : ℕ) : Function.Bijective (d i) := by
      have hn : IsNilpotent (p i) := by
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, hk _ (Ideal.pow_mem_pow ha k)⟩
      obtain ⟨n, hn⟩ := hn
      have ht : TauCeti.IsDerivedComplete (Ideal.span {p i}) (B i) := by
        apply TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n)
        rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero, Submodule.bot_smul]
      have hw := ht.bijective (Ideal.mem_span_singleton_self _)
      rw [tel] at hw
      exact hw
    constructor
    · intro z w eq
      have hi (i : ℕ) := (hd i).injective
        (show d i (fun k => (z k).val i) = d i (fun k => (w k).val i) from
          funext fun k => congrArg (fun y : F.limit => y.val i) (congrFun eq k))
      exact funext fun k => Subtype.ext (funext fun i => congrFun (hi i) k)
    · intro y
      choose z hz using fun i => (hd i).surjective (fun k => (y k).val i)
      have compat (i : ℕ) : (fun k => F.step i (z (i + 1) k)) = z i := by
        apply (hd i).injective
        funext k
        change F.step i (z (i + 1) k) - p i * F.step i (z (i + 1) (k + 1)) = _
        have hp : F.step i (p (i + 1)) = p i := (TauCeti.mem_ringTowerLimit.mp a.property) i
        rw [← hp, ← map_mul, ← map_sub]
        exact (congrArg (F.step i) (congrFun (hz (i + 1)) k)).trans
          (((TauCeti.mem_ringTowerLimit.mp (y k).property) i).trans (congrFun (hz i) k).symm)
      refine ⟨fun k => ⟨fun i => z i k, TauCeti.mem_ringTowerLimit.mpr fun i => congrFun (compat i) k⟩, ?_⟩
      exact funext fun k => Subtype.ext (funext fun i => congrFun (hz i) k)
  · constructor
    intro x hx
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨k, hk⟩ := h i
    have hh := hx k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hh
    exact hk x hh

private theorem complete (C : DiagonalChart f) (a : ℕ) [Smooth f] :
    IsAdicComplete (G.I.map (algebraMap A (C.completedEnvelope a N))) (C.completedEnvelope a N) := by
  let F := C.precisionSystem a N
  let b := algebraMap A (C.envelope a N)
  let I := G.I.map (F.of.comp b)
  apply complete_limit F I (Ideal.FG.map G.locallyPrincipal.fg _)
  intro n
  let e : F.limit →+* _ := (Pi.evalRingHom (fun k => C.envelope a N ⧸ F.level k) n).comp F.limit.subtype
  refine ⟨n+1, ?_⟩
  suffices h : I ^ (n+1) ≤ RingHom.ker e from fun x hx => RingHom.mem_ker.mp (h hx)
  rw [show I = G.I.map (F.of.comp b) from rfl, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro x hx
  apply RingHom.mem_ker.mpr
  change Ideal.Quotient.mk (F.level n) (b x) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show (G.I ^ n.succPNat.val).map b ≤ F.level n from le_sup_left) (Ideal.mem_map_of_mem _ hx)
end

section
variable {C : Type*} [Category* C] {X : C} (R : Cᵒᵖ ⥤ CommRingCat.{u}) (S : Sieve X)
  {A : Type u} [CommRing A] (I : Ideal A) [IsAdicComplete I A]

/-- Scalar gluing from a cofinal family of quotients. -/
private theorem power_cover (V : ℕ+ → C) (v : ∀ i, V i ⟶ X) (hv : ∀ i, S (v i))
    (cof : ∀ {Y : C} (g : Y ⟶ X), S g → ∃ i, ∃ k : Y ⟶ V i, k ≫ v i = g)
    (step : ∀ i j : ℕ+, i ≤ j → ∃ k : V i ⟶ V j, k ≫ v j = v i)
    (p : A →+* R.obj (op X)) (hp : Function.Surjective p)
    (q : ∀ i, A →+* R.obj (op (V i))) (hq : ∀ i, Function.Surjective (q i))
    (hker : ∀ i, RingHom.ker (q i) = I ^ i.val)
    (he : ∀ i x, R.map (v i).op (p x) = q i x) :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (S : Presieve X) := by
  intro s hs
  choose y hy using fun n => hq n (s (v n) (hv n))
  have h {i j : ℕ+} (h : i ≤ j) : y i - y j ∈ I ^ i.val := by
    obtain ⟨k, hk⟩ := step i j h
    have hs' : s (v i) (hv i) = R.map k.op (s (v j) (hv j)) := by
      have h' := hs.to_sieveCompatible (v j) k (hv j)
      have eq : (⟨v i, hv i⟩ : {g : V i ⟶ X // S g}) = ⟨k ≫ v j, S.downward_closed (hv j) k⟩ :=
        Subtype.ext hk.symm
      exact (congrArg (fun g : {g : V i ⟶ X // S g} => s g.1 g.2) eq).trans h'
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, hy, hs', ← hy, ← he, ← he]
    exact (ConcreteCategory.congr_hom (R.map_comp (v j).op k.op) _).symm.trans
      (congrArg (fun g : V i ⟶ X => R.map g.op (p (y j))) hk)
  have hc {m n : ℕ} (hm : m ≤ n) : y m.succPNat ≡ y n.succPNat [SMOD (I ^ m • (⊤ : Ideal A))] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ _) (h (i := m.succPNat) (j := n.succPNat) (Nat.succ_le_succ hm))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := I) (fun n => y n.succPNat) hc
  have w (i : ℕ+) : R.map (v i).op (p a) = s (v i) (hv i) := by
    rw [he, ← hy, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hker]
    have hh := (ha i.val).symm
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hh
    have e := (I ^ i.val).sub_mem hh (h (show i ≤ i.val.succPNat from Nat.le_succ _))
    rwa [sub_sub_sub_cancel_right] at e
  refine ⟨p a, ?_, ?_⟩
  · intro Y g hg
    obtain ⟨i, k, rfl⟩ := cof g hg
    exact (ConcreteCategory.congr_hom (R.map_comp (v i).op k.op) _).trans
      ((congrArg (R.map k.op) (w i)).trans (hs.to_sieveCompatible (v i) k (hv i)).symm)
  · intro z hz
    obtain ⟨b, hb⟩ := hp z
    refine hb.symm.trans (congrArg p ((IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_))
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply Ideal.pow_le_pow_right (Nat.le_succ n)
    rw [← show RingHom.ker (q n.succPNat) = I ^ (n+1) from hker _, RingHom.mem_ker, map_sub,
      sub_eq_zero, ← he, ← he, hb]
    exact (hz (v n.succPNat) (hv _)).trans (w _).symm
end

section
variable {C : Type*} [Category* C] (P : ObjectProperty C)

private def cover (down : ∀ {i j : C}, (i ⟶ j) → P j → P i) (X : C) : Sieve X where
  arrows := fun {Y} _ => P Y
  downward_closed := fun h g => down g h

end

section
open ChartDescent ModuleCat
open scoped TensorProduct
variable {S T : Type u} [CommRing S] [CommRing T] {p : S →+* T}
  {M : ModuleCat.{u} S} {L : ModuleCat.{u} T}

private theorem gen_induct (e : (extendScalars p).obj M ≅ L) (P : L → Prop)
    (ha : ∀ x y : L, P x → P y → P (x+y))
    (hg : ∀ a : T, ∀ x : M, P (a • e.hom (gen p x))) (z : L) : P z := by
  let _ := p.toAlgebra
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective z
  change TensorProduct S T M at x
  change P (e.hom x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact (e.hom.hom.map_add x y).symm ▸ ha _ _ hx hy
  | tmul a x =>
    have h : a • gen p x = (a ⊗ₜ[S] x : TensorProduct S T M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' a (1 : T) x).trans (by rw [smul_eq_mul, mul_one])
    exact (congrArg e.hom h).symm ▸ ((e.hom.hom.map_smul a _).symm ▸ hg a x)

private theorem dual_change (e : (extendScalars p).obj M ≅ L) (d : M ⟶ ModuleCat.of S S) :
    ∃ a : L ⟶ ModuleCat.of T T, ∀ x : M, a (e.hom (gen p x)) = p (d x) := by
  let b : M ⟶ (restrictScalars p).obj (ModuleCat.of T T) := ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj (ModuleCat.of T T)) {
    toFun x := p (d x)
    map_add' x y := (congrArg p (d.hom.map_add x y)).trans (map_add p _ _)
    map_smul' a x := (congrArg p (d.hom.map_smul a x)).trans (map_mul p _ _) }
  let a := ((extendRestrictScalarsAdj p).homEquiv _ _).symm b
  refine ⟨e.inv ≫ a, fun x => ?_⟩
  rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply e.hom e.inv, e.hom_inv_id]
  exact congrArg (fun q => q x) (((extendRestrictScalarsAdj p).homEquiv _ _).apply_symm_apply b)

private theorem dual_change_frame (e : (extendScalars p).obj M ≅ L)
    {n : ℕ} (b : Fin n → M) (d : Fin n → (M ⟶ ModuleCat.of S S))
    (h : ∀ x : M, ∑ l, (d l x : S) • b l = x)
    (a : Fin n → (L ⟶ ModuleCat.of T T))
    (ha : ∀ l x, a l (e.hom (gen p x)) = p (d l x)) (y : L) :
    ∑ l, (a l y : T) • e.hom (gen p (b l)) = y := by
  let t : L ⟶ L := ofHom (∑ l, (a l).hom.smulRight (e.hom (gen p (b l))))
  have ht (z : L) : t z = ∑ l, (a l z : T) • e.hom (gen p (b l)) := by
    simp only [t, ModuleCat.hom_ofHom, LinearMap.sum_apply]
    rfl
  have he : t = 𝟙 _ := by
    apply gen_ext_iso e
    intro x
    let k := ((extendRestrictScalarsAdj p).homEquiv M L) e.hom
    refine (ht _).trans ?_
    have eq : k (∑ l, (d l x : S) • b l) = ∑ l, p (d l x) • e.hom (gen p (b l)) := by
      exact (map_sum k.hom (fun l => (d l x : S) • b l) _).trans
        (Finset.sum_congr rfl fun l _ => k.hom.map_smul _ _)
    rw [h] at eq
    exact (Finset.sum_congr rfl (fun l _ => congrArg (fun z : T => z • e.hom (gen p (b l)))
      (ha l x))).trans eq.symm
  exact (ht y).symm.trans (congrArg (fun k => k y) he)
end

section
open ChartDescent ModuleCat
variable {C : Type*} [Category* C] {P : ObjectProperty C} {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable {F : PresheafOfModulesOfCommRing.{u} (P.ι.op ⋙ R)}
  {X Y Z : C}

private structure LocalValue (F : PresheafOfModulesOfCommRing.{u} (P.ι.op ⋙ R)) (X : C) where
  M : ModuleCat.{u} (R.obj (op X))
  fin : Module.Finite (R.obj (op X)) M ∧ Module.Projective (R.obj (op X)) M
  e : ∀ {Y : C} (f : Y ⟶ X) (h : P Y), (extendScalars (R.map f.op).hom).obj M ≅ F.obj (op ⟨Y,h⟩)
  comm : ∀ {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (h : P Y) (k : P Z) (x : M),
    (e (g ≫ f) k).hom (gen (R.map (g ≫ f).op).hom x) =
      F.map (ObjectProperty.homMk (P := P) (X := ⟨Z,k⟩) (Y := ⟨Y,h⟩) g).op ((e f h).hom (gen (R.map f.op).hom x))

private def LocalValue.res (A : LocalValue (P := P) (R := R) F X) (f : Y ⟶ X) (h : P Y) :=
  ((extendRestrictScalarsAdj (R.map f.op).hom).homEquiv A.M (F.obj (op ⟨Y,h⟩))) (A.e f h).hom

private theorem res_smul (A : LocalValue (P := P) (R := R) F X) (f : Y ⟶ X) (h : P Y) (a : R.obj (op X)) (x : A.M) :
    A.res f h (a • x) = R.map f.op a • (show F.obj (op ⟨Y,h⟩) from A.res f h x) :=
  (A.res f h).hom.map_smul a x

private theorem coord_comm (A : LocalValue (P := P) (R := R) F X) (d : A.M ⟶ ModuleCat.of (R.obj (op X)) (R.obj (op X)))
    (f : Y ⟶ X) (g : Z ⟶ Y) (h : P Y) (k : P Z) (x : F.obj (op ⟨Y,h⟩)) :
    (dual_change (A.e (g ≫ f) k) d).choose
        (F.map (ObjectProperty.homMk (P := P) (X := ⟨Z,k⟩) (Y := ⟨Y,h⟩) g).op x) =
      R.map g.op ((dual_change (A.e f h) d).choose x) := by
  let t : (⟨Z,k⟩ : P.FullSubcategory) ⟶ ⟨Y,h⟩ := ObjectProperty.homMk g
  let a := (dual_change (A.e f h) d).choose
  let b := (dual_change (A.e (g ≫ f) k) d).choose
  refine gen_induct (A.e f h) (fun z => b (F.map t.op z) = R.map g.op (a z)) ?_ ?_ x
  · intro x y hx hy
    exact ((congrArg b (map_add (F.restrictₛₗ t.op) x y)).trans (b.hom.map_add _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans ((congrArg (R.map g.op) (a.hom.map_add x y)).trans
        (map_add (R.map g.op).hom _ _)).symm)
  · intro r y
    have he : b (F.map t.op (A.res f h y)) = R.map g.op (a (A.res f h y)) :=
      (congrArg b (A.comm f g h k y).symm).trans (((dual_change (A.e (g ≫ f) k) d).choose_spec y).trans
        ((ConcreteCategory.congr_hom (R.map_comp f.op g.op) _).trans
          (congrArg (R.map g.op) ((dual_change (A.e f h) d).choose_spec y).symm)))
    exact ((congrArg b (F.map_smul t.op r (A.res f h y))).trans (b.hom.map_smul _ _)).trans
      ((congrArg (fun z : R.obj (op Z) => R.map g.op r * z) he).trans
        ((congrArg (R.map g.op) (a.hom.map_smul r (A.res f h y))).trans (map_mul (R.map g.op).hom _ _)).symm)

private theorem amalgamate (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (hr : Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    (A : LocalValue (P := P) (R := R) F X) (z : ∀ {Y : C} (_ : Y ⟶ X) (h : P Y), F.obj (op ⟨Y,h⟩))
    (hz : ∀ {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (h : P Y) (k : P Z),
      z (g ≫ f) k = F.map (ObjectProperty.homMk (P := P) (X := ⟨Z,k⟩) (Y := ⟨Y,h⟩) g).op (z f h)) :
    ∃! x : A.M, ∀ {Y : C} (f : Y ⟶ X) (h : P Y), A.res f h x = z f h := by
  obtain ⟨hf, hp⟩ := A.fin
  obtain ⟨n,b,d,hd⟩ := dual_frame A.M
  let s (i : Fin n) : Presieve.FamilyOfElements (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X) :=
    fun _ f h => (dual_change (A.e f h) (d i)).choose (z f h)
  have hc (i : Fin n) : (s i).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro Y Z f g h
    exact (congrArg (dual_change (A.e (g ≫ f) (down g h)) (d i)).choose (hz f g h _)).trans
      (coord_comm A (d i) f g h (down g h) (z f h))
  let a (i : Fin n) : R.obj (op X) := (hr _ (hc i)).choose
  refine ⟨∑ i, a i • b i, ?_, ?_⟩
  · intro Y f h
    have hh : A.res f h (∑ i, a i • b i) =
        ∑ i, R.map f.op (a i) • (show F.obj (op ⟨Y,h⟩) from A.res f h (b i)) :=
      (map_sum (A.res f h).hom _ _).trans (Finset.sum_congr rfl fun i _ => res_smul A f h _ _)
    exact hh.trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (fun r : R.obj (op Y) => r • (show F.obj (op ⟨Y,h⟩) from A.res f h (b i)))
        ((hr _ (hc i)).choose_spec.1 f h)).trans (dual_change_frame (A.e f h) b d hd
          (fun i => (dual_change (A.e f h) (d i)).choose)
          (fun i => (dual_change (A.e f h) (d i)).choose_spec) (z f h)))
  · intro x hx
    have ha (i : Fin n) : d i x = a i := by
      apply (hr _ (hc i)).choose_spec.2
      intro Y f h
      exact ((dual_change (A.e f h) (d i)).choose_spec x).symm.trans
        (congrArg (dual_change (A.e f h) (d i)).choose (hx f h))
    exact (hd x).symm.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun r : R.obj (op X) => r • b i) (ha i))

private theorem lift_ext (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (hr : Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    (A : LocalValue (P := P) (R := R) F X) {x y : A.M} (h : ∀ {Y : C} (f : Y ⟶ X) (i : P Y),
      A.res f i x = A.res f i y) : x = y :=
  (amalgamate down hr A (fun {_} f i => A.res f i y) (fun {_ _} f g i j => A.comm f g i j y)).unique
    h (fun _ _ => rfl)

private theorem lift_hom (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (hr : Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    (A B : LocalValue (P := P) (R := R) F X) :
    ∃ t : A.M ⟶ B.M, ∀ {Y : C} (f : Y ⟶ X) (h : P Y) (x : A.M),
      B.res f h (t x) = A.res f h x := by
  have gl (x : A.M) := amalgamate down hr B (fun {_} f i => A.res f i x)
    (fun {_ _} f g i j => A.comm f g i j x)
  let t (x : A.M) := (gl x).choose
  have ht {Y : C} (f : Y ⟶ X) (h : P Y) (x : A.M) : B.res f h (t x) = A.res f h x :=
    (gl x).choose_spec.1 f h
  refine ⟨ModuleCat.ofHom (X := A.M) (Y := B.M) { toFun := t, map_add' := ?_, map_smul' := ?_ }, ht⟩
  · intro x y
    refine lift_ext down hr B fun {_} f h => ?_
    exact (ht f h _).trans (((A.res f h).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (ht f h x).symm (ht f h y).symm).trans ((B.res f h).hom.map_add _ _).symm))
  · intro r x
    refine lift_ext down hr B fun {_} f h => ?_
    exact (ht f h _).trans (((A.res f h).hom.map_smul _ _).trans
      ((congrArg (fun w => r • w) (ht f h x).symm).trans ((B.res f h).hom.map_smul _ _).symm))

private theorem lift_iso (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (hr : Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    (A B : LocalValue (P := P) (R := R) F X) :
    ∃ t : A.M ≅ B.M, ∀ {Y : C} (f : Y ⟶ X) (h : P Y) (x : A.M),
      B.res f h (t.hom x) = A.res f h x := by
  obtain ⟨t, ht⟩ := lift_hom down hr A B
  obtain ⟨u, hu⟩ := lift_hom down hr B A
  refine ⟨⟨t, u, ?_, ?_⟩, ht⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      lift_ext down hr A fun {_} f h => (hu f h _).trans (ht f h x))
  · exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      lift_ext down hr B fun {_} f h => (ht f h _).trans (hu f h x))

private theorem pulled (A : LocalValue (P := P) (R := R) F X) (f : Y ⟶ X) :
    ∃ B : LocalValue (P := P) (R := R) F Y, ∃ e : (extendScalars (R.map f.op).hom).obj A.M ≅ B.M,
      ∀ {Z : C} (g : Z ⟶ Y) (h : P Z) (x : A.M),
        B.res g h (e.hom (gen (R.map f.op).hom x)) = A.res (g ≫ f) h x := by
  let L := (extendScalars (R.map f.op).hom).obj A.M
  have iso {Z : C} (g : Z ⟶ Y) (h : P Z) :
      ∃ e : (extendScalars (R.map g.op).hom).obj L ≅ F.obj (op ⟨Z,h⟩),
        ∀ x : A.M, e.hom (gen (R.map g.op).hom (gen (R.map f.op).hom x)) = A.res (g ≫ f) h x := by
    obtain ⟨e, he⟩ := comp_iso (R.map f.op).hom (R.map g.op).hom (R.map (g ≫ f).op).hom
      (congrArg CommRingCat.Hom.hom (R.map_comp f.op g.op)).symm (Iso.refl L)
    refine ⟨e.symm ≪≫ A.e (g ≫ f) h, fun x => ?_⟩
    exact (congrArg (fun y => (e.symm ≪≫ A.e (g ≫ f) h).hom y) (he x).symm).trans
      (congrArg (fun t => t (gen (R.map (g ≫ f).op).hom x)) (e.hom_inv_id_assoc (A.e (g ≫ f) h).hom))
  refine ⟨⟨L, ChartDescent.extend_finite _ (Iso.refl L) A.fin, fun {_} g h => (iso g h).choose, ?_⟩,
    Iso.refl L, fun {_} g h => (iso g h).choose_spec⟩
  intro U V g k h i x
  let p : (⟨V,i⟩ : P.FullSubcategory) ⟶ ⟨U,h⟩ := ObjectProperty.homMk k
  let l := ((extendRestrictScalarsAdj (R.map (k ≫ g).op).hom).homEquiv L (F.obj (op ⟨V,i⟩))) (iso _ i).choose.hom
  let r := ((extendRestrictScalarsAdj (R.map g.op).hom).homEquiv L (F.obj (op ⟨U,h⟩))) (iso _ h).choose.hom
  refine gen_induct (p := (R.map f.op).hom) (M := A.M) (Iso.refl L)
    (fun z => l z = F.map p.op (r z)) ?_ ?_ x
  · intro x y hx hy
    exact (l.hom.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((congrArg (F.map p.op) (r.hom.map_add x y)).trans (map_add (F.restrictₛₗ p.op) _ _)).symm)
  · intro a y
    let z := gen (R.map f.op).hom y
    have hh : l z = F.map p.op (r z) := by
      refine ((iso (k ≫ g) i).choose_spec y).trans ?_
      rw [Category.assoc]
      exact (A.comm (g ≫ f) k h i y).trans (congrArg (F.map p.op) ((iso g h).choose_spec y).symm)
    have hw : R.map (k ≫ g).op a = R.map k.op (R.map g.op a) :=
      ConcreteCategory.congr_hom (R.map_comp g.op k.op) _
    exact (l.hom.map_smul a z).trans ((congrArg₂
      (fun (b : R.obj (op V)) (w : F.obj (op ⟨V,i⟩)) => b • w) hw hh).trans
      ((congrArg (F.map p.op) (r.hom.map_smul a z)).trans (F.map_smul p.op _ _)).symm)

private theorem from_local (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (hr : ∀ X, Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    (A : ∀ X, LocalValue (P := P) (R := R) F X) :
    ∃ M : ObjectProperty.FullSubcategory (FiniteCartesian R),
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat P.ι R).obj M.obj ≅ F) := by
  have trans {X Y : C} (f : Y ⟶ X) :
      ∃ e : (extendScalars (R.map f.op).hom).obj (A X).M ≅ (A Y).M,
        ∀ {Z : C} (g : Z ⟶ Y) (h : P Z) (x : (A X).M),
          (A Y).res g h (e.hom (gen (R.map f.op).hom x)) = (A X).res (g ≫ f) h x := by
    obtain ⟨B,e,he⟩ := pulled (A X) f
    obtain ⟨a,ha⟩ := lift_iso down (hr Y) B (A Y)
    exact ⟨e ≪≫ a, fun {_} g h x => (ha g h _).trans (he g h x)⟩
  let t {X Y : C} (f : Y ⟶ X) := ((extendRestrictScalarsAdj (R.map f.op).hom).homEquiv
    (A X).M (A Y).M) (trans f).choose.hom
  have ht {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (h : P Z) (x : (A X).M) :
      (A Y).res g h (t f x) = (A X).res (g ≫ f) h x := (trans f).choose_spec g h x
  let E : PresheafOfModulesOfCommRing.{u} R := {
    obj := fun X => (A X.unop).M
    map := fun p => t p.unop
    map_id := fun X => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine lift_ext down (hr X.unop) (A X.unop) fun {_} g h => ?_
      exact (ht (𝟙 X.unop) g h x).trans
        (congrArg (fun q => (A X.unop).res q h x) (Category.comp_id g))
    map_comp := fun {X Y Z} p q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine lift_ext down (hr Z.unop) (A Z.unop) fun {_} g h => ?_
      exact (ht (q.unop ≫ p.unop) g h x).trans
        ((congrArg (fun r => (A X.unop).res r h x) (Category.assoc g q.unop p.unop).symm).trans
          ((ht q.unop g h (t p.unop x)).trans (ht p.unop (g ≫ q.unop) h x)).symm) }
  have hE : FiniteCartesian R E := by
    refine ⟨fun X => (A X.unop).fin, fun {X Y} p => ?_⟩
    have he : chartPullback R E p = (trans p.unop).choose.hom := by
      rw [chartPullback_eq]
      exact ((extendRestrictScalarsAdj (R.map p).hom).homEquiv _ _).symm_apply_apply _
    rw [he]
    infer_instance
  have (i : Cᵒᵖ) : IsIso (chartPullback R E (𝟙 i)) := hE.2 _
  let e (i : P.FullSubcategoryᵒᵖ) : E.obj (op i.unop.obj) ≅ F.obj i :=
    (asIso (chartPullback R E (𝟙 _))).symm ≪≫ (A i.unop.obj).e (𝟙 _) i.unop.property
  have he (i : P.FullSubcategoryᵒᵖ) (x : E.obj (op i.unop.obj)) :
      (e i).hom x = (A i.unop.obj).res (𝟙 _) i.unop.property x := by
    let j := op i.unop.obj
    have hh : chartPullback R E (𝟙 j) (gen (R.map (𝟙 j)).hom x) = x :=
      (chartPullback_one_tmul R E (𝟙 j) x).trans (E.map_id_apply _ _)
    have hinv := (asIso (chartPullback R E (𝟙 j))).hom_inv_id_apply (gen (R.map (𝟙 j)).hom x)
    exact congrArg ((A i.unop.obj).e (𝟙 _) i.unop.property).hom
      ((congrArg (asIso (chartPullback R E (𝟙 j))).inv hh.symm).trans hinv)
  refine ⟨⟨E,hE⟩, ⟨PresheafOfModules.isoMk (M₁ :=
    (PresheafOfModules.pushforward₀OfCommRingCat P.ι R).obj E) (M₂ := F) e ?_⟩⟩
  intro i j p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f := p.unop.hom
  refine (he j (t f x)).trans ((ht f (𝟙 _) j.unop.property x).trans ?_)
  have hw : 𝟙 _ ≫ f = f ≫ 𝟙 _ := (Category.id_comp _).trans (Category.comp_id _).symm
  exact (congrArg (fun g => (A i.unop.obj).res g j.unop.property x) hw).trans
    (((A i.unop.obj).comm (𝟙 _) f i.unop.property j.unop.property x).trans
      (congrArg (F.map p) (he i x).symm))

private theorem present_value (hF : FiniteCartesian (P.ι.op ⋙ R) F) (hx : P X) :
    Nonempty (LocalValue (P := P) (R := R) F X) := by
  let p {Y : C} (f : Y ⟶ X) (h : P Y) : (⟨Y,h⟩ : P.FullSubcategory) ⟶ ⟨X,hx⟩ :=
    ObjectProperty.homMk f
  have {Y : C} (f : Y ⟶ X) (h : P Y) : IsIso (chartPullback (P.ι.op ⋙ R) F (p f h).op) := hF.2 _
  refine ⟨⟨F.obj (op ⟨X,hx⟩), hF.1 (op ⟨X,hx⟩), fun {_} f h =>
    asIso (chartPullback (P.ι.op ⋙ R) F (p f h).op), ?_⟩⟩
  intro Y Z f g h k x
  let q : (⟨Z,k⟩ : P.FullSubcategory) ⟶ ⟨Y,h⟩ := ObjectProperty.homMk g
  exact (chartPullback_one_tmul (P.ι.op ⋙ R) F (p (g ≫ f) k).op x).trans
    ((F.map_comp_apply (p f h).op q.op x).trans (congrArg (F.map q.op)
      (chartPullback_one_tmul (P.ι.op ⋙ R) F (p f h).op x).symm))
end

section
open CategoryTheory.Limits ChartDescent ModuleCat

/-- Effectivity on a tower of finite projectives with scalar limit cone. -/
private theorem effect (D : ℕᵒᵖ ⥤ CommRingCat.{u}) (c : Cone D) (hc : IsLimit c)
    (hn : ∀ k : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ k)).op).hom ∧
      RingHom.ker (D.map (homOfLE (Nat.le_succ k)).op).hom ≤ nilradical (D.obj (op (k+1)))) :
    let B := fun k : ℕ => D.obj (op k)
    let π := fun k : ℕ => (c.π.app (op k)).hom
    let s := fun k : ℕ => (D.map (homOfLE (Nat.le_succ k)).op).hom
    ∀ (M : ∀ k, ModuleCat.{u} (B k)) (t : ∀ k, M (k+1) ⟶ (restrictScalars (s k)).obj (M k)),
      (∀ k, Module.Finite (B k) (M k) ∧ Module.Projective (B k) (M k)) →
      (∀ k, IsIso (((extendRestrictScalarsAdj (s k)).homEquiv _ _).symm (t k))) →
      ∃ L : ModuleCat.{u} c.pt, (Module.Finite c.pt L ∧ Module.Projective c.pt L) ∧
        ∃ e : ∀ k, (extendScalars (π k)).obj L ≅ M k, ∀ k (x : L),
          t k ((e (k+1)).hom (gen (π (k+1)) x)) = (e k).hom (gen (π k) x) := by
  intro B π s M t hfin hcart
  let M' (k : ℕ) : ModuleCat.{u} c.pt := (ModuleCat.restrictScalars (π k)).obj (M k)
  let t' (k : ℕ) : M' (k+1) ⟶ M' k :=
    ModuleCat.ofHom (X := M' (k+1)) (Y := M' k)
      { toFun := t k
        map_add' := map_add (t k).hom
        map_smul' := fun z x => by
          show (t k) (π (k+1) z • x) = π k z • (t k) x
          exact (map_smul (t k).hom (π (k+1) z) (show M (k+1) from x)).trans
            (congrArg (fun r : B k => r • (t k) x) (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ k)).op) z)) }
  let K := Functor.ofOpSequence (X := M') t'
  let L := limit K
  let Mstruct (k : ℕ) : Module (B k) (K.obj (op k)) := (M k).isModule
  have hscalar (k : ℕ) :
      letI := Mstruct k
      letI : Algebra c.pt (B k) := (π k).toAlgebra
      IsScalarTower c.pt (B k) (K.obj (op k)) := by
    let _ : Module (B k) (K.obj (op k)) := Mstruct k
    let _ : Algebra c.pt (B k) := (π k).toAlgebra
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hstep (k : ℕ) : K.map (homOfLE (Nat.le_succ k)).op = t' k :=
    Functor.ofOpSequence_map_homOfLE_succ (X := M') t' k
  have hd (k : ℕ) (x : K.obj (op (k+1))) : t k x = K.map (homOfLE (Nat.le_succ k)).op x := by
    rw [hstep]
    rfl
  have hflat (k : ℕ) : Module.Finite (B k) (M k) ∧ Module.Flat (B k) (M k) :=
    let _ := (hfin k).2
    ⟨(hfin k).1, Module.Flat.of_projective⟩
  obtain ⟨hLfinite, hLprojective, hL⟩ :=
    finiteProjective_limit_of_finiteFlat_of_isBaseChange D c hc K Mstruct hscalar t hd hn (hfin 0) hflat
      (fun k => DiagonalChart.scalar_extension_tmul (s k) (t k) (hcart k))
  choose e he using hL
  let E (k : ℕ) : (ModuleCat.extendScalars (π k)).obj L ≅ M k := (e k).toModuleIso
  have hE (k : ℕ) (x : L) :
      ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (E k).hom x =
        limit.π K (op k) x :=
    (he k (1 : B k) x).trans (one_smul (B k) (show M k from limit.π K (op k) x))
  refine ⟨L, ⟨hLfinite,hLprojective⟩, E, fun k x => ?_⟩
  exact (congrArg (t k) (hE (k+1) x)).trans ((hd k _).trans
    ((DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (limit.w K (homOfLE (Nat.le_succ k)).op)) x).trans (hE k x).symm))
end

section
open CategoryTheory.Limits ChartDescent ModuleCat

variable {C : Type*} [Category* C] {P : ObjectProperty C} {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {X : C} {F : PresheafOfModulesOfCommRing.{u} (P.ι.op ⋙ R)}

private structure Stages (P : ObjectProperty C) (X : C) where
  U : ℕ → P.FullSubcategory
  v : ∀ n, (U n).obj ⟶ X
  t : ∀ k, U k ⟶ U (k+1)
  w : ∀ k, (t k).hom ≫ v (k+1) = v k
  mono : ∀ k, Mono (v k)
  cof : ∀ {Y : C} (f : Y ⟶ X) (h : P Y), ∃ i, ∃ g : (⟨Y,h⟩ : P.FullSubcategory) ⟶ U i, g.hom ≫ v i = f

private def rings (R : Cᵒᵖ ⥤ CommRingCat.{u}) (S : Stages P X) : ℕᵒᵖ ⥤ CommRingCat.{u} :=
  Functor.ofOpSequence (X := fun k => R.obj (op (S.U k).obj)) fun k => R.map (S.t k).hom.op

private theorem ring_step (R : Cᵒᵖ ⥤ CommRingCat.{u}) (S : Stages P X) (n : ℕ) :
    (rings R S).map (homOfLE (Nat.le_succ n)).op = R.map (S.t n).hom.op :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun k => R.obj (op (S.U k).obj))
    (fun k => R.map (S.t k).hom.op) n

private def cone (R : Cᵒᵖ ⥤ CommRingCat.{u}) (S : Stages P X) : Cone (rings R S) where
  pt := R.obj (op X)
  π := NatTrans.ofOpSequence (fun k => R.map (S.v k).op) (fun k => by
    change 𝟙 _ ≫ R.map (S.v k).op =
      R.map (S.v (k+1)).op ≫ (rings R S).map (homOfLE (Nat.le_succ k)).op
    rw [Category.id_comp, ring_step]
    exact (congrArg (fun f => R.map f.op) (S.w k).symm).trans (R.map_comp (S.v (k+1)).op (S.t k).hom.op))

private theorem stage_values (S : Stages P X)
    (hc : IsLimit (cone R S))
    (hn : ∀ k : ℕ, Function.Surjective (R.map (S.t k).hom.op).hom ∧
      RingHom.ker (R.map (S.t k).hom.op).hom ≤ nilradical (R.obj (op (S.U (k+1)).obj)))
    (hF : FiniteCartesian (P.ι.op ⋙ R) F) :
    ∃ L : ModuleCat.{u} (R.obj (op X)), (Module.Finite (R.obj (op X)) L ∧ Module.Projective (R.obj (op X)) L) ∧
      ∃ e : ∀ k, (extendScalars (R.map (S.v k).op).hom).obj L ≅ F.obj (op (S.U k)),
        ∀ k (x : L), F.map (S.t k).op ((e (k+1)).hom (gen (R.map (S.v (k+1)).op).hom x)) =
          (e k).hom (gen (R.map (S.v k).op).hom x) := by
  have hn' (k : ℕ) : Function.Surjective ((rings R S).map (homOfLE (Nat.le_succ k)).op).hom ∧
      RingHom.ker ((rings R S).map (homOfLE (Nat.le_succ k)).op).hom ≤
        nilradical ((rings R S).obj (op (k+1))) := by
    rw [ring_step]
    exact hn k
  let M : ∀ k : ℕ, ModuleCat.{u} ((rings R S).obj (op k)) := fun k => F.obj (op (S.U k))
  have tm (k : ℕ) : ∃ t : M (k+1) ⟶
        (restrictScalars ((rings R S).map (homOfLE (Nat.le_succ k)).op).hom).obj (M k),
      IsIso (((extendRestrictScalarsAdj ((rings R S).map (homOfLE (Nat.le_succ k)).op).hom).homEquiv _ _).symm t) ∧
        ∀ x : M (k+1), t.hom x = F.map (S.t k).op x := by
    rw [ring_step]
    have h := hF.2 (S.t k).op
    rw [chartPullback_eq] at h
    exact ⟨F.map (S.t k).op, h, fun _ => rfl⟩
  obtain ⟨L,hL,e,he⟩ := effect (rings R S) (cone R S) hc hn' M (fun k => (tm k).choose)
    (fun k => hF.1 (op (S.U k))) (fun k => (tm k).choose_spec.1)
  exact ⟨L,hL,e, fun k x => ((tm k).choose_spec.2 _).symm.trans (he k x)⟩

private theorem value_top (S : Stages P X)
    (hc : IsLimit (cone R S))
    (hn : ∀ k : ℕ, Function.Surjective (R.map (S.t k).hom.op).hom ∧
      RingHom.ker (R.map (S.t k).hom.op).hom ≤ nilradical (R.obj (op (S.U (k+1)).obj)))
    (hF : FiniteCartesian (P.ι.op ⋙ R) F) :
    Nonempty (LocalValue (R := R) (P := P) F X) := by
  obtain ⟨M,hM,e,he⟩ := stage_values S hc hn hF
  let q (k : ℕ) (x : M) := (e k).hom (gen (R.map (S.v k).op).hom x)
  have walk (i j : ℕ) (h : i ≤ j) :
      ∃ t : S.U i ⟶ S.U j, t.hom ≫ S.v j = S.v i ∧ ∀ x, F.map t.op (q j x) = q i x := by
    induction h with
    | refl => exact ⟨𝟙 _, Category.id_comp _, fun x => F.map_id_apply _ _⟩
    | @step j hj ih =>
      obtain ⟨t,ht,ht'⟩ := ih
      refine ⟨t ≫ S.t j, ?_, fun x => ?_⟩
      · exact (Category.assoc t.hom (S.t j).hom _).trans ((congrArg (t.hom ≫ ·) (S.w j)).trans ht)
      · exact (F.map_comp_apply (S.t j).op t.op _).trans ((congrArg (F.map t.op) (he j x)).trans (ht' x))
  have compare {Y : P.FullSubcategory} (i j : ℕ) (g : Y ⟶ S.U i) (k : Y ⟶ S.U j)
      (w : g.hom ≫ S.v i = k.hom ≫ S.v j) (x : M) (h : i ≤ j) :
      F.map g.op (q i x) = F.map k.op (q j x) := by
    obtain ⟨t,ht,ht'⟩ := walk i j h
    have : Mono (S.v j) := S.mono j
    have eq : g ≫ t = k := ObjectProperty.hom_ext P ((cancel_mono (S.v j)).mp
      ((Category.assoc g.hom t.hom _).trans ((congrArg (g.hom ≫ ·) ht).trans w)))
    exact (congrArg (F.map g.op) (ht' x).symm).trans
      ((F.map_comp_apply t.op g.op _).symm.trans (F.congr_map_apply (congrArg Quiver.Hom.op eq) _))
  have restrict {Y : C} (f : Y ⟶ X) (h : P Y) :
      ∃ a : (extendScalars (R.map f.op).hom).obj M ≅ F.obj (op ⟨Y,h⟩),
        ∀ i (g : (⟨Y,h⟩ : P.FullSubcategory) ⟶ S.U i), g.hom ≫ S.v i = f →
          ∀ x : M, a.hom (gen (R.map f.op).hom x) = F.map g.op (q i x) := by
    obtain ⟨j,k,hk⟩ := S.cof f h
    have w : (R.map k.hom.op).hom.comp (R.map (S.v j).op).hom = (R.map f.op).hom :=
      congrArg CommRingCat.Hom.hom ((R.map_comp (S.v j).op k.hom.op).symm.trans
        (congrArg (fun p => R.map p.op) hk))
    obtain ⟨a,ha⟩ := comp_iso _ _ _ w (e j)
    have := hF.2 k.op
    refine ⟨a ≪≫ asIso (chartPullback (P.ι.op ⋙ R) F k.op), fun i g hg x => ?_⟩
    refine ((congrArg (chartPullback (P.ι.op ⋙ R) F k.op) (ha x)).trans
      (chartPullback_one_tmul (P.ι.op ⋙ R) F k.op (q j x))).trans ?_
    rcases le_total i j with hle | hle
    · exact (compare i j g k (hg.trans hk.symm) x hle).symm
    · exact compare j i k g (hk.trans hg.symm) x hle
  refine ⟨⟨M,hM, fun {_} f h => (restrict f h).choose, ?_⟩⟩
  intro Y Z f g h k x
  obtain ⟨i,p,hp⟩ := S.cof f h
  let r : (⟨Z,k⟩ : P.FullSubcategory) ⟶ ⟨Y,h⟩ := ObjectProperty.homMk g
  have w : (r ≫ p).hom ≫ S.v i = g ≫ f := (Category.assoc g p.hom _).trans (congrArg (g ≫ ·) hp)
  exact ((restrict (g ≫ f) k).choose_spec i (r ≫ p) w x).trans
    ((F.map_comp_apply p.op r.op _).trans
      (congrArg (F.map r.op) ((restrict f h).choose_spec i p hp x).symm))
end

section
open CategoryTheory.Limits
attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

private theorem power_limit {D : ℕᵒᵖ ⥤ CommRingCat.{u}} (c : Cone D)
    {A : Type u} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    (p : A →+* c.pt) (hp : Function.Surjective p)
    (q : ∀ n : ℕ, A →+* D.obj (op n)) (hq : ∀ n, Function.Surjective (q n))
    (hker : ∀ n, RingHom.ker (q n) = I ^ (n + 1))
    (he : ∀ n x, c.π.app (op n) (p x) = q n x) :
    Nonempty (IsLimit c) ∧ ∀ n : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ n)).op).hom ∧
      RingHom.ker (D.map (homOfLE (Nat.le_succ n)).op).hom ≤ nilradical (D.obj (op (n+1))) := by
  have comp {m n : ℕ} (h : m ≤ n) (x : A) : D.map (homOfLE h).op (q n x) = q m x := by
    rw [← he, ← he]
    exact ConcreteCategory.congr_hom (c.w (homOfLE h).op) _
  constructor
  · refine Nonempty.map (fun t => isLimitOfReflects (forget CommRingCat) (c := c) t) ?_
    apply (Types.isLimit_iff _).mpr
    intro s hs
    choose y hy using fun n => hq n (s (op n))
    have ha {m n : ℕ} (h : m ≤ n) : y m - y n ∈ I ^ (m+1) := by
      rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, hy, ← comp h (y n), hy]
      exact (hs (homOfLE h).op).symm
    have hc {m n : ℕ} (hm : m ≤ n) : y m ≡ y n [SMOD (I ^ m • (⊤ : Ideal A))] := by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_succ _) (ha hm)
    obtain ⟨a, h⟩ := IsPrecomplete.prec' (I := I) y hc
    have w (i : ℕ) : c.π.app (op i) (p a) = s (op i) := by
      rw [he, ← hy, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hker]
      have hh := (h (i+1)).symm
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hh
      have e := (I ^ (i+1)).sub_mem hh (ha (Nat.le_succ i))
      rwa [sub_sub_sub_cancel_right] at e
    refine ⟨p a, fun j => w j.unop, fun z hz => ?_⟩
    obtain ⟨b, hb⟩ := hp z
    refine hb.symm.trans (congrArg p ((IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_))
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply Ideal.pow_le_pow_right (Nat.le_succ n)
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, ← he, ← he, hb]
    exact (hz (op n)).trans (w _).symm
  · intro k
    constructor
    · intro x
      obtain ⟨a,rfl⟩ := hq k x
      exact ⟨q (k+1) a, comp (Nat.le_succ k) a⟩
    · intro x hx
      obtain ⟨a,rfl⟩ := hq (k+1) x
      have ha : a ∈ I ^ (k+1) := by
        rw [← hker, RingHom.mem_ker]
        exact (comp (Nat.le_succ k) a).symm.trans (RingHom.mem_ker.mp hx)
      apply mem_nilradical.mpr
      refine ⟨2, ?_⟩
      rw [← map_pow, ← RingHom.mem_ker, hker]
      apply Ideal.pow_le_pow_right (show k+1+1 ≤ (k+1)*2 by omega)
      rw [pow_mul]
      exact Ideal.pow_mem_pow ha 2
end

section
variable {C : Type*} [Category* C] (P : ObjectProperty C)

/-- Restriction is fully faithful if the scalar ring at a missing index
is the compatible limit on the indices lying over it. -/
private theorem restriction_homs (down : ∀ {i j : C}, (i ⟶ j) → P j → P i)
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (hr : ∀ X, Presieve.IsSheafFor (R ⋙ forget CommRingCat) ((cover P down X) : Presieve X))
    {M L : PresheafOfModulesOfCommRing.{u} R} (hL : FiniteCartesian R L) :
    Function.Bijective
      ((PresheafOfModules.pushforward₀OfCommRingCat P.ι R).map (X := M) (Y := L)) := by
  have hl (X : C) := projective_sheafFor L hL (cover P down X) (hr X)
  have ext {X : C} {x y : L.obj (op X)} (h : ∀ {Y : C} (f : Y ⟶ X), P Y →
      L.map f.op x = L.map f.op y) : x = y :=
    (hl X).isSeparatedFor.ext fun {_ f} hf => h f hf
  constructor
  · intro g h e
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ext (X := X.unop)
    intro Y f hf
    have he : g.app (op Y) = h.app (op Y) := congrArg (fun k => k.app (op ⟨Y,hf⟩)) e
    exact (PresheafOfModules.naturality_apply g f.op x).symm.trans
      ((congrArg (fun p => p (M.map f.op x)) he).trans (PresheafOfModules.naturality_apply h f.op x))
  · intro g
    let φ (Y : C) (h : P Y) : M.obj (op Y) ⟶ L.obj (op Y) := g.app (op ⟨Y,h⟩)
    have glue (X : C) (x : M.obj (op X)) :
        ∃ y : L.obj (op X), ∀ {Y : C} (f : Y ⟶ X) (h : P Y), L.map f.op y = φ Y h (M.map f.op x) := by
      let z : Presieve.FamilyOfElements (L.presheaf ⋙ forget AddCommGrpCat)
          ((cover P down X) : Presieve X) := fun Y f h => φ Y h (M.map f.op x)
      apply ExistsUnique.exists (p := z.IsAmalgamation)
      apply hl X
      apply (Presieve.compatible_iff_sieveCompatible _).mpr
      intro Y Z f k h
      let a : (⟨Z, down k h⟩ : P.FullSubcategory) ⟶ ⟨Y, h⟩ := ObjectProperty.homMk k
      exact (congrArg (φ Z _) (M.map_comp_apply f.op k.op x)).trans
        (PresheafOfModules.naturality_apply g a.op (M.map f.op x))
    let app (X : Cᵒᵖ) := fun x => (glue X.unop x).choose
    have ha (X : Cᵒᵖ) (x : M.obj X) {Y : C} (f : Y ⟶ X.unop) (h : P Y) :
        L.map f.op (app X x) = φ Y h (M.map f.op x) := (glue X.unop x).choose_spec f h
    let ψ (X : Cᵒᵖ) : M.obj X ⟶ L.obj X := ModuleCat.ofHom {
      toFun := app X
      map_add' := by
        intro x y
        apply ext (X := X.unop)
        intro Y f h
        rw [ha X _ f h]
        exact (congrArg (φ Y h) (map_add (M.restrictₛₗ f.op) x y)).trans
          ((map_add (φ Y h).hom _ _).trans ((congrArg₂ (· + ·) (ha X x f h).symm (ha X y f h).symm).trans
            (map_add (L.restrictₛₗ f.op) _ _).symm))
      map_smul' := by
        intro a x
        apply ext (X := X.unop)
        intro Y f h
        rw [ha X _ f h, M.map_smul, RingHom.id_apply, L.map_smul, ha X _ f h]
        exact (φ Y h).hom.map_smul _ _ }
    have hn {X Y : Cᵒᵖ} (q : X ⟶ Y) (x : M.obj X) : app Y (M.map q x) = L.map q (app X x) := by
      apply ext (X := Y.unop)
      intro Z f h
      exact (ha Y _ f h).trans ((congrArg (φ Z h) (M.map_comp_apply q f.op x).symm).trans
        (((ha X x (f ≫ q.unop) h).symm).trans (L.map_comp_apply q f.op _)))
    let p : M ⟶ L := { app := ψ, naturality := fun {_ _} q => ModuleCat.hom_ext (LinearMap.ext (hn q)) }
    refine ⟨p, ?_⟩
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (L.map_id_apply _ _).symm.trans ((ha (op X.unop.obj) x (𝟙 _) X.unop.property).trans
      (congrArg (φ X.unop.obj X.unop.property) (M.map_id_apply _ _)))
end

section
variable {K : Type*} [Category* K] (D : K ⥤ CommRingCat.{u})
  (L : ∀ i, Ideal (D.obj i))

private def quotient (hL : ∀ {i j} (t : i ⟶ j), L i ≤ (L j).comap (D.map t).hom) :
    K ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (D.obj i ⧸ L i)
  map t := CommRingCat.ofHom (Ideal.quotientMap _ _ (hL t))
  map_id i := by
    ext x
    change Ideal.quotientMap _ _ (hL (𝟙 i)) (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x
    rw [Ideal.quotientMap_mk, D.map_id]
    rfl
  map_comp {i j k} p q := by
    ext x
    change Ideal.quotientMap _ _ (hL (p ≫ q)) (Ideal.Quotient.mk _ x) =
      Ideal.quotientMap _ _ (hL q) (Ideal.quotientMap _ _ (hL p) (Ideal.Quotient.mk _ x))
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, D.map_comp]
    rfl

end
section
variable [Smooth f]
local notation "J" => (DiagonalChart f × SimplexCategory) × (WithTop ℕ+)ᵒᵈ

private def completed : J ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (i.1.1.completedEnvelope i.1.2.len N)
  map t := CommRingCat.ofHom (DiagonalChart.completedMap N (leOfHom t.1.1) t.1.2)
  map_id i := by
    ext x
    exact congrArg (fun p => p x) ((PrismaticOpen.completedDiagram f N).map_id i.1)
  map_comp p q := by
    ext x
    exact congrArg (fun t => t x) ((PrismaticOpen.completedDiagram f N).map_comp p.1 q.1)

private def level (i : J) (n : WithTop ℕ+) : Ideal ((completed f N).obj i) :=
  WithTop.recTopCoe ⊥ (fun k => (G.I.map (algebraMap A (i.1.1.completedEnvelope i.1.2.len N))) ^ k.val) n

private def kernel (i : J) := level f N i (OrderDual.ofDual i.2)

private theorem maps {i j : J} (t : i ⟶ j) :
    kernel f N i ≤ (kernel f N j).comap ((completed f N).map t).hom := by
  have h : OrderDual.ofDual j.2 ≤ OrderDual.ofDual i.2 := leOfHom t.2
  unfold kernel
  generalize OrderDual.ofDual i.2 = a, OrderDual.ofDual j.2 = b at h ⊢
  induction a using WithTop.recTopCoe with
  | top => exact bot_le
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact (WithTop.not_top_le_coe a h).elim
    | coe b =>
      apply Ideal.map_le_iff_le_comap.mp
      let g := DiagonalChart.completedMap N (leOfHom t.1.1) t.1.2
      have he : g.comp (algebraMap A _) = algebraMap A _ :=
        RingHom.ext (DiagonalChart.completedMap_commutes N (leOfHom t.1.1) t.1.2)
      change ((G.I.map (algebraMap A (i.1.1.completedEnvelope i.1.2.len N))) ^ a.val).map g ≤
        (G.I.map (algebraMap A (j.1.1.completedEnvelope j.1.2.len N))) ^ b.val
      rw [Ideal.map_pow, Ideal.map_map, he]
      exact Ideal.pow_le_pow_right (show b ≤ a from WithTop.coe_le_coe.mp h)

/-- The diagram of power quotients, with the completed chart at infinity. -/
def system := unopUnop _ ⋙ quotient (completed f N) (kernel f N) (maps f N)

local notation "R" => system f N
private def finite : ObjectProperty (J)ᵒᵖ := fun j => OrderDual.ofDual j.unop.2 ≠ ⊤
local notation "P" => finite f
private def infinity : ObjectProperty (J)ᵒᵖ := fun j => OrderDual.ofDual j.unop.2 = ⊤
local notation "Q" => infinity f

/-- The factorization through the completed chart of the same simplex
is terminal, for any choice of the target precision. -/
private theorem top_terminal (Y : (J)ᵒᵖᵒᵖ) :
    ∃ a : CostructuredArrow (ObjectProperty.ι Q).op Y,
      ∀ t, Nonempty (t ⟶ a) ∧ Subsingleton (t ⟶ a) := by
  let j : J := (Y.unop.unop.1, OrderDual.toDual ⊤)
  let X : ObjectProperty.FullSubcategory Q := ⟨op j, rfl⟩
  let q : j ⟶ Y.unop.unop := (𝟙 _, homOfLE (show OrderDual.ofDual Y.unop.unop.2 ≤ ⊤ from le_top))
  let a : CostructuredArrow (ObjectProperty.ι Q).op Y :=
    CostructuredArrow.mk (Y := op X) q.op.op
  refine ⟨a, fun t => ?_⟩
  have he : OrderDual.ofDual t.left.unop.obj.unop.2 = ⊤ := t.left.unop.property
  let g : t.left.unop.obj.unop ⟶ j :=
    (t.hom.unop.unop.1, homOfLE (show (⊤ : WithTop ℕ+) ≤ OrderDual.ofDual t.left.unop.obj.unop.2 from he.ge))
  let p : t.left ⟶ a.left := (ObjectProperty.homMk g.op).op
  constructor
  · refine ⟨CostructuredArrow.homMk p ?_⟩
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)
  · constructor
    intro l r
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unop_inj
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    have eq := (CostructuredArrow.w l).trans (CostructuredArrow.w r).symm
    exact (Category.comp_id _).symm.trans ((congrArg (fun z => z.unop.unop.1) eq).trans
      (Category.comp_id _))

private theorem top_initial : (ObjectProperty.ι Q).op.Initial := by
  constructor
  intro Y
  obtain ⟨a, ha⟩ := top_terminal f Y
  have : Nonempty (CostructuredArrow (ObjectProperty.ι Q).op Y) := ⟨a⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h s t
  exact (h (ha s).1.some).trans (h (ha t).1.some).symm

private theorem extend_top
    (M : ObjectProperty.FullSubcategory (FiniteCartesian ((ObjectProperty.ι Q).op ⋙ R))) :
    ∃ L : ObjectProperty.FullSubcategory (FiniteCartesian R),
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat (ObjectProperty.ι Q) R).obj L.obj ≅ M.obj) := by
  have := top_initial f
  let V := (ObjectProperty.ι Q)
  obtain ⟨L, hL, he⟩ := ChartDescent.extend_of_trivial V R M.property (by
    intro Y F _
    obtain ⟨a, ha⟩ := top_terminal f Y
    refine ⟨F.obj a, fun i => asIso (F.map (ha i).1.some), fun {i j} p => ?_⟩
    exact (F.map_comp p (ha j).1.some).symm.trans (congrArg F.map ((ha i).2.elim _ _)))
  exact ⟨⟨L, hL⟩, he⟩

private theorem down {i j : (J)ᵒᵖ} (p : i ⟶ j) (h : (P) j) : (P) i := by
  have he : OrderDual.ofDual i.unop.2 ≤ OrderDual.ofDual j.unop.2 := leOfHom p.unop.2
  exact fun ht => h (top_le_iff.mp (ht.ge.trans he))

local notation "K" => DiagonalChart f × SimplexCategory
private def index (b : K) (m : WithTop ℕ+) : (J)ᵒᵖ := op (b, OrderDual.toDual m)

private def vert (b : K) {m n : WithTop ℕ+} (h : m ≤ n) : index f b m ⟶ index f b n :=
  (show (b, OrderDual.toDual n) ⟶ (b, OrderDual.toDual m) from (𝟙 b, homOfLE h)).op

private theorem vert_mk (b : K) {m n : WithTop ℕ+} (h : m ≤ n)
    (x : b.1.completedEnvelope b.2.len N) :
    (R).map (vert f b h).op (Ideal.Quotient.mk (kernel f N (index f b n).unop) x) =
      Ideal.Quotient.mk (kernel f N (index f b m).unop) x := by
  exact congrArg (Ideal.Quotient.mk (kernel f N (index f b m).unop))
    (congrArg (fun z => z x) ((PrismaticOpen.completedDiagram f N).map_id b))

private theorem power_sieve_top (b : K) :
    Presieve.IsSheafFor ((R) ⋙ forget CommRingCat)
      ((cover (P) (down f) (index f b ⊤)) : Presieve (index f b ⊤)) := by
  let S := b.1.completedEnvelope b.2.len N
  let I := G.I.map (algebraMap A S)
  have : IsAdicComplete I S := complete f N b.1 b.2.len
  let v (n : ℕ+) := vert f b (show (n : WithTop ℕ+) ≤ ⊤ from le_top)
  refine power_cover (R) (cover (P) (down f) (index f b ⊤)) I
    (fun n => index f b n) v (fun i => WithTop.coe_ne_top) ?_ ?_
    (Ideal.Quotient.mk (⊥ : Ideal S)) (Ideal.Quotient.mk_surjective (I := (⊥ : Ideal S)))
    (fun n => Ideal.Quotient.mk (I ^ n.val)) (fun n => Ideal.Quotient.mk_surjective (I := I ^ n.val))
    (fun n => Ideal.mk_ker (I := I ^ n.val))
    (fun n => vert_mk f N b (show (n : WithTop ℕ+) ≤ ⊤ from le_top))
  · intro Y g h
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show OrderDual.ofDual Y.unop.2 ≠ ⊤ from h)
    let k : Y ⟶ index f b i :=
      (show (index f b i).unop ⟶ Y.unop from (g.unop.1, homOfLE hi.ge)).op
    refine ⟨i, k, ?_⟩
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
  · intro i j h
    refine ⟨vert f b (WithTop.coe_le_coe.mpr h), ?_⟩
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)

private theorem power_sieve (X : (J)ᵒᵖ) :
    Presieve.IsSheafFor ((R) ⋙ forget CommRingCat) ((cover (P) (down f) X) : Presieve X) := by
  by_cases h : (P) X
  · intro s hs
    refine ⟨s (𝟙 X) h, ?_, fun y hy => ?_⟩
    · intro Y g hg
      exact (hs.to_sieveCompatible (𝟙 X) g h).symm.trans
        (congrArg (fun p : Y ⟶ X => s p hg) (Category.comp_id _))
    · exact (ConcreteCategory.congr_hom ((R).map_id (op X)) y).symm.trans (hy (𝟙 X) h)
  · have he : X = index f X.unop.1 ⊤ :=
      congrArg op (Prod.ext rfl (congrArg OrderDual.toDual (not_not.mp h)))
    exact he.symm ▸ power_sieve_top f N X.unop.1

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The map on hom sets for finite powers
is bijective. This is the morphism part of adic completeness. -/
private theorem finite_homs
    (M L : ObjectProperty.FullSubcategory (FiniteCartesian R)) :
    Function.Bijective ((PresheafOfModules.pushforward₀OfCommRingCat (ObjectProperty.ι P) R).map
      (X := M.obj) (Y := L.obj)) := by
  exact restriction_homs (P) (down f) R (power_sieve f N) L.property

private def sequence (b : K) : Stages (P) (index f b ⊤) where
  U n := ⟨index f b n.succPNat, WithTop.coe_ne_top⟩
  v n := vert f b (show (n.succPNat : WithTop ℕ+) ≤ ⊤ from le_top)
  t k := ObjectProperty.homMk (vert f b (WithTop.coe_le_coe.mpr
    (show k.succPNat ≤ (k+1).succPNat from Nat.le_succ _)))
  w _ := Quiver.Hom.unop_inj (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))
  mono _ := by
    constructor
    intro Z a a' h
    apply Quiver.Hom.unop_inj
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact (Category.id_comp _).symm.trans ((congrArg (fun p => p.unop.1) h).trans
      (Category.id_comp _))
  cof := by
    intro Y g h
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show OrderDual.ofDual Y.unop.2 ≠ ⊤ from h)
    have hh : OrderDual.ofDual Y.unop.2 ≤ (i.natPred.succPNat : WithTop ℕ+) := by
      rw [PNat.succPNat_natPred]
      exact hi.ge
    let k : Y ⟶ index f b i.natPred.succPNat :=
      (show (index f b i.natPred.succPNat).unop ⟶ Y.unop from (g.unop.1, homOfLE hh)).op
    refine ⟨i.natPred, ObjectProperty.homMk k, ?_⟩
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)

private theorem complete_value (b : K)
    (Y : ObjectProperty.FullSubcategory (FiniteCartesian ((ObjectProperty.ι P).op ⋙ R))) :
    Nonempty (LocalValue («P» := (P)) («R» := (R)) Y.obj (index f b ⊤)) := by
  let S := b.1.completedEnvelope b.2.len N
  let I := G.I.map (algebraMap A S)
  have : IsAdicComplete I S := complete f N b.1 b.2.len
  let U := sequence f b
  obtain ⟨⟨h⟩, hn⟩ := power_limit (cone (R) U) I
    (Ideal.Quotient.mk (⊥ : Ideal S)) (Ideal.Quotient.mk_surjective (I := (⊥ : Ideal S)))
    (fun n => Ideal.Quotient.mk (I ^ (n+1))) (fun n => Ideal.Quotient.mk_surjective (I := I ^ (n+1)))
    (fun n => Ideal.mk_ker (I := I ^ (n+1)))
    (fun n => vert_mk f N b (show (n.succPNat : WithTop ℕ+) ≤ ⊤ from le_top))
  refine value_top U h ?_ Y.property
  intro k
  have hk := hn k
  rw [ring_step] at hk
  exact hk

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Take the projective limit at each
completed chart and recover the finite values via base change. -/
private theorem extend_finite
    (Y : ObjectProperty.FullSubcategory (FiniteCartesian ((ObjectProperty.ι P).op ⋙ R))) :
    ∃ M : ObjectProperty.FullSubcategory (FiniteCartesian R),
      Nonempty ((PresheafOfModules.pushforward₀OfCommRingCat (ObjectProperty.ι P) R).obj M.obj ≅ Y.obj) := by
  have hh (X : (J)ᵒᵖ) : Nonempty (LocalValue («P» := (P)) («R» := (R)) Y.obj X) := by
    by_cases h : (P) X
    · exact present_value Y.property h
    · have he : X = index f X.unop.1 ⊤ :=
        congrArg op (Prod.ext rfl (congrArg OrderDual.toDual (not_not.mp h)))
      exact he.symm ▸ complete_value f N X.unop.1 Y
  exact from_local (down f) (power_sieve f N) (fun X => (hh X).some)

/-- Projection of the completed ring to the indicated quotient. -/
def projection (i : J) : i.1.1.completedEnvelope i.1.2.len N →+* (R).obj (op (op i)) :=
  Ideal.Quotient.mk (kernel f N i)

/-- Projections are surjective at all levels, including infinity. -/
theorem projection_surjective (i : J) : Function.Surjective (projection f N i) :=
  Ideal.Quotient.mk_surjective (I := kernel f N i)

/-- At infinity the projection has trivial kernel. -/
theorem ker_top (i : J) (h : OrderDual.ofDual i.2 = ⊤) :
    RingHom.ker (projection f N i) = ⊥ := by
  refine (Ideal.mk_ker (I := kernel f N i)).trans ?_
  rw [kernel, h]
  rfl

/-- At a positive level the kernel is the corresponding power of the base ideal. -/
theorem ker_finite (i : J) (k : ℕ+) (h : OrderDual.ofDual i.2 = (k : WithTop ℕ+)) :
    RingHom.ker (projection f N i) =
      (G.I.map (algebraMap A (i.1.1.completedEnvelope i.1.2.len N))) ^ k.val := by
  refine (Ideal.mk_ker (I := kernel f N i)).trans ?_
  rw [kernel, h]
  rfl

/-- The quotient projections commute with the completed chart maps. -/
theorem projection_natural {i j : J} (t : i ⟶ j) :
    ((R).map t.op.op).hom.comp (projection f N i) =
      (projection f N j).comp (DiagonalChart.completedMap N (leOfHom t.1.1) t.1.2) :=
  Ideal.quotientMap_comp_mk (maps f N t)

/-- Restriction to either the finite stages or the completed charts gives an equivalence. -/
theorem restriction (T : ObjectProperty (J)ᵒᵖ)
    (hT : T = (fun j => OrderDual.ofDual j.unop.2 ≠ ⊤) ∨
          T = (fun j => OrderDual.ofDual j.unop.2 = ⊤)) :
    ∃ e : ObjectProperty.FullSubcategory (FiniteCartesian R) ≌
      ObjectProperty.FullSubcategory (FiniteCartesian (T.ι.op ⋙ R)),
      Nonempty (e.functor ⋙ ObjectProperty.ι (FiniteCartesian (T.ι.op ⋙ R)) ≅
        (ObjectProperty.ι (FiniteCartesian R)) ⋙ PresheafOfModules.pushforward₀OfCommRingCat T.ι R) := by
  refine restriction_equiv_of_bijective T.ι R (ObjectProperty.ι (FiniteCartesian R)) (fun E => E.property) ?_ ?_
  · rcases hT with rfl | rfl
    · exact finite_homs f N
    · have := top_initial f
      intro M L
      exact restriction_bijective (ObjectProperty.ι Q) R (M' := L.obj) M.property
  rcases hT with rfl | rfl
  · exact extend_finite f N
  · exact extend_top f N

end
end AdicDiagram

end Masullo.ADIV
