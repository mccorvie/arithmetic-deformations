module

public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Morphisms of diagrams over complete rings can be glued
from all positive orders. Only the target needs to be finite projective.
The filtration need not consist of powers of a single ideal. -/

public section
noncomputable section
namespace Masullo.ADIV
open CategoryTheory Opposite ModuleCat ChartDescent
open scoped TensorProduct
universe u v w

namespace TaylorTower
section Scalars
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}

private theorem gen_add (p : A →+* C) (x y : M) :
    gen p (x + y) = gen p x + gen p y :=
  ((extendRestrictScalarsAdj p).unit.app M).hom.map_add _ _

private theorem gen_smul (p : A →+* C) (a : A) (x : M) :
    gen p (a • x) = p a • gen p x :=
  ((extendRestrictScalarsAdj p).unit.app M).hom.map_smul _ _

private theorem gen_surjective (p : A →+* C) (hp : Function.Surjective p) :
    Function.Surjective (gen p (M := M)) := by
  let _ := p.toAlgebra
  intro z
  change TensorProduct A C M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, gen_add p a b⟩
  | tmul c m =>
    obtain ⟨a, rfl⟩ := hp c
    refine ⟨a • m, (gen_smul p a m).trans ?_⟩
    rw [gen, extendRestrictScalarsAdj_unit_app_apply]
    exact (TensorProduct.smul_tmul' (p a) (1 : C) m).trans (by rw [smul_eq_mul, mul_one])

/-- A linear functional descends along scalar extension. -/
private theorem coord_congr (p : A →+* C) (d : M ⟶ ModuleCat.of A A)
    {x y : M} (h : gen p x = gen p y) : p (d x) = p (d y) := by
  let b : M ⟶ (restrictScalars p).obj (ModuleCat.of C C) :=
    ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj (ModuleCat.of C C))
      { toFun z := p (d z)
        map_add' z w := (congrArg p (d.hom.map_add z w)).trans (map_add p _ _)
        map_smul' a z := (congrArg p (d.hom.map_smul a z)).trans (map_mul p _ _) }
  let e := (extendRestrictScalarsAdj p).homEquiv M (ModuleCat.of C C)
  have hb (z : M) : e.symm b (gen p z) = p (d z) :=
    congrArg (fun f => f z) (e.apply_symm_apply b)
  exact (hb x).symm.trans ((congrArg (e.symm b) h).trans (hb y))

/-- Restriction on scalar extensions around a commutative square. -/
private theorem square_map (p : A →+* C) (q : B →+* D) (r : A →+* B) (s : C →+* D)
    (h : s.comp p = q.comp r) (f : M ⟶ (restrictScalars r).obj N) :
    ∃ g : (extendScalars p).obj M ⟶ (restrictScalars s).obj ((extendScalars q).obj N),
      ∀ x, g (gen p x) = gen q (M := N) (f x) := by
  let L := (restrictScalars s).obj ((extendScalars q).obj N)
  let b : M ⟶ (restrictScalars p).obj L :=
    ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj L)
      { toFun x := gen q (M := N) (f x)
        map_add' x y := (congrArg (gen q (M := N)) (f.hom.map_add x y)).trans (gen_add q _ _)
        map_smul' a x := by
          have ha : s (p a) = q (r a) := DFunLike.congr_fun h a
          have hf : f (a • x) = r a • (f x : N) := f.hom.map_smul a x
          change gen q (M := N) (f (a • x)) = s (p a) • gen q (M := N) (f x)
          rw [hf, ha]
          exact gen_smul q (M := N) (r a) (f x) }
  let e := (extendRestrictScalarsAdj p).homEquiv M L
  exact ⟨e.symm b, fun x => congrArg (fun f => f x) (e.apply_symm_apply b)⟩

end Scalars

section Completeness
variable {A : Type u} [CommRing A] {C : ℕ+ → Type u} [∀ n, CommRing (C n)]
  {M : ModuleCat.{u} A} (p : ∀ n, A →+* C n)

private theorem separated_module (sep : ∀ a b : A, (∀ n, p n a = p n b) → a = b)
    (hf : Module.Finite A M ∧ Module.Projective A M)
    (x y : M) (h : ∀ n, gen (p n) x = gen (p n) y) : x = y := by
  obtain ⟨h₁,h₂⟩ := hf
  obtain ⟨k,b,d,hd⟩ := dual_frame M
  have he (j : Fin k) : (d j x : A) = d j y :=
    sep _ _ (fun n => coord_congr (p n) (d j) (h n))
  exact (hd x).symm.trans ((Finset.sum_congr rfl fun j _ =>
    congrArg (fun z : A => z • b j) (he j)).trans (hd y))

private theorem complete_module
    (glue : ∀ a : ℕ+ → A, (∀ m n, m ≤ n → p m (a n) = p m (a m)) →
      ∃ z, ∀ n, p n z = p n (a n))
    (hf : Module.Finite A M ∧ Module.Projective A M)
    (x : ℕ+ → M) (h : ∀ m n, m ≤ n → gen (p m) (x n) = gen (p m) (x m)) :
    ∃ y : M, ∀ n, gen (p n) y = gen (p n) (x n) := by
  obtain ⟨h₁,h₂⟩ := hf
  obtain ⟨k,b,d,hd⟩ := dual_frame M
  choose a ha using fun j => glue (fun n => d j (x n))
    (fun m n hmn => coord_congr (p m) (d j) (h m n hmn))
  refine ⟨∑ j, a j • b j, fun n => ?_⟩
  have e (z : Fin k → A) :
      gen (p n) (∑ j, z j • b j) = ∑ j, p n (z j) • gen (p n) (b j) :=
    (map_sum ((extendRestrictScalarsAdj (p n)).unit.app M).hom (fun j => z j • b j) _).trans
      (Finset.sum_congr rfl fun j _ => gen_smul _ _ _)
  rw [e]
  exact (Finset.sum_congr rfl fun j _ =>
    congrArg (fun c : C n => c • gen (p n) (b j)) (ha j n)).trans
      ((e (fun j => d j (x n))).symm.trans (congrArg (gen (p n)) (hd (x n))))

end Completeness
end TaylorTower

variable {J : Type v} [Category.{w} J]
local notation "K" => J × ℕ+ᵒᵈ
local notation "at₀" i:max => op (op i)

/-- A diagram of complete rings with positive quotient projections, natural
for simultaneous changes of object and order. Completeness is expressed
using arbitrary representatives of the residues. -/
structure TaylorTower (R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}) (S : Kᵒᵖᵒᵖ ⥤ CommRingCat.{u}) where
  q (i : K) : R.obj (at₀ i.1) →+* S.obj (at₀ i)
  natural {i j : K} (t : i ⟶ j) :
    (S.map t.op.op).hom.comp (q i) = (q j).comp (R.map t.1.op.op).hom
  onto (i : K) : Function.Surjective (q i)
  sep (i : J) (a b : R.obj (at₀ i)) :
    (∀ n : ℕ+, q (i, OrderDual.toDual n) a = q (i, OrderDual.toDual n) b) → a = b
  glue (i : J) (a : ℕ+ → R.obj (at₀ i)) :
    (∀ m n, m ≤ n → q (i, OrderDual.toDual m) (a n) = q (i, OrderDual.toDual m) (a m)) →
    ∃ z : R.obj (at₀ i), ∀ n : ℕ+, q (i, OrderDual.toDual n) z = q (i, OrderDual.toDual n) (a n)

namespace TaylorTower
variable {R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {S : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
  (P : TaylorTower R S)

section Reduction
variable (M : PresheafOfModulesOfCommRing.{u} R)

/-- The module of residues at a given chart and order. -/
@[expose] def value (i : K) : ModuleCat.{u} (S.obj (at₀ i)) :=
  (extendScalars (P.q i)).obj (M.obj (at₀ i.1))

/-- Restriction on the quotient is characterized by its values on residues. -/
theorem restriction {i j : K} (t : i ⟶ j) :
    ∃ g : P.value M i ⟶ (restrictScalars (S.map t.op.op).hom).obj (P.value M j),
      ∀ x : M.obj (at₀ i.1), g (gen (P.q i) x) =
        gen (P.q j) (M := M.obj (at₀ j.1)) (M.map t.1.op.op x) :=
  square_map (P.q i) (P.q j) (R.map t.1.op.op).hom (S.map t.op.op).hom
    (P.natural t) (M.map t.1.op.op)

/-- Scalar extension with its restriction along every arrow of the tower. -/
@[expose] def reduced : PresheafOfModulesOfCommRing.{u} S where
  obj i := P.value M i.unop.unop
  map t := (P.restriction M t.unop.unop).choose
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := gen_surjective (M := M.obj (at₀ i.unop.unop.1)) _ (P.onto i.unop.unop) z
    exact ((P.restriction M (𝟙 i.unop.unop)).choose_spec x).trans
      (congrArg (gen (P.q i.unop.unop) (M := M.obj (at₀ i.unop.unop.1))) (M.map_id_apply _ x))
  map_comp {i j k} t u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := gen_surjective (M := M.obj (at₀ i.unop.unop.1)) _ (P.onto i.unop.unop) z
    let f := t.unop.unop
    let g := u.unop.unop
    exact ((P.restriction M (f ≫ g)).choose_spec x).trans
      ((congrArg (gen (P.q k.unop.unop) (M := M.obj (at₀ k.unop.unop.1)))
        (M.map_comp_apply f.1.op.op g.1.op.op x)).trans
        (((P.restriction M g).choose_spec (M.map f.1.op.op x)).symm.trans
          (congrArg (P.restriction M g).choose ((P.restriction M f).choose_spec x).symm)))

/-- Projection of a section of the completed module to one positive order. -/
@[expose] def residue (i : K) (x : M.obj (at₀ i.1)) : (P.reduced M).obj (at₀ i) :=
  gen (P.q i) x

theorem residue_onto (i : K) : Function.Surjective (P.residue M i) :=
  gen_surjective _ (P.onto i)

theorem map_residue {i j : K} (t : i ⟶ j) (x : M.obj (at₀ i.1)) :
    (P.reduced M).map t.op.op (P.residue M i x) = P.residue M j (M.map t.1.op.op x) :=
  (P.restriction M t).choose_spec x

variable {M} {N : PresheafOfModulesOfCommRing.{u} R}

private theorem component_residue (f : M ⟶ N) (i : K) (x : M.obj (at₀ i.1)) :
    (extendScalars (P.q i)).map (f.app (at₀ i.1)) (P.residue M i x) =
      P.residue N i (f.app (at₀ i.1) x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj (P.q i)).unit.naturality
    (f.app (at₀ i.1))).symm

/-- Simultaneous reduction of presheaves and their maps at all positive orders. -/
@[expose] def reduction : PresheafOfModulesOfCommRing.{u} R ⥤ PresheafOfModulesOfCommRing.{u} S where
  obj := P.reduced
  map {M N} f :=
    { app := fun i => (extendScalars (P.q i.unop.unop)).map (f.app (at₀ i.unop.unop.1))
      naturality := by
        intro i j t
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := P.residue_onto M i.unop.unop z
        let g := t.unop.unop
        exact (congrArg ((extendScalars (P.q j.unop.unop)).map (f.app (at₀ j.unop.unop.1)))
            (P.map_residue M g x)).trans
          ((P.component_residue f _ _).trans
            ((congrArg (P.residue N j.unop.unop) (PresheafOfModules.naturality_apply f g.1.op.op x)).trans
              ((P.map_residue N g _).symm.trans
                (congrArg ((P.reduced N).map t) (P.component_residue f _ x).symm)))) }
  map_id M := PresheafOfModules.hom_ext fun i => (extendScalars (P.q i.unop.unop)).map_id _
  map_comp f g := PresheafOfModules.hom_ext fun i => (extendScalars (P.q i.unop.unop)).map_comp _ _

theorem reduction_map_residue (f : M ⟶ N) (i : K) (x : M.obj (at₀ i.1)) :
    (P.reduction.map f).app (at₀ i) (P.residue M i x) =
      P.residue N i (f.app (at₀ i.1) x) :=
  P.component_residue f i x

end Reduction

section Lifting
variable {M N : PresheafOfModulesOfCommRing.{u} R}
local notation "idx" i:max n:max => (i, OrderDual.toDual (n : ℕ+))

/-- Positive orders jointly detect equality of sections of finite projectives. -/
theorem residue_ext (hN : FiniteCartesian R N) (i : J) (x y : N.obj (at₀ i))
    (h : ∀ n : ℕ+, P.residue N (idx i n) x = P.residue N (idx i n) y) : x = y :=
  separated_module (A := R.obj (at₀ i)) (C := fun n => S.obj (at₀ (idx i n)))
    (fun n => P.q (idx i n)) (P.sep i) (hN.1 (at₀ i)) x y h

private theorem transition (f : P.reduced M ⟶ P.reduced N)
    {i j : K} (t : i ⟶ j) {x : M.obj (at₀ i.1)} {y : N.obj (at₀ i.1)}
    (h : P.residue N i y = f.app (at₀ i) (P.residue M i x)) :
    P.residue N j (N.map t.1.op.op y) = f.app (at₀ j) (P.residue M j (M.map t.1.op.op x)) :=
  (P.map_residue N t y).symm.trans ((congrArg ((P.reduced N).map t.op.op) h).trans
    ((PresheafOfModules.naturality_apply f t.op.op _).symm.trans
      (congrArg (f.app (at₀ j)) (P.map_residue M t x))))

private theorem lift_element (hN : FiniteCartesian R N) (f : P.reduced M ⟶ P.reduced N)
    (i : J) (x : M.obj (at₀ i)) :
    ∃ y : N.obj (at₀ i), ∀ n : ℕ+, P.residue N (idx i n) y =
      f.app (at₀ (idx i n)) (P.residue M (idx i n) x) := by
  choose a ha using fun n : ℕ+ =>
    P.residue_onto N (idx i n) (f.app (at₀ (idx i n)) (P.residue M (idx i n) x))
  have h (m n : ℕ+) (hmn : m ≤ n) :
      P.residue N (idx i m) (a n) = P.residue N (idx i m) (a m) := by
    let t : idx i n ⟶ idx i m := (𝟙 i, homOfLE (OrderDual.toDual_le_toDual.mpr hmn))
    exact (congrArg (P.residue N (idx i m)) (N.map_id_apply (at₀ i) (a n)).symm).trans
      ((P.transition f t (ha n)).trans
        ((congrArg (fun z => f.app (at₀ (idx i m)) (P.residue M (idx i m) z))
          (M.map_id_apply (at₀ i) x)).trans (ha m).symm))
  obtain ⟨y, hy⟩ := complete_module (A := R.obj (at₀ i))
    (C := fun n => S.obj (at₀ (idx i n))) (fun n => P.q (idx i n))
    (P.glue i) (hN.1 (at₀ i)) a h
  exact ⟨y, fun n => (hy n).trans (ha n)⟩

private theorem lift_component (hN : FiniteCartesian R N) (f : P.reduced M ⟶ P.reduced N)
    (i : J) :
    ∃ g : M.obj (at₀ i) ⟶ N.obj (at₀ i), ∀ (n : ℕ+) (x : M.obj (at₀ i)),
      P.residue N (idx i n) (g x) = f.app (at₀ (idx i n)) (P.residue M (idx i n) x) := by
  choose g hg using P.lift_element hN f i
  have hadd (x y : M.obj (at₀ i)) : g (x + y) = g x + g y := by
    refine P.residue_ext hN i _ _ fun n => ?_
    let j := idx i n
    exact (hg (x + y) n).trans
      ((congrArg (f.app (at₀ j)) (gen_add (P.q j) x y)).trans
        (((f.app (at₀ j)).hom.map_add _ _).trans
          ((congrArg₂ (· + ·) (hg x n).symm (hg y n).symm).trans (gen_add _ _ _).symm)))
  have hsmul (a : R.obj (at₀ i)) (x : M.obj (at₀ i)) : g (a • x) = a • g x := by
    refine P.residue_ext hN i _ _ fun n => ?_
    let j := idx i n
    exact (hg (a • x) n).trans
      ((congrArg (f.app (at₀ j)) (gen_smul (P.q j) a x)).trans
        (((f.app (at₀ j)).hom.map_smul (P.q j a) _).trans
          ((congrArg (fun z : (P.reduced N).obj (at₀ j) => P.q j a • z)
            (hg x n).symm).trans (gen_smul _ _ _).symm)))
  exact ⟨ModuleCat.ofHom (X := M.obj (at₀ i)) (Y := N.obj (at₀ i))
    { toFun := g, map_add' := hadd, map_smul' := hsmul }, fun n x => hg x n⟩

/-- For morphisms into finite projectives every compatible system lifts uniquely. -/
theorem map_bijective (hN : FiniteCartesian R N) :
    Function.Bijective (P.reduction.map (X := M) (Y := N)) := by
  constructor
  · intro g g' he
    apply PresheafOfModules.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine P.residue_ext hN i.unop.unop _ _ fun n => ?_
    let j := idx i.unop.unop n
    exact (P.reduction_map_residue g j x).symm.trans
      ((congrArg (fun f : P.reduced M ⟶ P.reduced N =>
        f.app (at₀ j) (P.residue M j x)) he).trans (P.reduction_map_residue g' j x))
  · intro f
    choose g hg using P.lift_component hN f
    have nat {i j : Jᵒᵖᵒᵖ} (t : i ⟶ j) :
        M.map t ≫ (restrictScalars (R.map t).hom).map (g j.unop.unop) =
          g i.unop.unop ≫ N.map t := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine P.residue_ext hN j.unop.unop _ _ fun n => ?_
      let u : idx i.unop.unop n ⟶ idx j.unop.unop n := (t.unop.unop, 𝟙 _)
      exact (hg j.unop.unop n (M.map t x)).trans (P.transition f u (hg i.unop.unop n x)).symm
    let G : M ⟶ N := { app := fun i => g i.unop.unop, naturality := nat }
    refine ⟨G, PresheafOfModules.hom_ext fun i => ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := P.residue_onto M i.unop.unop z
    exact (P.reduction_map_residue G i.unop.unop x).trans (hg i.unop.unop.1 (OrderDual.ofDual i.unop.unop.2) x)


/-- Gluing isomorphisms amounts to gluing both morphisms and detecting
their two inverse identities in all positive quotients. -/
theorem mapIso_bijective (hM : FiniteCartesian R M) (hN : FiniteCartesian R N) :
    Function.Bijective (P.reduction.mapIso (X := M) (Y := N)) := by
  constructor
  · intro e e' h
    exact Iso.ext ((P.map_bijective hN).injective (congrArg Iso.hom h))
  · intro f
    obtain ⟨g, hg⟩ := (P.map_bijective (M := M) hN).surjective f.hom
    obtain ⟨g', hg'⟩ := (P.map_bijective (M := N) hM).surjective f.inv
    have h : g ≫ g' = 𝟙 M := (P.map_bijective hM).injective (by
      rw [Functor.map_comp, hg, hg', f.hom_inv_id, P.reduction.map_id])
    have h' : g' ≫ g = 𝟙 N := (P.map_bijective hN).injective (by
      rw [Functor.map_comp, hg, hg', f.inv_hom_id, P.reduction.map_id])
    exact ⟨⟨g, g', h, h'⟩, Iso.ext hg⟩

/-- Full faithfulness on morphisms, with arbitrary source. -/
@[expose] def homEquiv (hN : FiniteCartesian R N) :
    (M ⟶ N) ≃ (P.reduced M ⟶ P.reduced N) :=
  Equiv.ofBijective _ (P.map_bijective hN)

/-- Isomorphisms of finite cartesian diagrams correspond to natural
isomorphisms of their entire quotient diagrams. -/
@[expose] def isoEquiv (hM : FiniteCartesian R M) (hN : FiniteCartesian R N) :
    (M ≅ N) ≃ (P.reduced M ≅ P.reduced N) :=
  Equiv.ofBijective _ (P.mapIso_bijective hM hN)

/-- Pull a natural family of scalar-extension identifications into an
isomorphism of presheaves on the full tower. -/
@[expose] def evaluationIso {L : PresheafOfModulesOfCommRing.{u} S}
    (e : ∀ i : K, (extendScalars (P.q i)).obj (M.obj (at₀ i.1)) ≅ L.obj (at₀ i))
    (he : ∀ {i j : K} (t : i ⟶ j) (x : M.obj (at₀ i.1)),
      L.map t.op.op ((e i).hom (P.residue M i x)) =
        (e j).hom (P.residue M j (M.map t.1.op.op x))) :
    P.reduced M ≅ L := by
  refine PresheafOfModules.isoMk (fun i => e i.unop.unop) ?_
  intro i j t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := P.residue_onto M i.unop.unop z
  exact (congrArg (e j.unop.unop).hom (P.map_residue M t.unop.unop x)).trans
    (he t.unop.unop x).symm

/-- Cartesianity is preserved for every arrow, by comparing the two
iterated extensions of scalars along its commutative square. -/
theorem finiteCartesian (hM : FiniteCartesian R M) : FiniteCartesian S (P.reduced M) := by
  refine ⟨fun i => extend_finite (P.q i.unop.unop) (Iso.refl _)
    (hM.1 (at₀ i.unop.unop.1)), ?_⟩
  intro i j t
  let g := t.unop.unop
  let r := (R.map g.1.op.op).hom
  let q := P.q j.unop.unop
  let p := P.q i.unop.unop
  let s := (S.map t).hom
  let L := M.obj (at₀ i.unop.unop.1)
  have h := hM.2 g.1.op.op
  obtain ⟨a, ha⟩ := comp_iso p s (q.comp r) (P.natural g) (M := L) (Iso.refl _)
  obtain ⟨b, hb⟩ := comp_iso r q (q.comp r) rfl (asIso (chartPullback R M g.1.op.op))
  suffices a.hom ≫ chartPullback S (P.reduced M) t = b.hom from
    @IsIso.of_isIso_fac_left _ _ _ _ _ a.hom _ b.hom a.isIso_hom b.isIso_hom this
  apply gen_ext_iso (f := q.comp r) (M := L) (Iso.refl _)
  intro x
  have hc : b.hom (gen (q.comp r) x) = P.residue M j.unop.unop (M.map g.1.op.op x) :=
    (hb x).trans (congrArg (P.residue M j.unop.unop) (chartPullback_one_tmul R M g.1.op.op x))
  exact (congrArg (chartPullback S (P.reduced M) t) (ha x)).trans
    ((chartPullback_one_tmul S (P.reduced M) t (P.residue M i.unop.unop x)).trans
      ((P.map_residue M g x).trans hc.symm))

/-- As a functor on finite cartesian presheaves, simultaneous reduction is
fully faithful. -/
def fullyFaithful :
    (ObjectProperty.ι (FiniteCartesian R) ⋙ P.reduction).FullyFaithful where
  preimage {X Y} f := ObjectProperty.homMk
    ((P.homEquiv (M := X.obj) Y.property).symm f)
  map_preimage {X Y} f := (P.homEquiv (M := X.obj) Y.property).apply_symm_apply f
  preimage_map {X Y} f := ObjectProperty.hom_ext _
    ((P.homEquiv (M := X.obj) Y.property).symm_apply_apply f.hom)

end Lifting

section Change
variable {S' : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}} (Q : TaylorTower R S')
  (e : ∀ i : J × ℕ+ᵒᵈ, S.obj (op (op i)) ≃+* S'.obj (op (op i)))

/-- An identification of two presentations of the same quotients is
automatically natural, since the projections are surjective. -/
@[expose] def change (he : ∀ i, (e i).toRingHom.comp (P.q i) = Q.q i) :
    (S ⋙ forget₂ _ RingCat) ⟶ (S' ⋙ forget₂ _ RingCat) where
  app i := RingCat.ofHom (e i.unop.unop).toRingHom
  naturality {i j} t := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := P.onto i.unop.unop y
    let g := t.unop.unop
    exact (congrArg (e j.unop.unop) (DFunLike.congr_fun (P.natural g) x)).trans
      ((DFunLike.congr_fun (he j.unop.unop) ((R.map g.1.op.op).hom x)).trans
        ((DFunLike.congr_fun (Q.natural g) x).symm.trans
          (congrArg (S'.map t).hom (DFunLike.congr_fun (he i.unop.unop) x).symm)))

private theorem change_component {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (p : A →+* B) (q : A →+* C) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (a : B ≃+* C) (ha : a.toRingHom.comp p = q) (M : ModuleCat.{u} A) :
    ∃ l : (extendScalars p).obj M ≅
        (restrictScalars a.toRingHom).obj ((extendScalars q).obj M),
      ∀ x : M, l.hom (gen p x) = gen q x := by
  have hb : a.symm.toRingHom.comp q = p := by
    apply RingHom.ext
    intro x
    exact (congrArg a.symm (DFunLike.congr_fun ha x).symm).trans (a.symm_apply_apply _)
  obtain ⟨f, hf⟩ := square_map (M := M) (N := M) p q (RingHom.id A) a.toRingHom
    ha ((restrictScalarsId' _ rfl).inv.app M)
  obtain ⟨g, hg⟩ := square_map (M := M) (N := M) q p (RingHom.id A) a.symm.toRingHom
    hb ((restrictScalarsId' _ rfl).inv.app M)
  have hi : IsIso f := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · have hleft (y : (extendScalars p).obj M) : g (f y) = y := by
        obtain ⟨x, rfl⟩ := gen_surjective _ hp y
        exact (congrArg g (hf x)).trans (hg x)
      intro x y h
      exact (hleft x).symm.trans ((congrArg g h).trans (hleft y))
    · intro y
      obtain ⟨x, rfl⟩ := gen_surjective (M := M) _ hq y
      exact ⟨gen p x, hf x⟩
  exact ⟨asIso f, hf⟩

/-- The two scalar extensions agree after identifying their quotient rings.
The comparison sends every projected vector to the same projected vector. -/
theorem changeIso_exists (he : ∀ i, (e i).toRingHom.comp (P.q i) = Q.q i)
    (M : PresheafOfModulesOfCommRing.{u} R) :
    ∃ l : P.reduced M ≅ (PresheafOfModules.restrictScalars (P.change Q e he)).obj (Q.reduced M),
      ∀ (i : K) (x : M.obj (at₀ i.1)), l.hom.app (at₀ i) (P.residue M i x) = Q.residue M i x := by
  choose a ha using fun i : K => change_component (P.q i) (Q.q i) (P.onto i)
    (Q.onto i) (e i) (he i) (M.obj (at₀ i.1))
  refine ⟨P.evaluationIso (M := M) (L :=
    (PresheafOfModules.restrictScalars (P.change Q e he)).obj (Q.reduced M))
      a ?_, ha⟩
  intro i j t x
  exact (congrArg ((Q.reduced M).map t.op.op) (ha i x)).trans
    ((Q.map_residue M t x).trans (ha j _).symm)

end Change
end TaylorTower
end Masullo.ADIV
