module

public import Masullo.PartIV.Chapter2.PullbackModule
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! Generic groupoid and moduli-diagram constructions for Complete Part IV, Chapter 2,
§§IV.2.2.1–IV.2.2.2 (pp. 413–414):
* `Vect C r`: the groupoid `Vect_r(C)` of finite projective `C`-modules of constant rank `r`
  and their isomorphisms, equivalent to a point when `C` is the zero ring.
* `PiGroupoid`, `HomotopyEqualizer` (`Eq^h`), `ActionGroupoid` (`[X / G]`), and `TwoFiberProduct`.
* `ModuliDiagram`: a two-leg ring diagram `(S, (L_x), (i_x), (s_x))` yielding the homotopy
  equalizer groupoid (IV.2.2.1.1), the fixed-module fibre and automorphisms (IV.2.2.1.2), and
  the `GL_r` action groupoid (IV.2.2.2.1) with its fully faithful embedding onto free objects.
* `LocalLatticeGroupoid` and `FullSubgroupoid`: the local groupoids of two lattices and a
  comparison used to form local-condition substacks by 2-fibre product (p. 414). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory
open scoped TensorProduct Matrix

/-! ### Vector bundles `Vect_r(C)` -/

section VectDefs

/-- Paper: Complete IV.2.2.1, p. 413. An object of `Vect_r(C)`: a finite projective `C`-module
of constant rank `r` (meaning `rankAtStalk M p = r` at every prime `p ∈ Spec C`, so over the
zero ring every module qualifies). -/
structure Vect (C : Type*) [CommRing C] (r : ℕ) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module C carrier]
  [finite : Module.Finite C carrier]
  [projective : Module.Projective C carrier]
  rank_eq (p : PrimeSpectrum C) : Module.rankAtStalk (R := C) carrier p = r

attribute [instance] Vect.addCommGroup Vect.module Vect.finite Vect.projective

/-- Paper: Complete IV.2.2.1, p. 413. Groupoid structure on `Vect_r(C)` with `C`-linear
isomorphisms as morphisms. -/
instance instGroupoidVect (C : Type*) [CommRing C] (r : ℕ) : Groupoid (Vect C r) where
  Hom M N := M.carrier ≃ₗ[C] N.carrier
  id M := LinearEquiv.refl C M.carrier
  comp e₁ e₂ := e₁.trans e₂
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv e := e.symm
  inv_comp e := LinearEquiv.symm_trans_self e
  comp_inv e := LinearEquiv.self_trans_symm e

/-- Paper: Complete IV.2.2.1, p. 413. "The groupoid for the zero ring is a point": when `C` is
the zero ring (`Subsingleton C`), `Vect_r(C)` is nonempty and has a unique isomorphism between
any two objects. -/
theorem vect_zero_ring_isPoint.{uC, uM} (C : Type uC) [CommRing C] [Subsingleton C] (r : ℕ) :
    Nonempty (Vect.{uC, uM} C r) ∧
      ∀ X Y : Vect.{uC, uM} C r, Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  refine ⟨⟨⟨PUnit.{uM + 1}, fun p => (p.isPrime.ne_top (Subsingleton.elim _ _)).elim⟩⟩, ?_⟩
  intro X Y
  have : Subsingleton X.carrier := Module.subsingleton C X.carrier
  have : Subsingleton Y.carrier := Module.subsingleton C Y.carrier
  refine ⟨⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun x => Subsingleton.elim _ x
    right_inv := fun y => Subsingleton.elim _ y
    map_add' := fun _ _ => Subsingleton.elim _ _
    map_smul' := fun _ _ => Subsingleton.elim _ _ }⟩, ?_⟩
  exact ⟨fun e₁ e₂ => LinearEquiv.ext fun _ => Subsingleton.elim _ _⟩

/-- The standard free module `Fin r → C` as an object of `Vect_r(C)`. -/
@[expose] def Vect.freeObj (C : Type*) [CommRing C] (r : ℕ) : Vect C r where
  carrier := Fin r → C
  rank_eq p := by
    have : Nontrivial C := ⟨⟨0, 1, fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by rw [← h]; exact p.asIdeal.zero_mem) isUnit_one)⟩⟩
    rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := C) (M := Fin r → C)) p]
    simp

section VectPullback
variable {C D : Type*} [CommRing C] [CommRing D]

/-- Paper: Complete IV.2.2.1, p. 413. Extension of scalars `f^* : Vect_r(C) ⥤ Vect_r(D)` along
an explicit ring homomorphism `f : C →+* D`, built via `PullbackModule`. -/
@[expose] def Vect.pullback (f : C →+* D) (r : ℕ) : Vect C r ⥤ Vect D r where
  obj M :=
    { carrier := PullbackModule f M.carrier
      finite := inferInstanceAs (Module.Finite (ScalarTarget f) (ScalarTarget f ⊗[C] M.carrier))
      projective :=
        inferInstanceAs (Module.Projective (ScalarTarget f) (ScalarTarget f ⊗[C] M.carrier))
      rank_eq := fun p => by
        let : Algebra C D := f.toAlgebra
        have : Module.Flat C M.carrier := inferInstance
        have h1 : Module.rankAtStalk (R := D) (D ⊗[C] M.carrier) p =
            Module.rankAtStalk (R := C) M.carrier (p.comap (algebraMap C D)) :=
          Module.rankAtStalk_baseChange (R := C) (M := M.carrier) (S := D) p
        exact h1.trans (M.rank_eq (p.comap (algebraMap C D))) }
  map e := PullbackModule.mapEquiv f e
  map_id M := by
    apply LinearEquiv.toLinearMap_injective
    rw [PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_id f M.carrier
  map_comp e₁ e₂ := by
    apply LinearEquiv.toLinearMap_injective
    change (PullbackModule.mapEquiv f (e₁.trans e₂)).toLinearMap =
      (PullbackModule.mapEquiv f e₂).toLinearMap.comp (PullbackModule.mapEquiv f e₁).toLinearMap
    rw [PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap,
      PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_comp f e₂.toLinearMap e₁.toLinearMap

end VectPullback

end VectDefs

/-! ### Generic groupoid constructions: products, homotopy equalizers, action groupoids, 2-fibre products -/

section GenericGroupoids

/-- Product of a family of groupoids `∏_x 𝒟_x`, wrapped as a `structure` to avoid typeclass
collisions with `CategoryTheory.Pi`. -/
structure PiGroupoid {ι : Type*} (𝒟 : ι → Type*) where
  eval : ∀ x, 𝒟 x

/-- Morphisms in `PiGroupoid 𝒟`: tuples of morphisms componentwise. -/
structure PiGroupoid.Hom {ι : Type*} {𝒟 : ι → Type*} [∀ x, Groupoid (𝒟 x)]
    (X Y : PiGroupoid 𝒟) where
  eval : ∀ x, X.eval x ⟶ Y.eval x

@[ext] theorem PiGroupoid.Hom.ext {ι : Type*} {𝒟 : ι → Type*} [∀ x, Groupoid (𝒟 x)]
    {X Y : PiGroupoid 𝒟} {f g : PiGroupoid.Hom X Y} (h : ∀ x, f.eval x = g.eval x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

instance instGroupoidPiGroupoid {ι : Type*} (𝒟 : ι → Type*) [∀ x, Groupoid (𝒟 x)] :
    Groupoid (PiGroupoid 𝒟) where
  Hom X Y := PiGroupoid.Hom X Y
  id X := ⟨fun x => 𝟙 (X.eval x)⟩
  comp f g := ⟨fun x => f.eval x ≫ g.eval x⟩
  id_comp _ := by apply PiGroupoid.Hom.ext; intro x; exact Category.id_comp _
  comp_id _ := by apply PiGroupoid.Hom.ext; intro x; exact Category.comp_id _
  assoc _ _ _ := by apply PiGroupoid.Hom.ext; intro x; exact Category.assoc _ _ _
  inv f := ⟨fun x => Groupoid.inv (f.eval x)⟩
  inv_comp f := by apply PiGroupoid.Hom.ext; intro x; exact Groupoid.inv_comp (f.eval x)
  comp_inv f := by apply PiGroupoid.Hom.ext; intro x; exact Groupoid.comp_inv (f.eval x)

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. The homotopy equalizer
`Eq^h(𝒞 ⇉ 𝒟)` of two functors `F, G : 𝒞 ⥤ 𝒟` between groupoids: objects are pairs `(obj, iso)`
with `iso : F.obj obj ⟶ G.obj obj` (remembering the isomorphism between the two images). -/
structure HomotopyEqualizer {𝒞 𝒟 : Type*} [Groupoid 𝒞] [Groupoid 𝒟] (F G : 𝒞 ⥤ 𝒟) where
  obj : 𝒞
  iso : F.obj obj ⟶ G.obj obj

/-- Morphisms in `HomotopyEqualizer F G`: morphisms `hom : X.obj ⟶ Y.obj` in `𝒞` intertwining
the comparisons (`F.map hom ≫ Y.iso = X.iso ≫ G.map hom`). -/
structure HomotopyEqualizer.Hom {𝒞 𝒟 : Type*} [Groupoid 𝒞] [Groupoid 𝒟] {F G : 𝒞 ⥤ 𝒟}
    (X Y : HomotopyEqualizer F G) where
  hom : X.obj ⟶ Y.obj
  comm : F.map hom ≫ Y.iso = X.iso ≫ G.map hom

@[ext] theorem HomotopyEqualizer.Hom.ext {𝒞 𝒟 : Type*} [Groupoid 𝒞] [Groupoid 𝒟] {F G : 𝒞 ⥤ 𝒟}
    {X Y : HomotopyEqualizer F G} {f g : HomotopyEqualizer.Hom X Y} (h : f.hom = g.hom) :
    f = g := by
  cases f; cases g; cases h; rfl

instance instGroupoidHomotopyEqualizer {𝒞 𝒟 : Type*} [Groupoid 𝒞] [Groupoid 𝒟] (F G : 𝒞 ⥤ 𝒟) :
    Groupoid (HomotopyEqualizer F G) where
  Hom X Y := HomotopyEqualizer.Hom X Y
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [F.map_comp, G.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := by apply HomotopyEqualizer.Hom.ext; exact Category.id_comp _
  comp_id _ := by apply HomotopyEqualizer.Hom.ext; exact Category.comp_id _
  assoc _ _ _ := by apply HomotopyEqualizer.Hom.ext; exact Category.assoc _ _ _
  inv {X Y} f := ⟨Groupoid.inv f.hom, by
    have h1 : F.map (Groupoid.inv f.hom) ≫ F.map f.hom = 𝟙 _ := by
      rw [← F.map_comp, Groupoid.inv_comp, F.map_id]
    have h2 : G.map f.hom ≫ G.map (Groupoid.inv f.hom) = 𝟙 _ := by
      rw [← G.map_comp, Groupoid.comp_inv, G.map_id]
    calc F.map (Groupoid.inv f.hom) ≫ X.iso
        = F.map (Groupoid.inv f.hom) ≫ X.iso ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = F.map (Groupoid.inv f.hom) ≫ X.iso ≫ G.map f.hom ≫ G.map (Groupoid.inv f.hom) := by
          rw [h2]
      _ = F.map (Groupoid.inv f.hom) ≫ (X.iso ≫ G.map f.hom) ≫ G.map (Groupoid.inv f.hom) := by
          simp only [Category.assoc]
      _ = F.map (Groupoid.inv f.hom) ≫ (F.map f.hom ≫ Y.iso) ≫ G.map (Groupoid.inv f.hom) := by
          rw [← f.comm]
      _ = (F.map (Groupoid.inv f.hom) ≫ F.map f.hom) ≫ Y.iso ≫ G.map (Groupoid.inv f.hom) := by
          simp only [Category.assoc]
      _ = Y.iso ≫ G.map (Groupoid.inv f.hom) := by rw [h1, Category.id_comp]⟩
  inv_comp f := by apply HomotopyEqualizer.Hom.ext; exact Groupoid.inv_comp f.hom
  comp_inv f := by apply HomotopyEqualizer.Hom.ext; exact Groupoid.comp_inv f.hom

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. The action groupoid
`[X / G]` associated to a left action of a group `G` on a type `X`. -/
structure ActionGroupoid (G : Type*) (X : Type*) [Group G] [MulAction G X] where
  pt : X

/-- Morphisms in `ActionGroupoid G X` from `a` to `b`: group elements `g : G` carrying `a` to `b`. -/
structure ActionGroupoid.Hom {G X : Type*} [Group G] [MulAction G X]
    (a b : ActionGroupoid G X) where
  act : G
  act_eq : act • a.pt = b.pt

@[ext] theorem ActionGroupoid.Hom.ext {G X : Type*} [Group G] [MulAction G X]
    {a b : ActionGroupoid G X} {f g : ActionGroupoid.Hom a b} (h : f.act = g.act) : f = g := by
  cases f; cases g; cases h; rfl

instance instGroupoidActionGroupoid (G X : Type*) [Group G] [MulAction G X] :
    Groupoid (ActionGroupoid G X) where
  Hom a b := ActionGroupoid.Hom a b
  id a := ⟨1, one_smul G a.pt⟩
  comp f g := ⟨g.act * f.act, by rw [mul_smul, f.act_eq, g.act_eq]⟩
  id_comp f := by apply ActionGroupoid.Hom.ext; exact mul_one f.act
  comp_id f := by apply ActionGroupoid.Hom.ext; exact one_mul f.act
  assoc f g h := by apply ActionGroupoid.Hom.ext; exact (mul_assoc h.act g.act f.act).symm
  inv f := ⟨f.act⁻¹, by rw [← f.act_eq, inv_smul_smul]⟩
  inv_comp f := by apply ActionGroupoid.Hom.ext; exact mul_inv_cancel f.act
  comp_inv f := by apply ActionGroupoid.Hom.ext; exact inv_mul_cancel f.act

/-- Paper: Complete IV.2.2.1, p. 414. The 2-fibre product `𝒜 ×_𝒞 ℬ` of two functors
`F : 𝒜 ⥤ 𝒞` and `G : ℬ ⥤ 𝒞` between groupoids, used to impose local conditions `𝒵_x`. -/
structure TwoFiberProduct {𝒜 ℬ 𝒞 : Type*} [Groupoid 𝒜] [Groupoid ℬ] [Groupoid 𝒞]
    (F : 𝒜 ⥤ 𝒞) (G : ℬ ⥤ 𝒞) where
  fst : 𝒜
  snd : ℬ
  iso : F.obj fst ⟶ G.obj snd

/-- Morphisms in `TwoFiberProduct F G`. -/
structure TwoFiberProduct.Hom {𝒜 ℬ 𝒞 : Type*} [Groupoid 𝒜] [Groupoid ℬ] [Groupoid 𝒞]
    {F : 𝒜 ⥤ 𝒞} {G : ℬ ⥤ 𝒞} (X Y : TwoFiberProduct F G) where
  homFst : X.fst ⟶ Y.fst
  homSnd : X.snd ⟶ Y.snd
  comm : F.map homFst ≫ Y.iso = X.iso ≫ G.map homSnd

@[ext] theorem TwoFiberProduct.Hom.ext {𝒜 ℬ 𝒞 : Type*} [Groupoid 𝒜] [Groupoid ℬ] [Groupoid 𝒞]
    {F : 𝒜 ⥤ 𝒞} {G : ℬ ⥤ 𝒞} {X Y : TwoFiberProduct F G}
    {f g : TwoFiberProduct.Hom X Y} (h1 : f.homFst = g.homFst) (h2 : f.homSnd = g.homSnd) :
    f = g := by
  cases f; cases g; cases h1; cases h2; rfl

instance instGroupoidTwoFiberProduct {𝒜 ℬ 𝒞 : Type*} [Groupoid 𝒜] [Groupoid ℬ] [Groupoid 𝒞]
    (F : 𝒜 ⥤ 𝒞) (G : ℬ ⥤ 𝒞) : Groupoid (TwoFiberProduct F G) where
  Hom X Y := TwoFiberProduct.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by simp⟩
  comp f g := ⟨f.homFst ≫ g.homFst, f.homSnd ≫ g.homSnd, by
    rw [F.map_comp, G.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := by apply TwoFiberProduct.Hom.ext <;> exact Category.id_comp _
  comp_id _ := by apply TwoFiberProduct.Hom.ext <;> exact Category.comp_id _
  assoc _ _ _ := by apply TwoFiberProduct.Hom.ext <;> exact Category.assoc _ _ _
  inv {X Y} f := ⟨Groupoid.inv f.homFst, Groupoid.inv f.homSnd, by
    have h1 : F.map (Groupoid.inv f.homFst) ≫ F.map f.homFst = 𝟙 _ := by
      rw [← F.map_comp, Groupoid.inv_comp, F.map_id]
    have h2 : G.map f.homSnd ≫ G.map (Groupoid.inv f.homSnd) = 𝟙 _ := by
      rw [← G.map_comp, Groupoid.comp_inv, G.map_id]
    calc F.map (Groupoid.inv f.homFst) ≫ X.iso
        = F.map (Groupoid.inv f.homFst) ≫ X.iso ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = F.map (Groupoid.inv f.homFst) ≫ (X.iso ≫ G.map f.homSnd) ≫
            G.map (Groupoid.inv f.homSnd) := by rw [← h2]; simp only [Category.assoc]
      _ = (F.map (Groupoid.inv f.homFst) ≫ F.map f.homFst) ≫ Y.iso ≫
            G.map (Groupoid.inv f.homSnd) := by rw [← f.comm]; simp only [Category.assoc]
      _ = Y.iso ≫ G.map (Groupoid.inv f.homSnd) := by rw [h1, Category.id_comp]⟩
  inv_comp f := by apply TwoFiberProduct.Hom.ext <;> exact Groupoid.inv_comp _
  comp_inv f := by apply TwoFiberProduct.Hom.ext <;> exact Groupoid.comp_inv _

end GenericGroupoids

/-! ### Generic two-leg moduli diagram (IV.2.2.1.1)–(IV.2.2.2.1) -/

section ModuliDiagramDefs

/-- Paper: Complete IV.2.2.1, p. 413. A two-leg ring diagram `(i_x, s_x : base →+* target x)`
with explicit carrier types `base` and `target x` (avoiding structure-projection typeclass
blockers), unifying the punctured moduli problem (`S_R ⇉ ∏ P_{w,j,R}`), the adic moduli problem
(`S_R ⇉ ∏ U_{w,R}`), and the fixed-arithmetic-disc moduli problem (`S(R) ⇉ ∏ P_{w,j}(R)`). -/
structure ModuliDiagram (base : Type*) [CommRing base] (Idx : Type*)
    (target : Idx → Type*) [∀ x, CommRing (target x)] where
  iMap : ∀ x, base →+* target x
  sMap : ∀ x, base →+* target x

section ModuliDiagramOps

variable {base : Type*} [CommRing base] {Idx : Type*} {target : Idx → Type*}
  [∀ x, CommRing (target x)]

/-- Product of pullback functors `s^* : Vect_r(base) ⥤ ∏_x Vect_r(target x)`. -/
@[expose] def ModuliDiagram.sFunctor (D : ModuliDiagram base Idx target) (r : ℕ) :
    Vect base r ⥤ PiGroupoid (fun x => Vect (target x) r) where
  obj M := ⟨fun x => (Vect.pullback (D.sMap x) r).obj M⟩
  map e := ⟨fun x => (Vect.pullback (D.sMap x) r).map e⟩
  map_id M := by apply PiGroupoid.Hom.ext; intro x; exact (Vect.pullback (D.sMap x) r).map_id M
  map_comp e₁ e₂ := by
    apply PiGroupoid.Hom.ext; intro x; exact (Vect.pullback (D.sMap x) r).map_comp e₁ e₂

/-- Product of pullback functors `i^* : Vect_r(base) ⥤ ∏_x Vect_r(target x)`. -/
@[expose] def ModuliDiagram.iFunctor (D : ModuliDiagram base Idx target) (r : ℕ) :
    Vect base r ⥤ PiGroupoid (fun x => Vect (target x) r) where
  obj M := ⟨fun x => (Vect.pullback (D.iMap x) r).obj M⟩
  map e := ⟨fun x => (Vect.pullback (D.iMap x) r).map e⟩
  map_id M := by apply PiGroupoid.Hom.ext; intro x; exact (Vect.pullback (D.iMap x) r).map_id M
  map_comp e₁ e₂ := by
    apply PiGroupoid.Hom.ext; intro x; exact (Vect.pullback (D.iMap x) r).map_comp e₁ e₂

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. The moduli groupoid
`Eq^h(Vect_r(base) ⇉ ∏_x Vect_r(target x))` of a two-leg diagram `D`. -/
@[expose] def ModuliDiagram.toGroupoid (D : ModuliDiagram base Idx target) (r : ℕ) : Type _ :=
  HomotopyEqualizer (D.sFunctor r) (D.iFunctor r)

instance instGroupoidModuliDiagram (D : ModuliDiagram base Idx target) (r : ℕ) :
    Groupoid (D.toGroupoid r) :=
  inferInstanceAs (Groupoid (HomotopyEqualizer (D.sFunctor r) (D.iFunctor r)))

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.2) (`sht:fibre`), p. 413. The product of comparison
isomorphisms for an underlying module `∏_x Isom_{L_x}(s_x^* M, i_x^* M)`. -/
@[expose] def ModuliDiagram.Fibre (D : ModuliDiagram base Idx target) (M : Type*) [AddCommGroup M]
    [Module base M] : Type _ :=
  ∀ x, PullbackModule (D.sMap x) M ≃ₗ[target x] PullbackModule (D.iMap x) M

/-- Paper: Complete IV.2.2.1, p. 413. For an underlying module and comparisons `α`, this is the subtype of `g ∈ Aut_{base}(M)` such that `i_x(g) ∘ α_x = α_x ∘ s_x(g)` for
every `x`. -/
@[expose] def ModuliDiagram.FibreAut (D : ModuliDiagram base Idx target) {M : Type*} [AddCommGroup M]
    [Module base M] (α : D.Fibre M) : Type _ :=
  { g : M ≃ₗ[base] M // ∀ x,
      (PullbackModule.mapEquiv (D.iMap x) g).toLinearMap.comp (α x).toLinearMap =
        (α x).toLinearMap.comp (PullbackModule.mapEquiv (D.sMap x) g).toLinearMap }

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.2) (`sht:fibre`), p. 413. The fibre over the
specified finite projective module of constant rank `r`. -/
@[expose] def ModuliDiagram.rankedFibre (D : ModuliDiagram base Idx target) {r : ℕ}
    (M : Vect base r) : Type _ :=
  D.Fibre M.carrier

/-- Paper: Complete IV.2.2.1, p. 413. A point of the fibre defines an object over `M`. -/
@[expose] def ModuliDiagram.ofFibre (D : ModuliDiagram base Idx target) {r : ℕ}
    (M : Vect base r) (α : D.rankedFibre M) : D.toGroupoid r :=
  ⟨M, ⟨α⟩⟩

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.2) (`sht:fibre`), p. 413. An isomorphism over the
identity of the marked underlying module forces the two families of comparisons to agree. -/
theorem ModuliDiagram.rankedFibre_eq_of_hom_over_id
    (D : ModuliDiagram base Idx target) {r : ℕ} (M : Vect base r)
    {α β : D.rankedFibre M} (e : D.ofFibre M α ⟶ D.ofFibre M β)
    (he : e.hom = 𝟙 M) : α = β := by
  funext x
  let S := Vect.pullback (D.sMap x) r
  let I := Vect.pullback (D.iMap x) r
  let f : M ⟶ M := e.hom
  have h : S.map f ≫ (β x : S.obj M ⟶ I.obj M) = (α x : S.obj M ⟶ I.obj M) ≫ I.map f :=
    congrArg (fun k => PiGroupoid.Hom.eval k x) e.comm
  have hf : f = 𝟙 M := he
  rw [hf, S.map_id, I.map_id] at h
  exact h.symm

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.2) (`sht:fibre`), p. 413. A morphism in the
marked fibre is unique whenever it exists. -/
theorem ModuliDiagram.rankedFibre_hom_over_id_subsingleton
    (D : ModuliDiagram base Idx target) {r : ℕ} (M : Vect base r)
    (α β : D.rankedFibre M) :
    Subsingleton {e : D.ofFibre M α ⟶ D.ofFibre M β // e.hom = 𝟙 M} := by
  refine ⟨fun e f => Subtype.ext ?_⟩
  exact HomotopyEqualizer.Hom.ext (e.property.trans f.property.symm)

/-- Paper: Complete IV.2.2.1, p. 413. Forgetting to the underlying linear equivalence
identifies automorphisms with the equivalences that intertwine every comparison. -/
theorem ModuliDiagram.fullAut (D : ModuliDiagram base Idx target) {r : ℕ}
    (M : Vect base r) (α : D.rankedFibre M) :
    Nonempty { e : Aut (D.ofFibre M α) ≃ D.FibreAut α //
      ∀ g, (e g).val = g.asIso.hom.hom } := by
  let X := D.ofFibre M α
  let toFibre (g : Aut X) : D.FibreAut α :=
    ⟨g.asIso.hom.hom, fun x => by
      have h : (PullbackModule.mapEquiv (D.sMap x) g.asIso.hom.hom).trans (α x) =
          (α x).trans (PullbackModule.mapEquiv (D.iMap x) g.asIso.hom.hom) :=
        congrArg (fun f => PiGroupoid.Hom.eval f x) g.asIso.hom.comm
      exact congrArg LinearEquiv.toLinearMap h.symm⟩
  let toHom (g : D.FibreAut α) : X ⟶ X :=
    { hom := g.val
      comm := by
        apply PiGroupoid.Hom.ext
        intro x
        exact LinearEquiv.toLinearMap_injective (g.property x).symm }
  let e : Aut X ≃ D.FibreAut α :=
    { toFun := toFibre
      invFun := fun g => Aut.of (asIso (toHom g))
      left_inv := fun _ => Aut.ext (Iso.ext (HomotopyEqualizer.Hom.ext rfl))
      right_inv := fun _ => Subtype.ext rfl }
  exact ⟨⟨e, fun _ => rfl⟩⟩

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. The product
`∏_x GL_r(target x)` of local general linear groups. -/
@[expose] def ModuliDiagram.GLProd (_D : ModuliDiagram base Idx target) (r : ℕ) : Type _ :=
  ∀ x, GL (Fin r) (target x)

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. The twisted conjugation
action `(g · C)_x = i_x(g) C_x s_x(g)^{-1}` of `GL_r(base)` on `∏_x GL_r(target x)`. -/
instance instMulActionGLProd (D : ModuliDiagram base Idx target) (r : ℕ) :
    MulAction (GL (Fin r) base) (D.GLProd r) where
  smul g C x :=
    Matrix.GeneralLinearGroup.map (D.iMap x) g * C x *
      (Matrix.GeneralLinearGroup.map (D.sMap x) g)⁻¹
  one_smul C := by
    funext x
    change Matrix.GeneralLinearGroup.map (D.iMap x) 1 * C x *
      (Matrix.GeneralLinearGroup.map (D.sMap x) 1)⁻¹ = C x
    simp
  mul_smul g₁ g₂ C := by
    funext x
    change Matrix.GeneralLinearGroup.map (D.iMap x) (g₁ * g₂) * C x *
      (Matrix.GeneralLinearGroup.map (D.sMap x) (g₁ * g₂))⁻¹ =
      Matrix.GeneralLinearGroup.map (D.iMap x) g₁ *
        (Matrix.GeneralLinearGroup.map (D.iMap x) g₂ * C x *
          (Matrix.GeneralLinearGroup.map (D.sMap x) g₂)⁻¹) *
        (Matrix.GeneralLinearGroup.map (D.sMap x) g₁)⁻¹
    simp only [map_mul, mul_inv_rev, mul_assoc]

section ActionFunctor
variable (D : ModuliDiagram base Idx target) (r : ℕ)

/-- Realization of a matrix tuple `C : ∏_x GL_r(target x)` as the comparison equivalence on
the standard free module `Fin r → base` at index `x`. -/
@[expose] def ModuliDiagram.matrixCompEquiv (C : D.GLProd r) (x : Idx) :
    PullbackModule (D.sMap x) (Fin r → base) ≃ₗ[target x]
      PullbackModule (D.iMap x) (Fin r → base) :=
  ((PullbackModule.piEquiv (D.sMap x) r).trans
    (Matrix.GeneralLinearGroup.toLin (C x)).toLinearEquiv).trans
    (PullbackModule.piEquiv (D.iMap x) r).symm

private theorem actionToModuli_comm {C₁ C₂ : ActionGroupoid (GL (Fin r) base) (D.GLProd r)}
    (f : C₁ ⟶ C₂) (x : Idx) :
    (PullbackModule.mapEquiv (D.sMap x) (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv).trans
        (D.matrixCompEquiv r C₂.pt x) =
      (D.matrixCompEquiv r C₁.pt x).trans
        (PullbackModule.mapEquiv (D.iMap x)
          (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv) := by
  have hact : C₂.pt x * Matrix.GeneralLinearGroup.map (D.sMap x) f.act =
      Matrix.GeneralLinearGroup.map (D.iMap x) f.act * C₁.pt x := by
    have hx := congrFun f.act_eq x
    change Matrix.GeneralLinearGroup.map (D.iMap x) f.act * C₁.pt x *
        (Matrix.GeneralLinearGroup.map (D.sMap x) f.act)⁻¹ = C₂.pt x at hx
    rw [← hx, mul_assoc, inv_mul_cancel, mul_one]
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro v
  change D.matrixCompEquiv r C₂.pt x
      (PullbackModule.mapEquiv (D.sMap x) (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv
        (PullbackModule.tmul (D.sMap x) 1 v)) =
    PullbackModule.mapEquiv (D.iMap x) (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv
      (D.matrixCompEquiv r C₁.pt x (PullbackModule.tmul (D.sMap x) 1 v))
  rw [PullbackModule.mapEquiv_tmul]
  apply (PullbackModule.piEquiv (D.iMap x) r).injective
  have hpi : ∀ (φ : base →+* target x) (g : GL (Fin r) base) (w : Fin r → base),
      PullbackModule.piEquiv φ r
          (PullbackModule.tmul φ 1 ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv w)) =
        (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map φ g)).toLinearEquiv
          (PullbackModule.piEquiv φ r (PullbackModule.tmul φ 1 w)) := by
    intro φ g w
    ext i
    simp only [PullbackModule.piEquiv_tmul, one_mul]
    change φ (((g : Matrix (Fin r) (Fin r) base) *ᵥ w) i) =
      ((φ.mapMatrix (g : Matrix (Fin r) (Fin r) base)) *ᵥ fun j => φ (w j)) i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hpi_map : ∀ (u : Fin r → target x),
      PullbackModule.piEquiv (D.iMap x) r
          (PullbackModule.mapEquiv (D.iMap x) (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv
            ((PullbackModule.piEquiv (D.iMap x) r).symm u)) =
        (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (D.iMap x) f.act)).toLinearEquiv
          u := by
    intro u
    have hu : u = ∑ j : Fin r, Pi.single j (u j) := (Finset.univ_sum_single u).symm
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [map_sum]
    congr 1
    funext j
    rw [PullbackModule.piEquiv_symm_single, PullbackModule.mapEquiv_tmul]
    have hsm : PullbackModule.tmul (D.iMap x) (u j)
        ((Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv (Pi.single j 1)) =
      u j • PullbackModule.tmul (D.iMap x) 1
        ((Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv (Pi.single j 1)) := by
      rw [PullbackModule.smul_tmul, mul_one]
    rw [hsm, map_smul, hpi, PullbackModule.piEquiv_tmul]
    ext i
    simp [Pi.single_apply, Matrix.mulVec, dotProduct, mul_comm]
  simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [hpi, hpi_map]
  have hm := congrArg (fun M : GL (Fin r) (target x) =>
    (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
      (PullbackModule.piEquiv (D.sMap x) r (PullbackModule.tmul (D.sMap x) 1 v))) hact
  simpa [map_mul] using hm

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. Functor from the action
groupoid `[∏_x GL_r(target x) / GL_r(base)]` into `D.toGroupoid r`, realizing the matrices
`C_x` as comparisons on the standard free module `Fin r → base`. -/
@[expose] def ModuliDiagram.actionToModuli :
    ActionGroupoid (GL (Fin r) base) (D.GLProd r) ⥤ D.toGroupoid r where
  obj C :=
    { obj := Vect.freeObj base r
      iso := ⟨fun x => D.matrixCompEquiv r C.pt x⟩ }
  map f :=
    { hom := (Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv
      comm := by
        apply PiGroupoid.Hom.ext
        intro x
        exact actionToModuli_comm D r f x }
  map_id _ := by
    apply HomotopyEqualizer.Hom.ext
    apply LinearEquiv.ext
    intro v
    change (Matrix.GeneralLinearGroup.toLin (1 : GL (Fin r) base)).toLinearEquiv v = v
    simp
    rfl
  map_comp f g := by
    apply HomotopyEqualizer.Hom.ext
    apply LinearEquiv.ext
    intro v
    change (Matrix.GeneralLinearGroup.toLin (g.act * f.act)).toLinearEquiv v =
      (Matrix.GeneralLinearGroup.toLin g.act).toLinearEquiv
        ((Matrix.GeneralLinearGroup.toLin f.act).toLinearEquiv v)
    simp [map_mul]
    rfl

section MatrixEquivalences

private def matrixLinearEquiv (R : Type*) [CommRing R] (n : ℕ) :
    GL (Fin n) R ≃ ((Fin n → R) ≃ₗ[R] (Fin n → R)) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin n → R))).toEquiv

private def matrixComparisonEquiv (x : Idx) :
    GL (Fin r) (target x) ≃
      (PullbackModule (D.sMap x) (Fin r → base) ≃ₗ[target x]
        PullbackModule (D.iMap x) (Fin r → base)) :=
  let s := PullbackModule.piEquiv (D.sMap x) r
  let i := PullbackModule.piEquiv (D.iMap x) r
  (matrixLinearEquiv (target x) r).trans
    { toFun := fun e => (s.trans e).trans i.symm
      invFun := fun e => (s.symm.trans e).trans i
      left_inv := fun _ => LinearEquiv.ext fun _ => by
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      right_inv := fun _ => LinearEquiv.ext fun _ => by
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] }

end MatrixEquivalences

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. The functor
`ModuliDiagram.actionToModuli` is fully faithful (bijective on hom-sets). -/
theorem ModuliDiagram.actionToModuli_fullyFaithful
    (C₁ C₂ : ActionGroupoid (GL (Fin r) base) (D.GLProd r)) :
    Function.Bijective (fun f : C₁ ⟶ C₂ => (D.actionToModuli r).map f) := by
  constructor
  · intro f g h
    apply ActionGroupoid.Hom.ext
    exact (matrixLinearEquiv base r).injective (congrArg (fun k => k.hom) h)
  · intro e
    let u : (Fin r → base) ≃ₗ[base] (Fin r → base) := e.hom
    let g := (matrixLinearEquiv base r).symm u
    have hg : matrixLinearEquiv base r g = u := (matrixLinearEquiv base r).apply_symm_apply u
    let C' : ActionGroupoid (GL (Fin r) base) (D.GLProd r) := ⟨g • C₁.pt⟩
    let f : C₁ ⟶ C' := ⟨g, rfl⟩
    have hact : g • C₁.pt = C₂.pt := by
      funext x
      apply (matrixComparisonEquiv D r x).injective
      let s := PullbackModule.mapEquiv (D.sMap x) (matrixLinearEquiv base r g)
      let i := PullbackModule.mapEquiv (D.iMap x) (matrixLinearEquiv base r g)
      have h : s.trans (D.matrixCompEquiv r C₂.pt x) = (D.matrixCompEquiv r C₁.pt x).trans i := by
        dsimp only [s, i]
        rw [hg]
        exact congrArg (fun k => PiGroupoid.Hom.eval k x) e.comm
      have h' : s.trans (D.matrixCompEquiv r C'.pt x) = (D.matrixCompEquiv r C₁.pt x).trans i :=
        actionToModuli_comm D r f x
      have hmatrix : D.matrixCompEquiv r C'.pt x = D.matrixCompEquiv r C₂.pt x := by
        apply LinearEquiv.ext
        intro m
        simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
          LinearEquiv.congr_fun (h'.trans h.symm) (s.symm m)
      exact hmatrix
    exact ⟨⟨g, hact⟩, HomotopyEqualizer.Hom.ext hg⟩

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1) (`sht:matrices`), p. 414. The essential image of
`ModuliDiagram.actionToModuli` is precisely the full subgroupoid of objects whose underlying
`base`-module is free of rank `r`. -/
theorem ModuliDiagram.actionToModuli_essImage (X : D.toGroupoid r) :
    (∃ C : ActionGroupoid (GL (Fin r) base) (D.GLProd r),
        Nonempty ((D.actionToModuli r).obj C ⟶ X)) ↔
      Nonempty (X.obj.carrier ≃ₗ[base] (Fin r → base)) := by
  constructor
  · rintro ⟨C, ⟨f⟩⟩
    exact ⟨(f.hom : (Fin r → base) ≃ₗ[base] X.obj.carrier).symm⟩
  · rintro ⟨b⟩
    let s (x : Idx) := PullbackModule.mapEquiv (D.sMap x) b.symm
    let i (x : Idx) := PullbackModule.mapEquiv (D.iMap x) b.symm
    let α (x : Idx) : PullbackModule (D.sMap x) (Fin r → base) ≃ₗ[target x]
        PullbackModule (D.iMap x) (Fin r → base) :=
      ((s x).trans (X.iso.eval x)).trans (i x).symm
    let C : D.GLProd r := fun x => (matrixComparisonEquiv D r x).symm (α x)
    refine ⟨⟨C⟩, ⟨{ hom := b.symm, comm := ?_ }⟩⟩
    apply PiGroupoid.Hom.ext
    intro x
    have hC : D.matrixCompEquiv r C x = α x :=
      (matrixComparisonEquiv D r x).apply_symm_apply (α x)
    have h : (s x).trans (X.iso.eval x) = (D.matrixCompEquiv r C x).trans (i x) := by
      rw [hC]
      exact LinearEquiv.ext fun m =>
        ((i x).apply_symm_apply (((s x).trans (X.iso.eval x)) m)).symm
    exact h

end ActionFunctor

end ModuliDiagramOps

section DiagramPushforward
variable {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂] {ι : Type*}
variable {T₁ T₂ : ι → Type*} [∀ x, CommRing (T₁ x)] [∀ x, CommRing (T₂ x)]
variable {D₁ : ModuliDiagram B₁ ι T₁} {D₂ : ModuliDiagram B₂ ι T₂}

/-- Comparison isomorphism pushed forward along compatible ring homomorphisms `f₀ : B₁ →+* B₂`,
`fₓ : T₁ →+* T₂`, `hi : fₓ ∘ i₁ = i₂ ∘ f₀`, `hs : fₓ ∘ s₁ = s₂ ∘ f₀` on an abstract module `M`. -/
@[expose] def pushforwardComp {B₁ B₂ T₁ T₂ : Type*} [CommRing B₁] [CommRing B₂] [CommRing T₁]
    [CommRing T₂] (f₀ : B₁ →+* B₂) (fₓ : T₁ →+* T₂) {i₁ s₁ : B₁ →+* T₁} {i₂ s₂ : B₂ →+* T₂}
    (hi : fₓ.comp i₁ = i₂.comp f₀) (hs : fₓ.comp s₁ = s₂.comp f₀) {M : Type*} [AddCommGroup M]
    [Module B₁ M] (α : PullbackModule s₁ M ≃ₗ[T₁] PullbackModule i₁ M) :
    PullbackModule s₂ (PullbackModule f₀ M) ≃ₗ[T₂] PullbackModule i₂ (PullbackModule f₀ M) :=
  let e1 := PullbackModule.compEquiv f₀ s₂ M
  let e2 := PullbackModule.congr hs.symm M
  let e3 := (PullbackModule.compEquiv s₁ fₓ M).symm
  let e4 := PullbackModule.mapEquiv fₓ α
  let e5 := PullbackModule.compEquiv i₁ fₓ M
  let e6 := PullbackModule.congr hi M
  let e7 := (PullbackModule.compEquiv f₀ i₂ M).symm
  (((e1.trans e2).trans e3).trans e4).trans ((e5.trans e6).trans e7)

private theorem pushforwardComp_comm {B₁ B₂ T₁ T₂ : Type*} [CommRing B₁] [CommRing B₂]
    [CommRing T₁] [CommRing T₂] (f₀ : B₁ →+* B₂) (fₓ : T₁ →+* T₂) {i₁ s₁ : B₁ →+* T₁}
    {i₂ s₂ : B₂ →+* T₂} (hi : fₓ.comp i₁ = i₂.comp f₀) (hs : fₓ.comp s₁ = s₂.comp f₀)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module B₁ M₁] [AddCommGroup M₂] [Module B₁ M₂]
    (e : M₁ ≃ₗ[B₁] M₂)
    (α₁ : PullbackModule s₁ M₁ ≃ₗ[T₁] PullbackModule i₁ M₁)
    (α₂ : PullbackModule s₁ M₂ ≃ₗ[T₁] PullbackModule i₁ M₂)
    (hcomm : (PullbackModule.mapEquiv s₁ e).trans α₂ = α₁.trans (PullbackModule.mapEquiv i₁ e)) :
    (PullbackModule.mapEquiv s₂ (PullbackModule.mapEquiv f₀ e)).trans
        (pushforwardComp f₀ fₓ hi hs α₂) =
      (pushforwardComp f₀ fₓ hi hs α₁).trans
        (PullbackModule.mapEquiv i₂ (PullbackModule.mapEquiv f₀ e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    have hmul : PullbackModule.tmul s₂ 1 (PullbackModule.tmul f₀ b m) =
        s₂ b • PullbackModule.tmul s₂ 1 (PullbackModule.tmul f₀ 1 m) := by
      have h1 : PullbackModule.tmul f₀ b m = b • PullbackModule.tmul f₀ 1 m := by
        rw [PullbackModule.smul_tmul, mul_one]
      rw [h1, PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]
    change pushforwardComp f₀ fₓ hi hs α₂
        (PullbackModule.mapEquiv s₂ (PullbackModule.mapEquiv f₀ e)
          (PullbackModule.tmul s₂ 1 (PullbackModule.tmul f₀ b m))) =
      PullbackModule.mapEquiv i₂ (PullbackModule.mapEquiv f₀ e)
        (pushforwardComp f₀ fₓ hi hs α₁
          (PullbackModule.tmul s₂ 1 (PullbackModule.tmul f₀ b m)))
    rw [hmul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [pushforwardComp, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, map_one, mul_one]
    have hnat : ∀ (u : PullbackModule i₁ M₁),
        PullbackModule.mapEquiv i₂ (PullbackModule.mapEquiv f₀ e)
          ((PullbackModule.compEquiv f₀ i₂ M₁).symm
            (PullbackModule.congr hi M₁
              (PullbackModule.compEquiv i₁ fₓ M₁ (PullbackModule.tmul fₓ 1 u)))) =
        (PullbackModule.compEquiv f₀ i₂ M₂).symm
          (PullbackModule.congr hi M₂
            (PullbackModule.compEquiv i₁ fₓ M₂
              (PullbackModule.tmul fₓ 1 (PullbackModule.mapEquiv i₁ e u)))) := by
      intro u
      induction u using PullbackModule.inductionOn with
      | tmul t a =>
        simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
          PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, one_mul]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [PullbackModule.tmul_add, map_add] at hu₁ hu₂ ⊢
        rw [hu₁, hu₂]
    rw [hnat]
    congr 4
    have hφ := congrArg (fun f => f (PullbackModule.tmul s₁ 1 m)) hcomm
    simpa [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul] using hφ
  | add a b ha hb =>
    change pushforwardComp f₀ fₓ hi hs α₂
        (PullbackModule.mapEquiv s₂ (PullbackModule.mapEquiv f₀ e)
          (PullbackModule.tmul s₂ 1 (a + b))) =
      PullbackModule.mapEquiv i₂ (PullbackModule.mapEquiv f₀ e)
        (pushforwardComp f₀ fₓ hi hs α₁ (PullbackModule.tmul s₂ 1 (a + b)))
    rw [PullbackModule.tmul_add, map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ha hb

/-- Functorial pushforward between two moduli diagrams along compatible ring homomorphisms
`f₀ : B₁ →+* B₂` and `fₓ : T₁ x →+* T₂ x`. -/
@[expose] def ModuliDiagram.pushforward (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀) (r : ℕ) :
    HomotopyEqualizer (D₁.sFunctor r) (D₁.iFunctor r) ⥤
      HomotopyEqualizer (D₂.sFunctor r) (D₂.iFunctor r) where
  obj X :=
    { obj := (Vect.pullback f₀ r).obj X.obj
      iso := ⟨fun x => pushforwardComp f₀ (fₓ x) (hi x) (hs x) (X.iso.eval x)⟩ }
  map {X Y} φ :=
    { hom := (Vect.pullback f₀ r).map φ.hom
      comm := by
        apply PiGroupoid.Hom.ext
        intro x
        exact pushforwardComp_comm f₀ (fₓ x) (hi x) (hs x) φ.hom (X.iso.eval x) (Y.iso.eval x)
          (congrArg (fun h : PiGroupoid.Hom _ _ => h.eval x) φ.comm) }
  map_id X := by
    apply HomotopyEqualizer.Hom.ext
    exact (Vect.pullback f₀ r).map_id X.obj
  map_comp e₁ e₂ := by
    apply HomotopyEqualizer.Hom.ext
    exact (Vect.pullback f₀ r).map_comp e₁.hom e₂.hom

end DiagramPushforward

end ModuliDiagramDefs

/-! ### Local groupoids of two lattices and a comparison (`𝒵_x`, p. 414) -/

section LocalLattices

/-- Paper: Complete IV.2.2.1, p. 414. The local groupoid of two lattices (`srcLat`, `tgtLat` over
`PPlus`) and a comparison (`comp` over `P` along `ι : PPlus →+* P`). -/
structure LocalLatticeGroupoid.{uP, uQ, uM} (PPlus : Type uP) (P : Type uQ) [CommRing PPlus]
    [CommRing P] (ι : PPlus →+* P) (r : ℕ) where
  srcLat : Vect.{uP, uM} PPlus r
  tgtLat : Vect.{uP, uM} PPlus r
  comp : (Vect.pullback ι r).obj srcLat ⟶ (Vect.pullback ι r).obj tgtLat

/-- Morphisms in `LocalLatticeGroupoid`: pairs of lattice isomorphisms intertwining the
comparison after puncturing. -/
structure LocalLatticeGroupoid.Hom.{uP, uQ, uM} {PPlus : Type uP} {P : Type uQ} [CommRing PPlus]
    [CommRing P] {ι : PPlus →+* P} {r : ℕ}
    (X Y : LocalLatticeGroupoid.{uP, uQ, uM} PPlus P ι r) where
  homSrc : X.srcLat ⟶ Y.srcLat
  homTgt : X.tgtLat ⟶ Y.tgtLat
  comm : (Vect.pullback ι r).map homSrc ≫ Y.comp = X.comp ≫ (Vect.pullback ι r).map homTgt

@[ext] theorem LocalLatticeGroupoid.Hom.ext.{uP, uQ, uM} {PPlus : Type uP} {P : Type uQ}
    [CommRing PPlus] [CommRing P] {ι : PPlus →+* P} {r : ℕ}
    {X Y : LocalLatticeGroupoid.{uP, uQ, uM} PPlus P ι r}
    {f g : LocalLatticeGroupoid.Hom X Y} (h1 : f.homSrc = g.homSrc) (h2 : f.homTgt = g.homTgt) :
    f = g := by
  cases f; cases g; cases h1; cases h2; rfl

instance instGroupoidLocalLatticeGroupoid.{uP, uQ, uM} (PPlus : Type uP) (P : Type uQ)
    [CommRing PPlus] [CommRing P] (ι : PPlus →+* P) (r : ℕ) :
    Groupoid (LocalLatticeGroupoid.{uP, uQ, uM} PPlus P ι r) where
  Hom X Y := LocalLatticeGroupoid.Hom X Y
  id X := ⟨𝟙 X.srcLat, 𝟙 X.tgtLat, by simp⟩
  comp f g := ⟨f.homSrc ≫ g.homSrc, f.homTgt ≫ g.homTgt, by
    rw [(Vect.pullback ι r).map_comp, (Vect.pullback ι r).map_comp, Category.assoc, g.comm,
      ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := by apply LocalLatticeGroupoid.Hom.ext <;> exact Category.id_comp _
  comp_id _ := by apply LocalLatticeGroupoid.Hom.ext <;> exact Category.comp_id _
  assoc _ _ _ := by apply LocalLatticeGroupoid.Hom.ext <;> exact Category.assoc _ _ _
  inv {X Y} f := ⟨Groupoid.inv f.homSrc, Groupoid.inv f.homTgt, by
    have h1 : (Vect.pullback ι r).map (Groupoid.inv f.homSrc) ≫ (Vect.pullback ι r).map f.homSrc =
        𝟙 _ := by
      rw [← (Vect.pullback ι r).map_comp, Groupoid.inv_comp, (Vect.pullback ι r).map_id]
    have h2 : (Vect.pullback ι r).map f.homTgt ≫ (Vect.pullback ι r).map (Groupoid.inv f.homTgt) =
        𝟙 _ := by
      rw [← (Vect.pullback ι r).map_comp, Groupoid.comp_inv, (Vect.pullback ι r).map_id]
    calc (Vect.pullback ι r).map (Groupoid.inv f.homSrc) ≫ X.comp
        = (Vect.pullback ι r).map (Groupoid.inv f.homSrc) ≫ X.comp ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = (Vect.pullback ι r).map (Groupoid.inv f.homSrc) ≫
            (X.comp ≫ (Vect.pullback ι r).map f.homTgt) ≫
            (Vect.pullback ι r).map (Groupoid.inv f.homTgt) := by
          rw [← h2]; simp only [Category.assoc]
      _ = ((Vect.pullback ι r).map (Groupoid.inv f.homSrc) ≫ (Vect.pullback ι r).map f.homSrc) ≫
            Y.comp ≫ (Vect.pullback ι r).map (Groupoid.inv f.homTgt) := by
          rw [← f.comm]; simp only [Category.assoc]
      _ = Y.comp ≫ (Vect.pullback ι r).map (Groupoid.inv f.homTgt) := by rw [h1, Category.id_comp]⟩
  inv_comp f := by apply LocalLatticeGroupoid.Hom.ext <;> exact Groupoid.inv_comp _
  comp_inv f := by apply LocalLatticeGroupoid.Hom.ext <;> exact Groupoid.comp_inv _

/-- Paper: Complete IV.2.2.1, p. 414. Full subgroupoid cut out by a predicate `Z` on a groupoid
`𝒞` (representing a full substack `𝒵_x` of a local lattice-comparison groupoid). -/
structure FullSubgroupoid {𝒞 : Type*} [Groupoid 𝒞] (Z : 𝒞 → Prop) where
  val : 𝒞
  prop : Z val

instance instGroupoidFullSubgroupoid {𝒞 : Type*} [Groupoid 𝒞] (Z : 𝒞 → Prop) :
    Groupoid (FullSubgroupoid Z) where
  Hom X Y := X.val ⟶ Y.val
  id X := 𝟙 X.val
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  inv f := Groupoid.inv f
  inv_comp := Groupoid.inv_comp
  comp_inv := Groupoid.comp_inv

/-- Inclusion functor of a full subgroupoid `FullSubgroupoid Z ⥤ 𝒞`. -/
@[expose] def FullSubgroupoid.incl {𝒞 : Type*} [Groupoid 𝒞] (Z : 𝒞 → Prop) :
    FullSubgroupoid Z ⥤ 𝒞 where
  obj X := X.val
  map f := f

end LocalLattices

end Masullo.PartIV.Shtukas
