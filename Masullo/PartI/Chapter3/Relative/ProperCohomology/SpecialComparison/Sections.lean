module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra

/-! GB 5.2.1, p. 28. Compare the limit of the structure crystal with the
completed tensor nerve. The formula on representatives also identifies the
simplicial and presentation operators, including repeated vertices. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Limits Crystalline Opposite RelativeTotal AffineCris
open Affine.ClassicalCech (complete completeMap completeMap_val)
open scoped Pointwise PiTensorProduct Simplicial

attribute [local instance] ModuleCat.hasLimitsOfShape
variable {K : Type} [CommRing K] (U V : Presentation K)
local notation "Z₀" => botDPRing K
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "Mod" => (ModuleCat K : Type 2)
local notation "upF" => (ModuleCat.uliftFunctor K : ModuleCat K ⥤ Mod)

section

private theorem regularEquiv {D : Type} [CommRing D] (F : System D)
    (L : ℕ → Ideal D) (h : Antitone L) (e : L = F.level) :
    ∃ i : (System.sections L h : Type) ≃+ (F.limit : Type),
      (∀ (x : System.sections L h) (n : ℕ) (b : D),
        (i x).val n = Ideal.Quotient.mk _ b ↔ x.val n = Submodule.Quotient.mk b) ∧
      ∀ (x : System.sections L h) (r : D), i (r • x) = F.of r * i x := by
  subst L
  let i : (System.sections F.level h : Type) ≃+ (F.limit : Type) :=
    { toFun x := ⟨x.val, (F.regular_sections _).mp x.property⟩
      invFun x := ⟨x.val, (F.regular_sections _).mpr x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  refine ⟨i, fun _ _ _ => Iff.rfl, fun x r => Subtype.ext (funext fun n => ?_)⟩
  change r • (x.val n) = Ideal.Quotient.mk (F.level n) r * x.val n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hb]
  rfl

end

/-- The positive precision diagram in the ordinary crystalline site. -/
@[expose] def site : Idx ⥤ (AffineCris U.base)ᵒᵖ :=
  AffineCris.nerve U.base U.π U.onto

/-- The actual GB structure crystal evaluated on this diagram. -/
@[expose] def sections : Idx ⥤ Mod :=
  (evaluate U.site).obj (structureModule U.base).sheaf

/-- The cosimplicial module underlying the completed tensor algebras. -/
@[expose] def modules : CosimplicialObject (ModuleCat.{0} K) :=
  U.nerve ⋙ algebraModules K

/-- The residue map at the GB index n has factorial precision n + 1. -/
@[expose] def project (a : SimplexCategory) (n : ℕ) :
    (U.envelope a.len).object ⟶ (U.site.obj (a, op n)).unop.thickening.B :=
  let f := truncatedCompatibleEnvelope_isDPMorphism Z₀
    (algebraMap Z₀ (PiTensorProduct Z₀ (fun _ : Fin (a.len+1) => U.P)))
    (RingHom.ker (tensorAugmentation U.base U.π a.len).toRingHom)
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.zero_lt_succ _⟩
  DividedPowers.DPMorphism.mk' f ≫
    DividedPowers.DPMorphism.mk' (nerveIsoLevel U.base U.π U.onto (a, op n)).inv.pd

theorem project_vertex (a : SimplexCategory) (n : ℕ) (j : Fin (a.len+1)) (x : U.P) :
    U.project a n (U.vertex j x) = nerveFactor U.base U.π U.onto (a, op n) j x := rfl

local notation "tower(" U "," a ")" => Functor.obj (Functor.curry.obj (sections U)) a

private theorem exists_limitIso (a : SimplexCategory) :
    ∃ e : (upF).obj (U.modules.obj a) ≅ limit tower(U,a),
      ∀ (x : complete (U.envelope a.len).object) (n : ℕ) (b : (U.envelope a.len).object),
        x.val (n+1) = Ideal.Quotient.mk _ b →
        (limit.π tower(U,a) (op n) (e.hom (ULift.up x))).down = U.project a n b := by
  let D := (U.envelope a.len).object
  let F := pdSystem D.dividedPowers
  let s := (U.envelope a.len).map.comp (algebraMap Z₀ _)
  let M := F.moduleLimit D
  let : Module K ↥M := Module.compHom ↥M s
  obtain ⟨e, he⟩ := structure_completion U.π U.onto a.len
  let e' : (↑(limit tower(U,a)) : Type 1) ≃ₗ[K] ↥M := e
  obtain ⟨i, hi, hs⟩ := regularEquiv F _ _ F.regular_levels
  let l : (↑(limit tower(U,a)) : Type 1) ≃ₗ[K] (U.modules.obj a) :=
    { toAddEquiv := e'.toAddEquiv.trans i
      map_smul' r x := by
        change i (e' (r • x)) = F.of (s r) * i (e' x)
        exact (congrArg i (e'.map_smul r x)).trans (hs (e x) (s r)) }
  let p : (↑((upF).obj (U.modules.obj a)) : Type 1) ≃ₗ[K] (↑(limit tower(U,a)) : Type 1) :=
    ULift.moduleEquiv ≪≫ₗ l.symm
  refine ⟨p.toModuleIso, fun x n b hb => ?_⟩
  let y := p (ULift.up x)
  have hy : i (e y) = x := l.apply_symm_apply x
  apply (he y n b).mp
  apply (hi _ _ _).mp
  exact (congrArg (fun t : F.limit => t.val (n+1)) hy).trans hb

/-- The coefficient identification in GB 5.2.1 with the actual structure
sheaf limit, in the universe of its injective resolutions. -/
def limitIso (a : SimplexCategory) :
    (upF).obj (U.modules.obj a) ≅ limit tower(U,a) :=
  (U.exists_limitIso a).choose

theorem limitIso_π (a : SimplexCategory) (x : complete (U.envelope a.len).object)
    (n : ℕ) (b : (U.envelope a.len).object) (hb : x.val (n+1) = Ideal.Quotient.mk _ b) :
    (limit.π tower(U,a) (op n) ((U.limitIso a).hom (ULift.up x))).down = U.project a n b :=
  (U.exists_limitIso a).choose_spec x n b hb

variable {U V} {a b : SimplexCategory}

/-- The square for a substitution can be tested just on the images of the
tensor factors at each positive precision. -/
theorem limitIso_naturality (f : U.Change V) (u : Fin (a.len+1) → Fin (b.len+1))
    (s : tower(U,a) ⟶ tower(V,b))
    (g : ∀ n : ℕ, (U.site.obj (a, op n)).unop.thickening.B ⟶
      (V.site.obj (b, op n)).unop.thickening.B)
    (hg : ∀ (n : ℕ) x, (s.app (op n) (ULift.up x)).down = g n x)
    (hv : ∀ (n : ℕ) j x, g n (nerveFactor U.base U.π U.onto (a, op n) j x) =
      nerveFactor V.base V.π V.onto (b, op n) (u j) (f.ambient x)) :
    (upF).map ((algebraModules K).map (changeMap f u)) ≫ (V.limitIso b).hom =
      (U.limitIso a).hom ≫ lim.map s := by
  apply limit.hom_ext
  intro i
  obtain ⟨n⟩ := i
  have he : U.project a n ≫ g n = substitution f u ≫ V.project b n := by
    apply U.vertex_ext
    intro j x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, substitution_vertex]
    exact hv n j x
  erw [Category.assoc, Category.assoc, limit.map_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change complete (U.envelope a.len).object at x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  apply ULift.ext
  exact (V.limitIso_π b _ n _ (completeMap_val (substitution f u) x _ z hz.symm)).trans
    ((ConcreteCategory.congr_hom he z).symm.trans
      ((congrArg (g n) (U.limitIso_π a x n z hz.symm).symm).trans (hg n _).symm))

/-- Paper: GB Proposition 5.2.1, p. 28. The completed tensor nerve identifies
with the actual cosimplicial diagram of limits of structure crystal sections. -/
def sectionsIso (U : Presentation K) :
    U.modules ⋙ upF ≅ Functor.curry.obj U.sections ⋙ lim :=
  NatIso.ofComponents U.limitIso (fun {a b} θ =>
    limitIso_naturality (a := a) (b := b) U.refl θ.toOrderHom
      ((Functor.curry.obj U.sections).map θ)
      (fun n => DividedPowers.DPMorphism.mk' (U.site.map (X := (a, op n)) (Y := (b, op n)) (θ, 𝟙 (op n))).unop.pd)
      (fun _ _ => rfl) (fun n j x => RingHom.congr_fun
        (nerveFactor_map U.base U.π U.onto (i := (a, op n)) (j := (b, op n)) (θ, 𝟙 (op n)) j) x))

theorem sectionsIso_app (U : Presentation K) (a : SimplexCategory) :
    U.sectionsIso.hom.app a = (U.limitIso a).hom := by rfl

end Masullo.ADII.Scholze.SpecialComparison.Presentation
