module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Cochain

/-!
# Reduction of the cochain comparison

ADII v1, equation (9.3.1), p. 27. Complete, equation (I.3.5.5.2), p. 108.
We use the scalar tower isomorphisms of `ModuleCat` to compare the
maps on generators in consecutive precisions.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory KaehlerDifferential
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h

namespace Precision

section Tower

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
local notation "F(" a ")" => ModuleCat.extendScalars a
local notation "G(" a ")" => ModuleCat.extendScalarsComp a g

private def down (M : ModuleCat.{0} A) :
    (F(f)).obj M →+ (F(g.comp f)).obj M :=
  ((G(f)).inv.app M).hom.toAddMonoidHom.comp (gen g ((F(f)).obj M))

private theorem down_smul (M : ModuleCat.{0} A) (b : B) (x : (F(f)).obj M) :
    down f g M (b • x) = g b • down f g M x := by
  change (G(f)).inv.app M (gen g _ (b • x)) = _
  rw [gen_smul, map_smul]
  rfl

private theorem up_gen (M : ModuleCat.{0} A) (x : M) :
    (G(f)).hom.app M (gen (g.comp f) M x) = gen g ((F(f)).obj M) (gen f M x) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x

private theorem down_gen (M : ModuleCat.{0} A) (x : M) :
    down f g M (gen f M x) = gen (g.comp f) M x := by
  change (G(f)).inv.app M (gen g _ (gen f M x)) = _
  rw [← up_gen]
  exact ((G(f)).app M).hom_inv_id_apply _

private theorem down_array (M : ModuleCat.{0} A) {ι : Type} [Fintype ι]
    (v : (F(f)).obj (ModuleCat.of A (ι → M))) (i : ι) :
    array (g.comp f) M ι (down f g (ModuleCat.of A (ι → M)) v) i =
      down f g M (array f M ι v i) := by
  induction v using gen_induction f (ModuleCat.of A (ι → M)) with
  | ht b x =>
    rw [down_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, down_smul, down_gen]
    let a : ι → M := x
    erw [array_gen (g.comp f) M a, array_gen f M a]
    exact congrArg (g b • ·) (down_gen f g M (a i)).symm
  | ha x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem square {A' : Type} [CommRing A'] (f' : A' →+* B)
    (M : ModuleCat.{0} A) (N : ModuleCat.{0} A')
    (u : (F(f)).obj M ⟶ (F(f')).obj N) (v : (F(g.comp f)).obj M ⟶ (F(g.comp f')).obj N)
    (h : ∀ x : M, down f' g N (u (gen f M x)) = v (gen (g.comp f) M x)) :
    (F(g)).map u ≫ (G(f')).inv.app N = (G(f)).inv.app M ≫ v := by
  rw [← cancel_epi ((G(f)).hom.app M), Iso.hom_inv_id_app_assoc]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (G(f')).inv.app N ((F(g)).map u ((G(f)).hom.app M (gen (g.comp f) M x))) = _
  rw [up_gen, map_gen]
  exact h x

end Tower

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)
variable {B : Type} [CommRing B] (f : Ah(R) →+* B) (q : ℚ →+* B)
    (m : ℕ)
local notation "c" => RingHom.comp f (constIncl R)
local notation "V" => Functor.obj (ModuleCat.extendScalars c) (ModuleCat.of R E)
local notation "Y" => relCoeff R E
local notation "J(" p ")" => (Fin p ↪o Fin e)
local notation "Ω₀(" p ")" => HomologicalComplex.X (deRhamComplex R E) p
local notation "Λ₀(" p ")" => ModuleCat.of Ah(R) (J(p) → Y)
local notation "EC(" a ")" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars a) (ComplexShape.up ℕ)

variable {C : Type} [CommRing C] (g : B →+* C)

private theorem down_const (n : ℕ) (hf : f H(R) ^ n = 0) (hg : (g.comp f) H(R) ^ m = 0)
    (v : ↥(V)) :
    down f g Y ((constantsIso E f n hf).hom v) =
      (constantsIso E (g.comp f) m hg).hom (down c g (ModuleCat.of R E) v) := by
  induction v using gen_induction c (ModuleCat.of R E) with
  | ht b x =>
    rw [map_smul, down_smul, down_smul, map_smul]
    let a : E := x
    erw [constantsIso_gen E f n hf a, down_gen c g _ x, down_gen f g Y (constIncl E a)]
    exact congrArg (g b • ·) (constantsIso_gen E (g.comp f) m hg a).symm
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The degreewise comparisons respect reduction with the canonical tensor
associativity isomorphisms, for any map between the two precisions. -/
theorem degree_reduce (hf : f H(R) ^ (m + 1) = 0) (hg : (g.comp f) H(R) ^ m = 0) (p : ℕ) :
    (ModuleCat.extendScalars g).map (degreeIso L f q m.succ hf p).hom ≫
        (ModuleCat.extendScalarsComp f g).inv.app Λ₀(p) =
      (ModuleCat.extendScalarsComp c g).inv.app Ω₀(p) ≫
        (degreeIso L (g.comp f) (g.comp q) m hg p).hom := by
  refine square c g f Ω₀(p) Λ₀(p) _ _ ?_
  intro x
  apply (array (g.comp f) Y J(p)).injective
  funext I
  let ω : ⋀[E]^p (Ω[E⁄R]) := x
  rw [down_array]
  erw [degreeIso_gen L f q (m + 1) hf p ω I,
    degreeIso_gen L (g.comp f) (g.comp q) m hg p ω I]
  rw [down_const f m g _ hf hg]
  apply congrArg (constantsIso E (g.comp f) m hg).hom
  let M := ModuleCat.of R E
  refine (wedge_reduce L c q (f H(R)) (g.comp c) (g.comp q) (g (f H(R)))
    g (down c g M) (down_smul c g M) (down_gen c g M) (fun _ => rfl) rfl m hg _ _).trans ?_
  exact congrArg (wedge L (g.comp c) (g.comp q) (g (f H(R))) m (indices I))
    (down_gen c g M ((L.formsBasis p).repr ω I))

section Normalization

/-- If the parameter vanishes, the scalar map factors through augmentation. -/
theorem factors_constAug (h0 : f H(R) = 0) :
    (c).comp (constAug R) = f := by
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := constAug_decomposition R x
  conv_rhs => rw [hy, map_add, map_mul, h0, zero_mul, add_zero]
  rfl

private theorem normalized_gen (hf : f H(R) ^ m = 0) (h0 : f H(R) = 0)
    (p : ℕ) (ω : ⋀[E]^p (Ω[E⁄R])) :
    (cochainIso L f q m hf).hom.f p (gen c Ω₀(p) ω) =
      gen f Λ₀(p) (fun I => constIncl E ((L.formsBasis p).repr ω I)) := by
  apply (array f Y J(p)).injective
  funext I
  rw [cochainIso_f]
  refine (degreeIso_gen L f q m hf p ω I).trans ?_
  have hw : wedge L c q (f H(R)) m (indices I) = 1 := by rw [h0, wedge_zero]
  rw [hw, one_apply_eq_self, constantsIso_gen]
  exact (congrFun (array_gen f Y
    (fun K : J(p) => constIncl E ((L.formsBasis p).repr ω K))) I).symm

private theorem reduction_square (b : R →+* B) (hb : b.comp (constAug R) = f)
    (v : (EC(b)).obj (deRhamComplex R E) ⟶ (EC(f)).obj L.relComplex)
    (hv : ∀ p (ω : ⋀[E]^p (Ω[E⁄R])), v.f p (gen b Ω₀(p) ω) =
      gen f Λ₀(p) (fun I => constIncl E ((L.formsBasis p).repr ω I))) :
    v = (EC(b)).map L.reductionIso.inv ≫
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp (constAug R) b)
        (.up ℕ)).inv.app L.relComplex ≫
        eqToHom (congrArg (fun a => (EC(a)).obj L.relComplex) hb) := by
  subst f
  rw [eqToHom_refl, Category.comp_id]
  apply HomologicalComplex.hom_ext
  intro p
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let ω : ⋀[E]^p (Ω[E⁄R]) := x
  let y : J(p) → Y := fun I => constIncl E ((L.formsBasis p).repr ω I)
  have he : L.reductionIso.inv.f p ω = gen (constAug R) Λ₀(p) y :=
    L.reductionIso_inv_apply p ω
  refine (hv p ω).trans ?_
  symm
  change (ModuleCat.extendScalarsComp (constAug R) b).inv.app Λ₀(p)
    ((ModuleCat.extendScalars b).map (L.reductionIso.inv.f p) (gen b Ω₀(p) ω)) = _
  erw [map_gen b (L.reductionIso.inv.f p) ω, he]
  exact down_gen (constAug R) b Λ₀(p) y

/-- When `h` maps to zero, the comparison is exactly extension of the
inverse of the fixed-frame special fibre map. -/
theorem cochainIso_reduction (hf : f H(R) ^ m = 0) (h0 : f H(R) = 0) :
    (cochainIso L f q m hf).hom = (EC(c)).map L.reductionIso.inv ≫
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp (constAug R) c)
        (.up ℕ)).inv.app L.relComplex ≫
        eqToHom (congrArg (fun a => (EC(a)).obj L.relComplex) (factors_constAug f h0)) :=
  reduction_square L f c (factors_constAug f h0) _ (normalized_gen L f q m hf h0)

end Normalization

end Precision

end Masullo.ADII.Scholze.RelFrame
