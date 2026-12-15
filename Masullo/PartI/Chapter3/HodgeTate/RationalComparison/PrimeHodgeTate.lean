module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeNatural
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete I.3.1.3.1, p. 76. Naturality of the Hodge–Tate comparison
for the original envelope at prime powers. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat


local notation "N" => (ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor _)


section

variable {R k : Type} [CommRing R] [CommRing k] (t : R) (f : R →+* k)
local notation "F" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
  (ComplexShape.up ℤ))

private theorem projection {X : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : ∀ i, IsSMulRegular (X.X i) t)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    {W : CochainComplex (ModuleCat.{0} k) ℤ}
    (p : (F).obj (decalage t X h) ⟶ W)
    (γ : W ≅ (F).obj (bockstein t X h)) (n : ℤ)
    (hp : ∀ x : decalageCycles t X n,
      (p ≫ γ.hom).f n ((1 : k) ⊗ₜ[R,f] x) =
        (1 : k) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t X n) x)) :
    Epi (p.f n) ∧ ∃ e : W.X n ≅ ((F).obj X).homology n,
      ∀ x : decalageCycles t X n, ∃ z : ((F).obj X).cycles n,
        ((F).obj X).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
        (p.f n ≫ e.hom) ((1 : k) ⊗ₜ[R,f] x) = ((F).obj X).homologyπ n z := by
  obtain ⟨ρ, hρ⟩ := bockstein_flat_specialization t X h f hf n
  have hep : Epi ((p ≫ γ.hom).f n) := by
    constructor
    intro Z a b he
    apply ModuleCat.ExtendScalars.hom_ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t X n) q
    refine (congrArg a (hp x).symm).trans ?_
    exact (ConcreteCategory.congr_hom he _).trans (congrArg b (hp x))
  refine ⟨(epi_comp_iff_of_isIso (p.f n) (γ.hom.f n)).mp hep, (HomologicalComplex.eval _ _ n).mapIso γ ≪≫ ρ, ?_⟩
  intro x
  obtain ⟨z, hz, hπ⟩ := hρ x
  exact ⟨z, hz, (congrArg ρ.hom (hp x)).trans hπ⟩

private theorem commute {X Y : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : ∀ i, IsSMulRegular (X.X i) t) (j : ∀ i, IsSMulRegular (Y.X i) t)
    (u : X ⟶ Y) {W V : CochainComplex (ModuleCat.{0} k) ℤ} (v : W ⟶ V)
    (p : (F).obj (decalage t X h) ⟶ W) (q : (F).obj (decalage t Y j) ⟶ V)
    (hpq : (F).map (NaturalEta.lift t h j u) ≫ q = p ≫ v)
    (n : ℤ) (ep : Epi (p.f n)) (a : W.X n ≅ ((F).obj X).homology n)
    (b : V.X n ≅ ((F).obj Y).homology n)
    (ha : ∀ x : decalageCycles t X n, ∃ z : ((F).obj X).cycles n,
        ((F).obj X).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
        (p.f n ≫ a.hom) ((1 : k) ⊗ₜ[R,f] x) = ((F).obj X).homologyπ n z)
    (hb : ∀ x : decalageCycles t Y n, ∃ z : ((F).obj Y).cycles n,
        ((F).obj Y).iCycles n z = (1 : k) ⊗ₜ[R,f] x.val ∧
        (q.f n ≫ b.hom) ((1 : k) ⊗ₜ[R,f] x) = ((F).obj Y).homologyπ n z) :
    v.f n ≫ b.hom = a.hom ≫ homologyMap ((F).map u) n := by
  apply (cancel_epi (p.f n)).mp
  have hh := HomologicalComplex.congr_hom hpq n
  rw [comp_f, comp_f] at hh
  rw [← Category.assoc, ← hh, Category.assoc, ← Category.assoc (p.f n)]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let y := ((NaturalEta.lift t h j u).f n).hom x
  obtain ⟨z, hz, hπ⟩ := ha x
  obtain ⟨w, hw, hπ'⟩ := hb y
  let r := (F).map u
  have he : cyclesMap r n z = w := by
    apply (ModuleCat.mono_iff_injective (((F).obj Y).iCycles n)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i r n) z).trans ?_
    rw [ModuleCat.comp_apply, hz, hw]
    exact (ModuleCat.ExtendScalars.map_tmul f (u.f n) 1 x.val).trans
      (congrArg (fun a => (1 : k) ⊗ₜ[R,f] a) (NaturalEta.lift_val t h j u n x).symm)
  have hh' := ConcreteCategory.congr_hom (homologyπ_naturality r n) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, he] at hh'
  exact hπ'.trans (hh'.symm.trans (congrArg (homologyMap r n) hπ.symm))

end

private theorem move_degree {k : Type} [CommRing k]
    {D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ} (r : D ⟶ W)
    (hr : ∀ A, IsIso (extendMap (r.app A) upN))
    (n : ℕ) (H : SmoothZ ⥤ ModuleCat.{0} k)
    (e : ∀ A, ((W.obj A).extend upN).X (n : ℤ) ≅ H.obj A)
    (he : ∀ {A B : SmoothZ} (f : A ⟶ B),
      (extendMap (W.map f) upN).f n ≫ (e B).hom = (e A).hom ≫ H.map f) :
    ∃ a : ∀ A, (D.obj A).X n ≅ H.obj A, ∀ {A B : SmoothZ} (f : A ⟶ B),
      (D.map f).f n ≫ (a B).hom = (a A).hom ≫ H.map f := by
  let j (A : SmoothZ) := (D.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl
  let r' (A : SmoothZ) := extendMap (r.app A) upN
  have hi (A : SmoothZ) : IsIso (r' A) := hr A
  refine ⟨fun A => (j A).symm ≪≫ asIso ((r' A).f n) ≪≫ e A, ?_⟩
  intro A B f
  have h : extendMap (D.map f) upN ≫ r' B = r' A ≫ extendMap (W.map f) upN := by
    unfold r'
    rw [← extendMap_comp, ← extendMap_comp, r.naturality]
  have he' := HomologicalComplex.congr_hom h n
  rw [comp_f, comp_f] at he'
  have hj : (D.map f).f n ≫ (j B).inv =
      (j A).inv ≫ (extendMap (D.map f) upN).f n := by
    rw [extendMap_f _ upN (i := n) (i' := (n : ℤ)) rfl]
    exact (Iso.inv_hom_id_assoc (j A) _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [← Category.assoc, hj, Category.assoc, ← Category.assoc _ ((r' B).f n), he']
  simp only [Category.assoc, he f]

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76, first formula. In every nonnegative
degree the cohomology of the original rational fibre model is naturally
isomorphic to differential forms. The maps on forms are specified on
generators for every morphism of smooth algebras. -/
theorem prime_hodge_tate_natural {m : ℕ} [NeZero m] (hm : IsPrimePow m) :
    let k := CyclotomicField m ℚ
    let X := N ⋙ G[m]
    ∃ (D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (ω : ∀ A, D.obj A ≅ deRhamComplexOver k A),
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
          v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
            (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
            g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ n : ℕ, ∃ e : ∀ A, (D.obj A).X n ≅ (X.obj A).homology (n : ℤ),
        ∀ {A B : SmoothZ} (f : A ⟶ B),
          (D.map f).f n ≫ (e B).hom = (e A).hom ≫ homologyMap (X.map f) n) ∧
      ∀ (A : SmoothZ) C, IsCyclotomicCompletion (derivedTotal habiroData A) C →
        Nonempty (DerivedCategory.Q.obj (X.obj A) ≅ derivedBaseChange (zetaHom m) C) := by
  intro k X
  let t := t[cycl m]
  have hc : IsCyclOrQInt m (cycl m) := Or.inl rfl
  obtain ⟨K, D, W, φ, ω, l, r, -, -, hf, -, ⟨a, ha, -, hγ⟩, -⟩ := prime_natural hm hc
  have ha' : a = 1 :=
    mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero m ℤ) (ha.symm.trans (mul_one _).symm)
  subst a
  refine ⟨D, ω, fun f => (hf f).2, ?_, fun A C hC =>
    habiro_beta_normalization_raw A hm.one_lt C hC⟩
  intro n
  choose γ β hβ hp using hγ
  have hr (A : SmoothZ) : IsIso (extendMap (r.app A) upN) := by
    have hi : IsIso (extendMap (ω A).hom upN) :=
      inferInstanceAs (IsIso ((ComplexShape.embeddingUpNat.extendFunctor _).map (ω A).hom))
    exact IsIso.of_isIso_fac_right (hβ A)
  let p (A : SmoothZ) := φ A ≫ extendMap (l.app A) upN
  let reg (A : SmoothZ) := habiro_nerve_regular A hm.one_lt hc
  have proj (A : SmoothZ) (x : decalageCycles t E[A] n) :
      (p A ≫ (γ A).hom).f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
        (1 : k) ⊗ₜ[Habiro,zetaHom m] (Submodule.Quotient.mk (p := bocksteinRel t E[A] n) x) := by
    obtain ⟨y, hy, ey⟩ := hp A n x
    have he : y = x := Subtype.ext hy
    subst y
    rw [map_one, one_pow] at ey
    unfold p
    rw [Category.assoc]
    exact ey
  have pe (A : SmoothZ) := projection t (zetaHom m) (reg A) (zetaHom_flat_factor hm.one_lt)
    (p A) (γ A) n (proj A)
  choose e he using fun A => (pe A).2
  let H := X ⋙ homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) (n : ℤ)
  apply move_degree r hr n H e
  intro A B f
  have hh : G[m].map (NaturalEta.lift t (reg A) (reg B) ((N).map f)) ≫ p B =
      p A ≫ extendMap (W.map f) upN := by
    unfold p
    rw [← Category.assoc, (hf f).1, Category.assoc, Category.assoc,
      ← extendMap_comp, ← extendMap_comp, l.naturality]
  exact commute t (zetaHom m) (reg A) (reg B) ((N).map f) (extendMap (W.map f) upN)
    (p A) (p B) hh n (pe A).1 (e A) (e B) (he A) (he B)

end Masullo.ADII.Hab.Original
