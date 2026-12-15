module

public import Masullo.AppendixA.SmallEtale.SheafifiedEnvelopes
public import Masullo.AppendixA.CoordinateChange.FlagFaceMaps
public import Mathlib.CategoryTheory.Localization.Construction
import Masullo.AppendixA.SmallEtale.OverlapDiagrams_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Strict diagrams on the small site and localization over ordinary forms. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite Limits
open Masullo.ADII (h)
open scoped Classical
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Proposition A.3.6.2, p. 500. Evaluation of an actual complex of sheaves at an
étale object, keeping all cochain degrees and differentials. -/
@[expose] def eval {Z : Scheme.{0}} (W : Z.Etale) :=
  ((sheafSections Z.smallEtaleTopology (ModuleCat.{0} Sh)).obj (op W)).mapHomologicalComplex (.up ℕ)

section OrdinaryMapHelpers

/-- `ℤ`-linear maps out of `Ω^p_A` agreeing on every `b₀ • d b₁ ∧ ⋯ ∧ d b_p` are equal. -/
private theorem sec3r_forms_ext {A M : Type} [CommRing A] [AddCommGroup M] {p : ℕ}
    {f g : ⋀[A]^p (Ω[A⁄ℤ]) →ₗ[ℤ] M}
    (h : ∀ b : Fin (p + 1) → A,
      f (b 0 • exteriorPower.ιMulti A p fun i ↦ KaehlerDifferential.D ℤ A (b i.succ)) =
        g (b 0 • exteriorPower.ιMulti A p fun i ↦ KaehlerDifferential.D ℤ A (b i.succ))) : f = g :=
  LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ) (KaehlerDifferential.D ℤ A)
    (KaehlerDifferential.span_range_derivation ℤ A) p) (by rintro _ ⟨b, rfl⟩; exact h b)

end OrdinaryMapHelpers

section DeRhamPullback

open KaehlerDifferential

variable {A' B' : Type} [CommRing A'] [CommRing B'] [Algebra A' B']

/-- Cross-ring exterior power of the Kähler map `Ω[A'/ℤ] → Ω[B'/ℤ]`. -/
private def sec3r_drMapExt (n : ℕ) : ⋀[A']^n (Ω[A'⁄ℤ]) →ₗ[A'] ⋀[B']^n (Ω[B'⁄ℤ]) :=
  exteriorPower.alternatingMapLinearEquiv
    (({ (exteriorPower.ιMulti B' n (M := Ω[B'⁄ℤ])).toMultilinearMap.restrictScalars A' with
        map_eq_zero_of_eq' := fun v _ _ h hij =>
          (exteriorPower.ιMulti B' n).map_eq_zero_of_eq v h hij } :
      Ω[B'⁄ℤ] [⋀^Fin n]→ₗ[A'] ⋀[B']^n (Ω[B'⁄ℤ])).compLinearMap (map ℤ ℤ A' B'))

private theorem sec3r_drMapExt_ιMulti (n : ℕ) (ω : Fin n → Ω[A'⁄ℤ]) :
    sec3r_drMapExt n (exteriorPower.ιMulti A' n ω) =
      exteriorPower.ιMulti B' n (fun i => map ℤ ℤ A' B' (ω i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem sec3r_drMapExt_smul_ιMulti_D (n : ℕ) (b : A') (x : Fin n → A') :
    sec3r_drMapExt n (b • exteriorPower.ιMulti A' n (fun i => D ℤ A' (x i))) =
      algebraMap A' B' b • exteriorPower.ιMulti B' n
        (fun i => D ℤ B' (algebraMap A' B' (x i))) := by
  rw [map_smul, sec3r_drMapExt_ιMulti, algebraMap_smul]
  simp only [map_D]

private theorem sec3r_drMapExt_d (p : ℕ) (ω : ⋀[A']^p (Ω[A'⁄ℤ])) :
    sec3r_drMapExt (p + 1) (deRhamDifferential (A := ℤ) p ω) =
      deRhamDifferential (A := ℤ) (B := B') p (sec3r_drMapExt p ω) := by
  have key : ((sec3r_drMapExt (A' := A') (B' := B') (p + 1)).restrictScalars ℤ) ∘ₗ
      deRhamDifferential (A := ℤ) (B := A') p =
      deRhamDifferential (A := ℤ) (B := B') p ∘ₗ
        ((sec3r_drMapExt (A' := A') (B' := B') p).restrictScalars ℤ) := by
    refine sec3r_forms_ext fun b => ?_
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply]
    rw [deRhamDifferential_smul_ιMulti_D p b, sec3r_drMapExt_ιMulti, map_smul,
      sec3r_drMapExt_ιMulti]
    simp only [map_D]
    simpa only [algebraMap_smul] using
      (deRhamDifferential_smul_ιMulti_D (A := ℤ) (B := B') p fun i => algebraMap A' B' (b i)).symm
  exact LinearMap.congr_fun key ω

variable (A' B') in
/-- The cochain map of integral de Rham complexes induced by `A' → B'`. -/
private def sec3r_drComplexMap : deRhamComplex ℤ A' ⟶ deRhamComplex ℤ B' :=
  CochainComplex.ofHom
    (fun p => ModuleCat.ofHom ((sec3r_drMapExt (A' := A') (B' := B') p).restrictScalars ℤ))
    fun p => by
      ext ω
      simp only [deRhamComplex_d]
      exact sec3r_drMapExt_d p ω

end DeRhamPullback

/-- Paper: Complete Definition A.3.6.7, p. 503. The ordinary pullback of affine de Rham forms
is characterized on all coefficient multiples of elementary differentials. -/
theorem exists_ordinaryMap {A B : Type} [CommRing A] [CommRing B] (u : A →+* B) :
    ∃! f : KaehlerDifferential.deRhamComplex ℤ A ⟶ KaehlerDifferential.deRhamComplex ℤ B,
      ∀ r (b : A) (a : Fin r → A), f.f r (b • exteriorPower.ιMulti A r
        (fun i ↦ KaehlerDifferential.D ℤ A (a i))) =
        u b • exteriorPower.ιMulti B r (fun i ↦ KaehlerDifferential.D ℤ B (u (a i))) := by
  let _ : Algebra A B := u.toAlgebra
  refine ⟨sec3r_drComplexMap A B, fun r b a ↦ sec3r_drMapExt_smul_ιMulti_D r b a, fun g hg ↦ ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (sec3r_forms_ext fun b ↦ ?_)
  exact (hg r (b 0) (fun i ↦ b i.succ)).trans
    (sec3r_drMapExt_smul_ιMulti_D r (b 0) (fun i ↦ b i.succ)).symm

/-- Paper: Complete Definition A.3.6.7, p. 503. Pullback on ordinary affine de Rham complexes. -/
def ordinaryMap {A B : Type} [CommRing A] [CommRing B] (u : A →+* B) := (exists_ordinaryMap u).exists.choose

/-- Paper: Complete Definition A.3.6.7, p. 503. The named ordinary pullback maps each
elementary de Rham form to the one obtained by applying the ring map to its entries. -/
theorem ordinaryMap_apply {A B : Type} [CommRing A] [CommRing B] (u : A →+* B) (r : ℕ)
    (b : A) (a : Fin r → A) :
    (ordinaryMap u).f r (b • exteriorPower.ιMulti A r (fun i ↦ KaehlerDifferential.D ℤ A (a i))) =
      u b • exteriorPower.ιMulti B r (fun i ↦ KaehlerDifferential.D ℤ B (u (a i))) :=
  (exists_ordinaryMap u).exists.choose_spec r b a

/-- Paper: Complete Definition A.3.6.7, p. 503. Ordinary de Rham forms on the small étale site.
On the affine basis the complex is the usual integral de Rham complex. Its restrictions
are the differential maps for the corresponding ring maps. Scalars act through q=1. -/
structure OrdinaryForms (Z : Scheme.{0}) where
  complex : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ
  atAffine : ∀ W : Z.AffineEtale, (eval ((Scheme.AffineEtale.Spec Z).obj W)).obj complex ≅
    ((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
      (KaehlerDifferential.deRhamComplex ℤ W.left.unop)
  natural : ∀ (V W : Z.AffineEtale) (u : V ⟶ W) (r : ℕ),
    let p := ordinaryMap u.left.unop.hom
    (atAffine W).hom.f r ≫ (ModuleCat.restrictScalars ADII.completedBaseAug).map (p.f r) =
      (complex.X r).obj.map ((Scheme.AffineEtale.Spec Z).map u).op ≫ (atAffine V).hom.f r

/-- Paper: Complete Definition A.3.6.7, p. 503. Ordinary forms and their derivatives are sheaves
on the small étale site with the displayed affine restriction maps. -/
theorem ordinaryForms_nonempty (Z : Scheme.{0}) : Nonempty (OrdinaryForms Z) := by sorry

/-- Paper: Complete Definition A.3.6.7, p. 503. Weak equivalences in the actual slice category of
complexes over the de Rham augmentation are the underlying quasi-isomorphisms. -/
@[expose] def augmentedEquivalences {Z : Scheme.{0}} (Ω : OrdinaryForms Z) :
    MorphismProperty (Over Ω.complex) := fun _ _ u ↦ QuasiIso u.left

/-- Paper: Complete Definition A.3.6.7, p. 503. The localization functor for augmented complexes. -/
@[expose] def localize {Z : Scheme.{0}} (Ω : OrdinaryForms Z) := (augmentedEquivalences Ω).Q

section CylinderHelpers

open CategoryTheory Limits

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- Degree-zero differential of the corrected cylinder: `(Y,S) ↦ (-dY, Y+dS, -Y)`. -/
private noncomputable def sec3r_d0 (K : CochainComplex C ℕ) :
    K.X 1 ⊞ K.X 0 ⟶ K.X 2 ⊞ (K.X 1 ⊞ K.X 1) :=
  biprod.lift (-(biprod.fst ≫ K.d 1 2)) (biprod.lift (biprod.fst + biprod.snd ≫ K.d 0 1) (-biprod.fst))

/-- Positive-degree differential of the corrected cylinder: `(x,a,b) ↦ (-dx, x+da, -x+db)`. -/
private noncomputable def sec3r_dS (K : CochainComplex C ℕ) (n : ℕ) :
    K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) ⟶ K.X (n+3) ⊞ (K.X (n+2) ⊞ K.X (n+2)) :=
  biprod.lift (-(biprod.fst ≫ K.d (n+2) (n+3)))
    (biprod.lift (biprod.fst + biprod.snd ≫ biprod.fst ≫ K.d (n+1) (n+2))
      (-biprod.fst + biprod.snd ≫ biprod.snd ≫ K.d (n+1) (n+2)))

/-- Degree-zero contracting homotopy `(x,a,b) ↦ (-b,0)`. -/
private noncomputable def sec3r_H0 (K : CochainComplex C ℕ) :
    K.X 2 ⊞ (K.X 1 ⊞ K.X 1) ⟶ K.X 1 ⊞ K.X 0 :=
  -(biprod.snd ≫ biprod.snd ≫ biprod.inl)

/-- Positive-degree contracting homotopy `(x,a,b) ↦ (-b,0,0)`. -/
private noncomputable def sec3r_HS (K : CochainComplex C ℕ) (n : ℕ) :
    K.X (n+3) ⊞ (K.X (n+2) ⊞ K.X (n+2)) ⟶ K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) :=
  -(biprod.snd ≫ biprod.snd ≫ biprod.inl)

private theorem sec3r_d0_dS (K : CochainComplex C ℕ) : sec3r_d0 K ≫ sec3r_dS K 0 = 0 := by
  ext <;> simp only [sec3r_d0, sec3r_dS, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.add_comp, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, HomologicalComplex.d_comp_d, comp_zero, zero_comp,

      neg_zero, neg_neg, add_zero, neg_add_cancel, add_neg_cancel]

private theorem sec3r_dS_dS (K : CochainComplex C ℕ) (n : ℕ) :
    sec3r_dS K n ≫ sec3r_dS K (n+1) = 0 := by
  ext <;> simp only [sec3r_dS, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.add_comp, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, HomologicalComplex.d_comp_d, comp_zero, zero_comp,

      neg_zero, neg_neg, add_zero, neg_add_cancel, add_neg_cancel]

private theorem sec3r_htpy0 (K : CochainComplex C ℕ) :
    sec3r_d0 K ≫ sec3r_H0 K + biprod.snd ≫ biprod.inr = 𝟙 _ := by
  ext <;> simp only [sec3r_d0, sec3r_H0,
      biprod.lift_snd_assoc, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, zero_comp, Category.comp_id,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      neg_neg, add_zero, zero_add]

private theorem sec3r_htpy1 (K : CochainComplex C ℕ) :
    sec3r_dS K 0 ≫ sec3r_HS K 0 + sec3r_H0 K ≫ sec3r_d0 K +
      (biprod.snd ≫ (biprod.fst + biprod.snd)) ≫ (biprod.inl ≫ biprod.inr) = 𝟙 _ := by
  ext <;> simp only [sec3r_d0, sec3r_dS, sec3r_H0, sec3r_HS, Category.assoc, biprod.lift_fst,
      biprod.lift_snd, biprod.lift_snd_assoc, Preadditive.add_comp,
      Preadditive.neg_comp, Preadditive.comp_add, Preadditive.comp_neg, comp_zero, zero_comp,
      Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
      biprod.inr_snd, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
      biprod.inr_snd_assoc, neg_zero, neg_neg, add_zero, zero_add, neg_add_cancel]

private theorem sec3r_htpyS (K : CochainComplex C ℕ) (n : ℕ) :
    sec3r_dS K (n+1) ≫ sec3r_HS K (n+1) + sec3r_HS K n ≫ sec3r_dS K n +
      (biprod.snd ≫ (biprod.fst + biprod.snd)) ≫ (biprod.inl ≫ biprod.inr) = 𝟙 _ := by
  ext <;> simp only [sec3r_dS, sec3r_HS, Category.assoc, biprod.lift_fst,
      biprod.lift_snd, biprod.lift_snd_assoc, Preadditive.add_comp,
      Preadditive.neg_comp, Preadditive.comp_add, Preadditive.comp_neg, comp_zero, zero_comp,
      Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
      biprod.inr_snd, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
      biprod.inr_snd_assoc, neg_zero, neg_neg, add_zero, zero_add, neg_add_cancel]


/-- Terms of the corrected cylinder of an `ℕ`-graded cochain complex. -/
private noncomputable def sec3r_cylX (K : CochainComplex C ℕ) : ℕ → C
  | 0 => K.X 1 ⊞ K.X 0
  | n+1 => K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1))

private noncomputable def sec3r_cylD (K : CochainComplex C ℕ) :
    ∀ n, sec3r_cylX K n ⟶ sec3r_cylX K (n+1)
  | 0 => sec3r_d0 K
  | n+1 => sec3r_dS K n

private theorem sec3r_cylD_sq (K : CochainComplex C ℕ) :
    ∀ n, sec3r_cylD K n ≫ sec3r_cylD K (n+1) = 0
  | 0 => sec3r_d0_dS K
  | n+1 => sec3r_dS_dS K n

/-- The corrected cylinder: in degree zero it is `K¹ ⊞ K⁰`, so that the projection to `K`
is a homotopy equivalence also for `ℕ`-graded cochain complexes. -/
private noncomputable def sec3r_cyl (K : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (sec3r_cylX K) (sec3r_cylD K) (sec3r_cylD_sq K)

/-- A cochain map between `ℕ`-graded complexes from consecutive squares. -/
private def sec3r_mkHom {K L : CochainComplex C ℕ} (f : ∀ n, K.X n ⟶ L.X n)
    (h : ∀ n, f n ≫ L.d n (n+1) = K.d n (n+1) ≫ f (n+1)) : K ⟶ L where
  f := f
  comm' := by rintro i _ rfl; exact h i

private theorem sec3r_cyl_d (K : CochainComplex C ℕ) (n : ℕ) :
    (sec3r_cyl K).d n (n+1) = sec3r_cylD K n :=
  CochainComplex.of_d _ _ n

/-- Components of the projection `(x,a,b) ↦ a+b`. -/
private noncomputable def sec3r_πf (K : CochainComplex C ℕ) : ∀ n, sec3r_cylX K n ⟶ K.X n
  | 0 => biprod.snd
  | _+1 => biprod.snd ≫ (biprod.fst + biprod.snd)

/-- Components of the first end `a ↦ (0,a,0)`. -/
private noncomputable def sec3r_ι₀f (K : CochainComplex C ℕ) : ∀ n, K.X n ⟶ sec3r_cylX K n
  | 0 => biprod.inr
  | _+1 => biprod.inl ≫ biprod.inr

/-- Components of the second end `a ↦ (0,0,a)`, corrected in degree zero to `a ↦ (-da,a)`. -/
private noncomputable def sec3r_ι₁f (K : CochainComplex C ℕ) : ∀ n, K.X n ⟶ sec3r_cylX K n
  | 0 => biprod.lift (-K.d 0 1) (𝟙 _)
  | _+1 => biprod.inr ≫ biprod.inr


section Components
variable (K : CochainComplex C ℕ) (n : ℕ)

private theorem sec3r_π_comm0 :
    (biprod.snd : K.X 1 ⊞ K.X 0 ⟶ K.X 0) ≫ K.d 0 1 =
      sec3r_d0 K ≫ ((biprod.snd : K.X 2 ⊞ (K.X 1 ⊞ K.X 1) ⟶ _) ≫ (biprod.fst + biprod.snd)) := by
  ext <;> simp only [sec3r_d0, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_snd_assoc,
      Preadditive.comp_add, Preadditive.comp_neg, zero_comp,
      biprod.inl_fst, biprod.inr_fst,
      biprod.inl_snd_assoc, biprod.inr_snd_assoc,
      neg_zero, add_zero, zero_add,
      add_neg_cancel]

private theorem sec3r_π_commS :
    ((biprod.snd : K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) ⟶ _) ≫ (biprod.fst + biprod.snd)) ≫
      K.d (n+1) (n+2) = sec3r_dS K n ≫
        ((biprod.snd : K.X (n+3) ⊞ (K.X (n+2) ⊞ K.X (n+2)) ⟶ _) ≫ (biprod.fst + biprod.snd)) := by
  ext <;> simp only [sec3r_dS, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_snd_assoc, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.comp_neg, zero_comp,
      biprod.inl_fst, biprod.inr_fst,
      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      neg_zero, add_zero, zero_add,
      add_neg_cancel]

private theorem sec3r_ι₀_comm0 :
    (biprod.inr : K.X 0 ⟶ K.X 1 ⊞ K.X 0) ≫ sec3r_d0 K =
      K.d 0 1 ≫ ((biprod.inl : K.X 1 ⟶ K.X 1 ⊞ K.X 1) ≫ (biprod.inr : _ ⟶ K.X 2 ⊞ _)) := by
  ext <;> simp only [sec3r_d0, Category.assoc, biprod.lift_fst, biprod.lift_snd,

      Preadditive.comp_add, Preadditive.comp_neg, comp_zero, zero_comp, Category.comp_id,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      neg_zero, zero_add
      ]

private theorem sec3r_ι₀_commS :
    ((biprod.inl : K.X (n+1) ⟶ K.X (n+1) ⊞ K.X (n+1)) ≫ (biprod.inr : _ ⟶ K.X (n+2) ⊞ _)) ≫
      sec3r_dS K n = K.d (n+1) (n+2) ≫
        ((biprod.inl : K.X (n+2) ⟶ K.X (n+2) ⊞ K.X (n+2)) ≫ (biprod.inr : _ ⟶ K.X (n+3) ⊞ _)) := by
  ext <;> simp only [sec3r_dS, Category.assoc, biprod.lift_fst, biprod.lift_snd,

      Preadditive.comp_add, Preadditive.comp_neg, comp_zero, zero_comp, Category.comp_id,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      neg_zero, zero_add
      ]

private theorem sec3r_ι₁_comm0 :
    (biprod.lift (-K.d 0 1) (𝟙 _) : K.X 0 ⟶ K.X 1 ⊞ K.X 0) ≫ sec3r_d0 K =
      K.d 0 1 ≫ ((biprod.inr : K.X 1 ⟶ K.X 1 ⊞ K.X 1) ≫ (biprod.inr : _ ⟶ K.X 2 ⊞ _)) := by
  ext <;> simp only [sec3r_d0, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, comp_zero, Category.comp_id,
      Category.id_comp, biprod.inr_fst, biprod.inr_snd,

      HomologicalComplex.d_comp_d, neg_zero, neg_neg, neg_add_cancel
      ]

private theorem sec3r_ι₁_commS :
    ((biprod.inr : K.X (n+1) ⟶ K.X (n+1) ⊞ K.X (n+1)) ≫ (biprod.inr : _ ⟶ K.X (n+2) ⊞ _)) ≫
      sec3r_dS K n = K.d (n+1) (n+2) ≫
        ((biprod.inr : K.X (n+2) ⟶ K.X (n+2) ⊞ K.X (n+2)) ≫ (biprod.inr : _ ⟶ K.X (n+3) ⊞ _)) := by
  ext <;> simp only [sec3r_dS, Category.assoc, biprod.lift_fst, biprod.lift_snd,

      Preadditive.comp_add, Preadditive.comp_neg, comp_zero, zero_comp, Category.comp_id,
      biprod.inr_fst, biprod.inr_snd,
      biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      neg_zero, zero_add
      ]

private theorem sec3r_ι₀_πS :
    ((biprod.inl : K.X (n+1) ⟶ K.X (n+1) ⊞ K.X (n+1)) ≫ (biprod.inr : _ ⟶ K.X (n+2) ⊞ _)) ≫
      ((biprod.snd : K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) ⟶ _) ≫ (biprod.fst + biprod.snd)) =
        𝟙 _ := by
  simp only [Category.assoc,

      Preadditive.comp_add,
      biprod.inl_fst, biprod.inl_snd,
      biprod.inr_snd_assoc,
      add_zero
      ]

private theorem sec3r_ι₁_πS :
    ((biprod.inr : K.X (n+1) ⟶ K.X (n+1) ⊞ K.X (n+1)) ≫ (biprod.inr : _ ⟶ K.X (n+2) ⊞ _)) ≫
      ((biprod.snd : K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) ⟶ _) ≫ (biprod.fst + biprod.snd)) =
        𝟙 _ := by
  simp only [Category.assoc,

      Preadditive.comp_add,
      biprod.inr_fst, biprod.inr_snd,
      biprod.inr_snd_assoc,
      zero_add
      ]

end Components

private theorem sec3r_π_comm (K : CochainComplex C ℕ) (n : ℕ) :
    sec3r_πf K n ≫ K.d n (n+1) = (sec3r_cyl K).d n (n+1) ≫ sec3r_πf K (n+1) := by
  rw [sec3r_cyl_d]
  cases n with
  | zero => exact sec3r_π_comm0 K
  | succ n => exact sec3r_π_commS K n

private theorem sec3r_ι₀_comm (K : CochainComplex C ℕ) (n : ℕ) :
    sec3r_ι₀f K n ≫ (sec3r_cyl K).d n (n+1) = K.d n (n+1) ≫ sec3r_ι₀f K (n+1) := by
  rw [sec3r_cyl_d]
  cases n with
  | zero => exact sec3r_ι₀_comm0 K
  | succ n => exact sec3r_ι₀_commS K n

private theorem sec3r_ι₁_comm (K : CochainComplex C ℕ) (n : ℕ) :
    sec3r_ι₁f K n ≫ (sec3r_cyl K).d n (n+1) = K.d n (n+1) ≫ sec3r_ι₁f K (n+1) := by
  rw [sec3r_cyl_d]
  cases n with
  | zero => exact sec3r_ι₁_comm0 K
  | succ n => exact sec3r_ι₁_commS K n

private noncomputable def sec3r_π (K : CochainComplex C ℕ) : sec3r_cyl K ⟶ K :=
  sec3r_mkHom (sec3r_πf K) (sec3r_π_comm K)

private noncomputable def sec3r_ι₀ (K : CochainComplex C ℕ) : K ⟶ sec3r_cyl K :=
  sec3r_mkHom (sec3r_ι₀f K) (sec3r_ι₀_comm K)

private noncomputable def sec3r_ι₁ (K : CochainComplex C ℕ) : K ⟶ sec3r_cyl K :=
  sec3r_mkHom (sec3r_ι₁f K) (sec3r_ι₁_comm K)

private theorem sec3r_ι₀_π (K : CochainComplex C ℕ) : sec3r_ι₀ K ≫ sec3r_π K = 𝟙 K := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  cases n with
  | zero => exact biprod.inr_snd
  | succ n => exact sec3r_ι₀_πS K n

private theorem sec3r_ι₁_π (K : CochainComplex C ℕ) : sec3r_ι₁ K ≫ sec3r_π K = 𝟙 K := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  cases n with
  | zero => exact biprod.lift_snd _ _
  | succ n => exact sec3r_ι₁_πS K n

/-- The contracting homotopy, as a family indexed by the relation of the complex shape. -/
private noncomputable def sec3r_cylH (K : CochainComplex C ℕ) :
    ∀ n, (sec3r_cyl K).X (n+1) ⟶ (sec3r_cyl K).X n
  | 0 => sec3r_H0 K
  | n+1 => sec3r_HS K n

private noncomputable def sec3r_hfam (K : CochainComplex C ℕ) :
    ∀ i j, (ComplexShape.up ℕ).Rel j i → ((sec3r_cyl K).X i ⟶ (sec3r_cyl K).X j) :=
  fun _ j hij ↦ eqToHom (congrArg (sec3r_cyl K).X hij.symm) ≫ sec3r_cylH K j

private theorem sec3r_id_eq (K : CochainComplex C ℕ) :
    𝟙 (sec3r_cyl K) = Homotopy.nullHomotopicMap' (sec3r_hfam K) + sec3r_π K ≫ sec3r_ι₀ K := by
  ext n
  rw [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.id_f]
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right (k₀ := 1) rfl (fun l hl ↦ by
      simp only [ComplexShape.up_Rel] at hl; omega), sec3r_hfam, eqToHom_refl, Category.id_comp,
      sec3r_cyl_d]
    exact (sec3r_htpy0 K).symm
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n) (k₀ := n+2) rfl rfl, sec3r_hfam, sec3r_hfam,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, sec3r_cyl_d, sec3r_cyl_d]
    cases n with
    | zero => exact (sec3r_htpy1 K).symm
    | succ n => exact (sec3r_htpyS K n).symm

/-- The projection of the corrected cylinder is a homotopy equivalence. -/
private noncomputable def sec3r_cylEquiv (K : CochainComplex C ℕ) :
    HomotopyEquiv (sec3r_cyl K) K where
  hom := sec3r_π K
  inv := sec3r_ι₀ K
  homotopyHomInvId := ((Homotopy.ofEq (sec3r_id_eq K)).trans
    (((Homotopy.nullHomotopy' (sec3r_hfam K)).add (Homotopy.refl (sec3r_π K ≫ sec3r_ι₀ K))).trans
      (Homotopy.ofEq (zero_add _)))).symm
  homotopyInvHomId := Homotopy.ofEq (sec3r_ι₀_π K)


section PhiComponents
variable {K L M : CochainComplex C ℕ}

private theorem sec3r_φ_comm0 (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1)) :
    biprod.desc (h 0) (f.f 0) ≫ L.d 0 1 =
      sec3r_d0 K ≫ biprod.desc (h 1) (biprod.desc (f.f 1) (g.f 1)) := by
  have h1 := hfS 0
  ext <;> simp only [sec3r_d0, Category.assoc,
      Preadditive.add_comp, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, zero_comp,

      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.lift_desc, HomologicalComplex.Hom.comm, neg_zero,
      add_zero, zero_add]
  · rw [h1]; abel

private theorem sec3r_φ_commS (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1)) (n : ℕ) :
    biprod.desc (h (n+1)) (biprod.desc (f.f (n+1)) (g.f (n+1))) ≫ L.d (n+1) (n+2) =
      sec3r_dS K n ≫ biprod.desc (h (n+2)) (biprod.desc (f.f (n+2)) (g.f (n+2))) := by
  have h1 := hfS (n+1)
  ext <;> simp only [sec3r_dS, Category.assoc,
      Preadditive.add_comp, Preadditive.neg_comp,
      Preadditive.comp_add, Preadditive.comp_neg, zero_comp,

      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.lift_desc, HomologicalComplex.Hom.comm, neg_zero,
      add_zero, zero_add]
  · rw [h1]; abel

private theorem sec3r_ι₁_φ0 (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hf0 : f.f 0 = K.d 0 1 ≫ h 0 + g.f 0) :
    (biprod.lift (-K.d 0 1) (𝟙 _) : K.X 0 ⟶ K.X 1 ⊞ K.X 0) ≫ biprod.desc (h 0) (f.f 0) =
      g.f 0 := by
  rw [biprod.lift_desc, hf0, Preadditive.neg_comp, Category.id_comp]; abel

private theorem sec3r_φ_over0 (f : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (εK : K ⟶ M) (εL : L ⟶ M) (hf : f ≫ εL = εK)
    (hh : ∀ n, h n ≫ εL.f n = 0) :
    biprod.desc (h 0) (f.f 0) ≫ εL.f 0 = biprod.snd ≫ εK.f 0 := by
  rw [← hf]
  ext <;> simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_snd_assoc,
    biprod.inr_snd_assoc, hh, zero_comp, HomologicalComplex.comp_f]

private theorem sec3r_φ_overS (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (εK : K ⟶ M) (εL : L ⟶ M) (hf : f ≫ εL = εK) (hg : g ≫ εL = εK)
    (hh : ∀ n, h n ≫ εL.f n = 0) (n : ℕ) :
    biprod.desc (h (n+1)) (biprod.desc (f.f (n+1)) (g.f (n+1))) ≫ εL.f (n+1) =
      ((biprod.snd : K.X (n+2) ⊞ (K.X (n+1) ⊞ K.X (n+1)) ⟶ _) ≫ (biprod.fst + biprod.snd)) ≫
        εK.f (n+1) := by
  subst hf
  have hg' := congrArg (fun e ↦ HomologicalComplex.Hom.f e (n+1)) hg
  simp only [HomologicalComplex.comp_f] at hg'
  ext <;> simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_snd_assoc,
    biprod.inr_snd_assoc, hh, zero_comp, HomologicalComplex.comp_f, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inr_fst_assoc,
    add_zero, zero_add, hg']

end PhiComponents

/-- Components of the map `(x,a,b) ↦ h x + f a + g b` out of the corrected cylinder. -/
private noncomputable def sec3r_φf {K L : CochainComplex C ℕ} (f g : K ⟶ L)
    (h : ∀ n, K.X (n+1) ⟶ L.X n) : ∀ n, sec3r_cylX K n ⟶ L.X n
  | 0 => biprod.desc (h 0) (f.f 0)
  | n+1 => biprod.desc (h (n+1)) (biprod.desc (f.f (n+1)) (g.f (n+1)))

/-- The map out of the corrected cylinder determined by a homotopy. -/
private noncomputable def sec3r_φ {K L : CochainComplex C ℕ} (f g : K ⟶ L)
    (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1)) :
    sec3r_cyl K ⟶ L :=
  sec3r_mkHom (sec3r_φf f g h) fun n ↦ by
    rw [sec3r_cyl_d]
    cases n with
    | zero => exact sec3r_φ_comm0 f g h hfS
    | succ n => exact sec3r_φ_commS f g h hfS n

section PhiProperties
variable {K L M : CochainComplex C ℕ}

private theorem sec3r_ι₀_φ (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1)) :
    sec3r_ι₀ K ≫ sec3r_φ f g h hfS = f := by
  ext n
  rw [HomologicalComplex.comp_f]
  cases n with
  | zero => exact biprod.inr_desc _ _
  | succ n =>
    exact (Category.assoc _ _ _).trans ((congrArg _ (biprod.inr_desc _ _)).trans
      (biprod.inl_desc _ _))

private theorem sec3r_ι₁_φ (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1))
    (hf0 : f.f 0 = K.d 0 1 ≫ h 0 + g.f 0) :
    sec3r_ι₁ K ≫ sec3r_φ f g h hfS = g := by
  ext n
  rw [HomologicalComplex.comp_f]
  cases n with
  | zero => exact sec3r_ι₁_φ0 f g h hf0
  | succ n =>
    exact (Category.assoc _ _ _).trans ((congrArg _ (biprod.inr_desc _ _)).trans
      (biprod.inr_desc _ _))

private theorem sec3r_φ_over (f g : K ⟶ L) (h : ∀ n, K.X (n+1) ⟶ L.X n)
    (hfS : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ L.d n (n+1) + g.f (n+1))
    (εK : K ⟶ M) (εL : L ⟶ M) (hf : f ≫ εL = εK) (hg : g ≫ εL = εK)
    (hh : ∀ n, h n ≫ εL.f n = 0) :
    sec3r_φ f g h hfS ≫ εL = sec3r_π K ≫ εK := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  cases n with
  | zero => exact sec3r_φ_over0 f h εK εL hf hh
  | succ n => exact sec3r_φ_overS f g h εK εL hf hg hh n

end PhiProperties

end CylinderHelpers

/-- Paper: Complete Lemma A.3.6.8, p. 503. A cochain homotopy whose composite with the
augmentation vanishes identifies the two endpoints after localization in the slice. -/
theorem homotopy_over {Z : Scheme.{0}} (Ω : OrdinaryForms Z) (A B : Over Ω.complex)
    (f g : A ⟶ B) (D : Homotopy f.left g.left) (_hD : ∀ i j, D.hom i j ≫ B.hom.f j = 0) :
    (localize Ω).map f = (localize Ω).map g := by
  have hf0 : f.left.f 0 = A.left.d 0 1 ≫ D.hom 1 0 + g.left.f 0 := by
    have h := D.comm 0
    rwa [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero] at h
  have hfS : ∀ n, f.left.f (n+1) = A.left.d (n+1) (n+2) ≫ D.hom (n+2) (n+1) +
      D.hom (n+1) n ≫ B.left.d n (n+1) + g.left.f (n+1) := fun n ↦ by
    have h := D.comm (n+1)
    rwa [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at h
  let Cy : Over Ω.complex := Over.mk (sec3r_π A.left ≫ A.hom)
  let P : Cy ⟶ A := Over.homMk (sec3r_π A.left) rfl
  let I0 : A ⟶ Cy := Over.homMk (sec3r_ι₀ A.left) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ A.hom) (sec3r_ι₀_π A.left)).trans (Category.id_comp _)))
  let I1 : A ⟶ Cy := Over.homMk (sec3r_ι₁ A.left) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ A.hom) (sec3r_ι₁_π A.left)).trans (Category.id_comp _)))
  let h : ∀ n, A.left.X (n+1) ⟶ B.left.X n := fun n ↦ D.hom (n+1) n
  have hfS' : ∀ n, f.left.f (n+1) = A.left.d (n+1) (n+2) ≫ h (n+1) + h n ≫ B.left.d n (n+1) +
      g.left.f (n+1) := hfS
  have hh : ∀ n, h n ≫ B.hom.f n = 0 := fun n ↦ _hD _ _
  let φ := sec3r_φ f.left g.left h hfS'
  have hφ : φ ≫ B.hom = sec3r_π A.left ≫ A.hom :=
    sec3r_φ_over f.left g.left h hfS' A.hom B.hom (Over.w f) (Over.w g) hh
  let Φ : Cy ⟶ B := Over.homMk φ hφ
  have hI0 : I0 ≫ Φ = f := Over.OverMorphism.ext (sec3r_ι₀_φ _ _ _ hfS')
  have hI1 : I1 ≫ Φ = g := Over.OverMorphism.ext (sec3r_ι₁_φ _ _ _ hfS' hf0)
  have hI0P : I0 ≫ P = 𝟙 A := Over.OverMorphism.ext (sec3r_ι₀_π A.left)
  have hI1P : I1 ≫ P = 𝟙 A := Over.OverMorphism.ext (sec3r_ι₁_π A.left)
  have hW : augmentedEquivalences Ω P :=
    show QuasiIso (sec3r_cylEquiv A.left).hom from inferInstance
  have hP : IsIso ((localize Ω).map P) :=
    Localization.inverts (augmentedEquivalences Ω).Q (augmentedEquivalences Ω) P hW
  have h0 : (localize Ω).map I0 = inv ((localize Ω).map P) := by
    apply IsIso.eq_inv_of_inv_hom_id
    rw [← CategoryTheory.Functor.map_comp, hI0P, CategoryTheory.Functor.map_id]
  have h1 : (localize Ω).map I1 = inv ((localize Ω).map P) := by
    apply IsIso.eq_inv_of_inv_hom_id
    rw [← CategoryTheory.Functor.map_comp, hI1P, CategoryTheory.Functor.map_id]
  rw [← hI0, ← hI1, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h0, h1]


/-- Paper: Complete Proposition A.3.6.2, p. 500. Specialize a fixed flag to a single algebra and
view its face presentation over that algebra using the specified equality of flags. -/
@[expose] def constantFace {n : ℕ} (F : PresentationFlag n) (s : F.Selectors) {R : CommAlgCat.{0} S}
    (hF : F.rings = (Functor.const _).obj R) (E : {E : Finset (Fin (n+1)) // E.Nonempty}) :
    PolynomialPresentation R :=
  cast (congrArg (fun A : CommAlgCat.{0} S ↦ PolynomialPresentation A)
    (congrArg (fun D : Fin (n+1) ⥤ CommAlgCat.{0} S ↦ D.obj (E.val.max' E.property)) hF))
    (F.face s E.val E.property)

section ConstantFaceHelpers

/-- Transporting a polynomial presentation along an equality of algebras keeps regularity. -/
private theorem sec3r_cast_regular {A B : CommAlgCat.{0} S} (e : A = B)
    (T : PolynomialPresentation A) :
    (cast (congrArg (fun C : CommAlgCat.{0} S ↦ PolynomialPresentation C) e) T).data.RegularEquations ↔
      T.data.RegularEquations := by
  subst e; rfl

end ConstantFaceHelpers

/-- Paper: Complete Proposition A.3.6.2, p. 500. Each constant face retains the regular list
from the simultaneous presentation. -/
theorem constantFace_regular {n : ℕ} (F : PresentationFlag n) (s : F.Selectors) {R : CommAlgCat.{0} S}
    (hF : F.rings = (Functor.const _).obj R) (E : {E : Finset (Fin (n+1)) // E.Nonempty}) :
    (constantFace F s hF E).data.RegularEquations := by
  refine (sec3r_cast_regular (congrArg (fun D : Fin (n+1) ⥤ CommAlgCat.{0} S ↦
    D.obj (E.val.max' E.property)) hF) (F.face s E.val E.property)).2 ?_
  have hU : (F.exists_face s E.val E.property).choose.RegularEquations := by
    show RingTheory.Sequence.IsRegular _ (List.ofFn (F.exists_face s E.val E.property).choose.equation)
    rw [(F.exists_face s E.val E.property).choose_spec.2.1]
    exact F.equations_regular s E.val E.property
  exact hU

/-- Paper: Complete Proposition A.3.6.2, p. 500. The face diagram is a functor of actual sheaf
complexes. Its values on affine objects are the extended tensor complexes, the global
sections diagram recovers the original polynomial factor maps, and each face arrow
is a quasi-isomorphism. -/
theorem sheafified_faces {n : ℕ} (F : PresentationFlag n) (s : F.Selectors) (X : AffineChart)
    (hF : F.rings = (Functor.const _).obj X.ring) :
    let Faces := {E : Finset (Fin (n+1)) // E.Nonempty}
    let hat := ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)
    let global := eval (Scheme.Etale.mk (𝟙 (fibre X)))
    ∃ K : Faces ⥤ CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℕ,
      (∀ (E : Faces) (V : (fibre X).AffineEtale),
        let W := (Scheme.AffineEtale.Spec _).obj V
        ∀ L : AmbientLift (constantFace F s hF E) W,
          Nonempty ((eval W).obj (K.obj E) ≅ hat.obj (L.complex (constantFace_regular F s hF E)))) ∧
      (∀ (E G : Faces) (i : E ⟶ G), QuasiIso (K.map i)) ∧
      ∃ e : ∀ E : Faces, global.obj (K.obj E) ≅ hat.obj (F.face s E.val E.property).complex,
        ∀ (E G : Faces) (i : E ⟶ G), global.map (K.map i) ≫ (e G).hom =
          (e E).hom ≫ hat.map (F.map s E.property G.property (leOfHom i)) := by sorry

section LineHelpers

/-- On the special fibre of the affine line the coordinate has nonzero differential:
specializing `q ↦ 1` maps it to the basis differential `dX` of `ℤ[X]`. -/
private theorem sec3r_D_ne :
    KaehlerDifferential.D ℤ (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S))
      (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ≠ 0 := by
  let A := MvPolynomial (Fin 1) S
  let T := MvPolynomial (Fin 1) ℤ
  let ψ : A →+* T := MvPolynomial.map (Polynomial.evalRingHom 1)
  have hker : hIdeal A ≤ RingHom.ker ψ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C, Masullo.ADII.h, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  let g : A ⧸ hIdeal A →+* T := Ideal.Quotient.lift _ ψ fun a ha ↦ hker ha
  let _ : Algebra (A ⧸ hIdeal A) T := g.toAlgebra
  intro h0
  have h1 := congrArg (KaehlerDifferential.map ℤ ℤ (A ⧸ hIdeal A) T) h0
  rw [KaehlerDifferential.map_D, map_zero] at h1
  have h2 : algebraMap (A ⧸ hIdeal A) T (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      MvPolynomial.X 0 := by
    show ψ (MvPolynomial.X 0) = _
    exact MvPolynomial.map_X _ _
  rw [h2, ← KaehlerDifferential.mvPolynomialBasis_apply] at h1
  exact (KaehlerDifferential.mvPolynomialBasis ℤ (Fin 1)).ne_zero 0 h1

/-- In degree zero the integral de Rham differential is the universal derivation, read
through `⋀[R]^0 Ω ≅ R` and `⋀[R]^1 Ω ≅ Ω`. -/
private theorem sec3r_oneEquiv_d_zero {R : Type} [CommRing R] (ξ : ⋀[R]^0 (Ω[R⁄ℤ])) :
    exteriorPower.oneEquiv R (Ω[R⁄ℤ]) (KaehlerDifferential.deRhamDifferential (A := ℤ) 0 ξ) =
      KaehlerDifferential.D ℤ R (exteriorPower.zeroEquiv R (Ω[R⁄ℤ]) ξ) := by
  refine LinearMap.congr_fun (sec3r_forms_ext
    (f := (exteriorPower.oneEquiv R (Ω[R⁄ℤ])).toLinearMap.restrictScalars ℤ ∘ₗ
      KaehlerDifferential.deRhamDifferential (A := ℤ) 0)
    (g := (KaehlerDifferential.D ℤ R).toLinearMap ∘ₗ
      (exteriorPower.zeroEquiv R (Ω[R⁄ℤ])).toLinearMap.restrictScalars ℤ) fun b ↦ ?_) ξ
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, KaehlerDifferential.deRhamDifferential_smul_ιMulti_D, map_smul,
    exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  simp

/-- If the degree-zero de Rham differential vanishes, so does every exact differential. -/
private theorem sec3r_D_eq_zero {R : Type} [CommRing R]
    (hd : (KaehlerDifferential.deRhamComplex ℤ R).d 0 1 = 0) (r : R) :
    KaehlerDifferential.D ℤ R r = 0 := by
  have h := sec3r_oneEquiv_d_zero (R := R)
    ((exteriorPower.zeroEquiv R (Ω[R⁄ℤ])).symm r)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h]
  have h3 : KaehlerDifferential.deRhamDifferential (A := ℤ) (B := R) 0
      ((exteriorPower.zeroEquiv R (Ω[R⁄ℤ])).symm r) = 0 := by
    have := congrArg (fun φ ↦ φ.hom ((exteriorPower.zeroEquiv R (Ω[R⁄ℤ])).symm r)) hd
    exact this
  rw [h3, map_zero]

/-- Vanishing of the sheaf differential forces vanishing of the affine de Rham differential. -/
private theorem sec3r_affine_d_eq_zero {Z : Scheme.{0}} (Ω : OrdinaryForms Z) (W : Z.AffineEtale)
    (hd : Ω.complex.d 0 1 = 0) :
    (KaehlerDifferential.deRhamComplex ℤ W.left.unop).d 0 1 = 0 := by
  let e := Ω.atAffine W
  have hE : ((eval ((Scheme.AffineEtale.Spec Z).obj W)).obj Ω.complex).d 0 1 = 0 := by
    rw [eval, Functor.mapHomologicalComplex_obj_d, hd, Functor.map_zero]
  have hc := e.hom.comm 0 1
  rw [hE, zero_comp, Functor.mapHomologicalComplex_obj_d] at hc
  have hT := (cancel_epi (e.hom.f 0)).1 (hc.trans (comp_zero).symm)
  ext x
  have := congrArg (fun φ ↦ φ.hom x) hT
  exact this

end LineHelpers

/-- Paper: Complete Definition A.3.6.7, p. 503. For the line, ordinary forms have nonzero
differential and the identity of the de Rham augmentation is an augmented equivalence. -/
theorem ordinary_line_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    ∃ Ω : OrdinaryForms (fibre X), Ω.complex.d 0 1 ≠ 0 ∧
      let K := Over.mk (𝟙 Ω.complex)
      augmentedEquivalences Ω (𝟙 K) ∧ IsIso ((localize Ω).map (𝟙 K)) := by
  intro A X
  obtain ⟨Ω⟩ := ordinaryForms_nonempty (fibre X)
  refine ⟨Ω, fun hd ↦ ?_, ?_⟩
  · let R := CommRingCat.of (X.ring ⧸ hIdeal X.ring)
    let ι : Spec R ⟶ fibre X := 𝟙 (Spec R)
    have : Etale ι := (inferInstance : Etale (𝟙 (Spec R)))
    let W : (fibre X).AffineEtale := Scheme.AffineEtale.mk ι
    exact sec3r_D_ne (sec3r_D_eq_zero (R := MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S))
      (sec3r_affine_d_eq_zero Ω W hd) _)
  · intro K
    refine ⟨?_, ?_⟩
    · show QuasiIso (𝟙 Ω.complex)
      infer_instance
    · rw [CategoryTheory.Functor.map_id]
      infer_instance

end Masullo.ADI.EtaleSite
