module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-! Complete, Part I, Chapter 3.

ADII, Theorem 10.5.1. Functoriality of the specialized décalage and its
comparison with the nonnegative complex on smooth algebras. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.NaturalEta

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.embeddingUpNat
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "E[" ν "," A "]" => (HomologicalComplex.extend (totalComplex (enlargedData ν) A) upN)

section

variable {R : Type} [CommRing R] (t : R)
    {M N : CochainComplex (ModuleCat.{0} R) ℤ}

private theorem preservesCycles (f : M ⟶ N) (i : ℤ) (x : M.X i)
    (hx : x ∈ decalageCycles t M i) : (f.f i).hom x ∈ decalageCycles t N i := by
  obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t M i x).mp hx
  apply (mem_decalageCycles_iff t N i _).mpr
  refine ⟨(f.f (i + 1)).hom y, ?_⟩
  rw [← map_smul, hy, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]

/-- A cochain map on the submodules defining the décalage. -/
def lift (hM : ∀ i, IsSMulRegular (M.X i) t) (hN : ∀ i, IsSMulRegular (N.X i) t)
    (f : M ⟶ N) : decalage t M hM ⟶ decalage t N hN where
  f i := ModuleCat.ofHom ((f.f i).hom.restrict (preservesCycles t f i))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [decalage_d, decalage_d]
    ext x
    apply Subtype.ext
    change decalageDiv t N hN i ⟨(f.f i).hom x.val, preservesCycles t f i _ x.property⟩ =
      (f.f (i + 1)).hom (decalageDiv t M hM i x)
    apply hN (i + 1)
    change t • _ = t • _
    rw [smul_decalageDiv, ← map_smul]
    change (N.d i (i+1)).hom ((f.f i).hom x.val) = _
    rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]
    exact congrArg (f.f (i+1)).hom (smul_decalageDiv t M hM i x).symm

/-- Restriction of the original component, with no choice of representative. -/
theorem lift_val (hM : ∀ i, IsSMulRegular (M.X i) t) (hN : ∀ i, IsSMulRegular (N.X i) t)
    (f : M ⟶ N) (i : ℤ) (x : decalageCycles t M i) :
    (((lift t hM hN f).f i).hom x : decalageCycles t N i).val = (f.f i).hom x.val := by
  rfl

variable {C : Type*} [Category* C] (F : C ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- Apply décalage simultaneously to a diagram of regular complexes. -/
def diagram (reg : ∀ A i, IsSMulRegular ((F.obj A).X i) t) :
    C ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := decalage t (F.obj A) (reg A)
  map {A B} f := lift t (reg A) (reg B) (F.map f)
  map_id A := by
    rw [F.map_id]
    ext i x
    rfl
  map_comp f g := by
    rw [F.map_comp]
    ext i x
    rfl

private theorem supported {M : CochainComplex (ModuleCat.{0} R) ℤ}
    [M.IsStrictlySupported upN] (hM : ∀ i, IsSMulRegular (M.X i) t)
    {T : Type} [CommRing T] (g : R →+* T) :
    (((ModuleCat.extendScalars g).mapHomologicalComplex upZ).obj
      (decalage t M hM)).IsStrictlySupported upN where
  isZero j hj := by
    have := ModuleCat.subsingleton_of_isZero (M.isZero_X_of_isStrictlySupported upN j hj)
    apply (ModuleCat.extendScalars g).map_isZero
    rw [decalage_X]
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (decalageCycles t M j)))

end

/-- The extended nerve as a functor, with the maps used in Theorem 10.5.1. -/
@[expose] def nerve (ν : Enlargement) : SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  commonFunctor (enlargedData ν) ⋙ (Functor.whiskeringRight _ _ _).obj
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
     forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

variable (ν : Enlargement) (m : ℕ) [NeZero m] (t : Habiro)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Regularity for both allowed choices,
including the identity parameter at order one. -/
theorem regular {c : S} (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) (A : SmoothZ) (i : ℤ) :
    IsSMulRegular (E[ν,A].X i) (algebraMap S Habiro c) := by
  rcases hc with rfl | ⟨hm, rfl⟩
  · rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)).eq_or_lt with h | hm
    · subst m
      rw [qInt_one, map_one]
      intro x y hxy
      exact (one_smul Habiro x).symm.trans (hxy.trans (one_smul Habiro y))
    · exact nerve_regular ν A hm (Or.inr rfl) i
  · exact nerve_regular ν A hm (Or.inl rfl) i

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The nonnegative functor of specialized
décalages with the required restriction maps on all smooth algebras. -/
theorem exists_K (reg : ∀ A i, IsSMulRegular (E[ν,A].X i) t) :
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex upZ
    ∃ (K : SmoothZ ⥤ CochainComplex (ModuleCat.{0} (CyclotomicField m ℚ)) ℕ)
      (κ : ∀ A, (K.obj A).extend upN ≅ G.obj (decalage t E[ν,A] (reg A))),
      ∀ {A B : SmoothZ} (f : A ⟶ B),
        ∃ u : decalage t E[ν,A] (reg A) ⟶ decalage t E[ν,B] (reg B),
          (∀ i (x : decalageCycles t E[ν,A] i),
            ((u.f i).hom x : decalageCycles t E[ν,B] i).val = (nerveArrow ν f).f i x.val) ∧
          extendMap (K.map f) upN ≫ (κ B).hom = (κ A).hom ≫ G.map u := by
  intro G
  let F := diagram t (nerve ν) reg
  let H := F ⋙ G
  have hiso (A : SmoothZ) : IsIso ((H.obj A).ιStupidTrunc upN) :=
    ((H.obj A).isIso_ιStupidTrunc_iff upN).mpr <|
    supported t (M := E[ν,A]) (reg A) (zetaHom m)
  let κ (A : SmoothZ) := asIso ((H.obj A).ιStupidTrunc upN)
  refine ⟨H ⋙ ComplexShape.embeddingUpNat.restrictionFunctor _, κ, ?_⟩
  intro A B f
  exact ⟨F.map f, lift_val t (reg A) (reg B) (nerveArrow ν f),
    ιStupidTrunc_naturality (H.map f) upN⟩

end Masullo.ADII.Hab.NaturalEta
