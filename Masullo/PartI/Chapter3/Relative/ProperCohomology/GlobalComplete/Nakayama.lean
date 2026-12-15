module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.MV
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Total
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. A derived Nakayama test adapted to
short exact sequences in which the kernel of reduction represents the
original complex. We apply the test to the augmentation of an affine
hypercover. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] extensionLinear

section Cones
variable {C : Type*} [Category* C] [Abelian C]

private theorem biprod_exact {S T : ShortComplex C} (hs : S.ShortExact) (ht : T.ShortExact) :
    ∃ w : biprod.map S.f T.f ≫ biprod.map S.g T.g = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have := hs.mono_f
  have := hs.epi_g
  have := ht.mono_f
  have := ht.epi_g
  have w : biprod.map S.f T.f ≫ biprod.map S.g T.g = 0 := by
    ext <;> simp
  refine ⟨w, ShortComplex.ShortExact.mk' ?_ (biprod.map_mono _ _) (biprod.map_epi _ _)⟩
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι _ _ (fun {Z} x hx => ?_) (fun {Z} x hx => ?_) ?_
  · exact biprod.lift
      (hs.exact.lift (x ≫ biprod.fst) (by simpa using hx =≫ biprod.fst))
      (ht.exact.lift (x ≫ biprod.snd) (by simpa using hx =≫ biprod.snd))
  · ext <;> simp
  · intro Z x hx y hy
    rw [← cancel_mono (biprod.map S.f T.f), hy]
    ext <;> simp

private def coneIso {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).X n ≅ K.X (n + 1) ⊞ L.X n :=
  homotopyCofiber.XIsoBiprod f n (n+1) rfl

@[reassoc (attr := simp)] private lemma left_coneIso {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (n : ℤ) (h : n + 1 + (-1) = n) :
    (mappingCone.inl f).v (n+1) n h ≫ (coneIso f n).hom = biprod.inl :=
  homotopyCofiber.inlX_XIsoBiprod_hom f (n+1) n rfl

@[reassoc (attr := simp)] private lemma right_coneIso {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone.inr f).f n ≫ (coneIso f n).hom = biprod.inr :=
  homotopyCofiber.inrX_XIsoBiprod_hom f (n+1) n rfl

private lemma coneIso_naturality {K L P Q : CochainComplex C ℤ} {f : K ⟶ L} {g : P ⟶ Q}
    {a : K ⟶ P} {b : L ⟶ Q} (w : f ≫ b = a ≫ g) (n : ℤ) :
    (mappingCone.map f g a b w).f n ≫ (coneIso g n).hom =
      (coneIso f n).hom ≫ biprod.map (a.f (n+1)) (b.f n) := by
  rw [mappingCone.ext_from_iff f (n+1) n rfl]
  constructor <;> simp [mappingCone.map]

private theorem cone_exact {S T : ShortComplex (CochainComplex C ℤ)}
    (hs : S.ShortExact) (ht : T.ShortExact) (φ : S ⟶ T) :
    ∃ w : mappingCone.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂ ≫
        mappingCone.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃ = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  refine ⟨?_, ?_⟩
  · rw [← mappingCone.map_comp]
    ext n
    simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map]
  · apply shortExact_of_degreewise_shortExact
    intro n
    obtain ⟨_, hb⟩ := biprod_exact ((shortExact_iff_degreewise_shortExact _).mp hs (n+1))
      ((shortExact_iff_degreewise_shortExact _).mp ht n)
    exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (coneIso φ.τ₁ n) (coneIso φ.τ₂ n) (coneIso φ.τ₃ n)
      (coneIso_naturality φ.comm₁₂ n).symm (coneIso_naturality φ.comm₂₃ n).symm)).mpr hb

end Cones

section Detection
variable {B : Type} [CommRing B] (t : B)
local notation "ModB" => (ModuleCat B : Type 1)
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor ModB

private theorem cone_smul {K L : CochainComplex ModB ℤ} (f : K ⟶ L)
    {a : K ⟶ K} {b : L ⟶ L} (w : f ≫ b = a ≫ f)
    (ha : a = t • 𝟙 K) (hb : b = t • 𝟙 L) :
    mappingCone.map f f a b w = t • 𝟙 _ := by
  subst a b
  ext n : 1
  simp [mappingCone.ext_from_iff _ (n+1) n rfl, mappingCone.map,
    Linear.comp_smul, Linear.smul_comp]

private theorem cone_zero {K L : CochainComplex ModB ℤ} (f : K ⟶ L)
    (hk : IsDerivedComplete (Ideal.span {t}) (Q.obj K))
    (hl : IsDerivedComplete (Ideal.span {t}) (Q.obj L))
    (hi : IsIso (Q.map (t • 𝟙 (mappingCone f)))) : QuasiIso f := by
  have h := mappingCone_triangle_distinguished f
  have ht : t ∈ Ideal.span {t} := Ideal.subset_span rfl
  have hc : IsDerivedCompleteAt (Q.obj (mappingCone f)) t :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ h))
      (isDerivedComplete_shift _ hk 1 t ht) (isDerivedComplete_shift _ hl 1 t ht)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hi
  rw [← isIso_Q_map_iff_quasiIso]
  apply (Triangle.isZero₃_iff_isIso₁ _ h).mp
  apply (IsZero.iff_id_eq_zero _).mpr
  let M := Q.obj (mappingCone f)
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc _ (𝟙 M)
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv (t • 𝟙 M) ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

private theorem middle {S T : ShortComplex (CochainComplex ModB ℤ)}
    (hs : S.ShortExact) (ht : T.ShortExact) (φ : S ⟶ T)
    (u : S.X₂ ⟶ S.X₁) (v : T.X₂ ⟶ T.X₁)
    (hu : QuasiIso u) (hv : QuasiIso v)
    (su : u ≫ S.f = t • 𝟙 _) (sv : v ≫ T.f = t • 𝟙 _)
    (hk : IsDerivedComplete (Ideal.span {t}) (Q.obj S.X₂))
    (hl : IsDerivedComplete (Ideal.span {t}) (Q.obj T.X₂))
    (h : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  have := ht.mono_f
  have w : φ.τ₂ ≫ v = u ≫ φ.τ₁ := by
    rw [← cancel_mono T.f, Category.assoc, Category.assoc, φ.comm₁₂, ← Category.assoc u,
      su, sv, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let a := mappingCone.map φ.τ₂ φ.τ₁ u v w
  let b := mappingCone.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂
  have ha : IsIso (Q.map a) :=
    isIso₃_of_isIso₁₂ (Q.mapTriangle.map (mappingCone.triangleMap φ.τ₂ φ.τ₁ u v w))
      (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _)
      (inferInstanceAs (IsIso (Q.map u))) (inferInstanceAs (IsIso (Q.map v)))
  obtain ⟨_, hh⟩ := cone_exact hs ht φ
  have hb : IsIso (Q.map b) :=
    (Triangle.isZero₃_iff_isIso₁ _ (triangleOfSES_distinguished hh)).mp
      ((Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished φ.τ₃)).mpr
        (inferInstanceAs (IsIso (Q.map φ.τ₃))))
  have hab : a ≫ b = t • 𝟙 _ := by
    dsimp only [a, b]
    rw [← mappingCone.map_comp]
    exact cone_smul t _ _ su sv
  apply cone_zero t _ hk hl
  rw [← hab, Q.map_comp]
  infer_instance

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A map of derived complete complexes is
a quasi-isomorphism if it is so on a quotient by the parameter and both
factorizations of multiplication through the kernel are quasi-isomorphisms. -/
theorem quasiIso_of_parameter {S T : ShortComplex (CochainComplex ModB ℕ)}
    (hs : S.ShortExact) (ht : T.ShortExact) (φ : S ⟶ T)
    (u : S.X₂ ⟶ S.X₁) (v : T.X₂ ⟶ T.X₁)
    (hu : QuasiIso u) (hv : QuasiIso v)
    (su : u ≫ S.f = t • 𝟙 _) (sv : v ≫ T.f = t • 𝟙 _)
    (hk : IsDerivedComplete (Ideal.span {t}) (Q.obj (S.X₂.extend ComplexShape.embeddingUpNat)))
    (hl : IsDerivedComplete (Ideal.span {t}) (Q.obj (T.X₂.extend ComplexShape.embeddingUpNat)))
    (h : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  have aux {K L : CochainComplex ModB ℕ} (g : K ⟶ L) (hg : QuasiIso g) :
      QuasiIso ((Ext).map g) := (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hg
  apply (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
  refine middle t (extend_shortExact hs) (extend_shortExact ht) ((Ext).mapShortComplex.map φ)
    ((Ext).map u) ((Ext).map v) (aux _ hu) (aux _ hv) ?_ ?_ hk hl (aux _ h)
  · rw [ShortComplex.map_f, ← Functor.map_comp, su, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  · rw [ShortComplex.map_f, ← Functor.map_comp, sv, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl

end Detection
end Masullo.ADII.Scholze.Projectivity
