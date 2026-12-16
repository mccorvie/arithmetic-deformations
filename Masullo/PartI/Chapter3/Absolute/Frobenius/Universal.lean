module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-! A criterion for a map between derived h-complete complexes to present
derived p-completion. Apply ordinary reduction twice on regular terms. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R : Type} [CommRing R] (t a : R)

/-- The first parameter is regular, and the second is regular modulo the first. -/
public structure PairRegular (M : (ModuleCat.{0} R)) : Prop where
  regular : IsSMulRegular M t
  cancel (x y : M) : a • x = t • y → ∃ z : M, x = t • z

/-- An arrow of regular modules inducing an isomorphism modulo both parameters. -/
public structure PairComparison {M N : (ModuleCat.{0} R)} (f : M ⟶ N) : Prop where
  source : PairRegular t a M
  target : PairRegular t a N
  lift (y : N) : ∃ x : M, ∃ b c : N, y - f x = t • b + a • c
  reflect (x : M) (b c : N) : f x = t • b + a • c → ∃ u v : M, x = t • u + a • v

section Quotient

private def multiples (M : (ModuleCat.{0} R)) := LinearMap.range (t • LinearMap.id : M →ₗ[R] M)

private def reduce : (ModuleCat.{0} R) ⥤ (ModuleCat.{0} R) where
  obj M := ModuleCat.of R (M ⧸ multiples t M)
  map {M N} f := ModuleCat.ofHom ((multiples t M).mapQ (multiples t N) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom t x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

private def proj (M : (ModuleCat.{0} R)) : M →ₗ[R] (reduce t).obj M := (multiples t M).mkQ

private theorem proj_surj (M : (ModuleCat.{0} R)) : Function.Surjective (proj t M) :=
  Submodule.Quotient.mk_surjective _

private theorem proj_zero (M : (ModuleCat.{0} R)) (x : M) :
    proj t M x = 0 ↔ ∃ y : M, x = t • y := by
  change (Submodule.Quotient.mk x : M ⧸ multiples t M) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

private theorem proj_map {M N : (ModuleCat.{0} R)} (f : M ⟶ N) (x : M) :
    (reduce t).map f (proj t M x) = proj t N (f x) := rfl

private instance reduce_add : (reduce t).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := proj_surj t M x
    exact map_add (proj t N) (f x) (g x)

private instance reduce_linear : (reduce t).Linear R where
  map_smul {M N} f r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := proj_surj t M x
    exact map_smul (proj t N) _ _

private theorem reg_reduce (M : (ModuleCat.{0} R)) (h : PairRegular t a M) :
    IsSMulRegular ((reduce t).obj M) a := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := proj_surj t M x
  obtain ⟨v, rfl⟩ := proj_surj t M y
  have hz : proj t M (a • (u - v)) = 0 := by
    rw [map_smul, map_sub, smul_sub]
    exact sub_eq_zero.mpr hxy
  obtain ⟨b, hb⟩ := (proj_zero t M _).mp hz
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((proj_zero t M _).mpr (h.cancel _ _ hb)))

private def both (M : (ModuleCat.{0} R)) : M →ₗ[R] (reduce a).obj ((reduce t).obj M) :=
  (proj a _).comp (proj t M)

private theorem both_zero (M : (ModuleCat.{0} R)) (x : M) :
    both t a M x = 0 ↔ ∃ b c : M, x = t • b + a • c := by
  rw [both, LinearMap.comp_apply, proj_zero]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, rfl⟩ := proj_surj t M u
    obtain ⟨b, hb⟩ := (proj_zero t M (x - a • c)).mp (by rw [map_sub, map_smul, hu, sub_self])
    exact ⟨b, c, (sub_eq_iff_eq_add.mp hb)⟩
  · rintro ⟨b, c, rfl⟩
    exact ⟨proj t M c, by rw [map_add, (proj_zero t M _).mpr ⟨b, rfl⟩, zero_add, map_smul]⟩

private theorem both_iso {M N : (ModuleCat.{0} R)} (f : M ⟶ N) (h : PairComparison t a f) :
    IsIso ((reduce a).map ((reduce t).map f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have sur (P : (ModuleCat.{0} R)) : Function.Surjective (both t a P) :=
    (proj_surj a _).comp (proj_surj t P)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := sur M x
    obtain ⟨b, c, he⟩ := (both_zero t a N (f x)).mp hx
    exact (both_zero t a M x).mpr (h.reflect _ _ _ he)
  · intro y
    obtain ⟨y, rfl⟩ := sur N y
    obtain ⟨x, b, c, he⟩ := h.lift y
    refine ⟨both t a M x, ?_⟩
    exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans
      ((both_zero t a N (y - f x)).mpr ⟨b, c, he⟩))).symm

end Quotient

section Cones

variable {t : R}

private theorem extend_regular (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (n : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X n) t := by
  by_cases hn : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hi).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)

private theorem cone_regular (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hL : ∀ n, IsSMulRegular (L.X n) t) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) t := by
  apply (ModuleCat.mono_iff_injective (t • 𝟙 ((mappingCone f).X n))).mp
  constructor
  intro Z u v he
  have aux {Y : ModuleCat.{0} R} (p : (mappingCone f).X n ⟶ Y)
      (hy : IsSMulRegular Y t) : u ≫ p = v ≫ p := by
    have hm : Mono (t • 𝟙 Y) := (ModuleCat.mono_iff_injective _).mpr hy
    rw [← cancel_mono (t • 𝟙 Y)]
    have hp := congrArg (· ≫ p) he
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.comp_id] using hp
  exact mappingCone.ext_to f n (n+1) rfl (aux _ (hK _)) (aux _ (hL _))

private theorem cone_zero_iff :
    IsZero (DerivedCategory.Q.obj (mappingCone f)) ↔ QuasiIso f :=
  (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished f)).trans
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f)

private theorem cone_complete (hK : IsDerivedComplete (Ideal.span {t}) (DerivedCategory.Q.obj K))
    (hL : IsDerivedComplete (Ideal.span {t}) (DerivedCategory.Q.obj L)) :
    IsDerivedComplete (Ideal.span {t}) (DerivedCategory.Q.obj (mappingCone f)) := fun r hr =>
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
    (isDerivedComplete_shift _ hK 1 r hr) (isDerivedComplete_shift _ hL 1 r hr)

private theorem complete_zero_of_invertible (M : DerivedCategory (ModuleCat.{0} R))
    (hc : IsDerivedCompleteAt M t) (hi : IsIso (t • 𝟙 M)) : IsZero M := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc _ (𝟙 M)
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv (t • 𝟙 M) ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

end Cones

section

local notation "E(" r ")" => Functor.mapHomologicalComplex (reduce r) (ComplexShape.up ℤ)
open DerivedCategory (Q)

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ}

/-- On a complex of regular terms, a vanishing quotient makes scalar
multiplication invertible in the derived category. -/
private theorem iso_of_reduce_zero (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hz : IsZero (Q.obj ((E(t)).obj K))) : IsIso (Q.map (t • 𝟙 K)) := by
  let π : K ⟶ (E(t)).obj K := {
    f := fun n => ModuleCat.ofHom (proj t (K.X n))
    comm' := fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (proj_map t (K.d i j) x).symm) }
  have w : (t • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.Hom.ext
    exact funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (proj_zero t (K.X n) _).mpr ⟨x, rfl⟩)
  have hs : (ShortComplex.mk (t • 𝟙 K) π w).ShortExact := by
    refine shortExact_of_degreewise_shortExact _ fun n => ?_
    let s := (ShortComplex.mk (t • 𝟙 K) π w).map (HomologicalComplex.eval _ _ n)
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective s.f).mpr (hK n)) ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, hy⟩ := (proj_zero t (K.X n) x).mp hx
      exact ⟨y, hy.symm⟩
    · exact (ModuleCat.epi_iff_surjective s.g).mpr (proj_surj t (K.X n))
  exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hs)).mp hz

private theorem detect (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hc : IsDerivedComplete (Ideal.span {t}) (Q.obj K))
    (hi : IsIso (Q.map (a • 𝟙 ((E(t)).obj K)))) : IsIso (Q.map (a • 𝟙 K)) := by
  let u := a • 𝟙 K
  have hu : QuasiIso ((E(t)).map u) := by
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    have hs : (E(t)).map u = a • 𝟙 ((E(t)).obj K) := by
      apply HomologicalComplex.Hom.ext
      exact funext fun n => ((reduce t).map_smul a (𝟙 (K.X n))).trans
        (congrArg (a • ·) ((reduce t).map_id _))
    rw [hs]
    exact hi
  have hz : IsZero (Q.obj ((E(t)).obj (mappingCone u))) :=
    ((cone_zero_iff _).mpr hu).of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso u (reduce t)))
  have hu' := iso_of_reduce_zero t (cone_regular u hK hK) hz
  rw [Q.map_smul, Q.map_id] at hu'
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((cone_zero_iff u).mp
    (complete_zero_of_invertible _ (cone_complete u hc hc t (Ideal.mem_span_singleton_self t)) hu'))

private theorem iso_on_cone (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hcK : IsDerivedComplete (Ideal.span {t}) (Q.obj K))
    (hcL : IsDerivedComplete (Ideal.span {t}) (Q.obj L))
    (hk : ∀ n, IsSMulRegular (((E(t)).obj K).X n) a)
    (hl : ∀ n, IsSMulRegular (((E(t)).obj L).X n) a)
    (hred : QuasiIso ((E(a)).map ((E(t)).map f))) :
    IsIso (a • 𝟙 (Q.obj (mappingCone f))) := by
  let g := (E(t)).map f
  let e := mappingCone.mapHomologicalComplexIso f (reduce t)
  have hz : IsZero (Q.obj ((E(a)).obj (mappingCone g))) :=
    ((cone_zero_iff _).mpr hred).of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso g (reduce a)))
  have hi := detect t a (cone_regular f hK hL) (cone_complete f hcK hcL)
    (iso_of_reduce_zero (K := (E(t)).obj (mappingCone f)) a (fun n =>
      IsSMulRegular.of_injective (e.hom.f n).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance) (cone_regular g hk hl n))
      (hz.of_iso (Q.mapIso ((E(a)).mapIso e))))
  rw [Q.map_smul, Q.map_id] at hi
  exact hi

end

section

open DerivedCategory (Q)
local notation "iUp" => ComplexShape.embeddingUpNat

private theorem extend_reduce_regular (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (hK : ∀ n, PairRegular t a (K.X n)) (n : ℤ) :
    IsSMulRegular ((reduce t).obj ((K.extend iUp).X n)) a := by
  by_cases hn : ∃ i, (iUp).f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := ((reduce t).mapIso (K.extendXIso iUp hi)).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (reg_reduce t a _ (hK i))
  · have := ModuleCat.isZero_iff_subsingleton.mp ((reduce t).map_isZero
      (K.isZero_extend_X iUp n (fun i h => hn ⟨i, h⟩)))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem vanish {M X : DerivedCategory (ModuleCat.{0} R)}
    (hM : IsIso (a • 𝟙 M)) (hX : IsDerivedCompleteAt X a) (φ : M ⟶ X) : φ = 0 := by
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hX _ φ
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv (a • 𝟙 M) ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

private theorem bijective_of_iso_on_cone {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (hi : IsIso (a • 𝟙 (Q.obj (mappingCone f))))
    {X : DerivedCategory (ModuleCat.{0} R)} (hX : IsDerivedCompleteAt X a) :
    Function.Bijective (fun g : Q.obj L ⟶ X => Q.map f ≫ g) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  constructor
  · intro φ ψ h
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ hT (φ - ψ) (by
      change Q.map f ≫ (φ - ψ) = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    apply sub_eq_zero.mp
    rw [hχ, vanish a hi hX χ, comp_zero]
  · intro ψ
    have hs := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isIso (a • 𝟙 (Q.obj (mappingCone f)))
    rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hs
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ
      (vanish a hs hX _)
    exact ⟨χ, hχ.symm⟩

/-- If two derived t-complete complexes have regular terms for (t,a), a map
identifying their reductions modulo both scalars is initial into derived a-complete objects. -/
public theorem universal {K L : CochainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (hf : ∀ n, PairComparison t a (f.f n))
    (hcK : IsDerivedComplete (Ideal.span {t}) (Q.obj (K.extend iUp)))
    (hcL : IsDerivedComplete (Ideal.span {t}) (Q.obj (L.extend iUp)))
    (X : DerivedCategory (ModuleCat.{0} R)) (hX : IsDerivedComplete (Ideal.span {a}) X) :
    Function.Bijective (fun g : Q.obj (L.extend iUp) ⟶ X => Q.map (extendMap f iUp) ≫ g) := by
  apply bijective_of_iso_on_cone a _ _ (hX _ (Ideal.mem_span_singleton_self a))
  apply iso_on_cone t a _ (extend_regular K (fun n => (hf n).source.regular))
    (extend_regular L (fun n => (hf n).target.regular)) hcK hcL
    (extend_reduce_regular t a K (fun n => (hf n).source))
    (extend_reduce_regular t a L (fun n => (hf n).target))
  let G := reduce t ⋙ reduce a
  have h (n : ℤ) : IsIso (G.map ((extendMap f iUp).f n)) := by
    by_cases hn : ∃ i, (iUp).f i = n
    · obtain ⟨i, hi⟩ := hn
      have : IsIso (G.map (f.f i)) := both_iso t a _ (hf i)
      rw [extendMap_f _ _ hi, G.map_comp, G.map_comp]
      infer_instance
    · exact (G.map_isZero (K.isZero_extend_X iUp n (fun i hi => hn ⟨i, hi⟩))).isIso
        (G.map_isZero (L.isZero_extend_X iUp n (fun i hi => hn ⟨i, hi⟩))) _
  let u := ((reduce a).mapHomologicalComplex (.up ℤ)).map
    (((reduce t).mapHomologicalComplex (.up ℤ)).map (extendMap f iUp))
  have : ∀ n, IsIso (u.f n) := h
  have : IsIso u := HomologicalComplex.Hom.isIso_of_components _
  exact inferInstanceAs (QuasiIso u)

end

section Joint

-- Here the source of the comparison need not already be complete for
-- the first parameter. Test the cone first modulo t, then modulo a.
open DerivedCategory (Q)
local notation "iUp" => ComplexShape.embeddingUpNat
local notation "E(" r ")" => Functor.mapHomologicalComplex (reduce r) (ComplexShape.up ℤ)

private theorem orthogonal_pair {K : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ n, IsSMulRegular (K.X n) t)
    (hi : IsIso (a • 𝟙 (Q.obj ((E(t)).obj K))))
    {X : DerivedCategory (ModuleCat.{0} R)} (hX : IsDerivedComplete (Ideal.span {t,a}) X)
    (u : Q.obj K ⟶ X) : u = 0 := by
  let π : K ⟶ (E(t)).obj K := {
    f := fun n => ModuleCat.ofHom (proj t (K.X n))
    comm' := fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (proj_map t (K.d i j) x).symm) }
  have w : (t • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.Hom.ext
    exact funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (proj_zero t (K.X n) _).mpr ⟨x, rfl⟩)
  have hs : (ShortComplex.mk (t • 𝟙 K) π w).ShortExact := by
    refine shortExact_of_degreewise_shortExact _ fun n => ?_
    let s := (ShortComplex.mk (t • 𝟙 K) π w).map (HomologicalComplex.eval _ _ n)
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective s.f).mpr (hK n)) ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, hy⟩ := (proj_zero t (K.X n) x).mp hx
      exact ⟨y, hy.symm⟩
    · exact (ModuleCat.epi_iff_surjective s.g).mpr (proj_surj t (K.X n))
  have ht : IsDerivedCompleteAt X t := hX t (Ideal.subset_span (Set.mem_insert _ _))
  have ha : IsDerivedCompleteAt X a := hX a (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hT := DerivedCategory.triangleOfSES_distinguished hs
  have he : Q.map (t • 𝟙 K) = t • 𝟙 (Q.obj K) := by rw [Q.map_smul, Q.map_id]
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective ht _ u
  constructor
  · intro φ ψ h
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ hT (φ - ψ) (by
      change Q.map (t • 𝟙 K) ≫ (φ - ψ) = 0
      rw [he, Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    exact sub_eq_zero.mp (hχ.trans (by rw [vanish a hi ha χ, comp_zero]))
  · intro ψ
    have hj := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isIso (a • 𝟙 (Q.obj ((E(t)).obj K)))
    rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hj
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ (vanish a hj ha _)
    exact ⟨χ, (congrArg (· ≫ χ) he.symm).trans hχ.symm⟩

private theorem pair_cone {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hk : ∀ n, IsSMulRegular (((E(t)).obj K).X n) a)
    (hl : ∀ n, IsSMulRegular (((E(t)).obj L).X n) a)
    (hred : QuasiIso ((E(a)).map ((E(t)).map f)))
    {X : DerivedCategory (ModuleCat.{0} R)} (hX : IsDerivedComplete (Ideal.span {t,a}) X)
    (u : Q.obj (mappingCone f) ⟶ X) : u = 0 := by
  let g := (E(t)).map f
  let e := mappingCone.mapHomologicalComplexIso f (reduce t)
  have hz : IsZero (Q.obj ((E(a)).obj (mappingCone g))) :=
    ((cone_zero_iff _).mpr hred).of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso g (reduce a)))
  have hi := iso_of_reduce_zero (K := (E(t)).obj (mappingCone f)) a (fun n =>
      IsSMulRegular.of_injective (e.hom.f n).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance) (cone_regular g hk hl n))
      (hz.of_iso (Q.mapIso ((E(a)).mapIso e)))
  rw [Q.map_smul, Q.map_id] at hi
  exact orthogonal_pair t a (cone_regular f hK hL) hi hX u

/-- Paper: Complete I.3.5.3.1, p. 102. For two parameters, comparison on
regular terms modulo both generators suffices for the universal property of
joint derived completion. No completeness of the source is required. -/
public theorem universal_joint {K L : CochainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (hf : ∀ n, PairComparison t a (f.f n))
    (X : DerivedCategory (ModuleCat.{0} R)) (hX : IsDerivedComplete (Ideal.span {t,a}) X) :
    Function.Bijective (fun g : Q.obj (L.extend iUp) ⟶ X => Q.map (extendMap f iUp) ≫ g) := by
  let G := reduce t ⋙ reduce a
  have h (n : ℤ) : IsIso (G.map ((extendMap f iUp).f n)) := by
    by_cases hn : ∃ i, (iUp).f i = n
    · obtain ⟨i, hi⟩ := hn
      have : IsIso (G.map (f.f i)) := both_iso t a _ (hf i)
      rw [extendMap_f _ _ hi, G.map_comp, G.map_comp]
      infer_instance
    · exact (G.map_isZero (K.isZero_extend_X iUp n (fun i hi => hn ⟨i, hi⟩))).isIso
        (G.map_isZero (L.isZero_extend_X iUp n (fun i hi => hn ⟨i, hi⟩))) _
  let u := ((reduce a).mapHomologicalComplex (.up ℤ)).map
    (((reduce t).mapHomologicalComplex (.up ℤ)).map (extendMap f iUp))
  have : ∀ n, IsIso (u.f n) := h
  have : IsIso u := HomologicalComplex.Hom.isIso_of_components _
  have hu : QuasiIso u := inferInstance
  let M := Q.obj (mappingCone (extendMap f iUp))
  have hv {Y : DerivedCategory (ModuleCat.{0} R)} (hY : IsDerivedComplete (Ideal.span {t,a}) Y)
      (g : M ⟶ Y) : g = 0 :=
    pair_cone t a _ (extend_regular K (fun n => (hf n).source.regular))
      (extend_regular L (fun n => (hf n).target.regular))
      (extend_reduce_regular t a K (fun n => (hf n).source))
      (extend_reduce_regular t a L (fun n => (hf n).target)) hu hY g
  have hs (g : M⟦(-1 : ℤ)⟧ ⟶ X) : g = 0 := by
    let e := (shiftEquiv _ (-1 : ℤ)).toAdjunction.homEquiv M X
    apply e.injective
    exact (hv (isDerivedComplete_shift _ hX _ ) (e g)).trans
      (hv (isDerivedComplete_shift _ hX _ ) (e 0)).symm
  have hT := DerivedCategory.mappingCone_triangle_distinguished (extendMap f iUp)
  constructor
  · intro φ ψ he
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ hT (φ - ψ) (by
      change Q.map (extendMap f iUp) ≫ (φ - ψ) = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr he)
    exact sub_eq_zero.mp (hχ.trans (by rw [hv hX χ, comp_zero]))
  · intro ψ
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ (hs _)
    exact ⟨χ, hχ.symm⟩

end Joint

end Masullo.ADII.Scholze.PrimeAction
