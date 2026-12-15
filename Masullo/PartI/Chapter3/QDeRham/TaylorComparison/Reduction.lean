module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Testing the cone of a map on regular cochain groups by its reduction. -/

noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits HomologicalComplex Pretriangulated

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

/-- A map between modules on which r acts injectively and which induces an
isomorphism on the quotients by r, expressed in terms of representatives. -/
public structure Reduction (r : R) (f : M ⟶ N) : Prop where
  left : IsSMulRegular M r
  right : IsSMulRegular N r
  lift : ∀ y : N, ∃ (x : M) (z : N), y - f x = r • z
  kernel : ∀ (x : M) (y : N), f x = r • y → ∃ z : M, x = r • z

namespace Reduction

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance reduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r} {f : M ⟶ N}

private theorem mod_iso (hf : Reduction r f) : IsIso ((reduce r).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h (x : M) : (reduce r).map f ((q r).app M x) = (q r).app N (f x) := rfl
  constructor
  · apply (injective_iff_map_eq_zero ((reduce r).map f).hom).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := q_surj r M x
    obtain ⟨y, hy⟩ := (q_zero r (f a)).mp hx
    exact (q_zero r a).mpr (hf.kernel a y hy)
  · intro x
    obtain ⟨y, rfl⟩ := q_surj r N x
    obtain ⟨a, z, hz⟩ := hf.lift y
    refine ⟨(q r).app M a, (sub_eq_zero.mp ?_).symm⟩
    rw [h, ← map_sub]
    exact (q_zero r _).mpr ⟨z, hz⟩

private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_extend (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hr : ∀ n, IsSMulRegular (C.X n) r) (i : ℤ) :
    IsSMulRegular ((C.extend ComplexShape.embeddingUpNat).X i) r := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact regular_iso (C.extendXIso _ hn) (hr n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem regular_prod {M N : ModuleCat.{0} R}
    (hm : IsSMulRegular M r) (hn : IsSMulRegular N r) :
    IsSMulRegular (ModuleCat.of R (M × N)) r :=
  fun _ _ he => Prod.ext (hm (congrArg Prod.fst he)) (hn (congrArg Prod.snd he))

variable {C B : CochainComplex (ModuleCat.{0} R) ℕ}

private theorem mod_extend_iso {g : C ⟶ B} (hg : ∀ n, Reduction r (g.f n)) :
    IsIso (((reduce r).mapHomologicalComplex _).map (extendMap g ComplexShape.embeddingUpNat)) := by
  let e := ComplexShape.embeddingUpNat
  have h₀ : IsIso (((reduce r).mapHomologicalComplex _).map g) := by
    have h (n : ℕ) : IsIso ((((reduce r).mapHomologicalComplex _).map g).f n) := (hg n).mod_iso
    exact Hom.isIso_of_components _
  rw [← isIso_comp_right_iff _ (mapHomologicalComplexExtendIso (reduce r) B e).inv,
    mapHomologicalComplexExtendIso_inv_naturality]
  exact IsIso.comp_isIso' inferInstance
    ((e.extendFunctor _).map_isIso (((reduce r).mapHomologicalComplex _).map g))

/-- If reduction is an isomorphism degreewise and the terms are regular,
multiplication by r is invertible on the derived cone. -/
public theorem cone {g : C ⟶ B} (hg : ∀ n, Reduction r (g.f n)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj
      (CochainComplex.mappingCone (extendMap g ComplexShape.embeddingUpNat)))) := by
  let f := extendMap g ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone f
  let G := (reduce r).mapHomologicalComplex (.up ℤ)
  have h : IsIso (G.map f) := mod_extend_iso hg
  have hz : IsZero (DerivedCategory.Q.obj (G.obj K)) :=
    (Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (G.map f))
      (DerivedCategory.Q.map_isIso (G.map f))).of_iso
        (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f (reduce r)))
  have hK (n : ℤ) : IsSMulRegular (K.X n) r := regular_iso
    (homotopyCofiber.XIsoBiprod f n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (regular_prod (regular_extend C (fun i => (hg i).left) _)
      (regular_extend B (fun i => (hg i).right) _))
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
      (mod_exact K hK))).mp hz
  rwa [Functor.map_smul, DerivedCategory.Q.map_id] at hi

section Filtered

variable {J : Type} [SmallCategory J] [IsFiltered J] {X Y : J ⥤ ModuleCat.{0} R}
  {c : Cocone X} {d : Cocone Y}

private theorem rep (hc : IsColimit ((CategoryTheory.forget (ModuleCat.{0} R)).mapCocone c)) (x : c.pt) :
    ∃ (i : J) (a : X.obj i), c.ι.app i a = x :=
  Types.jointly_surjective _ hc x

private theorem push {i j : J} (p : i ⟶ j) (x : X.obj i) :
    c.ι.app j (X.map p x) = c.ι.app i x :=
  ConcreteCategory.congr_hom (c.w p) x

private theorem regular_filtered (hc : IsColimit ((CategoryTheory.forget (ModuleCat.{0} R)).mapCocone c))
    (hr : ∀ i, IsSMulRegular (X.obj i) r) : IsSMulRegular c.pt r := by
  intro x y h
  obtain ⟨i, a, rfl⟩ := rep hc x
  obtain ⟨j, b, rfl⟩ := rep hc y
  have he : c.ι.app i (r • a) = c.ι.app j (r • b) := by
    rw [map_smul, map_smul]
    exact h
  obtain ⟨k, p, q, hk⟩ : ∃ (k : J) (p : i ⟶ k) (q : j ⟶ k),
      X.map p (r • a) = X.map q (r • b) :=
    (Types.FilteredColimit.isColimit_eq_iff _ hc).mp he
  rw [map_smul, map_smul] at hk
  rw [← push p, ← push q, hr k hk]

/-- On filtered colimits the two regularity assertions and the isomorphism
modulo r can all be checked on representatives. -/
public theorem filtered (hc : IsColimit ((CategoryTheory.forget (ModuleCat.{0} R)).mapCocone c))
    (hd : IsColimit ((CategoryTheory.forget (ModuleCat.{0} R)).mapCocone d))
    (u : X ⟶ Y) (hu : ∀ i, Reduction r (u.app i)) (g : c.pt ⟶ d.pt)
    (hg : ∀ i, c.ι.app i ≫ g = u.app i ≫ d.ι.app i) : Reduction r g := by
  have h (i : J) (x : X.obj i) : g (c.ι.app i x) = d.ι.app i (u.app i x) :=
    ConcreteCategory.congr_hom (hg i) x
  refine ⟨regular_filtered hc (fun i => (hu i).left),
    regular_filtered hd (fun i => (hu i).right), ?_, ?_⟩
  · intro y
    obtain ⟨i, b, rfl⟩ := rep hd y
    obtain ⟨a, z, hz⟩ := (hu i).lift b
    exact ⟨c.ι.app i a, d.ι.app i z, by rw [h, ← map_sub, hz, map_smul]⟩
  · intro x y hxy
    obtain ⟨i, a, rfl⟩ := rep hc x
    obtain ⟨j, b, rfl⟩ := rep hd y
    rw [h, ← map_smul] at hxy
    obtain ⟨k, p, q, hk⟩ : ∃ (k : J) (p : i ⟶ k) (q : j ⟶ k),
        Y.map p (u.app i a) = Y.map q (r • b) :=
      (Types.FilteredColimit.isColimit_eq_iff _ hd).mp hxy
    rw [map_smul] at hk
    obtain ⟨z, hz⟩ := (hu k).kernel _ _
      ((ConcreteCategory.congr_hom (u.naturality p) a).trans hk)
    change X.map p a = r • z at hz
    exact ⟨c.ι.app k z, by rw [← push p, hz, map_smul]⟩

end Filtered
end Reduction
end Masullo.ADII.Hab
