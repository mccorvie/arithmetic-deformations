module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Matching families for a cover of one
affine test. Compatibility is equality on all common refinements, which
avoids choosing generators on the intersections. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
universe u

variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    {x : C} {ι : Type u} {y : ι → C} (a : ∀ i, x ⟶ y i)

/-- Matching sections for a family of maps, using the direction of the ring maps. -/
@[expose] public def matching (M : C ⥤ ModuleCat.{u} A) :
    Submodule A (∀ i, M.obj (y i)) where
  carrier := {s | ∀ i j (z : C) (f : y i ⟶ z) (g : y j ⟶ z),
    a i ≫ f = a j ≫ g → M.map f (s i) = M.map g (s j)}
  zero_mem' := by
    intro i j z f g _
    rw [Pi.zero_apply, Pi.zero_apply, map_zero, map_zero]
  add_mem' := by
    intro b c hb hc i j z f g e
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hb i j z f g e, hc i j z f g e]
  smul_mem' := by
    intro r b hb i j z f g e
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, hb i j z f g e]

/-- Apply a natural transformation to a matching family. -/
@[expose] public def matchingMap {M L : C ⥤ ModuleCat.{u} A} (b : M ⟶ L) :
    ModuleCat.of A (matching a M) ⟶ ModuleCat.of A (matching a L) :=
  ModuleCat.ofHom
    { toFun s := ⟨fun i => b.app (y i) (s.val i), by
        intro i j z f g e
        change (b.app (y i) ≫ L.map f) _ = (b.app (y j) ≫ L.map g) _
        rw [← b.naturality, ← b.naturality, ModuleCat.comp_apply, ModuleCat.comp_apply,
          s.property i j z f g e]⟩
      map_add' s t := Subtype.ext (funext fun i => map_add (b.app (y i)).hom _ _)
      map_smul' r s := Subtype.ext (funext fun i => map_smul (b.app (y i)).hom _ _) }

/-- Matching families degree by degree. -/
@[expose] public def matchingComplex (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    CochainComplex (ModuleCat.{u} A) ℕ where
  X n := ModuleCat.of A (matching a (K.X n))
  d n m := matchingMap a (K.d n m)
  shape n m h := by
    rw [K.shape n m h]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun _ => rfl)
  d_comp_d' n m l _ _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (K.d_comp_d n m l) (y i)) (s.val i))

/-- The usual restriction into compatible sections on a cover. -/
@[expose] public def matchingRestriction (M : C ⥤ ModuleCat.{u} A) :
    M.obj x ⟶ ModuleCat.of A (matching a M) :=
  ModuleCat.ofHom
    { toFun z := ⟨fun i => M.map (a i) z, by
        intro i j w f g e
        exact ConcreteCategory.congr_hom
          ((M.map_comp (a i) f).symm.trans ((congrArg M.map e).trans (M.map_comp (a j) g))) z⟩
      map_add' s t := Subtype.ext (funext fun i => map_add (M.map (a i)).hom _ _)
      map_smul' r s := Subtype.ext (funext fun i => map_smul (M.map (a i)).hom _ _) }

/-- The affine cover augmentation on the given complex of diagrams. -/
@[expose] public def matchingAugmentation (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    K.asFunctor.obj x ⟶ matchingComplex a K where
  f n := matchingRestriction a (K.X n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom ((K.d n m).naturality (a i)) z)

private theorem extend_sections {S T : C ⥤ Type u} (j : S ⟶ T)
    (hj : ∀ z, Function.Injective (j.app z)) (M : C ⥤ ModuleCat.{u} A) [Injective M]
    (b : S ⟶ M ⋙ forget _) : ∃ w : T ⟶ M ⋙ forget _, j ≫ w = b := by
  let d := (ModuleCat.adj A).whiskerRight C
  let L := (Functor.whiskeringRight C (Type u) (ModuleCat.{u} A)).obj (ModuleCat.free A)
  have h (z : C) : Mono ((L.map j).app z) :=
    (ModuleCat.mono_iff_injective _).mpr (Finsupp.mapDomain_injective (hj z))
  have : Mono (L.map j) := NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := Injective.factors ((d.homEquiv S M).symm b) (L.map j)
  refine ⟨d.homEquiv T M v, ?_⟩
  erw [← d.homEquiv_naturality_left, hv, Equiv.apply_symm_apply]

/-- On an injective diagram, every matching family extends, even if the
arrows are not jointly covering. Extend from the free module on their
generated sieve to the free module on the representable. -/
public theorem matchingRestriction_epi (M : C ⥤ ModuleCat.{u} A) [Injective M] :
    Epi (matchingRestriction a M) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro s
  let S : C ⥤ Type u :=
    { obj z := {f : x ⟶ z // ∃ (i : ι) (h : y i ⟶ z), a i ≫ h = f}
      map f := ↾fun p => ⟨p.val ≫ f, by
        obtain ⟨i, h, he⟩ := p.property
        exact ⟨i, h ≫ f, by rw [← Category.assoc, he]⟩⟩
      map_id _ := by ext p; exact Category.comp_id _
      map_comp f g := by ext p; exact (Category.assoc _ _ _).symm }
  let j : S ⟶ coyoneda.obj (op x) :=
    { app _ := ↾fun p => p.val
      naturality _ _ _ := rfl }
  have data (z : C) (p : S.obj z) : ∃ (i : ι) (h : y i ⟶ z), a i ≫ h = (j.app z p) :=
    p.property
  choose i h he using data
  let t (z : C) (p : S.obj z) : M.obj z := M.map (h z p) (s.val (i z p))
  have ht (z : C) (p : S.obj z) (k : ι) (u : y k ⟶ z) (hu : a k ≫ u = j.app z p) :
      t z p = M.map u (s.val k) := s.property _ _ _ _ _ ((he z p).trans hu.symm)
  let b : S ⟶ M ⋙ forget _ :=
    { app z := ↾fun p => t z p
      naturality := fun {z w} f => by
        ext p
        change t w (S.map f p) = M.map f (t z p)
        rw [ht w _ (i z p) (h z p ≫ f) (by rw [← Category.assoc, he]; rfl), M.map_comp]
        rfl }
  obtain ⟨w, hw⟩ := extend_sections j (fun _ => Subtype.val_injective) M b
  refine ⟨w.app x (𝟙 x), Subtype.ext (funext fun k => ?_)⟩
  let p : S.obj (y k) := ⟨a k, k, 𝟙 _, Category.comp_id _⟩
  have e := ConcreteCategory.congr_hom (w.naturality (a k)) (𝟙 x)
  change w.app (y k) (𝟙 x ≫ a k) = M.map (a k) (w.app x (𝟙 x)) at e
  rw [Category.id_comp] at e
  refine e.symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hw (y k)) p).trans ?_)
  change t (y k) p = _
  rw [ht _ _ k (𝟙 _) (Category.comp_id _), M.map_id]
  rfl

private theorem lift_cycle {K L : CochainComplex (ModuleCat.{u} A) ℕ}
    (f : K ⟶ L) [Epi f] (hf : QuasiIso f) (n : ℕ)
    (z : K.X n) (hz : K.dFrom n z = 0) (he : f.f n z = 0) :
    ∃ w : K.xPrev n, K.dTo n w = z ∧ f.f ((ComplexShape.up ℕ).prev n) w = 0 := by
  let j := kernel.ι f
  have hS : (ShortComplex.mk j f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  have h := hS.acyclic_X₁ hf
  have hn := hS.exact.map (eval _ _ n)
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).mp hn z he
  change j.f n t = z at ht
  have hd : (kernel f).dFrom n t = 0 := by
    apply (ModuleCat.mono_iff_injective (j.f ((ComplexShape.up ℕ).next n))).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (j.comm n ((ComplexShape.up ℕ).next n)).symm t).trans
      (by change K.dFrom n (j.f n t) = 0; rw [ht, hz])
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff ((kernel f).sc n)).mp (h n) t hd
  let m := (ComplexShape.up ℕ).prev n
  refine ⟨j.f m u, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (j.comm m n) u).trans
      (by change j.f n (((kernel f).sc n).f u) = z; rw [hu, ht])
  · exact ConcreteCategory.congr_hom (congrArg (fun g => g.f m) (kernel.condition f)) u

/-- A single epimorphic arrow acts surjectively on an injective diagram.
If it acts by a quasi-isomorphism, its kernel is acyclic. -/
public theorem primitive_on_epi {t : C} (e : x ⟶ t) [Epi e]
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n)) (h : QuasiIso (K.asFunctor.map e))
    (n : ℕ) (z : (K.X n).obj x) (hz : (K.dFrom n).app x z = 0)
    (he : (K.X n).map e z = 0) :
    ∃ w : (K.xPrev n).obj x, (K.dTo n).app x w = z ∧ (K.xPrev n).map e w = 0 := by
  have hep (m : ℕ) : Epi ((K.X m).map e) := by
    let M := K.X m
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro r
    let j := coyoneda.map e.op
    let b : coyoneda.obj (op t) ⟶ M ⋙ forget _ :=
      { app _ := ↾fun f => M.map f r
        naturality := fun {_ _} f => by
          ext p
          exact ConcreteCategory.congr_hom (M.map_comp p f) r }
    obtain ⟨w, hw⟩ := extend_sections j (fun _ _ _ h => (cancel_epi e).mp h) M b
    refine ⟨w.app x (𝟙 x), ?_⟩
    have hf := ConcreteCategory.congr_hom (w.naturality e) (𝟙 x)
    have hg := ConcreteCategory.congr_hom (NatTrans.congr_app hw t) (𝟙 t)
    change w.app t (𝟙 x ≫ e) = M.map e (w.app x (𝟙 x)) at hf
    change w.app t (e ≫ 𝟙 t) = M.map (𝟙 t) r at hg
    rw [Category.id_comp] at hf
    rw [Category.comp_id, M.map_id] at hg
    exact hf.symm.trans hg
  have : Epi (K.asFunctor.map e) := epi_of_epi_f _ hep
  exact lift_cycle (K.asFunctor.map e) h n z hz he

/-- A cycle vanishing on the chosen pieces admits a primitive vanishing
on those same pieces whenever the affine matching map is a quasi-isomorphism. -/
public theorem primitive_on_cover (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n)) (h : QuasiIso (matchingAugmentation a K))
    (n : ℕ) (z : (K.X n).obj x) (hz : (K.dFrom n).app x z = 0)
    (he : ∀ i, (K.X n).map (a i) z = 0) :
    ∃ w : (K.xPrev n).obj x, (K.dTo n).app x w = z ∧
      ∀ i, (K.xPrev n).map (a i) w = 0 := by
  have : Epi (matchingAugmentation a K) :=
    epi_of_epi_f _ (fun n => matchingRestriction_epi a (K.X n))
  obtain ⟨w, hw, hw'⟩ := lift_cycle (matchingAugmentation a K) h n z hz (Subtype.ext (funext he))
  exact ⟨w, hw, fun i => congrFun (congrArg Subtype.val hw') i⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
