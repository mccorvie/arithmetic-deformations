module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Differentials
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.SmoothLiftingComparison

/-! PD forms on opens of the smooth lifting. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline Opposite KaehlerDifferential
open Crystalline.GlobalCrystallineSituation

universe u

open Crystalline.GlobalCrystallineSituation.SmallSite

variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
    {R : Type u} [CommRing R] (e : R ≃+* Γ(S.S.scheme, ⊤))

/-- The actual PD sections on restrictions to opens of a crystalline
thickening. -/
@[expose] public def openPDForms :
    B.obj.thickening.target.scheme.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj U := pdForms (B.obj.restrictOpen U.unop) e
  map {U V} f := pdFormsMap _ e (B.obj.restrictOpenLE f.unop.le)
  map_id U := by
    apply HomologicalComplex.hom_ext
    intro n
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h := (S.crysDifferentialForms n).presheaf.map_id (op (B.obj.restrictOpen U.unop))
    have he := B.obj.restrictOpenFunctor.map_id U.unop
    change S.crysFormMap (B.obj.restrictOpenFunctor.map (𝟙 U.unop)) x = _
    rw [he]
    exact ConcreteCategory.congr_hom h x
  map_comp {U V W} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h := (S.crysDifferentialForms n).presheaf.map_comp
      (B.obj.restrictOpenFunctor.map f.unop).op (B.obj.restrictOpenFunctor.map g.unop).op
    change S.crysFormMap (B.obj.restrictOpenFunctor.map (g.unop ≫ f.unop)) x = _
    rw [Functor.map_comp]
    exact ConcreteCategory.congr_hom h x

/-- The ring of an open agrees with the ring at its restricted object. -/
@[expose] public def openEquiv (U : B.obj.thickening.target.scheme.Opens) :
    Γ(B.obj.thickening.target.scheme, U) ≃+* crysFormRing S (B.obj.restrictOpen U) where
  toFun := (openTopRes U).hom
  invFun := (openTopResInv U).hom
  left_inv r := ConcreteCategory.congr_hom (openTopRes_openTopResInv U) r
  right_inv r := ConcreteCategory.congr_hom (openTopResInv_openTopRes U) r
  map_mul' := map_mul _
  map_add' := map_add _

/-- Base elements go to the specified sections of the divided power base. -/
public theorem openEquiv_base (U : B.obj.thickening.target.scheme.Opens) (a : Γ(S.S.scheme, ⊤)) :
    openEquiv B U ((B.obj.toBase.hom.appLE ⊤ U le_top) a) =
      crysBase S (B.obj.restrictOpen U) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE U.ι B.obj.toBase.hom ⊤ U ⊤
    le_top U.ι_preimage_self.ge) a

/-- Compatibility with pullbacks along inclusions. -/
public theorem openEquiv_natural {U V : B.obj.thickening.target.scheme.Opensᵒᵖ}
    (f : U ⟶ V) (x : Γ(B.obj.thickening.target.scheme, U.unop)) :
    openEquiv B V.unop (B.obj.thickening.target.scheme.presheaf.map f x) =
      crysRingMap S (B.obj.restrictOpenLE f.unop.le) (openEquiv B U.unop x) :=
  ConcreteCategory.congr_hom (B.obj.openTopRes_naturality f) x

variable (T : Situation07MW S)

-- Restrict the smooth-lifting ideal calculation as in
-- StacksFrontier, SituationRestrict07MW.ideal_map_restrictedObject.
private theorem ideal_base (U : T.Y.Opens) (hU : IsAffineOpen U) :
    let C := T.crystallineThickening.obj.restrictOpen U
    Ideal.map (crysBaseAppLE S C).hom (S.S.ideal.obj (op ⊤)) =
      C.thickening.target.ideal.obj (op ⊤) := by
  have := T.isAffine
  let V : U.toScheme.affineOpens := ⟨⊤, @isAffineOpen_top _ hU⟩
  have h : (U.ι ≫ T.toBase).appTop ≫
      U.toScheme.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op =
        T.toBase.appTop ≫ T.Y.presheaf.map
          (homOfLE (show U.ι ''ᵁ V.val ≤ ⊤ from le_top)).op := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
    congr 1
    exact Scheme.Opens.ι_appLE _ ⊤ V.val _
  refine (congrArg (fun f => Ideal.map (CommRingCat.Hom.hom f) (S.S.ideal.obj (op ⊤))) h).trans ?_
  exact ideal_map_appTop_restrict S T.prime_nilpotent T.Y T.toBase T.toY T.cartesian
    ⟨U.ι ''ᵁ V.val, V.property.image_of_isOpenImmersion _⟩


/-- Compare the rings of an affine open diagram to the restrictions of
the smooth lifting, with the comparison fixed on all ordered wedges.
The two compatibility equations concern only maps of rings. -/
public def openComparison {J : Type u} [Category.{u} J] (r : J ⥤ T.Y.Opensᵒᵖ)
    (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (L : J ⥤ CommAlgCat.{u} R)
    (t : ∀ c, L.obj c ≃+* Γ(T.Y, (r.obj c).unop))
    (ht : ∀ c (x : R), t c (algebraMap R (L.obj c) x) =
      (T.toBase.appLE ⊤ (r.obj c).unop le_top) (e x))
    (hn : ∀ {c d} (f : c ⟶ d) (x : L.obj c),
      t d (L.map f x) = T.Y.presheaf.map (r.map f) (t c x)) :
    L ⋙ formsFunctor R ≅ r ⋙ openPDForms T.crystallineThickening e := by
  have := T.isAffine
  let A := T.crystallineThickening
  let U (c : J) := (r.obj c).unop
  let D (c : J) := A.obj.restrictOpen (U c)
  let a (c : J) := (t c).trans (openEquiv A (U c))
  have ha (c : J) (x : R) :
      a c (algebraMap R (L.obj c) x) = crysBase S (D c) (e x) :=
    (congrArg (openEquiv A (U c)) (ht c x)).trans (openEquiv_base A (U c) (e x))
  have h (c : J) : IsAffine (D c).thickening.target.scheme := hr c
  have spec (c : J) := formsComparison (D c) e (a c) (ha c) (ideal_base T (U c) (hr c))
  let g (c : J) := (spec c).choose
  have hg (c : J) (n : ℕ) (x : Fin (n+1) → L.obj c) :
      (g c).hom.f n (wedge R x) = (crysGen S (D c) n (a c ∘ x) : pdTerm (D c) e n) :=
    (spec c).choose_spec n x
  refine NatIso.ofComponents g fun {c d} f => ?_
  refine forms_ext fun n x => ?_
  change (g d).hom.f n ((formsMap (L.map f).hom).f n (wedge R x)) =
    (pdFormsMap (D c) e (A.obj.restrictOpenLE (r.map f).unop.le)).f n ((g c).hom.f n (wedge R x))
  rw [formsMap_wedge, hg, hg]
  symm
  refine (crysFormMap_crysGen S (A.obj.restrictOpenLE (r.map f).unop.le) (a c ∘ x)).trans ?_
  exact congrArg (crysGen S (D d) n) (funext fun j =>
    ((congrArg (openEquiv A (U d)) (hn f (x j))).trans
      (openEquiv_natural A (r.map f) (t c (x j)))).symm)

/-- On ordered wedges the affine comparison applies restriction to each function. -/
public theorem openComparison_wedge {J : Type u} [Category.{u} J] (r : J ⥤ T.Y.Opensᵒᵖ)
    (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (L : J ⥤ CommAlgCat.{u} R)
    (t : ∀ c, L.obj c ≃+* Γ(T.Y, (r.obj c).unop))
    (ht : ∀ c (x : R), t c (algebraMap R (L.obj c) x) =
      (T.toBase.appLE ⊤ (r.obj c).unop le_top) (e x))
    (hn : ∀ {c d} (f : c ⟶ d) (x : L.obj c),
      t d (L.map f x) = T.Y.presheaf.map (r.map f) (t c x)) (c : J) (n : ℕ) (x : Fin (n+1) → L.obj c) :
    ((openComparison e T r hr L t ht hn).hom.app c).f n (wedge R x) =
      (crysGen S (T.crystallineThickening.obj.restrictOpen (r.obj c).unop) n
        (openEquiv T.crystallineThickening (r.obj c).unop ∘ t c ∘ x) :
        pdTerm (T.crystallineThickening.obj.restrictOpen (r.obj c).unop) e n) := by
  have := T.isAffine
  let A := T.crystallineThickening
  let U (c : J) := (r.obj c).unop
  let D (c : J) := A.obj.restrictOpen (U c)
  let a (c : J) := (t c).trans (openEquiv A (U c))
  have ha (c : J) (x : R) :
      a c (algebraMap R (L.obj c) x) = crysBase S (D c) (e x) :=
    (congrArg (openEquiv A (U c)) (ht c x)).trans (openEquiv_base A (U c) (e x))
  have h (c : J) : IsAffine (D c).thickening.target.scheme := hr c
  have spec (c : J) := formsComparison (D c) e (a c) (ha c) (ideal_base T (U c) (hr c))
  exact (spec c).choose_spec n x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
