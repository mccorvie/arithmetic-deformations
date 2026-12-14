module

public import Masullo.GeneralBases.Sec2b
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.RingTheory.PiTensorProduct
import Masullo.GeneralBases.Sec5a_Imports

/-! # Affine crystalline objects and presentation nerves (GB §5 and ADI Appendix A.5)

Arrows of the site are geometric. Each closed affine open has a coordinate algebra
and a fixed-quotient thickening in the sense of GB §2.2. The object rings live in
one universe and diagrams of sections may take values in the next universe.
-/

public section
noncomputable section

namespace Masullo

open CategoryTheory CategoryTheory.Limits Crystalline AlgebraicGeometry Opposite
open scoped TensorProduct Pointwise Simplicial

universe u

variable {A : DividedPowerRing.{u}}

/-- The small affine site uses opens of Spec R. The ambient big affine site
allows any affine scheme over Spec R as the closed part. -/
inductive AffineSiteKind
  | small
  | big

/-- Paper: ADI Definition A.5.1.1, p. 122. A bounded compatible thickening of
an affine open of Spec R. The augmentation identifies its quotient with that open. -/
structure AffineCris (S : CrisBase A) (kind : AffineSiteKind := .small) where
  openBase : CrisBase A
  inclusion : S.R →ₐ[A] openBase.R
  isOpen : kind = .small → IsOpenImmersion (Spec.map (CommRingCat.ofHom inclusion.toRingHom))
  thickening : Cris openBase

namespace AffineCris

variable {S : CrisBase A} {kind : AffineSiteKind}

/-- Paper: ADI Definition A.5.1.1, p. 122. A PD map over A inducing a map
of the closed affine subschemes over Spec R, written in the scheme direction. -/
@[ext] structure Hom (X Y : AffineCris S kind) where
  ring : Y.thickening.B →ₐ[A] X.thickening.B
  closed : Y.openBase.R →ₐ[A] X.openBase.R
  pd : Y.thickening.B.dividedPowers.IsDPMorphism X.thickening.B.dividedPowers ring.toRingHom
  comm : X.thickening.augmentation.comp ring = closed.comp Y.thickening.augmentation
  over : closed.comp Y.inclusion = X.inclusion

instance instCategory : Category (AffineCris S kind) where
  Hom := Hom
  id X := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism, rfl, rfl⟩
  comp f g := ⟨f.ring.comp g.ring, f.closed.comp g.closed, f.pd.comp _ g.pd,
    by rw [← AlgHom.comp_assoc, f.comm, AlgHom.comp_assoc, g.comm, ← AlgHom.comp_assoc],
    by rw [AlgHom.comp_assoc, g.over, f.over]⟩

/-- Forget that the closed part is open, retaining its map to Spec R. -/
@[expose] def toBig (S : CrisBase A) : AffineCris S ⥤ AffineCris S .big where
  obj X := ⟨X.openBase, X.inclusion, (fun h ↦ AffineSiteKind.noConfusion h), X.thickening⟩
  map f := ⟨f.ring, f.closed, f.pd, f.comm, f.over⟩

/-- Paper: ADI Definition A.5.1.1, p. 122. Regard any thickening over an
affine open as a thickening over Spec R by composing the indicated opens. -/
@[expose] def overOpen {T : CrisBase A} (j : S.R →ₐ[A] T.R)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom))) :
    AffineCris T ⥤ AffineCris S where
  obj X := ⟨X.openBase, X.inclusion.comp j, by
    intro _
    have := X.isOpen rfl
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom ≫
      CommRingCat.ofHom X.inclusion.toRingHom))
    rw [Spec.map_comp]
    infer_instance, X.thickening⟩
  map f := ⟨f.ring, f.closed, f.pd, f.comm, by rw [← AlgHom.comp_assoc, f.over]⟩

/-- Paper: GB §5.1, p. 27. The whole-open objects are the old fixed-quotient
thickenings. Ring arrows in the old category become opposite scheme arrows. -/
@[expose] def whole : Cris S ⥤ (AffineCris S)ᵒᵖ where
  obj X := op ⟨S, AlgHom.id _ _, by intro _; change IsOpenImmersion (Spec.map (𝟙 _)); infer_instance, X⟩
  map f := Quiver.Hom.op (show Hom _ _ from ⟨f.hom, AlgHom.id _ _, f.pd, f.over, rfl⟩)

/-- Paper: GB §5.1, p. 27. An affine open restriction of the ambient scheme,
with the extended ideal. The site morphism already respects the divided powers. -/
@[expose] def IsRestriction {X Y : AffineCris S kind} (f : X ⟶ Y) : Prop :=
  IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ring.toRingHom)) ∧
    Y.thickening.B.ideal.map f.ring.toRingHom = X.thickening.B.ideal

/-- Paper: GB §5.1, p. 27. Zariski covering sieves contain affine open
restrictions whose images cover the prime spectrum of the ambient ring. -/
@[expose] def zariski (S : CrisBase A) (kind : AffineSiteKind := .small) :
    GrothendieckTopology (AffineCris S kind) :=
  sInf {J | ∀ (X : AffineCris S kind) (s : Sieve X),
    (∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S kind) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring.toRingHom)) → s ∈ J X}

/-- Paper: ADI Definition A.5.1.2, p. 123. In the indiscrete topology only
the maximal sieve covers. Its sheaves are all presheaves. -/
@[expose] def indiscrete (S : CrisBase A) (kind : AffineSiteKind := .small) :
    GrothendieckTopology (AffineCris S kind) := ⊥

/-- Paper: ADI Definition A.5.1.2, p. 123. Direct image for the change
of topology retains all sections and restrictions. -/
@[expose] def directImage (S : CrisBase A) (V : Type*) [Category* V] :
    Sheaf (zariski S) V ⥤ Sheaf (indiscrete S) V :=
  sheafToPresheaf _ _ ⋙ (sheafBotEquivalence V).inverse

/-- Paper: GB §5.1, p. 27. The crystalline structure presheaf takes a thickening
to its ambient ring and a restriction to its ring homomorphism. -/
@[expose] def structurePresheaf (S : CrisBase A) (kind : AffineSiteKind := .small) :
    (AffineCris S kind)ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of X.unop.thickening.B
  map f := CommRingCat.ofHom f.unop.ring.toRingHom

section

private theorem compatible_localization {B : DividedPowerRing.{u}} [Algebra A B]
    (h : DividedPowerRing.IsCompatible A B (algebraMap A B)) (b : B) :
    DividedPowerRing.IsCompatible A
      (.of (Localization.Away b) _
        (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)))
      ((algebraMap B (Localization.Away b)).comp (algebraMap A B)) := by
  obtain ⟨δ, hA, hB⟩ := h
  let l := algebraMap B (Localization.Away b)
  let ε := δ.mapOfIsLocalization (.powers b) (Localization.Away b)
  have hε := δ.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  have hI : (B.ideal + A.ideal.map (algebraMap A B)).map l =
      B.ideal.map l + A.ideal.map (l.comp (algebraMap A B)) := by
    simp only [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map]
  have hE : ∃ γ : DividedPowers ((B.ideal + A.ideal.map (algebraMap A B)).map l),
      A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
      (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        γ (RingHom.id _) := by
    have hd := hε.comp _ hB
    have hh : (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        ε (RingHom.id _) :=
      (B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers b) _ ε _).mpr hd
    exact ⟨ε, hε.comp _ hA, hh⟩
  change ∃ γ : DividedPowers (B.ideal.map l + A.ideal.map (l.comp (algebraMap A B))),
    A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
    (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
      γ (RingHom.id _)
  rw [← hI]
  exact hE

private theorem extends_localization {R : Type u} [CommRing R] [Algebra A R]
    (h : A.dividedPowers.Extends (algebraMap A R)) (r : R) :
    A.dividedPowers.Extends ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) := by
  obtain ⟨δ, hδ⟩ := h
  have hm := δ.isDPMorphism_mapOfIsLocalization (.powers r) (Localization.Away r)
  have he := Ideal.map_map (I := A.ideal) (algebraMap A R) (algebraMap R (Localization.Away r))
  have hE : ∃ ε : DividedPowers ((A.ideal.map (algebraMap A R)).map
      (algebraMap R (Localization.Away r))),
      A.dividedPowers.IsDPMorphism ε
        ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) :=
    ⟨_, hm.comp _ hδ⟩
  change ∃ ε : DividedPowers (A.ideal.map
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))),
    A.dividedPowers.IsDPMorphism ε
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))
  rw [← he]
  exact hE

private def localizationBase (X : AffineCris S kind) (b : X.thickening.B) : CrisBase A where
  R := Localization.Away (X.thickening.augmentation b)
  extends_pd := by
    rw [IsScalarTower.algebraMap_eq A X.openBase.R]
    exact extends_localization X.openBase.extends_pd _

private def localizationThickening (X : AffineCris S kind) (b : X.thickening.B) :
    Cris (localizationBase X b) := by
  let B := X.thickening.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := X.thickening.augmentation
  let aL : L →ₐ[A] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine {
    B := .of L _ δ
    compatible := ?_
    augmentation := aL
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }
  · exact compatible_localization X.thickening.compatible b
  · exact IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b X.thickening.surjective
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) X.thickening.ker_eq)
  · obtain ⟨m, n, hb⟩ := X.thickening.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def localizationObject (X : AffineCris S kind) (b : X.thickening.B) : AffineCris S kind where
  openBase := localizationBase X b
  inclusion := (IsScalarTower.toAlgHom A X.openBase.R
    (Localization.Away (X.thickening.augmentation b))).comp X.inclusion
  isOpen hk := by
    have := X.isOpen hk
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((algebraMap X.openBase.R (Localization.Away (X.thickening.augmentation b))).comp
        X.inclusion.toRingHom)))
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  thickening := localizationThickening X b

private def localizationArrow (X : AffineCris S kind) (b : X.thickening.B) :
    localizationObject X b ⟶ X where
  ring := IsScalarTower.toAlgHom A X.thickening.B (Localization.Away b)
  closed := IsScalarTower.toAlgHom A X.openBase.R (Localization.Away (X.thickening.augmentation b))
  pd := X.thickening.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  comm := by
    apply AlgHom.ext
    intro x
    let a := X.thickening.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x
  over := rfl

private theorem hom_eq_of_ring_eq {X Y : AffineCris S kind} {f g : X ⟶ Y}
    (h : f.ring = g.ring) : f = g := by
  apply Hom.ext h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Y.thickening.surjective x
  exact (AlgHom.congr_fun f.comm y).symm.trans
    ((congrArg (fun k : Y.thickening.B →ₐ[A] X.thickening.B ↦ X.thickening.augmentation (k y))
      h).trans (AlgHom.congr_fun g.comm y))

private def ambientSpec (S : CrisBase A) (kind : AffineSiteKind) :
    AffineCris S kind ⥤ Scheme.{u} where
  obj X := Spec (CommRingCat.of X.thickening.B)
  map f := Spec.map (CommRingCat.ofHom f.ring.toRingHom)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp (CommRingCat.ofHom g.ring.toRingHom) (CommRingCat.ofHom f.ring.toRingHom)

private theorem restriction_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (hr : Set.range ((ambientSpec S kind).map g) ⊆ Set.range ((ambientSpec S kind).map f)) :
    ∃ k : W ⟶ Y, k ≫ f = g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  let d : Spec (CommRingCat.of W.thickening.B) ⟶ Spec (CommRingCat.of Y.thickening.B) :=
    @IsOpenImmersion.lift _ _ _ (F.map f) (F.map g) hf' hr
  let k := (Spec.preimage d).hom
  have hk : k.comp f.ring.toRingHom = g.ring.toRingHom := by
    suffices he : CommRingCat.ofHom (k.comp f.ring.toRingHom) =
        CommRingCat.ofHom g.ring.toRingHom by exact congrArg CommRingCat.Hom.hom he
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage d) ≫ F.map f = F.map g
    rw [Spec.map_preimage]
    exact @IsOpenImmersion.lift_fac _ _ _ (F.map f) (F.map g) hf' hr
  let φ : Y.thickening.B →ₐ[A] W.thickening.B :=
    { __ := k
      commutes' := fun a ↦ by
        rw [← f.ring.commutes a]
        exact (RingHom.congr_fun hk _).trans (g.ring.commutes a) }
  have hp : Y.thickening.B.dividedPowers.IsDPMorphism W.thickening.B.dividedPowers k :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hf.2.symm f.pd (hk.symm ▸ g.pd)
  let aY := Y.thickening.augmentation
  let aW := W.thickening.augmentation
  have hker : RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.comp φ).toRingHom := by
    change RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.toRingHom.comp k)
    rw [Y.thickening.ker_eq, ← RingHom.comap_ker, W.thickening.ker_eq]
    exact Ideal.map_le_iff_le_comap.mp hp.ideal_comp
  let c := aY.liftOfSurjective Y.thickening.surjective (aW.comp φ) hker
  have hc : c.comp aY = aW.comp φ := AlgHom.liftOfSurjective_comp _ _ _ _
  have he : c.comp f.closed = g.closed := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := X.thickening.surjective x
    exact (congrArg c (AlgHom.congr_fun f.comm y).symm).trans
      ((AlgHom.congr_fun hc (f.ring y)).trans
        ((congrArg aW (RingHom.congr_fun hk y)).trans (AlgHom.congr_fun g.comm y)))
  have ho : c.comp Y.inclusion = W.inclusion := by
    rw [← f.over, ← AlgHom.comp_assoc, he, g.over]
  exact ⟨⟨φ, c, hp, hc.symm, ho⟩, hom_eq_of_ring_eq (AlgHom.toRingHom_injective hk)⟩

private theorem localization_ambient_open (X : AffineCris S kind) (b : X.thickening.B) :
    IsOpenImmersion ((ambientSpec S kind).map (localizationArrow X b)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of X.thickening.B) b

private theorem localization_ambient_range (X : AffineCris S kind) (b : X.thickening.B) :
    Set.range ((ambientSpec S kind).map (localizationArrow X b)) =
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum X.thickening.B)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away b) b

private theorem exists_local_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (x : (ambientSpec S kind).obj W)
    (hx : (ambientSpec S kind).map g x ∈ Set.range ((ambientSpec S kind).map f)) :
    ∃ (b : W.thickening.B) (k : localizationObject W b ⟶ Y),
      x ∈ Set.range ((ambientSpec S kind).map (localizationArrow W b)) ∧
      k ≫ f = localizationArrow W b ≫ g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  have ho : IsOpen ((F.map g) ⁻¹' Set.range (F.map f)) :=
    (F.map f).isOpenEmbedding.isOpen_range.preimage (F.map g).continuous
  have hx' : x ∈ (F.map g) ⁻¹' Set.range (F.map f) := hx
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx' ho
  have hr := localization_ambient_range W b
  obtain ⟨k, hk⟩ := restriction_factor f hf (localizationArrow W b ≫ g) (by
    rw [Functor.map_comp]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hsub (hr ▸ Set.mem_range_self y))
  exact ⟨b, k, hr.symm ▸ hb, hk⟩

private theorem scheme_hom_eq_locally {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, ∃ (W : Scheme.{u}) (l : W ⟶ X), IsOpenImmersion l ∧
      x ∈ Set.range l ∧ l ≫ f = l ≫ g) : f = g := by
  choose W l hl hx hfg using h
  let U : X.OpenCover := Scheme.Cover.mkOfCovers X W l
    (fun x ↦ ⟨x, hx x⟩) hl
  exact U.hom_ext f g hfg

private theorem compatible_on_intersection {X V W : AffineCris S kind}
    (f : V ⟶ X) (g : W ⟶ X) (hg : IsRestriction g) {E : Scheme.{u}}
    (d : (ambientSpec S kind).obj V ⟶ E) (e : (ambientSpec S kind).obj W ⟶ E)
    (h : ∀ (b : V.thickening.B) (k : localizationObject V b ⟶ W),
      k ≫ g = localizationArrow V b ≫ f →
      (ambientSpec S kind).map (localizationArrow V b) ≫ d = (ambientSpec S kind).map k ≫ e) :
    pullback.fst ((ambientSpec S kind).map f) ((ambientSpec S kind).map g) ≫ d =
      pullback.snd ((ambientSpec S kind).map f) ((ambientSpec S kind).map g) ≫ e := by
  let F := ambientSpec S kind
  have hg' : IsOpenImmersion (F.map g) := hg.1
  let fst := pullback.fst (F.map f) (F.map g)
  let snd := pullback.snd (F.map f) (F.map g)
  have hfst : IsOpenImmersion fst := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  have hpb : fst ≫ F.map f = snd ≫ F.map g := pullback.condition
  apply scheme_hom_eq_locally
  intro x
  have hx : F.map f (fst x) ∈ Set.range (F.map g) :=
    ⟨snd x, congrArg (fun a : pullback (F.map f) (F.map g) ⟶ F.obj X ↦ a x) hpb.symm⟩
  obtain ⟨b, k, ⟨z, hz⟩, hk⟩ := exists_local_factor g hg f (fst x) hx
  let a := localizationArrow V b
  have hm : F.map a ≫ F.map f = F.map k ≫ F.map g :=
    (F.map_comp a f).symm.trans ((congrArg F.map hk.symm).trans (F.map_comp k g))
  let l := pullback.lift (F.map a) (F.map k) hm
  have h₁ : l ≫ fst = F.map a := pullback.lift_fst _ _ _
  have h₂ : l ≫ snd = F.map k := pullback.lift_snd _ _ _
  have hl : IsOpenImmersion (l ≫ fst) := h₁.symm ▸ localization_ambient_open _ _
  refine ⟨_, l, @IsOpenImmersion.of_comp _ _ _ l fst hfst hl, ⟨z, ?_⟩, ?_⟩
  · apply fst.isOpenEmbedding.injective
    exact (congrArg (fun m : F.obj (localizationObject V b) ⟶ F.obj V ↦ m z) h₁).trans hz
  · calc
      l ≫ (fst ≫ d) = F.map a ≫ d :=
        (Category.assoc l fst d).symm.trans (congrArg (fun m ↦ m ≫ d) h₁)
      _ = F.map k ≫ e := h b k hk
      _ = l ≫ (snd ≫ e) :=
        (congrArg (fun m ↦ m ≫ e) h₂.symm).trans (Category.assoc l snd e)

private theorem structure_glue {X : AffineCris S kind} (s : Sieve X)
    (hs : ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S kind) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring.toRingHom))
    (E : CommRingCat.{u}) :
    Presieve.IsSheafFor (structurePresheaf S kind ⋙ coyoneda.obj (op E)) s.arrows := by
  let F := ambientSpec S kind
  choose Y f hfs hf hp using hs
  let U : (F.obj X).OpenCover :=
    Scheme.Cover.mkOfCovers (PrimeSpectrum X.thickening.B) (fun i ↦ F.obj (Y i))
      (fun i ↦ F.map (f i)) (fun x ↦ ⟨x, hp x⟩) (fun i ↦ (hf i).1)
  intro t ht
  have map_section {V W : AffineCris S kind} (a : V ⟶ W)
      (e : E ⟶ CommRingCat.of W.thickening.B) :
      F.map a ≫ Spec.map e = Spec.map (e ≫ CommRingCat.ofHom a.ring.toRingHom) :=
    (Spec.map_comp e (CommRingCat.ofHom a.ring.toRingHom)).symm
  let localMap : (i : U.I₀) → U.X i ⟶ Spec E := fun i ↦ Spec.map (t (f i) (hfs i))
  have hglue : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ localMap i =
      pullback.snd (U.f i) (U.f j) ≫ localMap j := by
    intro i j
    refine compatible_on_intersection (f i) (f j) (hf j) (localMap i) (localMap j) ?_
    intro b k hk
    let a := localizationArrow (Y i) b
    exact (map_section a (t (f i) (hfs i))).trans
      ((congrArg Spec.map (ht a k (hfs i) (hfs j) hk.symm)).trans
        (map_section k (t (f j) (hfs j))).symm)
  let d : Spec (CommRingCat.of X.thickening.B) ⟶ Spec E := U.glueMorphisms localMap hglue
  have hd (i : U.I₀) : U.f i ≫ d = localMap i := U.ι_glueMorphisms _ _ i
  refine ⟨Spec.preimage d, ?_, ?_⟩
  · intro W g hg
    apply Spec.map_injective
    change Spec.map (Spec.preimage d ≫ CommRingCat.ofHom g.ring.toRingHom) =
      Spec.map (t g hg)
    rw [Spec.map_comp, Spec.map_preimage]
    change F.map g ≫ d = Spec.map (t g hg)
    apply scheme_hom_eq_locally
    intro x
    let i : U.I₀ := F.map g x
    obtain ⟨b, k, hx, hk⟩ := exists_local_factor (f i) (hf i) g x
      (show i ∈ Set.range (F.map (f i)) from hp i)
    let a := localizationArrow W b
    refine ⟨_, F.map a, localization_ambient_open _ _, hx, ?_⟩
    have H : F.map a ≫ F.map g = F.map k ≫ U.f i := by
      exact (F.map_comp a g).symm.trans
        ((congrArg F.map hk.symm).trans (F.map_comp k (f i)))
    calc
      F.map a ≫ (F.map g ≫ d) = (F.map k ≫ U.f i) ≫ d :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun m ↦ m ≫ d) H)
      _ = F.map k ≫ localMap i := (Category.assoc _ _ _).trans
        (congrArg (fun m ↦ F.map k ≫ m) (hd i))
      _ = F.map a ≫ Spec.map (t g hg) := (map_section k (t (f i) (hfs i))).trans
        ((congrArg Spec.map (ht k a (hfs i) hg hk)).trans (map_section a (t g hg)).symm)
  · intro e he
    apply Spec.map_injective
    change Spec.map (e : E ⟶ CommRingCat.of X.thickening.B) = Spec.map (Spec.preimage d)
    rw [Spec.map_preimage]
    apply U.hom_ext
    intro i
    exact (map_section (f i) e).trans
      ((congrArg Spec.map (he (f i) (hfs i))).trans (hd i).symm)


end

/-- Paper: ADI Definition A.5.1.2, p. 123. The structure presheaf satisfies
Zariski descent. -/
theorem structure_isSheaf (S : CrisBase A) (kind : AffineSiteKind := .small) :
    Presheaf.IsSheaf (zariski S kind) (structurePresheaf S kind) := by
  intro E
  let P := structurePresheaf S kind ⋙ coyoneda.obj (op E)
  apply Presieve.isSheaf_of_le P (J₂ := Sheaf.finestTopology {P})
  · apply sInf_le
    intro X s hs
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro _ he Y g
    have he' : _ = P := Set.mem_singleton_iff.mp he
    rw [he']
    apply structure_glue
    intro p
    let F := ambientSpec S kind
    obtain ⟨Z, f, hf, hr, hp⟩ := hs (F.map g p)
    obtain ⟨b, k, hx, hk⟩ := exists_local_factor f hr g p hp
    refine ⟨localizationObject Y b, localizationArrow Y b, ?_, ⟨?_, rfl⟩, hx⟩
    · change s (localizationArrow Y b ≫ g)
      rw [← hk]
      exact s.downward_closed hf k
    · exact localization_ambient_open Y b
  · exact Sheaf.sheaf_for_finestTopology _ (Set.mem_singleton _)

/-- Paper: GB Definition 5.1.2, p. 27. A sheaf of A-modules equipped with the
action of the crystalline structure sheaf, compatible with restriction of scalars. -/
structure Coeff (S : CrisBase A) where
  sheaf : Sheaf (zariski S) (ModuleCat.{u+1} A)
  [action (X : AffineCris S) : Module X.thickening.B (sheaf.obj.obj (op X))]
  scalar (X : AffineCris S) (a : A) (x : sheaf.obj.obj (op X)) :
    algebraMap A X.thickening.B a • x = a • x
  restrict_smul {X Y : AffineCris S} (f : X ⟶ Y) (b : Y.thickening.B)
    (x : sheaf.obj.obj (op Y)) : sheaf.obj.map f.op (b • x) = f.ring b • sheaf.obj.map f.op x

attribute [instance] Coeff.action

/-- Paper: ADI §A.5.1, p. 123. The canonical extension of scalars along
the given arrow identifies the sections at the target ring with the base change. -/
@[expose] def CartesianAt (F : Coeff S) {X Y : AffineCris S} (f : X ⟶ Y) : Prop :=
  letI := f.ring.toRingHom.toAlgebra
  ∃ e : X.thickening.B ⊗[Y.thickening.B] (F.sheaf.obj.obj (op Y)) ≃ₗ[X.thickening.B]
      (F.sheaf.obj.obj (op X)), ∀ x, e (1 ⊗ₜ x) = F.sheaf.obj.map f.op x

/-- Paper: GB Definition 5.1.2, p. 27. On every affine open restriction,
sections are given by base change from the module on the ambient affine. -/
@[expose] def qcohaffine (F : Coeff S) : Prop :=
  ∀ ⦃X Y : AffineCris S⦄ (f : X ⟶ Y), IsRestriction f → CartesianAt F f

/-- Paper: GB §5.1, p. 28. A crystal has the base-change isomorphism on
every crystalline arrow, including arrows between different opens. -/
@[expose] def IsCrystal (F : Coeff S) : Prop :=
  ∀ ⦃X Y : AffineCris S⦄ (f : X ⟶ Y), CartesianAt F f

attribute [local instance] ModuleCat.hasLimitsOfShape

local notation "upN" => ComplexShape.up ℕ

section

private theorem forget_preserves_cover_colimits (S : CrisBase A) (X : AffineCris S) :
    PreservesColimitsOfShape ((zariski S).Cover X)ᵒᵖ (forget (ModuleCat.{u+1} A)) := by
  let D := ModuleCat.{u+1} A
  let U := ((zariski S).Cover X)ᵒᵖ
  let forgetModule : D ⥤ AddCommGrpCat.{u+1} := forget₂ _ _
  have : PreservesColimitsOfShape U forgetModule :=
    ModuleCat.forget₂PreservesColimitsOfShape.{u+1, u, u+1, u+1} A U
  have h : PreservesFilteredColimitsOfSize.{u+1, u+1} (forget AddCommGrpCat.{u+1}) :=
    AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
  have : PreservesColimitsOfShape U (forget AddCommGrpCat.{u+1}) :=
    h.preserves_filtered_colimits U
  exact Limits.comp_preservesColimitsOfShape forgetModule (forget AddCommGrpCat.{u+1})

end

/-- Paper: GB Remark 5.1.1, p. 27. In the next universe the site admits exact
sheafification of A-module presheaves. -/
theorem hasSheafify (S : CrisBase A) : HasSheafify (zariski S) (ModuleCat.{u+1} A) := by
  let D := ModuleCat.{u+1} A
  let J := zariski S
  have : ∀ (P : (AffineCris S)ᵒᵖ ⥤ D) (X : AffineCris S) (U : J.Cover X),
      HasMultiequalizer (U.index P) := fun _ _ _ ↦ by infer_instance
  have : ∀ X : AffineCris S, HasColimitsOfShape (J.Cover X)ᵒᵖ D :=
    fun _ ↦ by infer_instance
  have : ∀ X : AffineCris S, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D) :=
    forget_preserves_cover_colimits S
  exact HasSheafify.mk' J D (plusPlusAdjunction J D)

attribute [instance] hasSheafify

section

private theorem localization_restriction (X : AffineCris S) (a : X.thickening.B) :
    IsRestriction (localizationArrow X a) := ⟨localization_ambient_open _ _, rfl⟩

private theorem restriction_comp {U V W : AffineCris S} {f : U ⟶ V} {g : V ⟶ W}
    (hf : IsRestriction f) (hg : IsRestriction g) : IsRestriction (f ≫ g) := by
  have : IsOpenImmersion ((ambientSpec S .small).map f) := hf.1
  have : IsOpenImmersion ((ambientSpec S .small).map g) := hg.1
  constructor
  · change IsOpenImmersion ((ambientSpec S .small).map (f ≫ g))
    rw [Functor.map_comp]
    infer_instance
  · exact (Ideal.map_map _ _).symm.trans ((congrArg (Ideal.map f.ring.toRingHom) hg.2).trans hf.2)

/-- Covering by restrictions is already stable under pullback and transitivity. -/
private theorem covering_restrictions {X : AffineCris S} (s : Sieve X) :
    s ∈ zariski S .small X ↔ ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f) := by
  let J : GrothendieckTopology (AffineCris S) := {
    sieves X := {s | ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f)}
    top_mem' X := by
      intro p
      refine ⟨X, 𝟙 X, trivial, ⟨?_, ?_⟩, p, ?_⟩
      · change IsOpenImmersion (Spec.map (𝟙 _))
        infer_instance
      · exact Ideal.map_id _
      · rfl
    pullback_stable' := by
      intro X Y s g hs p
      obtain ⟨V, f, hsf, hf, hp⟩ := hs ((ambientSpec S .small).map g p)
      obtain ⟨a, k, ha, hk⟩ := exists_local_factor f hf g p hp
      have hsa : s (localizationArrow Y a ≫ g) := hk ▸ s.downward_closed hsf k
      exact ⟨_, localizationArrow Y a, hsa, localization_restriction _ _, ha⟩
    transitive' := by
      intro X s hs t ht p
      obtain ⟨Y, f, hsf, hf, y, rfl⟩ := hs p
      obtain ⟨Z, g, htg, hg, z, hz⟩ := ht hsf y
      exact ⟨Z, g ≫ f, htg, restriction_comp hg hf, z, congrArg ((ambientSpec S .small).map f) hz⟩ }
  constructor
  · intro hs
    exact (sInf_le (show J ∈ _ from fun _ _ hs ↦ hs) : zariski S ≤ J) X hs
  · intro hs
    apply (GrothendieckTopology.mem_sInf _ s).2
    intro J hJ
    exact hJ X s hs

private theorem factor_localization {W X : AffineCris S} (g : W ⟶ X) (a : X.thickening.B)
    (h : IsUnit (g.ring a)) : ∃ k, k ≫ localizationArrow X a = g := by
  apply restriction_factor _ (localization_restriction _ _) g
  rw [localization_ambient_range]
  rintro _ ⟨p, rfl⟩
  change a ∉ Ideal.comap g.ring.toRingHom p.asIdeal
  have := p.isPrime
  exact p.asIdeal.notMem_of_isUnit h

/-- A covering sieve closed under gluing across two coprime principal opens, including
the empty covering, contains the identity. The elements whose basic opens belong to the
sieve form an ideal. A covering supplies an element outside every maximal ideal. -/
private theorem covering_sieve_induction {X : AffineCris S} (s : Sieve X) (hs : s ∈ zariski S .small X)
    (empty : ∀ (Y : AffineCris S) (g : Y ⟶ X), IsEmpty (PrimeSpectrum Y.thickening.B) → s g)
    (pair : ∀ (Y : AffineCris S) (g : Y ⟶ X) (a b : Y.thickening.B), IsCoprime a b →
      s (localizationArrow Y a ≫ g) → s (localizationArrow Y b ≫ g) → s g) : s (𝟙 X) := by
  let good (a : X.thickening.B) := ∀ (Y : AffineCris S) (g : Y ⟶ X), IsUnit (g.ring a) → s g
  let K : Ideal X.thickening.B := {
    carrier := {a | good a}
    zero_mem' := by
      intro Y g h
      rw [map_zero, isUnit_zero_iff] at h
      exact empty _ _ (PrimeSpectrum.isEmpty_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h))
    add_mem' := by
      intro a b ha hb Y g h
      rw [map_add] at h
      apply pair Y g (g.ring a) (g.ring b) (by
        obtain ⟨u, hu⟩ := h
        exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu, u.inv_mul]⟩)
      · exact ha _ _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g.ring a)) (g.ring a))
      · exact hb _ _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g.ring b)) (g.ring b))
    smul_mem' := by
      intro c a ha Y g h
      have hca : IsUnit (g.ring c * g.ring a) := by simpa only [smul_eq_mul, map_mul] using h
      exact ha Y g (IsUnit.mul_iff.mp hca).2 }
  have htop : K = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K h
    let p : PrimeSpectrum X.thickening.B := ⟨m, hm.isPrime⟩
    obtain ⟨Y, f, hsf, hf, hp⟩ := (covering_restrictions s).1 hs p
    obtain ⟨a, k, hpa, hk⟩ := exists_local_factor f hf (𝟙 X) p hp
    rw [localization_ambient_range] at hpa
    apply hpa
    apply hKm
    intro V g hg
    obtain ⟨l, hl⟩ := factor_localization g a hg
    have hsa : s (localizationArrow X a) := by
      simpa only [hk, Category.comp_id] using s.downward_closed hsf k
    exact hl ▸ s.downward_closed hsa l
  have hone : (1 : X.thickening.B) ∈ K := htop ▸ Submodule.mem_top
  exact hone X (𝟙 X) isUnit_one

private instance localization_mono (X : AffineCris S) (a : X.thickening.B) :
    Mono (localizationArrow X a) where
  right_cancellation {W} f g h := by
    apply hom_eq_of_ring_eq
    apply AlgHom.toRingHom_injective
    exact IsLocalization.ringHom_ext (S := Localization.Away a) (.powers a)
      (congrArg (fun k : W ⟶ X ↦ k.ring.toRingHom) h)

private theorem unit_of_factor {W X : AffineCris S} {a : X.thickening.B}
    (k : W ⟶ localizationObject X a) : IsUnit ((k ≫ localizationArrow X a).ring a) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map k.ring

private theorem localization_overlap_factor (X : AffineCris S) {r a : X.thickening.B} (h : a ∣ r) :
    ∃ k, k ≫ localizationArrow X a = localizationArrow X r :=
  factor_localization _ a (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away r) r h)

/-- The intersection of the principal opens at `a` and `b` is the principal open at `a * b`. -/
private def basicSquare (X : AffineCris S) (a b : X.thickening.B) : Square (AffineCris S) :=
  let p := localization_overlap_factor X (dvd_mul_right a b)
  let q := localization_overlap_factor X (dvd_mul_left b a)
  ⟨p.choose, q.choose, localizationArrow X a, localizationArrow X b, p.choose_spec.trans q.choose_spec.symm⟩

private theorem basicSquare_fac (X : AffineCris S) (a b : X.thickening.B) :
    (basicSquare X a b).f₁₂ ≫ localizationArrow X a = localizationArrow X (a * b) :=
  (localization_overlap_factor X (dvd_mul_right a b)).choose_spec

private theorem basicSquare_pullback (X : AffineCris S) (a b : X.thickening.B) :
    (basicSquare X a b).IsPullback := by
  let sq := basicSquare X a b
  have hp := basicSquare_fac X a b
  have hq : sq.f₁₃ ≫ localizationArrow X b = localizationArrow X (a * b) := sq.fac.symm.trans hp
  have lift (c : PullbackCone sq.f₂₄ sq.f₃₄) :
      ∃ k, k ≫ localizationArrow X (a * b) = c.fst ≫ sq.f₂₄ := by
    apply factor_localization
    rw [map_mul]
    exact (unit_of_factor c.fst).mul (by rw [c.condition]; exact unit_of_factor c.snd)
  refine Square.IsPullback.mk _ (PullbackCone.IsLimit.mk _ (fun c ↦ (lift c).choose) ?_ ?_ ?_)
  · intro c
    apply (cancel_mono (localizationArrow X a)).1
    exact (Category.assoc _ _ _).trans (((lift c).choose ≫= hp).trans (lift c).choose_spec)
  · intro c
    apply (cancel_mono (localizationArrow X b)).1
    exact (Category.assoc _ _ _).trans (((lift c).choose ≫= hq).trans ((lift c).choose_spec.trans c.condition))
  · intro c m h₁ _
    apply (cancel_mono (localizationArrow X (a * b))).1
    exact (m ≫= hp.symm).trans ((Category.assoc _ _ _).symm.trans
      ((h₁ =≫ sq.f₂₄).trans (lift c).choose_spec.symm))

private theorem basicSquare_cover (X : AffineCris S) (a b : X.thickening.B) (h : IsCoprime a b) :
    Sieve.ofTwoArrows (localizationArrow X a) (localizationArrow X b) ∈ zariski S .small X := by
  apply (covering_restrictions _).2
  intro p
  have mem (c : X.thickening.B) (hc : c ∉ p.asIdeal) :
      p ∈ Set.range ((ambientSpec S .small).map (localizationArrow X c)) :=
    (localization_ambient_range X c).symm ▸ hc
  by_cases ha : a ∈ p.asIdeal
  · have hb : b ∉ p.asIdeal := by
      obtain ⟨c, d, e⟩ := h
      intro hb
      apply p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr ?_)
      exact e ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left c ha) (p.asIdeal.mul_mem_left d hb)
    exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, localization_restriction X b, mem b hb⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, localization_restriction X a, mem a ha⟩

private theorem glue_square (P : Sheaf (zariski S) (ModuleCat.{u+1} A)) (sq : Square (AffineCris S))
    [Mono sq.f₂₄] [Mono sq.f₃₄] (hp : sq.IsPullback)
    (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ zariski S .small sq.X₄)
    (x : P.obj.obj (op sq.X₂)) (y : P.obj.obj (op sq.X₃))
    (hxy : P.obj.map sq.f₁₂.op x = P.obj.map sq.f₁₃.op y) :
    ∃! z : P.obj.obj (op sq.X₄), P.obj.map sq.f₂₄.op z = x ∧ P.obj.map sq.f₃₄.op z = y := by
  let T := P.obj ⋙ forget (ModuleCat.{u+1} A)
  have ht : Presieve.IsSheaf (zariski S) T := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose _ (forget _)).obj P).property
  let f (i : WalkingPair) : pairFunction sq.X₂ sq.X₃ i ⟶ sq.X₄ :=
    i.casesOn sq.f₂₄ sq.f₃₄
  let t (i : WalkingPair) : T.obj (op (pairFunction sq.X₂ sq.X₃ i)) := i.casesOn x y
  have h := (Presieve.isSheafFor_arrows_iff T f).1 ((Presieve.isSheafFor_iff_generate _).2 (ht _ hc))
  have off {W : AffineCris S} (l : W ⟶ sq.X₂) (r : W ⟶ sq.X₃)
      (w : l ≫ sq.f₂₄ = r ≫ sq.f₃₄) : T.map l.op x = T.map r.op y := by
    obtain ⟨k, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hp.isLimit _ _ w
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (T.map k.op) hxy
  obtain ⟨z, hz, hu⟩ := h t (by
    rintro (_ | _) (_ | _) W l r w
    · exact congrArg (fun k ↦ T.map (Quiver.Hom.op k) x) ((cancel_mono sq.f₂₄).1 w)
    · exact off l r w
    · exact (off r l w.symm).symm
    · exact congrArg (fun k ↦ T.map (Quiver.Hom.op k) y) ((cancel_mono sq.f₃₄).1 w))
  exact ⟨z, ⟨hz .left, hz .right⟩, fun z' hz' ↦ hu z' (fun i ↦ i.casesOn hz'.1 hz'.2)⟩

/-- Extend a section of an injective sheaf along a mono using its map of free representables. -/
private theorem injective_restrict_surjective (P : Sheaf (zariski S) (ModuleCat.{u+1} A))
    [Injective P] {U V : AffineCris S} (i : U ⟶ V) [Mono i] : Function.Surjective (P.obj.map i.op) := by
  let q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
  have : q.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective P.obj := q.injective_obj_of_injective inferInstance
  let M := P.obj.obj (op U)
  let j : Presheaf.freeYoneda U M ⟶ Presheaf.freeYoneda V M := {
    app W := Sigma.map' (fun (g : W.unop ⟶ U) ↦ g ≫ i) (fun _ ↦ 𝟙 M)
    naturality := by
      intros
      apply Sigma.hom_ext
      intro g
      simp [Presheaf.freeYoneda, Category.assoc] }
  have (W : (AffineCris S)ᵒᵖ) : Mono (j.app W) := MonoCoprod.mono_map'_of_injective
    (fun _ ↦ M) (fun (g : W.unop ⟶ U) ↦ g ≫ i) (fun _ _ h ↦ (cancel_mono i).1 h)
  have : Mono j := NatTrans.mono_of_mono_app _
  let α : Presheaf.freeYoneda U M ⟶ P.obj := Presheaf.freeYonedaHomEquiv.symm (𝟙 M)
  let β := Injective.factorThru α j
  let k := Presheaf.freeYonedaHomEquiv β
  have hk : k ≫ P.obj.map i.op = 𝟙 M := by
    have hj : j ≫ β = α := Injective.comp_factorThru _ _
    change (Sigma.ι (fun _ : V ⟶ V ↦ M) (𝟙 V) ≫ β.app (op V)) ≫ P.obj.map i.op = 𝟙 M
    refine (Category.assoc _ _ _).trans ((Sigma.ι _ (𝟙 V) ≫= (β.naturality i.op).symm).trans ?_)
    let b₀ : (∐ fun _ : U ⟶ V ↦ M) ⟶ M := β.app (op U)
    change Sigma.ι _ (𝟙 V) ≫ Sigma.map' (fun t : V ⟶ V ↦ i ≫ t) (fun _ ↦ 𝟙 M) ≫ b₀ = _
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id]
    have e := congrArg (fun n : Presheaf.freeYoneda U M ⟶ P.obj ↦ Presheaf.freeYonedaHomEquiv n) hj
    rw [show Presheaf.freeYonedaHomEquiv α = 𝟙 M from Equiv.apply_symm_apply _ _] at e
    change Sigma.ι _ (𝟙 U) ≫ Sigma.map' (fun t : U ⟶ U ↦ t ≫ i) (fun _ ↦ 𝟙 M) ≫ b₀ = 𝟙 M at e
    simpa only [Sigma.ι_comp_map'_assoc, Category.id_comp] using e
  exact fun x ↦ ⟨k x, congrArg (fun g : M ⟶ M ↦ g x) hk⟩

private theorem imageSieve_of_exact (E : ShortComplex (Sheaf (zariski S) (ModuleCat.{u+1} A)))
    (he : E.Exact) (X : AffineCris S) (x : E.X₂.obj.obj (op X)) (hx : E.g.hom.app (op X) x = 0) :
    Presheaf.imageSieve E.f.hom x ∈ zariski S .small X := by
  let V := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
  let K := ShortComplex.mk E.iCycles E.g E.iCycles_g
  have hK : K.Exact := ShortComplex.exact_of_f_is_kernel _ E.cyclesIsKernel
  have : Mono K.f := inferInstanceAs (Mono E.iCycles)
  have hh := hK.map_of_mono_of_preservesKernel V inferInstance inferInstance
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hh x hx
  have : Epi E.toCycles := he.epi_toCycles
  let J := zariski S
  let D := ModuleCat.{u+1} A
  have : ∀ X : AffineCris S, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D) :=
    forget_preserves_cover_colimits S
  have : J.WEqualsLocallyBijective D := by infer_instance
  have : Sheaf.IsLocallySurjective E.toCycles := (Sheaf.isLocallySurjective_iff_epi' (φ := E.toCycles)).2 inferInstance
  apply (zariski S).superset_covering _ (Presheaf.imageSieve_mem (zariski S) E.toCycles.hom y)
  rintro W g ⟨t, ht⟩
  refine ⟨t, ?_⟩
  change E.iCycles.hom.app (op X) y = x at hy
  rw [← E.toCycles_i, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ht, NatTrans.naturality_apply, hy]

variable {P Q N : Sheaf (zariski S) (ModuleCat.{u+1} A)}

/-- Every section on the intersection is a difference of sections on the two principal opens. -/
private def SurjectiveDifference (P : Sheaf (zariski S) (ModuleCat.{u+1} A)) : Prop :=
  ∀ (X : AffineCris S) (a b : X.thickening.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), ∃ x y, P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

/-- The difference map for a coprime pair is surjective on kernel sections. -/
private def SurjectiveKernelDifference (f : P ⟶ Q) : Prop :=
  ∀ (X : AffineCris S) (a b : X.thickening.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), f.hom.app _ z = 0 →
      ∃ x y, f.hom.app _ x = 0 ∧ f.hom.app _ y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

private def LiftsKernelSections (i : N ⟶ P) (f : P ⟶ Q) : Prop :=
  ∀ (X : AffineCris S) (x : P.obj.obj (op X)), f.hom.app _ x = 0 → ∃ y, i.hom.app _ y = x

private theorem injective_patch (P : Sheaf (zariski S) (ModuleCat.{u+1} A)) [Injective P] :
    SurjectiveDifference P := by
  intro X a b _ d z
  have h : Mono (d.f₁₂ ≫ localizationArrow X a) := (basicSquare_fac X a b).symm ▸ localization_mono _ _
  have : Mono d.f₁₂ := mono_of_mono d.f₁₂ (localizationArrow X a)
  obtain ⟨x, hx⟩ := injective_restrict_surjective P d.f₁₂ z
  exact ⟨x, 0, by rw [map_zero, sub_zero]; exact hx⟩

private theorem surjectiveKernelDifference_of_exact (i : N ⟶ P) (f : P ⟶ Q) (w : i ≫ f = 0)
    (h : LiftsKernelSections i f) (hN : SurjectiveDifference N) : SurjectiveKernelDifference f := by
  have zero (X : AffineCris S) (x : N.obj.obj (op X)) : f.hom.app _ (i.hom.app _ x) = 0 :=
    congrArg (fun k : N ⟶ Q ↦ k.hom.app (op X) x) w
  intro X a b hab d z hz
  obtain ⟨v, rfl⟩ := h _ z hz
  obtain ⟨x, y, hxy⟩ := hN X a b hab v
  refine ⟨i.hom.app _ x, i.hom.app _ y, zero _ _, zero _ _, ?_⟩
  simpa only [map_sub, NatTrans.naturality_apply] using congrArg (i.hom.app (op d.X₁)) hxy

/-- Correct two local lifts by kernel sections so that they glue over their intersection. -/
private theorem pair_lift (f : P ⟶ Q) (d : Square (AffineCris S))
    [Mono d.f₂₄] [Mono d.f₃₄] (hp : d.IsPullback)
    (hc : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ∈ zariski S .small d.X₄)
    (hf : ∀ z : P.obj.obj (op d.X₁), f.hom.app _ z = 0 →
      ∃ x y, f.hom.app _ x = 0 ∧ f.hom.app _ y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z)
    (z : Q.obj.obj (op d.X₄)) (x : P.obj.obj (op d.X₂)) (y : P.obj.obj (op d.X₃))
    (hx : f.hom.app _ x = Q.obj.map d.f₂₄.op z) (hy : f.hom.app _ y = Q.obj.map d.f₃₄.op z) :
    ∃ v, f.hom.app _ v = z := by
  have compat : Q.obj.map d.f₁₂.op (Q.obj.map d.f₂₄.op z) =
      Q.obj.map d.f₁₃.op (Q.obj.map d.f₃₄.op z) := by
    have e := congrArg (fun k : d.X₁ ⟶ d.X₄ ↦ Q.obj.map k.op z) d.fac
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using e
  have hzero : f.hom.app _ (P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y) = 0 := by
    rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, hx, hy, sub_eq_zero]
    exact compat
  obtain ⟨r, s, hr, hs, hrs⟩ := hf _ hzero
  have he : P.obj.map d.f₁₂.op (x - r) = P.obj.map d.f₁₃.op (y - s) := by
    rw [map_sub, map_sub]
    rw [sub_eq_sub_iff_add_eq_add] at hrs ⊢
    simpa only [add_comm] using hrs.symm
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ := glue_square P d hp hc _ _ he
  refine ⟨v, ?_⟩
  apply (glue_square Q d hp hc _ _ compat).unique
  · constructor
    · rw [← NatTrans.naturality_apply, hv₁, map_sub, hr, sub_zero, hx]
    · rw [← NatTrans.naturality_apply, hv₂, map_sub, hs, sub_zero, hy]
  · exact ⟨rfl, rfl⟩

private theorem lifts_of_surjectiveKernelDifference (E : ShortComplex (Sheaf (zariski S) (ModuleCat.{u+1} A)))
    (he : E.Exact) (h : SurjectiveKernelDifference E.f) : LiftsKernelSections E.f E.g := by
  intro X x hx
  let s := Presheaf.imageSieve E.f.hom x
  have hs : s (𝟙 X) := by
    apply covering_sieve_induction s (imageSieve_of_exact E he X x hx)
    · intro Y g hY
      refine ⟨0, ?_⟩
      apply E.X₂.isSeparated Y (⊥ : Sieve Y) ((covering_restrictions _).2 fun p ↦ (hY.false p).elim)
      exact fun _ _ hf ↦ hf.elim
    · intro Y g a b hab ⟨v, hv⟩ ⟨w, hw⟩
      let d := basicSquare Y a b
      have : Mono d.f₂₄ := localization_mono Y a
      have : Mono d.f₃₄ := localization_mono Y b
      apply pair_lift E.f d (basicSquare_pullback Y a b) (basicSquare_cover Y a b hab)
        (h Y a b hab) (E.X₂.obj.map g.op x) v w
      · simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hv
        exact hv
      · simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hw
        exact hw
  obtain ⟨y, hy⟩ := hs
  change E.f.hom.app _ y = E.X₂.obj.map (𝟙 (op X)) x at hy
  rw [E.X₂.obj.map_id] at hy
  exact ⟨y, hy⟩

private theorem basicSquare_ring_surjective (X : AffineCris S) (a b : X.thickening.B) (hab : IsCoprime a b) :
    let d := basicSquare X a b
    ∀ r : d.X₁.thickening.B, ∃ (p : d.X₂.thickening.B) (q : d.X₃.thickening.B),
      d.f₁₂.ring p - d.f₁₃.ring q = r := by
  intro d
  let l := localizationArrow X (a * b)
  have h₁ := basicSquare_fac X a b
  have h₂ : d.f₁₃ ≫ d.f₃₄ = l := d.fac.symm.trans h₁
  have h := IsLocalization.Away.mayerVietoris_surjective (Bu := Localization.Away a)
    (Bv := Localization.Away b) (Buv := Localization.Away (a * b)) hab
    (ρu := d.f₁₂.ring.toRingHom) (ρv := d.f₁₃.ring.toRingHom)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₁)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₂)
  intro r
  obtain ⟨⟨p, q⟩, he⟩ := h r
  exact ⟨p, q, he⟩

private theorem cartesian_induction (F : Coeff S) {U X : AffineCris S} (f : U ⟶ X)
    (hf : CartesianAt F f) (C : F.sheaf.obj.obj (op U) → Prop)
    (hp : ∀ (r : U.thickening.B) (x : F.sheaf.obj.obj (op X)), C (r • F.sheaf.obj.map f.op x))
    (ha : ∀ x y, C x → C y → C (x + y)) (z : F.sheaf.obj.obj (op U)) : C z := by
  let := f.ring.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := hf
  obtain ⟨t, rfl⟩ := e.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have eq : r ⊗ₜ[X.thickening.B] x = r • (1 ⊗ₜ[X.thickening.B] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [eq, map_smul, he]
    exact hp _ _

private theorem patch_of_cartesian_square (F : Coeff S) (d : Square (AffineCris S))
    (hc : CartesianAt F (d.f₁₂ ≫ d.f₂₄))
    (hr : ∀ r : d.X₁.thickening.B, ∃ (p : d.X₂.thickening.B) (q : d.X₃.thickening.B),
      d.f₁₂.ring p - d.f₁₃.ring q = r) (z : F.sheaf.obj.obj (op d.X₁)) :
    ∃ x y, F.sheaf.obj.map d.f₁₂.op x - F.sheaf.obj.map d.f₁₃.op y = z := by
  have res {U V : AffineCris S} (p : U ⟶ V) (q : V ⟶ d.X₄) (m : F.sheaf.obj.obj (op d.X₄)) :
      F.sheaf.obj.map p.op (F.sheaf.obj.map q.op m) = F.sheaf.obj.map (p ≫ q).op m := by
    rw [op_comp, F.sheaf.obj.map_comp]; rfl
  apply cartesian_induction F _ hc
    (fun t ↦ ∃ x y, F.sheaf.obj.map d.f₁₂.op x - F.sheaf.obj.map d.f₁₃.op y = t) _ _ z
  · intro r m
    obtain ⟨p, q, hpq⟩ := hr r
    refine ⟨p • F.sheaf.obj.map d.f₂₄.op m, q • F.sheaf.obj.map d.f₃₄.op m, ?_⟩
    rw [F.restrict_smul, F.restrict_smul, res, res, d.fac, ← sub_smul, hpq]
  · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by rw [map_add, map_add]; abel⟩

private theorem coeff_patch (F : Coeff S) (hF : qcohaffine F) : SurjectiveDifference F.sheaf := by
  intro X a b hab d
  apply patch_of_cartesian_square F d _ (basicSquare_ring_surjective X a b hab)
  exact (congrArg (CartesianAt F) (basicSquare_fac X a b)).mpr (hF _ (localization_restriction _ _))

private theorem exact_sections_of_kernel (E : ShortComplex (Sheaf (zariski S) (ModuleCat.{u+1} A)))
    (hE : E.Exact) [Mono E.f] : LiftsKernelSections E.f E.g := by
  intro X
  let G := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
  exact (ShortComplex.moduleCat_exact_iff _).1
    (hE.map_of_mono_of_preservesKernel G inferInstance inferInstance)

/-- The first kernel has surjective difference maps by quasi-coherence. In each successive
degree the preceding injective term supplies the difference of lifts on the intersection. -/
private theorem resolution_sections_exact (F : Coeff S) (hF : qcohaffine F) (I : InjectiveResolution F.sheaf)
    (n : ℕ) : LiftsKernelSections (I.cocomplex.d n (n + 1)) (I.cocomplex.d (n + 1) (n + 2)) := by
  apply lifts_of_surjectiveKernelDifference _ (I.exact_succ n)
  induction n with
  | zero =>
    let E := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d
    have : Mono E.f := inferInstanceAs (Mono (I.ι.f 0))
    exact surjectiveKernelDifference_of_exact E.f E.g E.zero (exact_sections_of_kernel E I.exact₀) (coeff_patch F hF)
  | succ n ih =>
    exact surjectiveKernelDifference_of_exact _ _ (I.cocomplex.d_comp_d n (n + 1) (n + 2))
      (lifts_of_surjectiveKernelDifference _ (I.exact_succ n) ih) (injective_patch _)

private theorem resolution_sections_quasiIso (F : Coeff S) (hF : qcohaffine F)
    (I : InjectiveResolution F.sheaf) (X : AffineCris S) :
    let G := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  intro G
  let φ := (G.mapHomologicalComplex upN).map I.ι
  constructor
  intro i
  cases i with
  | zero =>
    apply (CochainComplex.quasiIsoAt₀_iff φ).2
    apply (ShortComplex.quasiIso_iff_of_zeros _ (G.map_zero _ _) (G.map_zero _ _)
      (show G.map (I.cocomplex.d 0 0) = 0 from by rw [I.cocomplex.shape _ _ (by decide), G.map_zero])).2
    exact ⟨I.exact₀.map_of_mono_of_preservesKernel G inferInstance inferInstance, G.map_mono (I.ι.f 0)⟩
  | succ n =>
    apply (quasiIsoAt_iff_exactAt φ _ (HomologicalComplex.ExactAt.of_isZero
      (G.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 F.sheaf (n + 1) (by simp))))).2
    apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp [CochainComplex.next])).2
    exact (ShortComplex.moduleCat_exact_iff _).2 (resolution_sections_exact F hF I n X)

end

/-- Paper: ADI Lemma A.5.1.4, p. 123. Applying the direct image to a sheaf
injective resolution leaves no positive cohomology for quasi-coherent coefficients.
Degree zero is the underlying presheaf via the augmentation of the resolution. -/
theorem RpiO [Algebra.FiniteType A S.R] (F : Coeff S) (hF : qcohaffine F)
    (I : InjectiveResolution F.sheaf) :
    QuasiIso (((sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)).mapHomologicalComplex upN).map I.ι) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).2
  intro X
  exact resolution_sections_quasiIso F hF I X.unop

/-- Paper: ADI equation (A.5.3), p. 123. Apply sections to an injective resolution
to model crystalline derived global sections by a nonnegative A-linear complex. -/
@[expose] def derivedSections {F : Sheaf (zariski S) (ModuleCat.{u+1} A)}
    (I : InjectiveResolution F) :
    CochainComplex (ModuleCat.{u+1} A) ℕ :=
  (((sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)) ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex

/-- Paper: GB equation (5.1.1), p. 28. For quasi-coherent coefficients the
change of topology identifies derived sections in the two topoi. The comparison
of resolutions extends the identity on the underlying coefficient presheaf. -/
theorem changeTopology [Algebra.FiniteType A S.R] (F : Coeff S) (hF : qcohaffine F)
    (I : InjectiveResolution F.sheaf) (L : InjectiveResolution F.sheaf.obj) :
    let q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
    ∃ h : (q.mapHomologicalComplex upN).obj I.cocomplex ⟶ L.cocomplex,
      (I.ι.f 0).hom ≫ h.f 0 = L.ι.f 0 ∧ QuasiIso ((lim.mapHomologicalComplex upN).map h) := by
  let D := ModuleCat.{u+1} A
  let J := zariski S
  let q := sheafToPresheaf J D
  have : q.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J D)
  let e := (HomologicalComplex.singleMapHomologicalComplex q upN 0).app F.sheaf
  have hq := RpiO F hF I
  let K : InjectiveResolution F.sheaf.obj :=
    { cocomplex := (q.mapHomologicalComplex upN).obj I.cocomplex
      injective := fun n ↦ q.injective_obj_of_injective (I.injective n)
      ι := e.inv ≫ (q.mapHomologicalComplex upN).map I.ι
      quasiIso := inferInstance }
  let c := K.homotopyEquiv L
  let sections : ((AffineCris S)ᵒᵖ ⥤ D) ⥤ D := lim
  have : sections.Additive := by
    constructor
    intro X Y f g
    apply limit.hom_ext
    intro x
    simp only [sections, lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]
  refine ⟨c.hom, ?_, (sections.mapHomotopyEquiv c).quasiIso_hom⟩
  have he : e.inv.f 0 = 𝟙 F.sheaf.obj := by
    have he' : e.inv.f 0 = q.map (𝟙 F.sheaf) := by
      simpa only [e, Iso.app_inv, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
        Category.id_comp, eqToIso.hom, eqToIso.inv, eqToHom_refl] using
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self q upN 0 F.sheaf
    exact he'.trans (q.map_id F.sheaf)
  have hc := congrArg (fun f ↦ f.f 0) (K.homotopyEquiv_hom_ι L)
  change (e.inv.f 0 ≫ (I.ι.f 0).hom) ≫ c.hom.f 0 = L.ι.f 0 at hc
  rw [he] at hc
  exact (congrArg (fun f ↦ f ≫ c.hom.f 0) (Category.id_comp (I.ι.f 0).hom)).symm.trans hc

section Nerve

open scoped PiTensorProduct

variable (S) {P : Type u} [CommRing P] [Algebra A P]

local notation:max "Power" k:arg => ⨂[A] (_ : Fin ((k : ℕ) + 1)), P

section

private theorem tensor_hom_existsUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Type u} [CommRing Q] [Algebra A Q] (f : ι → P →ₐ[A] Q) :
    ∃! a : (⨂[A] _ : ι, P) →ₐ[A] Q, ∀ i, a.comp (PiTensorProduct.singleAlgHom i) = f i := by
  let m := (MultilinearMap.mkPiAlgebra A ι Q).compLinearMap (fun i ↦ (f i).toLinearMap)
  have hm (x : ι → P) : m x = ∏ i, f i (x i) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have ha (i : ι) : a.comp (PiTensorProduct.singleAlgHom i) = f i := by
    apply AlgHom.ext
    intro x
    change PiTensorProduct.lift m (PiTensorProduct.tprod A (MonoidHom.mulSingle _ i x)) = f i x
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  exact ⟨a, ha, fun a' ha' ↦ PiTensorProduct.algHom_ext fun i ↦ (ha' i).trans (ha i).symm⟩

end

/-- Paper: ADI Definition A.5.2.1, p. 123. The augmentation of the tensor
power sends each copy of P to R by the given presentation. -/
theorem exists_tensorAugmentation (π : P →ₐ[A] S.R) (k : ℕ) :
    ∃! a : Power k →ₐ[A] S.R, ∀ i : Fin (k + 1),
      a.comp (PiTensorProduct.singleAlgHom i) = π := by
  exact tensor_hom_existsUnique (fun _ : Fin (k + 1) ↦ π)

/-- Paper: GB Proposition 5.2.1, p. 28. The augmentation multiplying the
images of the tensor factors. -/
@[expose] def tensorAugmentation (π : P →ₐ[A] S.R) (k : ℕ) : Power k →ₐ[A] S.R :=
  (exists_tensorAugmentation S π k).exists.choose

section

private theorem smooth_piTensor [Algebra.Smooth A P] (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → Algebra.Smooth A (⨂[A] _ : ι, P) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hn
    rcases isEmpty_or_nonempty ι with hι | hι
    · let e := PiTensorProduct.isEmptyEquiv (R := A) (s := fun _ : ι ↦ P) ι
      have he : ∀ x y, e.toLinearMap (x * y) = e.toLinearMap x * e.toLinearMap y := by
        rw [LinearMap.map_mul_iff]
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro x
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro y
        change e (PiTensorProduct.tprod A x * PiTensorProduct.tprod A y) =
          e (PiTensorProduct.tprod A x) * e (PiTensorProduct.tprod A y)
        simp only [PiTensorProduct.tprod_mul_tprod, e, PiTensorProduct.isEmptyEquiv_apply_tprod,
          mul_one]
      have : Algebra.Smooth A A := {}
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofLinearEquiv e he).symm
    · let i := hι.some
      let I := (({i} : Set ι)ᶜ : Set ι)
      have hn' : Fintype.card I < n := by
        rw [← hn]
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        rintro h
        obtain ⟨⟨j, hj⟩, rfl⟩ := h i
        exact hj rfl
      let B := ⨂[A] _ : I, P
      have : Algebra.Smooth A B := ih (Fintype.card I) hn' I rfl
      have : Algebra.Smooth A (B ⊗[A] P) := Algebra.Smooth.comp A B (B ⊗[A] P)
      let e := PiTensorProduct.equivPiTensorComplSingletonTensor A (fun _ : ι ↦ P) i
      have he : ∀ x y, e.toLinearMap (x * y) = e.toLinearMap x * e.toLinearMap y := by
        rw [LinearMap.map_mul_iff]
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro x
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro y
        change e (PiTensorProduct.tprod A x * PiTensorProduct.tprod A y) =
          e (PiTensorProduct.tprod A x) * e (PiTensorProduct.tprod A y)
        simp only [PiTensorProduct.tprod_mul_tprod, e,
          PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, Algebra.TensorProduct.tmul_mul_tmul,
          Pi.mul_apply]
        rfl
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofLinearEquiv e he).symm

end

/-- A finite nonempty tensor power of a smooth algebra is smooth. -/
theorem tensorPower_smooth [Algebra.Smooth A P] (k : ℕ) : Algebra.Smooth A (Power k) := by
  exact smooth_piTensor (k + 1) (Fin (k + 1)) (Fintype.card_fin _)

section

private theorem tensorAugmentation_single (π : P →ₐ[A] S.R) (k : ℕ) (i : Fin (k + 1)) :
    (tensorAugmentation S π k).comp (PiTensorProduct.singleAlgHom i) = π :=
  (exists_tensorAugmentation S π k).exists.choose_spec i

end

/-- Each factor maps onto the quotient, so the tensor augmentation is onto. -/
theorem tensorAugmentation_surjective (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (k : ℕ) : Function.Surjective (tensorAugmentation S π k) := by
  intro x
  obtain ⟨p, rfl⟩ := hπ x
  exact ⟨PiTensorProduct.singleAlgHom (0 : Fin (k + 1)) p,
    AlgHom.congr_fun (tensorAugmentation_single S π k 0) p⟩

variable [Algebra.FiniteType A S.R] [Algebra.Smooth A P]

/-- Paper: ADI equation (A.5.4), p. 123. The index n starts at zero in Lean
and denotes precision N = n+1. The thickening is the compatible envelope of
the tensor presentation truncated by N! times its Nth divided power ideal. -/
@[expose] def level (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ) : Cris S :=
  letI := tensorPower_smooth (A := A) (P := P) k
  Cris.ofPresentation S (tensorAugmentation S π k) (tensorAugmentation_surjective S π hπ k)
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.zero_lt_succ _⟩

/-- Paper: ADI Definition A.5.2.1, p. 123. The ith copy of P in the finite
envelope. These maps determine every arrow of the presentation diagram. -/
@[expose] def factor (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (k n : ℕ) (i : Fin (k+1)) : P →+* (level S π hπ k n).B :=
  let Q := truncatedCompatibleEnvelope A (algebraMap A (Power k))
    (RingHom.ker (tensorAugmentation S π k).toRingHom)
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.zero_lt_succ _⟩
  Q.map.comp (PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (k+1) ↦ P) i).toRingHom

local notation "Idx" => SimplexCategory × ℕᵒᵖ

section

private theorem truncated_hom_ext {U : Type u} [CommRing U] [Algebra A U]
    (J : Ideal U) (m n : ℕ+) {B : DividedPowerRing.{u}} (fA : A →+* B)
    (hB : DividedPowerRing.IsCompatible A B fA) :
    let Q := truncatedCompatibleEnvelope A (algebraMap A U) J m n
    ∀ (g h : Q.object →+* B),
      Q.object.dividedPowers.IsDPMorphism B.dividedPowers g →
      Q.object.dividedPowers.IsDPMorphism B.dividedPowers h →
      (g.comp Q.map).comp (algebraMap A U) = fA →
      g.comp Q.map = h.comp Q.map → g = h := by
  let D := compatibleEnvelope A (algebraMap A U) J
  let Q := truncatedCompatibleEnvelope A (algebraMap A U) J m n
  let q : D.object →+* Q.object := Ideal.Quotient.mk (truncationIdeal D.object m n)
  intro _ g h hg hh hA hgh
  let T : CompatibleTarget A (algebraMap A U) J :=
    { object := B
      map := g.comp Q.map
      carries := by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono Q.carries).trans hg.ideal_comp
      compat := hA.symm ▸ hB }
  have hq := truncatedCompatibleEnvelope_isDPMorphism A (algebraMap A U) J m n
  obtain ⟨r, _, hr⟩ := compatibleEnvelope_isCompatibleEnvelope A (algebraMap A U) J T
  have hg' : g.comp q = r := hr _ ⟨RingHom.comp_assoc _ _ _, hg.comp _ hq⟩
  have hh' : h.comp q = r := hr _
    ⟨(RingHom.comp_assoc _ _ _).trans hgh.symm, hh.comp _ hq⟩
  exact RingHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (hg'.trans hh'.symm) y

private theorem compatible_bot {T : CrisBase A} :
    DividedPowerRing.IsCompatible A (.of T.R ⊥ (dividedPowersBot _)) (algebraMap A T.R) := by
  obtain ⟨δ, hd⟩ := T.extends_pd
  have h : (dividedPowersBot T.R).IsDPMorphism δ (RingHom.id _) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_bot]; exact bot_le, fun n hn x hx ↦ ?_⟩
    rw [Ideal.mem_bot.mp hx]
    exact (δ.dpow_eval_zero hn).trans ((dividedPowersBot T.R).dpow_eval_zero hn).symm
  change ∃ ε : DividedPowers (⊥ + A.ideal.map (algebraMap A T.R)),
    A.dividedPowers.IsDPMorphism ε (algebraMap A T.R) ∧
      (dividedPowersBot T.R).IsDPMorphism ε (RingHom.id _)
  rw [Ideal.add_eq_sup, bot_sup_eq]
  exact ⟨δ, hd, h⟩

private theorem pd_to_bot {B : DividedPowerRing.{u}} {R : Type u} [CommRing R]
    (f : B →+* R) (hf : B.ideal ≤ RingHom.ker f) :
    B.dividedPowers.IsDPMorphism (dividedPowersBot R) f := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨(Ideal.map_eq_bot_iff_le_ker f).mpr hf |>.le, fun n hn x hx ↦ ?_⟩
  rw [RingHom.mem_ker.mp (hf hx), (dividedPowersBot R).dpow_eval_zero hn]
  exact (RingHom.mem_ker.mp (hf (B.dividedPowers.dpow_mem hn hx))).symm

private def prec (n : ℕ) : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
private def factPrec (n : ℕ) : ℕ+ := ⟨(n + 1).factorial, Nat.factorial_pos _⟩

private def tensorToLevel (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ) :
    Power k →ₐ[A] (level S π hπ k n).B :=
  { __ := (truncatedCompatibleEnvelope A (algebraMap A (Power k))
      (RingHom.ker (tensorAugmentation S π k).toRingHom) (factPrec n) (prec n)).map
    commutes' := fun _ ↦ rfl }

private theorem tensorToLevel_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ) :
    (level S π hπ k n).augmentation.comp (tensorToLevel S π hπ k n) =
      tensorAugmentation S π k := by
  have := tensorPower_smooth (A := A) (P := P) k
  exact AlgHom.toRingHom_injective
    (Cris.presentation_augmentation S (tensorAugmentation S π k)
      (tensorAugmentation_surjective S π hπ k) (factPrec n) (prec n)).choose_spec.1

private theorem level_factor_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (k n : ℕ) (a : Fin (k + 1)) :
    (level S π hπ k n).augmentation.toRingHom.comp (factor S π hπ k n a) = π.toRingHom := by
  change (((level S π hπ k n).augmentation.comp (tensorToLevel S π hπ k n)).comp
    (PiTensorProduct.singleAlgHom a)).toRingHom = π.toRingHom
  rw [tensorToLevel_over, tensorAugmentation_single]

private theorem level_hom_ext (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ)
    {B : DividedPowerRing.{u}} [Algebra A B]
    (hB : DividedPowerRing.IsCompatible A B (algebraMap A B))
    (g h : (level S π hπ k n).B →ₐ[A] B)
    (hg : (level S π hπ k n).B.dividedPowers.IsDPMorphism B.dividedPowers g.toRingHom)
    (hh : (level S π hπ k n).B.dividedPowers.IsDPMorphism B.dividedPowers h.toRingHom)
    (he : ∀ a, g.toRingHom.comp (factor S π hπ k n a) =
      h.toRingHom.comp (factor S π hπ k n a)) : g = h := by
  apply AlgHom.toRingHom_injective
  apply truncated_hom_ext (RingHom.ker (tensorAugmentation S π k).toRingHom)
    (factPrec n) (prec n) (algebraMap A B) hB _ _ hg hh g.comp_algebraMap
  exact congrArg AlgHom.toRingHom (PiTensorProduct.algHom_ext
    (f := g.comp (tensorToLevel S π hπ k n)) (g := h.comp (tensorToLevel S π hπ k n))
    fun a ↦ AlgHom.toRingHom_injective (he a))

private theorem extend_level (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ)
    {T : CrisBase A} (X : Cris T) (j : S.R →ₐ[A] T.R)
    (hb : (((n + 1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (n + 1) = ⊥)
    (f : Fin (k + 1) → P →ₐ[A] X.B) (hf : ∀ a, X.augmentation.comp (f a) = j.comp π) :
    ∃ g : (level S π hπ k n).B →ₐ[A] X.B,
      (level S π hπ k n).B.dividedPowers.IsDPMorphism X.B.dividedPowers g.toRingHom ∧
      X.augmentation.comp g = j.comp (level S π hπ k n).augmentation ∧
      ∀ a, g.toRingHom.comp (factor S π hπ k n a) = (f a).toRingHom := by
  obtain ⟨v, hv, _⟩ := tensor_hom_existsUnique f
  have hv' : X.augmentation.comp v = j.comp (tensorAugmentation S π k) := by
    apply PiTensorProduct.algHom_ext
    intro a
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hv a, tensorAugmentation_single, hf a]
  let J := RingHom.ker (tensorAugmentation S π k).toRingHom
  let Q := truncatedCompatibleEnvelope A (algebraMap A (Power k)) J (factPrec n) (prec n)
  let Y := level S π hπ k n
  let target : CompatibleTarget A (algebraMap A (Power k)) J :=
    { object := X.B
      map := v.toRingHom
      carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
        rw [← X.ker_eq]
        exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hv' x).trans
          (congrArg j (RingHom.mem_ker.mp hx) |>.trans j.map_zero))
      compat := v.comp_algebraMap ▸ X.compatible }
  obtain ⟨g, ⟨hg, hpd⟩, _⟩ := truncatedCompatibleEnvelope_existsUnique A _ J
    (factPrec n) (prec n) target hb
  let w : Y.B →ₐ[A] X.B :=
    { __ := g
      commutes' := fun a ↦ (DFunLike.congr_fun hg (algebraMap A (Power k) a)).trans
        (v.commutes a) }
  have hw (a : Fin (k + 1)) : w.toRingHom.comp (factor S π hπ k n a) = (f a).toRingHom := by
    change g.comp (Q.map.comp (PiTensorProduct.singleAlgHom a).toRingHom) = (f a).toRingHom
    rw [← RingHom.comp_assoc, hg]
    exact congrArg AlgHom.toRingHom (hv a)
  refine ⟨w, hpd, ?_, hw⟩
  let R := DividedPowerRing.of T.R ⊥ (dividedPowersBot _)
  let a : Y.B →ₐ[A] R := X.augmentation.comp w
  let b : Y.B →ₐ[A] R := j.comp Y.augmentation
  apply level_hom_ext S π hπ k n (B := R) compatible_bot a b
  · exact (pd_to_bot X.augmentation.toRingHom X.ker_eq.ge).comp _ hpd
  · exact (pd_to_bot (B := Y.B) _ (fun x hx ↦ by
      exact (congrArg j (RingHom.mem_ker.mp (Y.ker_eq.ge hx))).trans j.map_zero))
  · intro i
    change X.augmentation.toRingHom.comp (w.toRingHom.comp (factor S π hπ k n i)) =
      j.toRingHom.comp (Y.augmentation.toRingHom.comp (factor S π hπ k n i))
    rw [hw, level_factor_over]
    exact congrArg AlgHom.toRingHom (hf i)

private theorem level_bound_of_le (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    let B := (level S π hπ k m).B
    (((n + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (n + 1) = ⊥ := by
  let B := (level S π hπ k m).B
  have hB : (((m + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (m + 1) = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A _ _ (factPrec m) (prec m)
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_succ h)
  apply eq_bot_iff.mpr
  calc
    (((n + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (n + 1) =
        (d : B) • (((m + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (n + 1) := by
      rw [hd, Nat.cast_mul, mul_comm, mul_smul]
    _ ≤ (d : B) • (((m + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (m + 1) :=
      smul_mono_right _ (smul_mono_right _ (B.dividedPowers.pdFiltration_antitone (Nat.succ_le_succ h)))
    _ = ⊥ := by rw [hB, Submodule.smul_bot']

private theorem exists_level_transition (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    {i j : Idx} (f : i ⟶ j) :
    ∃ g : level S π hπ i.1.len i.2.unop ⟶ level S π hπ j.1.len j.2.unop,
      ∀ a, g.hom.toRingHom.comp (factor S π hπ i.1.len i.2.unop a) =
        factor S π hπ j.1.len j.2.unop (f.1.toOrderHom a) := by
  let X := level S π hπ j.1.len j.2.unop
  let v (a : Fin (i.1.len + 1)) : P →ₐ[A] X.B :=
    (tensorToLevel S π hπ j.1.len j.2.unop).comp
      (PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (j.1.len + 1) ↦ P)
        (f.1.toOrderHom a))
  obtain ⟨g, hg, ho, hv⟩ := extend_level S π hπ i.1.len i.2.unop X (AlgHom.id _ _)
    (level_bound_of_le S π hπ _ (leOfHom f.2.unop)) v (fun a ↦ by
      change X.augmentation.comp ((tensorToLevel S π hπ _ _).comp
        (PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (j.1.len + 1) ↦ P)
          (f.1.toOrderHom a))) = π
      rw [← AlgHom.comp_assoc, tensorToLevel_over, tensorAugmentation_single])
  exact ⟨⟨g, hg, ho.trans (AlgHom.id_comp _)⟩, hv⟩

end

/-- Paper: ADI Definition A.5.2.1, p. 123. The finite envelope diagram has
the specified levels. An order map sends factor i to factor θ(i), and
decreasing the precision uses the canonical quotient, fixing every factor. -/
theorem exists_nerve (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) :
    ∃ (N : Idx ⥤ Cris S) (e : ∀ i : Idx, N.obj i ≅ level S π hπ i.1.len i.2.unop),
      ∀ {i j : Idx} (f : i ⟶ j) (a : Fin (i.1.len+1)),
        ((e i).inv ≫ N.map f ≫ (e j).hom).hom.toRingHom.comp (factor S π hπ _ _ a) =
          factor S π hπ _ _ (f.1.toOrderHom a) := by
  let N : Idx ⥤ Cris S :=
    { obj i := level S π hπ i.1.len i.2.unop
      map f := (exists_level_transition S π hπ f).choose
      map_id i := by
        let g := (exists_level_transition S π hπ (𝟙 i)).choose
        apply Cris.Hom.ext
        apply level_hom_ext S π hπ _ _ (level S π hπ i.1.len i.2.unop).compatible
          g.hom (AlgHom.id _ _) g.pd (DividedPowers.DPMorphism.id _).isDPMorphism
        intro a
        exact (exists_level_transition S π hπ (𝟙 i)).choose_spec a
      map_comp := fun {i j k} f g ↦ by
        let F := (exists_level_transition S π hπ f).choose
        let G := (exists_level_transition S π hπ g).choose
        let H := (exists_level_transition S π hπ (f ≫ g)).choose
        apply Cris.Hom.ext
        apply level_hom_ext S π hπ _ _ (level S π hπ k.1.len k.2.unop).compatible
          H.hom (G.hom.comp F.hom) H.pd (G.pd.comp _ F.pd)
        intro a
        have hf := (exists_level_transition S π hπ f).choose_spec a
        have hg := (exists_level_transition S π hπ g).choose_spec (f.1.toOrderHom a)
        have hh := (exists_level_transition S π hπ (f ≫ g)).choose_spec a
        exact hh.trans ((RingHom.comp_assoc _ _ _).trans
          ((congrArg (G.hom.toRingHom.comp) hf).trans hg)).symm }
  refine ⟨N, fun _ ↦ Iso.refl _, ?_⟩
  intro i j f a
  have he : (Iso.refl (N.obj j)).hom = 𝟙 (N.obj j) := rfl
  have hi : (Iso.refl (N.obj i)).inv = 𝟙 (N.obj i) := rfl
  rw [hi, he, Category.comp_id, Category.id_comp]
  exact (exists_level_transition S π hπ f).choose_spec a

/-- Paper: GB Proposition 5.2.1, p. 28. The cosimplicial system of
positive-precision affine crystalline objects associated to a smooth presentation. -/
@[expose] def nerve (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) :
    Idx ⥤ (AffineCris S)ᵒᵖ :=
  (exists_nerve S π hπ).choose ⋙ whole

/-- Paper: ADI equation (A.5.4), p. 123. Identify the value of the nerve
with the indicated quotient of the compatible tensor envelope. -/
@[expose] def nerveIsoLevel (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (i : Idx) :
    ((nerve S π hπ).obj i).unop.thickening ≅ level S π hπ i.1.len i.2.unop :=
  (exists_nerve S π hπ).choose_spec.choose i

/-- Paper: ADI Definition A.5.2.1, p. 123. The distinguished tensor factors
in the chosen functorial model of the finite envelopes. -/
@[expose] def nerveFactor (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (a : Fin (i.1.len+1)) :
    P →+* ((nerve S π hπ).obj i).unop.thickening.B :=
  ((nerveIsoLevel S π hπ i).inv.hom.toRingHom).comp (factor S π hπ _ _ a)

section

private theorem cris_iso_hom_inv {X Y : Cris S} (e : X ≅ Y) :
    e.inv.hom.toRingHom.comp e.hom.hom.toRingHom = RingHom.id X.B :=
  congrArg (fun f : X ⟶ X ↦ f.hom.toRingHom) e.hom_inv_id

end

/-- Paper: ADI Definition A.5.2.1, p. 123. Cofaces, codegeneracies,
and changes of precision act on the specified copies of P. -/
theorem nerveFactor_map (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    {i j : Idx} (f : i ⟶ j) (a : Fin (i.1.len+1)) :
    ((nerve S π hπ).map f).unop.ring.toRingHom.comp (nerveFactor S π hπ i a) =
      nerveFactor S π hπ j (f.1.toOrderHom a) := by
  let N := (exists_nerve S π hπ).choose
  let e := (exists_nerve S π hπ).choose_spec.choose
  have h := (exists_nerve S π hπ).choose_spec.choose_spec f a
  let x := (N.map f).hom.toRingHom.comp
    ((e i).inv.hom.toRingHom.comp (factor S π hπ i.1.len i.2.unop a))
  let y := factor S π hπ j.1.len j.2.unop (f.1.toOrderHom a)
  have h' : (e j).hom.hom.toRingHom.comp x = y := by
    exact (RingHom.comp_assoc _ _ _).symm.trans
      ((RingHom.comp_assoc _ _ _).symm.trans h)
  change x = (e j).inv.hom.toRingHom.comp y
  calc
    x = ((e j).inv.hom.toRingHom.comp (e j).hom.hom.toRingHom).comp x := by
      rw [cris_iso_hom_inv, RingHom.id_comp]
    _ = (e j).inv.hom.toRingHom.comp y :=
      (RingHom.comp_assoc _ _ _).trans (congrArg ((e j).inv.hom.toRingHom.comp) h')

/-- Paper: GB Remark 2.2.2, p. 7. On a whole-open object the smooth lift
and its unique factorial factorization give an arrow from the stated finite
presentation ring, at precision max(m,n). -/
@[expose] def wholeLift (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (X : Cris S) (m n : ℕ+) (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    let N := max m n
    whole.obj (Cris.ofPresentation S π hπ ⟨(N : ℕ).factorial, Nat.factorial_pos _⟩ N) ⟶
      whole.obj X :=
  let lift := X.exists_lift π hπ
  whole.map ((X.lift_from_factorial_envelope π hπ m n hb lift.choose lift.choose_spec).exists.choose)

section

private theorem extend_nerve_at (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (X : AffineCris S)
    (hb : (((i.2.unop + 1).factorial : ℕ) : X.thickening.B) •
      X.thickening.B.dividedPowers.pdFiltration (i.2.unop + 1) = ⊥)
    (f : Fin (i.1.len + 1) → P →ₐ[A] X.thickening.B)
    (hf : ∀ a, X.thickening.augmentation.comp (f a) = X.inclusion.comp π) :
    ∃ g : (nerve S π hπ).obj i ⟶ op X,
      ∀ a, g.unop.ring.toRingHom.comp (nerveFactor S π hπ i a) = (f a).toRingHom := by
  obtain ⟨g, hg, hcomm, hfactor⟩ :=
    extend_level S π hπ i.1.len i.2.unop X.thickening X.inclusion hb f hf
  let e := (exists_nerve S π hπ).choose_spec.choose i
  let h : X ⟶ ((nerve S π hπ).obj i).unop :=
    { ring := g.comp e.hom.hom
      closed := X.inclusion
      pd := hg.comp _ e.hom.pd
      comm := (AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun a ↦ a.comp e.hom.hom) hcomm).trans
          ((AlgHom.comp_assoc _ _ _).trans (congrArg (X.inclusion.comp) e.hom.over)))
      over := AlgHom.comp_id _ }
  refine ⟨h.op, fun a ↦ ?_⟩
  change (g.toRingHom.comp e.hom.hom.toRingHom).comp
    (e.inv.hom.toRingHom.comp (factor S π hπ _ _ a)) = (f a).toRingHom
  let b := factor S π hπ i.1.len i.2.unop a
  have hc : e.hom.hom.toRingHom.comp (e.inv.hom.toRingHom.comp b) = b :=
    (RingHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun c ↦ c.comp b) (cris_iso_hom_inv S e.symm)).trans (RingHom.id_comp b))
  exact (RingHom.comp_assoc _ _ _).trans
    ((congrArg g.toRingHom.comp hc).trans (hfactor a))

private theorem smooth_lift_to_thickening {T : CrisBase A} (X : Cris T)
    (a : P →ₐ[A] T.R) (m n : ℕ+)
    (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    ∃ f : P →ₐ[A] X.B, X.augmentation.comp f = a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective X.surjective
  have hnil : Ideal.IsLocallyNilpotent (RingHom.ker X.augmentation.toRingHom) := by
    rw [X.ker_eq]
    exact fun x hx ↦ ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot
      X.B.dividedPowers m.pos n.pos hb x hx⟩
  obtain ⟨f, hf⟩ := main_theorem07K4 A P X.B _ hnil (e.symm.toAlgHom.comp a)
  exact ⟨f, AlgHom.ext fun x ↦ (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective
    (f x)).symm.trans ((congrArg e (AlgHom.congr_fun hf x)).trans (e.apply_symm_apply _))⟩

end

/-- Paper: GB Proposition 5.2.1 (weakly final pro-object), p. 29. On every
variable open the given map to the closed part lifts through a finite thickening
of the presentation. On the whole open this is the lifting and factorial
factorization of GB Remark 2.2.2. -/
theorem exists_nerve_lift (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (X : AffineCris S) : ∃ (n : ℕ) (f : (nerve S π hπ).obj (⦋0⦌, op n) ⟶ op X),
      X.thickening.augmentation.toRingHom.comp
        (f.unop.ring.toRingHom.comp (nerveFactor S π hπ (⦋0⦌, op n) 0)) =
          (X.inclusion.comp π).toRingHom := by
  obtain ⟨m, n, hb⟩ := X.thickening.bounded
  obtain ⟨f, hf⟩ := smooth_lift_to_thickening X.thickening (X.inclusion.comp π) m n hb
  let N := max (m : ℕ) (n : ℕ)
  let k := N - 1
  have hN : 0 < N := lt_of_lt_of_le m.pos (le_max_left _ _)
  have hk : k + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN)
  have hbound : (((k + 1).factorial : ℕ) : X.thickening.B) •
      X.thickening.B.dividedPowers.pdFiltration (k + 1) = ⊥ := by
    rw [hk]
    exact factorial_smul_pdFiltration_eq_bot X.thickening.B.dividedPowers m.pos n.pos hb
  obtain ⟨g, hg⟩ := extend_nerve_at S π hπ (⦋0⦌, op k) X hbound (fun _ ↦ f) (fun _ ↦ hf)
  refine ⟨k, g, ?_⟩
  rw [hg 0]
  exact congrArg AlgHom.toRingHom hf

section

private theorem nerve_hom_ext (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    {i : Idx} {X : (AffineCris S)ᵒᵖ} (f g : (nerve S π hπ).obj i ⟶ X)
    (h : ∀ a, f.unop.ring.toRingHom.comp (nerveFactor S π hπ i a) =
      g.unop.ring.toRingHom.comp (nerveFactor S π hπ i a)) : f = g := by
  apply Quiver.Hom.unop_inj
  apply hom_eq_of_ring_eq
  let e := (exists_nerve S π hπ).choose_spec.choose i
  have he : f.unop.ring.comp e.inv.hom = g.unop.ring.comp e.inv.hom := by
    apply level_hom_ext S π hπ _ _ X.unop.thickening.compatible
    · exact f.unop.pd.comp _ e.inv.pd
    · exact g.unop.pd.comp _ e.inv.pd
    · intro a
      exact (RingHom.comp_assoc _ _ _).trans ((h a).trans (RingHom.comp_assoc _ _ _).symm)
  apply AlgHom.toRingHom_injective
  have hc := congrArg (fun p ↦ (AlgHom.toRingHom p).comp e.hom.hom.toRingHom) he
  change (f.unop.ring.toRingHom.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom =
    (g.unop.ring.toRingHom.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom at hc
  have cancel (r : ((exists_nerve S π hπ).choose.obj i).B →+* X.unop.thickening.B) :
      (r.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom = r :=
    (RingHom.comp_assoc _ _ _).trans
      ((congrArg r.comp (cris_iso_hom_inv S e)).trans (RingHom.comp_id r))
  exact (cancel f.unop.ring.toRingHom).symm.trans (hc.trans (cancel g.unop.ring.toRingHom))

private theorem nerve_bound (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (i : Idx) :
    let B := ((nerve S π hπ).obj i).unop.thickening.B
    (((i.2.unop + 1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (i.2.unop + 1) = ⊥ := by
  let e := (exists_nerve S π hπ).choose_spec.choose i
  let B := ((exists_nerve S π hπ).choose.obj i).B
  let L := (level S π hπ i.1.len i.2.unop).B
  let f := e.inv.hom.toRingHom
  let g := e.hom.hom.toRingHom
  have hI : L.ideal.map f = B.ideal := by
    refine le_antisymm e.inv.pd.ideal_comp ?_
    have hh := Ideal.map_mono (f := f) e.hom.pd.ideal_comp
    rwa [Ideal.map_map, cris_iso_hom_inv S e, Ideal.map_id] at hh
  have hP := e.inv.pd.map_pdFiltration_eq hI (i.2.unop + 1)
  have h := congrArg (Ideal.map f) (level_bound_of_le S π hπ i.1.len
    (m := i.2.unop) (n := i.2.unop) le_rfl)
  rw [Ideal.map_pointwise_smul, map_natCast, Ideal.map_bot, hP] at h
  exact h

private def nerveFactorAlg (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (a : Fin (i.1.len + 1)) : P →ₐ[A] ((nerve S π hπ).obj i).unop.thickening.B :=
  let e := (exists_nerve S π hπ).choose_spec.choose i
  e.inv.hom.comp ((tensorToLevel S π hπ i.1.len i.2.unop).comp
    (PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (i.1.len + 1) ↦ P) a))

private theorem nerveFactorAlg_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (a : Fin (i.1.len + 1)) :
    ((nerve S π hπ).obj i).unop.thickening.augmentation.comp (nerveFactorAlg S π hπ i a) = π := by
  let N := (exists_nerve S π hπ).choose
  let e := (exists_nerve S π hπ).choose_spec.choose i
  let b : P →ₐ[A] Power i.1.len :=
    PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (i.1.len + 1) ↦ P) a
  let p := tensorToLevel S π hπ i.1.len i.2.unop
  change (N.obj i).augmentation.comp (e.inv.hom.comp (p.comp b)) = π
  exact (AlgHom.comp_assoc _ _ _).symm.trans
    ((congrArg (fun g : (level S π hπ i.1.len i.2.unop).B →ₐ[A] S.R ↦ g.comp (p.comp b))
        e.inv.over).trans
      ((AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun g : Power i.1.len →ₐ[A] S.R ↦ g.comp b)
          (tensorToLevel_over S π hπ i.1.len i.2.unop)).trans
          (tensorAugmentation_single S π i.1.len a))))

end

/-- Paper: ADI Definition A.5.2.1, p. 123. A map of smooth presentations
over an affine open restriction induces the unique map of the finite diagrams
sending every generator through that map. This also covers a change of
presentation over the identity. Uniqueness fixes composites and identities. -/
theorem nerve_change (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    {T : CrisBase A} [Algebra.FiniteType A T.R] (j : S.R →ₐ[A] T.R)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom)))
    {P' : Type u} [CommRing P'] [Algebra A P'] [Algebra.Smooth A P']
    (π' : P' →ₐ[A] T.R) (hπ' : Function.Surjective π') (v : P →ₐ[A] P')
    (hv : π'.comp v = j.comp π) :
    ∃! t : nerve S π hπ ⟶ nerve T π' hπ' ⋙ (overOpen j hj).op,
      ∀ i a, (t.app i).unop.ring.toRingHom.comp (nerveFactor S π hπ i a) =
        (nerveFactor T π' hπ' i a).comp v.toRingHom := by
  let F := nerve S π hπ
  let G := nerve T π' hπ'
  let J := overOpen j hj
  have hx (i : Idx) :
      ∃ g : F.obj i ⟶ (G ⋙ J.op).obj i,
        ∀ a, g.unop.ring.toRingHom.comp (nerveFactor S π hπ i a) =
          (nerveFactor T π' hπ' i a).comp v.toRingHom := by
    let X := J.obj (G.obj i).unop
    exact extend_nerve_at S π hπ i X (nerve_bound T π' hπ' i)
      (fun a ↦ (nerveFactorAlg T π' hπ' i a).comp v)
      (fun a ↦ (AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun g ↦ g.comp v) (nerveFactorAlg_over T π' hπ' i a)).trans hv))
  let t : F ⟶ G ⋙ J.op :=
    { app := fun i ↦ (hx i).choose
      naturality := by
        intro i k f
        apply nerve_hom_ext S π hπ
        intro a
        let r := (F.map f).unop.ring.toRingHom
        let s := (G.map f).unop.ring.toRingHom
        let α : (F.obj i).unop.thickening.B →+* (G.obj i).unop.thickening.B :=
          (hx i).choose.unop.ring.toRingHom
        let β : (F.obj k).unop.thickening.B →+* (G.obj k).unop.thickening.B :=
          (hx k).choose.unop.ring.toRingHom
        let b := nerveFactor S π hπ i a
        let c := nerveFactor T π' hπ' i a
        change (β.comp r).comp b = (s.comp α).comp b
        have hl := (RingHom.comp_assoc b r β).trans
          ((congrArg β.comp (nerveFactor_map S π hπ f a)).trans
            ((hx k).choose_spec (f.1.toOrderHom a)))
        have hr := (RingHom.comp_assoc b α s).trans
          ((congrArg s.comp ((hx i).choose_spec a)).trans
            ((RingHom.comp_assoc v.toRingHom c s).symm.trans
              (congrArg (fun p : P' →+* (G.obj k).unop.thickening.B ↦ p.comp v.toRingHom)
                (nerveFactor_map T π' hπ' f a))))
        exact hl.trans hr.symm }
  refine ⟨t, fun i ↦ (hx i).choose_spec, fun t' ht' ↦ ?_⟩
  ext1
  funext i
  exact nerve_hom_ext S π hπ _ _ fun a ↦ (ht' i a).trans ((hx i).choose_spec a).symm

end Nerve

end AffineCris
end Masullo
