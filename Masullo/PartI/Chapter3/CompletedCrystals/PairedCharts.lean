module

public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
import Masullo.PartI.Chapter3.CompletedCrystals.PairedCharts_Imports

/-! Paired charts over a general scheme morphism and their two covering operations. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Descent
local notation "SmSch" => smoothSchemes.FullSubcategory
variable {X Y : SmSch}

section Sec8jHelpers

/-- Restrictions of a commuting square of schemes to compatible opens commute. -/
private theorem sec8j_resLE_square {A B C D : Scheme} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C)
    (d : C ⟶ D) (h : a ≫ b = c ≫ d) (UA : A.Opens) (UB : B.Opens) (UC : C.Opens) (UD : D.Opens)
    (ha : UA ≤ a ⁻¹ᵁ UB) (hb : UB ≤ b ⁻¹ᵁ UD) (hc : UA ≤ c ⁻¹ᵁ UC) (hd : UC ≤ d ⁻¹ᵁ UD) :
    a.resLE UB UA ha ≫ b.resLE UD UB hb = c.resLE UC UA hc ≫ d.resLE UD UC hd := by
  rw [Scheme.Hom.resLE_comp_resLE, Scheme.Hom.resLE_comp_resLE]
  simp only [h]

/-- Spectra turn a commuting square of rings into a commuting square of schemes. -/
private theorem sec8j_spec_square {A B C D : CommRingCat} (a : B ⟶ A) (b : D ⟶ B) (c : C ⟶ A)
    (d : D ⟶ C) (h : b ≫ a = d ≫ c) : Spec.map a ≫ Spec.map b = Spec.map c ≫ Spec.map d := by
  rw [← Spec.map_comp, ← Spec.map_comp, h]

end Sec8jHelpers

section Sec8jSubst
open Masullo.ADII.Affine
namespace Stage
variable {t u w : Stage}

/-- Composition of substitutions. -/
private def sec8j_comp (f : Substitution t u) (g : Substitution u w) : Substitution t w :=
  ⟨f.base ≫ g.base, fun x hx => g.labels _ (f.labels x hx), f.θ ≫ g.θ,
    g.parameterLE.trans f.parameterLE, g.factorialLE.trans f.factorialLE⟩

/-- The identity substitution. -/
private def sec8j_id (t : Stage) : Substitution t t :=
  ⟨𝟙 _, fun _ hx => hx, 𝟙 _, le_rfl, le_rfl⟩

private theorem sec8j_map_comp (f : Substitution t u) (g : Substitution u w) :
    (sec8j_comp f g).map = f.map ≫ g.map := by
  refine (exists_map (sec8j_comp f g)).unique (fun z => Substitution.map_projection _ z) ?_
  intro z
  change g.map (f.map (t.projection z)) = _
  rw [Substitution.map_projection, Substitution.map_projection]
  congr 1
  have h1 := ConcreteCategory.congr_hom ((stageMap g.base u.V w.V g.labels).naturality f.θ)
    (((stageMap f.base t.V u.V f.labels).app t.a) z)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [h1]
  change _ = (finiteCech (stage w.A w.V)).map (f.θ ≫ g.θ)
    ((stageMap (f.base ≫ g.base) t.V w.V _).app t.a z)
  rw [← stageMap_comp f.base g.base t.V u.V w.V f.labels g.labels,
    CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  rfl

private theorem sec8j_map_id (t : Stage) : (sec8j_id t).map = 𝟙 _ := by
  refine (exists_map (sec8j_id t)).unique (fun z => Substitution.map_projection _ z) ?_
  intro z
  have h := stageMap_id (A := t.A) t.V
  change t.projection z = t.projection
    ((finiteCech (stage t.A t.V)).map (𝟙 t.a) (((stageMap (𝟙 t.A) t.V t.V _).app t.a) z))
  rw [h, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

end Stage
end Sec8jSubst

section Sec8jTransport
open Masullo.ADII.Affine
variable (f : X ⟶ Y) [IsOpenImmersion f.hom]

private theorem sec8j_generating_map {A B : CommRingCat.{0}} (e : A ≃+* B) (s : Finset A)
    (hs : s ∈ generatingSets A) : s.map e.toEquiv.toEmbedding ∈ generatingSets B := by
  let e' : A ≃ₐ[ℤ] B := e.toIntAlgEquiv
  change Algebra.adjoin ℤ ((s.map e.toEquiv.toEmbedding : Finset B) : Set B) = ⊤
  have h1 : ((s.map e.toEquiv.toEmbedding : Finset B) : Set B) = e'.toAlgHom '' (s : Set A) := by
    rw [Finset.coe_map]; rfl
  rw [h1, ← AlgHom.map_adjoin]
  change Subalgebra.map e'.toAlgHom (Algebra.adjoin ℤ (s : Set A)) = ⊤
  rw [hs, Algebra.map_top, AlgHom.range_eq_top]
  exact e'.surjective

/-- The image of an affine open. -/
private def sec8j_imU (U : X.obj.affineOpens) : Y.obj.affineOpens :=
  ⟨f.hom ''ᵁ U.val, U.property.image_of_isOpenImmersion f.hom⟩

/-- Sections on `U` as sections on its image. -/
private def sec8j_ψ (U : X.obj.Opens) : Γ(X.obj, U) ≃+* Γ(Y.obj, f.hom ''ᵁ U) :=
  (f.hom.appIso U).symm.commRingCatIsoToRingEquiv

private theorem sec8j_ψ_nat {U V : X.obj.Opens} (inc : U ≤ V) (w : Γ(X.obj, V)) :
    Y.obj.presheaf.map (homOfLE (f.hom.image_mono inc)).op (sec8j_ψ f V w) =
      sec8j_ψ f U (X.obj.presheaf.map (homOfLE inc).op w) := by
  have := ConcreteCategory.congr_hom (f.hom.appIso_inv_naturality (homOfLE inc).op) w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Subsingleton.elim (f.hom.opensFunctor.op.map (homOfLE inc).op)
      (homOfLE (f.hom.image_mono inc)).op] at this
  exact this.symm

/-- Transported generating set. -/
private def sec8j_imV (i : Index X) : generatingSets Γ(Y.obj, f.hom ''ᵁ i.U.val) :=
  ⟨i.V.val.map (sec8j_ψ f i.U.val).toEquiv.toEmbedding,
    sec8j_generating_map _ _ i.V.property⟩

private theorem sec8j_mem_imV (i : Index X) (w : Γ(X.obj, i.U.val)) :
    sec8j_ψ f i.U.val w ∈ (sec8j_imV f i).val ↔ w ∈ i.V.val := by
  exact Finset.mem_map' (sec8j_ψ f i.U.val).toEquiv.toEmbedding

/-- Transported index. -/
private def sec8j_tI (i : Index X) : Index Y := ⟨sec8j_imU f i.U, sec8j_imV f i, i.a, i.m, i.n⟩

/-- Transported index morphism. -/
private def sec8j_tmap {i j : Index X} (φ : i ⟶ j) : sec8j_tI f i ⟶ sec8j_tI f j :=
  ⟨f.hom.image_mono φ.inc, by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change Y.obj.presheaf.map (homOfLE (f.hom.image_mono φ.inc)).op (sec8j_ψ f j.U.val w) ∈ _
    rw [sec8j_ψ_nat f φ.inc]
    exact (sec8j_mem_imV f i _).mpr (φ.labels w hw), φ.θ, φ.parameterLE, φ.factorialLE⟩

/-- Substitution from the transported stage back to the original one. -/
private def sec8j_down (i : Index X) : (sec8j_tI f i).stage.Substitution i.stage :=
  ⟨ObjectProperty.homMk (f.hom.appIso i.U.val).hom, by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    change (f.hom.appIso i.U.val).hom ((f.hom.appIso i.U.val).inv w) ∈ _
    rw [Iso.inv_hom_id_apply]
    exact hw, 𝟙 _, le_rfl, le_rfl⟩

/-- Substitution from the original stage to the transported one. -/
private def sec8j_up (i : Index X) : i.stage.Substitution (sec8j_tI f i).stage :=
  ⟨ObjectProperty.homMk (f.hom.appIso i.U.val).inv, fun x hx => (sec8j_mem_imV f i x).mpr hx,
    𝟙 _, le_rfl, le_rfl⟩

private theorem sec8j_down_up (i : Index X) :
    (sec8j_down f i).map ≫ (sec8j_up f i).map = 𝟙 _ := by
  rw [← Stage.sec8j_map_comp, ← Stage.sec8j_map_id]
  congr 1
  apply Stage.Substitution.ext
  · apply ObjectProperty.hom_ext
    exact (f.hom.appIso i.U.val).hom_inv_id
  · exact Category.comp_id _

private theorem sec8j_up_down (i : Index X) :
    (sec8j_up f i).map ≫ (sec8j_down f i).map = 𝟙 _ := by
  rw [← Stage.sec8j_map_comp, ← Stage.sec8j_map_id]
  congr 1
  apply Stage.Substitution.ext
  · apply ObjectProperty.hom_ext
    exact (f.hom.appIso i.U.val).inv_hom_id
  · exact Category.comp_id _

private theorem sec8j_down_nat {i j : Index X} (φ : i ⟶ j) :
    (sec8j_down f j).map ≫ (Index.subst φ).map =
      (Index.subst (sec8j_tmap f φ)).map ≫ (sec8j_down f i).map := by
  rw [← Stage.sec8j_map_comp, ← Stage.sec8j_map_comp]
  congr 1
  apply Stage.Substitution.ext
  · apply ObjectProperty.hom_ext
    have := f.hom.appIso_hom_naturality (homOfLE φ.inc).op
    rw [Subsingleton.elim ((f.hom.opensFunctor.map (homOfLE φ.inc).op.unop).op)
      (homOfLE (f.hom.image_mono φ.inc)).op] at this
    exact this.symm
  · change 𝟙 _ ≫ φ.θ = φ.θ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end Sec8jTransport

section Sec8jSpec

private theorem sec8j_spec_square_alg {R : Type} [CommRing R] {A B C D : CommAlgCat.{0} R}
    (a : B ⟶ A) (b : D ⟶ B) (c : C ⟶ A) (d : D ⟶ C) (h : b ≫ a = d ≫ c) :
    Spec.map (CommRingCat.ofHom a.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom b.hom.toRingHom) =
      Spec.map (CommRingCat.ofHom c.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom d.hom.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact ConcreteCategory.congr_hom h x

private theorem sec8j_spec_inv {R : Type} [CommRing R] {A B : CommAlgCat.{0} R}
    (a : A ⟶ B) (b : B ⟶ A) (h : b ≫ a = 𝟙 B) :
    Spec.map (CommRingCat.ofHom a.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom b.hom.toRingHom) =
      𝟙 _ := by
  rw [← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of B)
  ext x
  exact ConcreteCategory.congr_hom h x

end Sec8jSpec

section Sec8jTransport2
variable (f : X ⟶ Y) [IsOpenImmersion f.hom]

/-- The thickening of an index identifies with that of its transport. -/
private def sec8j_thIso (i : Index X) : (thickening X).obj i ≅ (thickening Y).obj (sec8j_tI f i) where
  hom := Spec.map (CommRingCat.ofHom (sec8j_down f i).map.hom.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (sec8j_up f i).map.hom.toRingHom)
  hom_inv_id := sec8j_spec_inv _ _ (sec8j_up_down f i)
  inv_hom_id := sec8j_spec_inv _ _ (sec8j_down_up f i)

private theorem sec8j_thIso_nat {i j : Index X} (φ : i ⟶ j) :
    (thickening X).map φ ≫ (sec8j_thIso f j).hom =
      (sec8j_thIso f i).hom ≫ (thickening Y).map (sec8j_tmap f φ) :=
  sec8j_spec_square_alg _ _ _ _ (sec8j_down_nat f φ)

private theorem sec8j_thIso_inv_nat {i j : Index X} (φ : i ⟶ j) :
    (thickening Y).map (sec8j_tmap f φ) ≫ (sec8j_thIso f j).inv =
      (sec8j_thIso f i).inv ≫ (thickening X).map φ := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← sec8j_thIso_nat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Sec8jTransport2
section Sec8jResIso

/-- Restrictions of mutually inverse maps compose to the identity. -/
private theorem sec8j_resLE_inv {A B : Scheme} (a : A ⟶ B) (b : B ⟶ A) (h : a ≫ b = 𝟙 A)
    (UA : A.Opens) (UB : B.Opens) (ha : UA ≤ a ⁻¹ᵁ UB) (hb : UB ≤ b ⁻¹ᵁ UA) :
    a.resLE UB UA ha ≫ b.resLE UA UB hb = 𝟙 _ := by
  have key : ∀ (k : A ⟶ A) (_ : k = 𝟙 A) (e : UA ≤ k ⁻¹ᵁ UA), k.resLE UA UA e = 𝟙 _ := by
    rintro k rfl e
    exact (Scheme.Hom.resLE_id _).trans (Scheme.homOfLE_rfl _ _)
  rw [Scheme.Hom.resLE_comp_resLE]
  exact key _ h _

/-- An isomorphism of schemes restricts to an isomorphism of an open and its preimage. -/
private def sec8j_resIso {A B : Scheme} (e : A ≅ B) (U : A.Opens) :
    (e.inv ⁻¹ᵁ U).toScheme ≅ U.toScheme where
  hom := e.inv.resLE U (e.inv ⁻¹ᵁ U) le_rfl
  inv := e.hom.resLE (e.inv ⁻¹ᵁ U) U (fun x hx => by
    change (e.hom ≫ e.inv) x ∈ U
    rw [e.hom_inv_id]
    exact hx)
  hom_inv_id := sec8j_resLE_inv _ _ e.inv_hom_id _ _ _ _
  inv_hom_id := sec8j_resLE_inv _ _ e.hom_inv_id _ _ _ _

end Sec8jResIso

section Sec8jFunctor
variable (f : X ⟶ Y) [IsOpenImmersion f.hom]

/-- The transport functor on site objects. -/
private def sec8j_F : Object X ⥤ Object Y where
  obj Z := ⟨sec8j_tI f Z.index, (sec8j_thIso f Z.index).inv ⁻¹ᵁ Z.W⟩
  map {Z₁ Z₂} g := ⟨sec8j_tmap f g.index, fun x hx => by
    change ((thickening Y).map (sec8j_tmap f g.index) ≫ (sec8j_thIso f Z₂.index).inv) x ∈ Z₂.W
    rw [sec8j_thIso_inv_nat, Scheme.Hom.comp_apply]
    exact g.over hx⟩
  map_id Z := Object.Hom.ext rfl
  map_comp g h := Object.Hom.ext rfl

private theorem sec8j_F_faithful : (sec8j_F f).Faithful := by
  refine ⟨fun {Z₁ Z₂} g₁ g₂ h => ?_⟩
  have hθ : g₁.index.θ = g₂.index.θ := congrArg (fun k : (sec8j_F f).obj Z₁ ⟶ (sec8j_F f).obj Z₂ => k.index.θ) h
  exact Object.Hom.ext (Index.Hom.ext hθ)

private theorem sec8j_F_full : (sec8j_F f).Full := by
  refine ⟨fun {Z₁ Z₂} h => ?_⟩
  have inc : Z₁.index.U.val ≤ Z₂.index.U.val := by
    rw [← f.hom.preimage_image_eq Z₁.index.U.val, ← f.hom.preimage_image_eq Z₂.index.U.val]
    exact fun x hx => h.index.inc hx
  let φ : Z₁.index ⟶ Z₂.index := ⟨inc, by
    intro v hv
    refine (sec8j_mem_imV f Z₁.index _).mp ?_
    rw [← sec8j_ψ_nat f inc]
    exact h.index.labels _ ((sec8j_mem_imV f Z₂.index v).mpr hv),
    h.index.θ, h.index.parameterLE, h.index.factorialLE⟩
  have hφ : sec8j_tmap f φ = h.index := Index.Hom.ext rfl
  refine ⟨⟨φ, fun x hx => ?_⟩, Object.Hom.ext hφ⟩
  let y := (sec8j_thIso f Z₁.index).hom x
  have hy : (sec8j_thIso f Z₁.index).inv y = x := by
    change ((sec8j_thIso f Z₁.index).hom ≫ (sec8j_thIso f Z₁.index).inv) x = x
    rw [Iso.hom_inv_id]
    rfl
  have h1 : y ∈ (sec8j_thIso f Z₁.index).inv ⁻¹ᵁ Z₁.W := by
    change (sec8j_thIso f Z₁.index).inv y ∈ Z₁.W
    rw [hy]
    exact hx
  have h2 := h.over h1
  change ((thickening Y).map h.index ≫ (sec8j_thIso f Z₂.index).inv) y ∈ Z₂.W at h2
  have h3 : ((sec8j_thIso f Z₁.index).inv ≫ (thickening X).map φ) y ∈ Z₂.W := by
    rw [← sec8j_thIso_inv_nat, hφ]
    exact h2
  rw [Scheme.Hom.comp_apply, hy] at h3
  exact h3

/-- The middle schemes agree under transport. -/
private def sec8j_middleIso : sec8j_F f ⋙ middle Y ≅ middle X :=
  NatIso.ofComponents (fun Z => sec8j_resIso (sec8j_thIso f Z.index) Z.W) (by
    intro Z₁ Z₂ g
    exact sec8j_resLE_square _ _ _ _ (sec8j_thIso_inv_nat f g.index) _ _ _ _ _ _ _ _)

end Sec8jFunctor

section Sec8jEssSurj
variable (f : X ⟶ Y) [IsOpenImmersion f.hom]

private theorem sec8j_ess (T : Object Y) (hT : T.index.U.val ≤ f.hom.opensRange) :
    ∃ Z : Object X, Nonempty ((sec8j_F f).obj Z ≅ T) := by
  have : IsIso (f.hom.app T.index.U.val) := f.hom.isIso_app _ hT
  let ζ : Γ(Y.obj, T.index.U.val) ≃+* Γ(X.obj, f.hom ⁻¹ᵁ T.index.U.val) :=
    (asIso (f.hom.app T.index.U.val)).commRingCatIsoToRingEquiv
  let U' : X.obj.affineOpens :=
    ⟨f.hom ⁻¹ᵁ T.index.U.val, T.index.U.property.preimage_of_isOpenImmersion f.hom hT⟩
  have hEq : f.hom ''ᵁ U'.val = T.index.U.val := by
    rw [f.hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr hT
  let i0 : Index X := ⟨U', ⟨T.index.V.val.map ζ.toEquiv.toEmbedding,
    sec8j_generating_map ζ _ T.index.V.property⟩, T.index.a, T.index.m, T.index.n⟩
  have hres : ∀ w : Γ(Y.obj, T.index.U.val),
      sec8j_ψ f U'.val (ζ w) = Y.obj.presheaf.map (homOfLE hEq.le).op w := by
    intro w
    have := ConcreteCategory.congr_hom (f.hom.app_appIso_inv T.index.U.val) w
    rw [ConcreteCategory.comp_apply] at this
    exact this
  let κh : sec8j_tI f i0 ⟶ T.index := ⟨hEq.le, by
      intro v hv
      have h := (sec8j_mem_imV f i0 (ζ v)).mpr (Finset.mem_map_of_mem ζ.toEquiv.toEmbedding hv)
      rw [hres] at h
      exact h, 𝟙 _, le_rfl, le_rfl⟩
  let κi : T.index ⟶ sec8j_tI f i0 := ⟨hEq.ge, by
      intro v hv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
      change Y.obj.presheaf.map (homOfLE hEq.ge).op (sec8j_ψ f U'.val (ζ w)) ∈ T.index.V.val
      rw [hres, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        Subsingleton.elim ((homOfLE hEq.le).op ≫ (homOfLE hEq.ge).op) (𝟙 _),
        CategoryTheory.Functor.map_id]
      exact hw, 𝟙 _, le_rfl, le_rfl⟩
  have hκ₁ : κh ≫ κi = 𝟙 _ := Index.Hom.ext (Category.comp_id _)
  have hκ₂ : κi ≫ κh = 𝟙 _ := Index.Hom.ext (Category.comp_id _)
  let m := (thickening Y).map κh
  let σ := (sec8j_thIso f i0).hom
  let Z : Object X := ⟨i0, (σ ≫ m) ⁻¹ᵁ T.W⟩
  refine ⟨Z, ⟨⟨⟨κh, ?_⟩, ⟨κi, ?_⟩, Object.Hom.ext hκ₁, Object.Hom.ext hκ₂⟩⟩⟩
  · intro x hx
    change ((sec8j_thIso f i0).inv ≫ σ ≫ m) x ∈ T.W at hx
    rw [Iso.inv_hom_id_assoc] at hx
    exact hx
  · intro x hx
    change ((thickening Y).map κi ≫ (sec8j_thIso f i0).inv ≫ σ ≫ m) x ∈ T.W
    rw [Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, hκ₂, CategoryTheory.Functor.map_id]
    exact hx

end Sec8jEssSurj

section Sec8jSite
variable (f : X ⟶ Y) [IsOpenImmersion f.hom]

private theorem sec8j_cover_preserve (Z : Object X) (S : Sieve Z) (hS : S ∈ zariski X Z) :
    S.functorPushforward (sec8j_F f) ∈ zariski Y ((sec8j_F f).obj Z) := by
  rw [covering_iff] at hS ⊢
  intro y hy
  obtain ⟨V, hV, hxV, hS'⟩ := hS ((sec8j_thIso f Z.index).inv y) hy
  refine ⟨(sec8j_thIso f Z.index).inv ⁻¹ᵁ V, fun z hz => hV hz, hxV, ?_⟩
  exact ⟨_, inclusion Z.index hV, 𝟙 _, hS', Object.Hom.ext (Index.Hom.ext (Category.comp_id _).symm)⟩

private theorem sec8j_cover_reflect (Z : Object X) (S : Sieve Z)
    (hS : S.functorPushforward (sec8j_F f) ∈ zariski Y ((sec8j_F f).obj Z)) : S ∈ zariski X Z := by
  have := sec8j_F_full f
  have := sec8j_F_faithful f
  rw [covering_iff] at hS ⊢
  intro x hx
  let σ := (sec8j_thIso f Z.index).hom
  let ρ := (sec8j_thIso f Z.index).inv
  have hρσ : ∀ z, ρ (σ z) = z := fun z => by
    change (σ ≫ ρ) z = z
    rw [Iso.hom_inv_id]
    rfl
  have hσρ : ∀ z, σ (ρ z) = z := fun z => by
    change (ρ ≫ σ) z = z
    rw [Iso.inv_hom_id]
    rfl
  obtain ⟨V, hV, hyV, hS'⟩ := hS (σ x) (by
    change ρ (σ x) ∈ Z.W
    rw [hρσ]
    exact hx)
  have hV' : σ ⁻¹ᵁ V ≤ Z.W := fun z hz => by
    have := hV hz
    change ρ (σ z) ∈ Z.W at this
    rwa [hρσ] at this
  refine ⟨σ ⁻¹ᵁ V, hV', hyV, ?_⟩
  obtain ⟨Z', g, k, hg, hk⟩ := hS'
  have hle : ρ ⁻¹ᵁ (σ ⁻¹ᵁ V) ≤ V := fun z hz => by
    change σ (ρ z) ∈ V at hz
    rwa [hσρ] at hz
  let j : (sec8j_F f).obj ⟨Z.index, σ ⁻¹ᵁ V⟩ ⟶ ⟨sec8j_tI f Z.index, V⟩ := inclusion _ hle
  have key : inclusion Z.index hV' = (sec8j_F f).preimage (j ≫ k) ≫ g := by
    apply (sec8j_F f).map_injective
    rw [CategoryTheory.Functor.map_comp, Functor.map_preimage]
    refine Eq.trans ?_ ((congrArg (j ≫ ·) hk).trans (Category.assoc _ _ _).symm)
    exact Object.Hom.ext (Index.Hom.ext (Category.comp_id _).symm)
  rw [key]
  exact S.downward_closed hg _

end Sec8jSite

/-- Paper: Complete §I.3.4.3. For an open immersion, the source site identifies
with the full subsite whose base affines are contained in the image. This
identification preserves both the open thickenings and the topology. -/
theorem open_immersion_subsite (f : X ⟶ Y) [IsOpenImmersion f.hom] :
    let P : ObjectProperty (Object Y) := fun t => t.index.U.val ≤ f.hom.opensRange
    ∃ e : Object X ≌ P.FullSubcategory,
      Nonempty (e.functor ⋙ P.ι ⋙ middle Y ≅ middle X) ∧
        (e.functor ⋙ P.ι).inducedTopology (zariski Y) = zariski X := by
  intro P
  have := sec8j_F_full f
  have := sec8j_F_faithful f
  have hP : ∀ Z, P ((sec8j_F f).obj Z) := fun Z => f.hom.image_le_opensRange Z.index.U.val
  have : (P.lift (sec8j_F f) hP).EssSurj := ⟨fun T => by
    obtain ⟨Z, ⟨e⟩⟩ := sec8j_ess f T.obj T.property
    exact ⟨Z, ⟨P.isoMk e⟩⟩⟩
  have : (P.lift (sec8j_F f) hP).IsEquivalence := { }
  refine ⟨(P.lift (sec8j_F f) hP).asEquivalence, ⟨sec8j_middleIso f⟩, ?_⟩
  change (sec8j_F f).inducedTopology (zariski Y) = zariski X
  have hdown : ∀ {c : Object X} {d : Object Y} (_ : d ⟶ (sec8j_F f).obj c),
      Σ c', (sec8j_F f).obj c' ≅ d := fun {c d} g =>
    have hd : d.index.U.val ≤ f.hom.opensRange :=
      g.index.inc.trans (f.hom.image_le_opensRange c.index.U.val)
    ⟨(sec8j_ess f d hd).choose, (sec8j_ess f d hd).choose_spec.some⟩
  have : (sec8j_F f).IsContinuous (zariski X) (zariski Y) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreservingOfDownwardsClosed (zariski Y) (sec8j_F f) hdown)
      ⟨fun {Z S} hS => sec8j_cover_preserve f Z S hS⟩
  apply Functor.restrictedTopology_eq_inducedTopology_of_isContinuous
  apply le_antisymm
  · rw [Functor.restrictedTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro Z R hR
    apply sec8j_cover_reflect f Z
    rw [← Sieve.generate_map_eq_functorPushforward]
    exact hR
  · intro Z S hS
    exact Functor.mem_restrictedTopology_of_functorPushforward_mem (sec8j_cover_preserve f Z S hS)

/-- Paper: Complete Equation (I.3.4.3.1), p. 97. A pair of affine charts lies over the
given map of smooth schemes. Simplex and precision agree; the two lists need
only contain the images of the target labels in the source. -/
structure Pair (f : X ⟶ Y) where
  source : Index X
  target : Index Y
  over : source.U.val ≤ f.hom ⁻¹ᵁ target.U.val
  labels : ∀ x ∈ target.V.val, (f.hom.appLE target.U.val source.U.val over) x ∈ source.V.val
  simplex : target.a = source.a
  parameter : target.m = source.m
  factorial : target.n = source.n

variable {f : X ⟶ Y}

/-- Paper: Complete Equation (I.3.4.3.1), p. 97. The prescribed map on a pair is the
finite quotient substitution for the pullback of functions along f. -/
@[expose] def Pair.subst (p : Pair f) : p.target.stage.Substitution p.source.stage :=
  ⟨ObjectProperty.homMk (f.hom.appLE _ _ p.over), p.labels, eqToHom p.simplex,
    p.parameter.ge, p.factorial.ge⟩

/-- Paper: Complete §I.3.4.3. Arrows of pairs are commuting squares of the actual
finite substitutions, with a site index morphism on each side. -/
@[ext] structure Pair.Hom (p q : Pair f) where
  source : p.source ⟶ q.source
  target : p.target ⟶ q.target
  square : (Index.subst target).map ≫ p.subst.map = q.subst.map ≫ (Index.subst source).map

instance instCategoryPairSec8 : Category (Pair f) where
  Hom := Pair.Hom
  id p := ⟨𝟙 _, 𝟙 _, by simp [Index.map_id]⟩
  comp a b := ⟨a.source ≫ b.source, a.target ≫ b.target, by
    rw [Index.map_comp, Index.map_comp, Category.assoc, a.square, ← Category.assoc, b.square,
      Category.assoc]⟩

/-- Paper: Complete §I.3.4.3. The projection to the chart in the source scheme. -/
@[expose] def pairSource (f : X ⟶ Y) : Pair f ⥤ Index X where
  obj := Pair.source
  map := Pair.Hom.source

/-- Paper: Complete §I.3.4.3. The projection to the chart in the target scheme. -/
@[expose] def pairTarget (f : X ⟶ Y) : Pair f ⥤ Index Y where
  obj := Pair.target
  map := Pair.Hom.target

/-- Paper: Complete Equation (I.3.4.3.1), p. 97. Pullback of coefficients is a natural
transformation on the entire category of pairs. -/
@[expose] def pairMap (f : X ⟶ Y) :
    (pairTarget f).op ⋙ finiteDiagram Y ⟶ (pairSource f).op ⋙ finiteDiagram X where
  app p := p.unop.subst.map
  naturality _ _ g := g.unop.square

/-- Paper: Complete §I.3.4.3. A pair of arbitrary opens must lie over the
specified affine scheme map of the pair. -/
structure OpenPair (f : X ⟶ Y) where
  pair : Pair f
  W' : ((thickening X).obj pair.source).Opens
  W : ((thickening Y).obj pair.target).Opens
  over : W' ≤ Spec.map (CommRingCat.ofHom pair.subst.map.hom.toRingHom) ⁻¹ᵁ W

/-- Paper: Complete §I.3.4.3. An arrow of open pairs is a commuting pair of
substitutions whose two ambient arrows map the specified opens into one another. -/
@[ext] structure OpenPair.Hom (p q : OpenPair f) where
  indices : p.pair ⟶ q.pair
  sourceLE : p.W' ≤ (thickening X).map indices.source ⁻¹ᵁ q.W'
  targetLE : p.W ≤ (thickening Y).map indices.target ⁻¹ᵁ q.W

instance instCategoryOpenPairSec8 : Category (OpenPair f) where
  Hom := OpenPair.Hom
  id p := ⟨𝟙 _, by change _ ≤ (thickening X).map (𝟙 _) ⁻¹ᵁ _; simp,
    by change _ ≤ (thickening Y).map (𝟙 _) ⁻¹ᵁ _; simp⟩
  comp a b := ⟨a.indices ≫ b.indices, by
    change _ ≤ (thickening X).map (a.indices.source ≫ b.indices.source) ⁻¹ᵁ _
    rw [CategoryTheory.Functor.map_comp]
    exact fun _ hx => b.sourceLE (a.sourceLE hx), by
    change _ ≤ (thickening Y).map (a.indices.target ≫ b.indices.target) ⁻¹ᵁ _
    rw [CategoryTheory.Functor.map_comp]
    exact fun _ hx => b.targetLE (a.targetLE hx)⟩

/-- Paper: Complete §I.3.4.3. Projection of open pairs to the actual source site. -/
@[expose] def openSource (f : X ⟶ Y) : OpenPair f ⥤ Object X where
  obj p := ⟨p.pair.source, p.W'⟩
  map g := ⟨g.indices.source, g.sourceLE⟩

/-- Paper: Complete §I.3.4.3. Projection of open pairs to the actual target site. -/
@[expose] def openTarget (f : X ⟶ Y) : OpenPair f ⥤ Object Y where
  obj p := ⟨p.pair.target, p.W⟩
  map g := ⟨g.indices.target, g.targetLE⟩

/-- Paper: Complete §I.3.4.3. The middle map of a pair is the restriction to its opens. -/
def OpenPair.middle (p : OpenPair f) : p.W'.toScheme ⟶ p.W.toScheme :=
  (Spec.map (CommRingCat.ofHom p.pair.subst.map.hom.toRingHom)).resLE _ _ p.over

/-- Paper: Complete §I.3.4.3. The square of scheme maps on opens commutes for every
arrow of pairs. -/
theorem OpenPair.square {p q : OpenPair f} (g : p ⟶ q) :
    ((thickening X).map g.indices.source).resLE q.W' p.W' g.sourceLE ≫ q.middle =
      p.middle ≫ ((thickening Y).map g.indices.target).resLE q.W p.W g.targetLE := by
  refine sec8j_resLE_square _ _ _ _ (sec8j_spec_square _ _ _ _ ?_) _ _ _ _ _ _ _ _
  ext x
  exact congrArg (fun φ => φ.hom x) g.indices.square.symm

/-- Paper: Complete §I.3.4.3. Restrict the source open of a pair. -/
def OpenPair.restrictSource (p : OpenPair f) (V : ((thickening X).obj p.pair.source).Opens)
    (hv : V ≤ p.W') : OpenPair f := ⟨p.pair, V, p.W, hv.trans p.over⟩

/-- Paper: Complete §I.3.4.3. Restrict the target open and intersect its inverse
image with the previous source open. -/
@[expose] def OpenPair.restrictTarget (p : OpenPair f) (V : ((thickening Y).obj p.pair.target).Opens)
    (_ : V ≤ p.W) : OpenPair f :=
  ⟨p.pair, p.W' ⊓ Spec.map (CommRingCat.ofHom p.pair.subst.map.hom.toRingHom) ⁻¹ᵁ V, V, inf_le_right⟩

/-- Paper: Complete §I.3.4.3. Pulling a target cover back in a pair covers the source open. -/
theorem OpenPair.pull_cover (p : OpenPair f) {ι : Type} (V : ι → ((thickening Y).obj p.pair.target).Opens)
    (leW : ∀ i, V i ≤ p.W) (cover : ⨆ i, V i = p.W) :
    ⨆ i, (p.restrictTarget (V i) (leW i)).W' = p.W' := by
  change ⨆ i, (p.W' ⊓ _ ⁻¹ᵁ V i) = p.W'
  rw [← inf_iSup_eq]
  refine (congrArg (p.W' ⊓ ·) (Scheme.Hom.preimage_iSup _ V).symm).trans ?_
  rw [cover]
  exact inf_eq_left.mpr p.over

section Sec8jLine

/-- The affine line over the integers is smooth. -/
private theorem sec8j_line_smooth : smoothSchemes (Spec (CommRingCat.of (Polynomial ℤ))) := by
  unfold smoothSchemes
  rw [show specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) from specZIsTerminal.hom_ext _ _]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

/-- The ring equivalence `Γ(Spec R, ⊤) ≃+* R`. -/
private noncomputable def sec8j_gammaEquiv (R : CommRingCat.{0}) : Γ(Spec R, ⊤) ≃+* R :=
  (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv

private theorem sec8j_adjoin_X :
    Algebra.adjoin ℤ {(sec8j_gammaEquiv (CommRingCat.of (Polynomial ℤ))).symm Polynomial.X} = ⊤ := by
  let e := (sec8j_gammaEquiv (CommRingCat.of (Polynomial ℤ))).symm.toIntAlgEquiv
  have h1 : ({(sec8j_gammaEquiv (CommRingCat.of (Polynomial ℤ))).symm Polynomial.X} : Set _) =
      e.toAlgHom '' {Polynomial.X} := by
    rw [Set.image_singleton]; rfl
  rw [h1, ← AlgHom.map_adjoin, Polynomial.adjoin_X, Algebra.map_top, AlgHom.range_eq_top]
  exact e.surjective

private theorem sec8j_appTop_apply {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop ((sec8j_gammaEquiv R).symm r) = (sec8j_gammaEquiv S).symm (φ r) := by
  apply (sec8j_gammaEquiv S).injective
  rw [RingEquiv.apply_symm_apply]
  have := congrArg (fun g => g.hom ((sec8j_gammaEquiv R).symm r)) (Scheme.ΓSpecIso_naturality φ)
  simp only [CommRingCat.comp_apply] at this
  refine this.trans ?_
  exact congrArg φ ((sec8j_gammaEquiv R).apply_symm_apply r)

end Sec8jLine

/-- Paper: Complete Equation (I.3.4.3.1), p. 97. For y ↦ x² the new label is independent of
the label x in the presentation, while their evaluations in the residue algebra
are related by squaring. -/
theorem square_pair_witness : ∃ (X Y : SmSch) (f : X ⟶ Y) (p : OpenPair f)
    (a : p.pair.source.stage.A.obj ≃+* Polynomial ℤ) (b : p.pair.target.stage.A.obj ≃+* Polynomial ℤ)
    (x : p.pair.source.V.val) (y : p.pair.target.V.val),
    a x.val = Polynomial.X ∧ b y.val = Polynomial.X ∧ p.W' = ⊤ ∧ p.W = ⊤ ∧
    let z := p.pair.subst.base.hom.hom y.val
    z = x.val^2 ∧ z ≠ x.val ∧ p.pair.source.stage.augmentation
      (p.pair.subst.map (p.pair.target.stage.variableAt 0 y)) = z := by
  classical
  let R : CommRingCat.{0} := CommRingCat.of (Polynomial ℤ)
  let L : SmSch := ⟨Spec R, sec8j_line_smooth⟩
  let φ : R ⟶ R := CommRingCat.ofHom (Polynomial.expand ℤ 2).toRingHom
  let F : L ⟶ L := ObjectProperty.homMk (Spec.map φ)
  let e := sec8j_gammaEquiv R
  let x0 : Γ(Spec R, ⊤) := e.symm Polynomial.X
  let x2 : Γ(Spec R, ⊤) := e.symm (Polynomial.X ^ 2)
  let U : L.obj.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hgen1 : ({x0} : Finset _) ∈ Affine.generatingSets Γ(L.obj, U.val) := by
    change Algebra.adjoin ℤ (({x0} : Finset _) : Set Γ(Spec R, ⊤)) = ⊤
    rw [Finset.coe_singleton]
    exact sec8j_adjoin_X
  have hgen2 : ({x0, x2} : Finset _) ∈ Affine.generatingSets Γ(L.obj, U.val) := by
    change Algebra.adjoin ℤ (({x0, x2} : Finset _) : Set Γ(Spec R, ⊤)) = ⊤
    refine top_unique (sec8j_adjoin_X.symm.trans_le (Algebra.adjoin_mono ?_))
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw, Finset.coe_insert]
    exact Set.mem_insert _ _
  let sI : Index L := ⟨U, ⟨{x0, x2}, hgen2⟩, SimplexCategory.mk 0, 1, 1⟩
  let tI : Index L := ⟨U, ⟨{x0}, hgen1⟩, SimplexCategory.mk 0, 1, 1⟩
  have hov : sI.U.val ≤ F.hom ⁻¹ᵁ tI.U.val := fun _ _ => trivial
  have hφ : F.hom.appLE tI.U.val sI.U.val hov x0 = x2 := by
    change (Spec.map φ).appTop (e.symm Polynomial.X) = e.symm (Polynomial.X ^ 2)
    rw [sec8j_appTop_apply]
    change e.symm (Polynomial.expand ℤ 2 Polynomial.X) = _
    rw [Polynomial.expand_X]
  have labels : ∀ x ∈ tI.V.val, (F.hom.appLE tI.U.val sI.U.val hov) x ∈ sI.V.val := by
    intro x hx
    change x ∈ ({x0} : Finset _) at hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [hφ]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let P : Pair F := ⟨sI, tI, hov, labels, rfl, rfl, rfl⟩
  let p : OpenPair F := ⟨P, ⊤, ⊤, fun _ _ => trivial⟩
  refine ⟨L, L, F, p, e, e, ⟨x0, Finset.mem_insert_self _ _⟩, ⟨x0, Finset.mem_singleton_self _⟩,
    e.apply_symm_apply _, e.apply_symm_apply _, rfl, rfl, ?_⟩
  intro z
  have hz : z = x2 := hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    exact map_pow e.symm Polynomial.X 2
  · rw [hz]
    intro h
    have h' := congrArg e h
    simp only [x2, x0, RingEquiv.apply_symm_apply] at h'
    have := congrArg Polynomial.natDegree h'
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
    exact absurd this (by norm_num)
  · exact (congrArg _ (Stage.Substitution.map_variable p.pair.subst 0 _)).trans
      (Stage.augmentation_variable _ _ _)

end Masullo.ADII.Site
