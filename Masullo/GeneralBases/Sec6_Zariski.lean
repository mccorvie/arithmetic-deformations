module

public import Masullo.GeneralBases.Sec6a
public import Masullo.GeneralBases.Sec5a
import Masullo.GeneralBases.Sec5a_Imports

/-! # Acyclicity on the global crystalline basis

As in the affine proof of §5, kernel sections lift over two coprime opens
by correcting the difference on their intersection. On the global site a
principal restriction can also shrink the base chart. The resulting mono
cover of the principal open must be treated before applying the ideal argument.
-/

public section
noncomputable section
namespace Masullo.GlobalCris
open CategoryTheory CategoryTheory.Limits Crystalline AlgebraicGeometry Opposite
open scoped TensorProduct AlgebraicGeometry
universe u
variable {H : Situation.{u}} {A : Type u} [CommRing A]
attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

section
private def localizationObject (X : Object H) (a : X.D.B) := (X.principal a).choose

private def localizationArrow (X : Object H) (a : X.D.B) : localizationObject X a ⟶ X :=
  (X.principal a).choose_spec.choose

private theorem localization_restriction (X : Object H) (a : X.D.B) :
    IsRestriction (localizationArrow X a) := (X.principal a).choose_spec.choose_spec.1

private theorem localization_ambient_range (X : Object H) (a : X.D.B) :
    Set.range (PrimeSpectrum.comap (localizationArrow X a).ring) = PrimeSpectrum.basicOpen a :=
  (X.principal a).choose_spec.choose_spec.2.1

private theorem locAway (X : Object H) (a : X.D.B) :
    letI := (localizationArrow X a).ring.toAlgebra
    IsLocalization.Away a (localizationObject X a).D.B :=
  (X.principal a).choose_spec.choose_spec.2.2.1

private theorem factor_localization {W X : Object H} (g : W ⟶ X) (a : X.D.B)
    (h : IsUnit (g.ring a)) : ∃ k, k ≫ localizationArrow X a = g :=
  (X.principal a).choose_spec.choose_spec.2.2.2 W g h

private theorem loc_unit (X : Object H) (a : X.D.B) : IsUnit ((localizationArrow X a).ring a) := by
  let := (localizationArrow X a).ring.toAlgebra
  have := locAway X a
  exact IsLocalization.Away.algebraMap_isUnit (S := (localizationObject X a).D.B) a

private theorem mono_of_restriction {Y X : Object H} (f : Y ⟶ X) (hf : IsRestriction f) : Mono f := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ring)) := hf.1
  constructor
  intro Z a b e
  apply Hom.ext
  refine congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom a.ring = CommRingCat.ofHom b.ring from ?_)
  apply Spec.map_injective
  apply (cancel_mono (Spec.map (CommRingCat.ofHom f.ring))).mp
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k : Z ⟶ X ↦ Spec.map (CommRingCat.ofHom k.ring)) e

private instance localization_mono (X : Object H) (a : X.D.B) : Mono (localizationArrow X a) :=
  mono_of_restriction _ (localization_restriction _ _)

private theorem cover_of_points {X : Object H} (s : Sieve X)
    (h : ∀ p : PrimeSpectrum X.D.B, ∃ (Y : Object H) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring)) : s ∈ zariski H X := by
  apply (GrothendieckTopology.mem_sInf _ s).2
  exact fun _ hJ ↦ hJ _ _ h

private theorem smaller_base_cover {X Y : Object H} (a : X.D.B) (f : Y ⟶ X) (hf : IsRestriction f)
    (hr : Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen a)
    (k : Y ⟶ localizationObject X a) (hk : k ≫ localizationArrow X a = f) :
    Sieve.generate (Presieve.singleton k) ∈ zariski H (localizationObject X a) := by
  let l := localizationArrow X a
  have hi : IsOpenImmersion (Spec.map (CommRingCat.ofHom l.ring)) := (localization_restriction X a).1
  have hk' : k.ring.comp l.ring = f.ring := congrArg Hom.ring hk
  have hu : Spec.map (CommRingCat.ofHom k.ring) ≫ Spec.map (CommRingCat.ofHom l.ring) =
      Spec.map (CommRingCat.ofHom f.ring) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hk']
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom k.ring) ≫ Spec.map (CommRingCat.ofHom l.ring)) :=
    hu.symm ▸ hf.1
  apply cover_of_points
  intro p
  refine ⟨Y, k, ⟨_, 𝟙 _, k, Presieve.singleton_self _, Category.id_comp _⟩, ⟨IsOpenImmersion.of_comp _ (Spec.map (CommRingCat.ofHom l.ring)), ?_⟩, ?_⟩
  · rw [← (localization_restriction X a).2, Ideal.map_map, hk', hf.2]
  · rw [← localization_ambient_range] at hr
    have hm : PrimeSpectrum.comap l.ring p ∈ Set.range (PrimeSpectrum.comap f.ring) := hr.ge (Set.mem_range_self p)
    obtain ⟨q, hq⟩ := hm
    refine ⟨q, (Spec.map (CommRingCat.ofHom l.ring)).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun m : Spec (CommRingCat.of Y.D.B) ⟶ Spec (CommRingCat.of X.D.B) ↦ m q) hu).trans hq

/-- A covering sieve closed under gluing across two coprime principal opens, including
the empty covering, contains the identity. The elements whose basic opens belong to the
sieve form an ideal. A covering supplies an element outside every maximal ideal. -/
private theorem covering_sieve_induction {X : Object H} (s : Sieve X) (hs : s ∈ zariski H X)
    (single : ∀ (Y Z : Object H) (g : Y ⟶ X) (k : Z ⟶ Y), Mono k →
      Sieve.generate (Presieve.singleton k) ∈ zariski H Y → s (k ≫ g) → s g)
    (empty : ∀ (Y : Object H) (g : Y ⟶ X), IsEmpty (PrimeSpectrum Y.D.B) → s g)
    (pair : ∀ (Y : Object H) (g : Y ⟶ X) (a b : Y.D.B), IsCoprime a b →
      s (localizationArrow Y a ≫ g) → s (localizationArrow Y b ≫ g) → s g) : s (𝟙 X) := by
  let good (a : X.D.B) := ∀ (Y : Object H) (g : Y ⟶ X), IsUnit (g.ring a) → s g
  let K : Ideal X.D.B := {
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
      · exact ha _ _ (loc_unit Y (g.ring a))
      · exact hb _ _ (loc_unit Y (g.ring b))
    smul_mem' := by
      intro c a ha Y g h
      have hca : IsUnit (g.ring c * g.ring a) := by simpa only [smul_eq_mul, map_mul] using h
      exact ha Y g (IsUnit.mul_iff.mp hca).2 }
  have htop : K = ⊤ := by
    by_contra h

    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K h
    let p : PrimeSpectrum X.D.B := ⟨m, hm.isPrime⟩
    obtain ⟨Y, f, a, hsf, hf, hp, hr, hu⟩ := Object.covering_principal s hs p
    rw [hr] at hp
    apply hp
    apply hKm
    intro V g hg
    obtain ⟨l, hl⟩ := factor_localization g a hg
    obtain ⟨k, hk⟩ := factor_localization f a hu
    have : Mono (k ≫ localizationArrow X a) := hk.symm ▸ mono_of_restriction f hf
    have hsa := single _ _ _ k (mono_of_mono k (localizationArrow X a)) (smaller_base_cover a f hf hr k hk) (hk.symm ▸ hsf)
    exact hl ▸ s.downward_closed hsa l
  have hone : (1 : X.D.B) ∈ K := htop ▸ Submodule.mem_top
  exact hone X (𝟙 X) isUnit_one

private theorem unit_of_factor {W X : Object H} {a : X.D.B}
    (k : W ⟶ localizationObject X a) : IsUnit ((k ≫ localizationArrow X a).ring a) :=
  (loc_unit X a).map k.ring

private theorem localization_overlap_factor (X : Object H) {r a : X.D.B} (h : a ∣ r) :
    ∃ k, k ≫ localizationArrow X a = localizationArrow X r :=
  factor_localization _ a (isUnit_of_dvd_unit (map_dvd (localizationArrow X r).ring h) (loc_unit X r))

/-- The intersection of the principal opens at `a` and `b` is the principal open at `a * b`. -/
private def basicSquare (X : Object H) (a b : X.D.B) : Square (Object H) :=
  let p := localization_overlap_factor X (dvd_mul_right a b)
  let q := localization_overlap_factor X (dvd_mul_left b a)
  ⟨p.choose, q.choose, localizationArrow X a, localizationArrow X b, p.choose_spec.trans q.choose_spec.symm⟩

private theorem basicSquare_fac (X : Object H) (a b : X.D.B) :
    (basicSquare X a b).f₁₂ ≫ localizationArrow X a = localizationArrow X (a * b) :=
  (localization_overlap_factor X (dvd_mul_right a b)).choose_spec

private theorem basicSquare_pullback (X : Object H) (a b : X.D.B) :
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

private theorem basicSquare_cover (X : Object H) (a b : X.D.B) (h : IsCoprime a b) :
    Sieve.ofTwoArrows (localizationArrow X a) (localizationArrow X b) ∈ zariski H X := by
  apply cover_of_points
  intro p
  have mem (c : X.D.B) (hc : c ∉ p.asIdeal) :
      p ∈ Set.range (PrimeSpectrum.comap (localizationArrow X c).ring) :=
    (localization_ambient_range X c).symm ▸ hc
  by_cases ha : a ∈ p.asIdeal
  · have hb : b ∉ p.asIdeal := by
      obtain ⟨c, d, e⟩ := h
      intro hb
      apply p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr ?_)
      exact e ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left c ha) (p.asIdeal.mul_mem_left d hb)
    exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, localization_restriction X b, mem b hb⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, localization_restriction X a, mem a ha⟩

private theorem glue_square (P : Sheaf (zariski H) (ModuleCat.{u+1} A)) (sq : Square (Object H))
    [Mono sq.f₂₄] [Mono sq.f₃₄] (hp : sq.IsPullback)
    (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ zariski H sq.X₄)
    (x : P.obj.obj (op sq.X₂)) (y : P.obj.obj (op sq.X₃))
    (hxy : P.obj.map sq.f₁₂.op x = P.obj.map sq.f₁₃.op y) :
    ∃! z : P.obj.obj (op sq.X₄), P.obj.map sq.f₂₄.op z = x ∧ P.obj.map sq.f₃₄.op z = y := by
  let T := P.obj ⋙ forget (ModuleCat.{u+1} A)
  have ht : Presieve.IsSheaf (zariski H) T := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose _ (forget _)).obj P).property
  let f (i : WalkingPair) : pairFunction sq.X₂ sq.X₃ i ⟶ sq.X₄ :=
    i.casesOn sq.f₂₄ sq.f₃₄
  let t (i : WalkingPair) : T.obj (op (pairFunction sq.X₂ sq.X₃ i)) := i.casesOn x y
  have h := (Presieve.isSheafFor_arrows_iff T f).1 ((Presieve.isSheafFor_iff_generate _).2 (ht _ hc))
  have off {W : Object H} (l : W ⟶ sq.X₂) (r : W ⟶ sq.X₃)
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

variable [HasSheafify (zariski H) (ModuleCat.{u+1} A)]

/-- Extend a section of an injective sheaf along a mono using its map of free representables. -/
private theorem injective_restrict_surjective (P : Sheaf (zariski H) (ModuleCat.{u+1} A))
    [Injective P] {U V : Object H} (i : U ⟶ V) [Mono i] : Function.Surjective (P.obj.map i.op) := by
  let q := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A)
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
  have (W : (Object H)ᵒᵖ) : Mono (j.app W) := MonoCoprod.mono_map'_of_injective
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

private theorem imageSieve_of_exact (E : ShortComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)))
    (he : E.Exact) (X : Object H) (x : E.X₂.obj.obj (op X)) (hx : E.g.hom.app (op X) x = 0) :
    Presheaf.imageSieve E.f.hom x ∈ zariski H X := by
  let V := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
  let K := ShortComplex.mk E.iCycles E.g E.iCycles_g
  have hK : K.Exact := ShortComplex.exact_of_f_is_kernel _ E.cyclesIsKernel
  have : Mono K.f := inferInstanceAs (Mono E.iCycles)
  have hh := hK.map_of_mono_of_preservesKernel V inferInstance inferInstance
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hh x hx
  have : Epi E.toCycles := he.epi_toCycles
  let J := zariski H
  let D := ModuleCat.{u+1} A
  have : ∀ X : Object H, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D) :=
    fun _ ↦ comp_preservesColimitsOfShape (forget₂ D AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
  have : J.WEqualsLocallyBijective D := by infer_instance
  have : Sheaf.IsLocallySurjective E.toCycles := (Sheaf.isLocallySurjective_iff_epi' (φ := E.toCycles)).2 inferInstance
  apply (zariski H).superset_covering _ (Presheaf.imageSieve_mem (zariski H) E.toCycles.hom y)
  rintro W g ⟨t, ht⟩
  refine ⟨t, ?_⟩
  change E.iCycles.hom.app (op X) y = x at hy
  rw [← E.toCycles_i, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ht, NatTrans.naturality_apply, hy]

variable {P Q N : Sheaf (zariski H) (ModuleCat.{u+1} A)}

/-- Every section on the intersection is a difference of sections on the two principal opens. -/
private def SurjectiveDifference (P : Sheaf (zariski H) (ModuleCat.{u+1} A)) : Prop :=
  ∀ (X : Object H) (a b : X.D.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), ∃ x y, P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

/-- The difference map for a coprime pair is surjective on kernel sections. -/
private def SurjectiveKernelDifference (f : P ⟶ Q) : Prop :=
  ∀ (X : Object H) (a b : X.D.B), IsCoprime a b →
    let d := basicSquare X a b
    ∀ z : P.obj.obj (op d.X₁), f.hom.app _ z = 0 →
      ∃ x y, f.hom.app _ x = 0 ∧ f.hom.app _ y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

private def LiftsKernelSections (i : N ⟶ P) (f : P ⟶ Q) : Prop :=
  ∀ (X : Object H) (x : P.obj.obj (op X)), f.hom.app _ x = 0 → ∃ y, i.hom.app _ y = x

private theorem injective_patch (P : Sheaf (zariski H) (ModuleCat.{u+1} A)) [Injective P] :
    SurjectiveDifference P := by
  intro X a b _ d z
  have h : Mono (d.f₁₂ ≫ localizationArrow X a) := (basicSquare_fac X a b).symm ▸ localization_mono _ _
  have : Mono d.f₁₂ := mono_of_mono d.f₁₂ (localizationArrow X a)
  obtain ⟨x, hx⟩ := injective_restrict_surjective P d.f₁₂ z
  exact ⟨x, 0, by rw [map_zero, sub_zero]; exact hx⟩

private theorem surjectiveKernelDifference_of_exact (i : N ⟶ P) (f : P ⟶ Q) (w : i ≫ f = 0)
    (h : LiftsKernelSections i f) (hN : SurjectiveDifference N) : SurjectiveKernelDifference f := by
  have zero (X : Object H) (x : N.obj.obj (op X)) : f.hom.app _ (i.hom.app _ x) = 0 :=
    congrArg (fun k : N ⟶ Q ↦ k.hom.app (op X) x) w
  intro X a b hab d z hz
  obtain ⟨v, rfl⟩ := h _ z hz
  obtain ⟨x, y, hxy⟩ := hN X a b hab v
  refine ⟨i.hom.app _ x, i.hom.app _ y, zero _ _, zero _ _, ?_⟩
  simpa only [map_sub, NatTrans.naturality_apply] using congrArg (i.hom.app (op d.X₁)) hxy

/-- Correct two local lifts by kernel sections so that they glue over their intersection. -/
private theorem pair_lift (f : P ⟶ Q) (d : Square (Object H))
    [Mono d.f₂₄] [Mono d.f₃₄] (hp : d.IsPullback)
    (hc : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ∈ zariski H d.X₄)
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

private theorem lifts_of_surjectiveKernelDifference (E : ShortComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)))
    (he : E.Exact) (h : SurjectiveKernelDifference E.f) : LiftsKernelSections E.f E.g := by
  intro X x hx
  let s := Presheaf.imageSieve E.f.hom x
  have hs : s (𝟙 X) := by
    apply covering_sieve_induction s (imageSieve_of_exact E he X x hx)
    · intro Y Z g k hk hcov
      let P := E.X₁.obj ⋙ forget (ModuleCat.{u+1} A)
      have ht : Presieve.IsSheaf (zariski H) P := (isSheaf_iff_isSheaf_of_type _ _).1
        ((sheafCompose _ (forget _)).obj E.X₁).property
      rintro ⟨v, hv⟩
      obtain ⟨y, hy, _⟩ := (Presieve.isSheafFor_singleton.mp
        ((Presieve.isSheafFor_iff_generate _).2 (ht _ hcov))) v
          (fun _ _ e ↦ by rw [(cancel_mono k).mp e])
      refine ⟨y, ?_⟩
      have hQ : Presieve.IsSheaf (zariski H) (E.X₂.obj ⋙ forget (ModuleCat.{u+1} A)) :=
        (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget _)).obj E.X₂).property
      apply Presieve.isSeparatedFor_singleton.mp
        ((Presieve.isSheafFor_iff_generate _).2 (hQ _ hcov)).isSeparatedFor
      change E.X₁.obj.map k.op y = v at hy
      change E.X₂.obj.map k.op (E.f.hom.app _ y) = E.X₂.obj.map k.op (E.X₂.obj.map g.op x)
      rw [← NatTrans.naturality_apply, hy, hv, op_comp, Functor.map_comp]
      rfl
    · intro Y g hY
      refine ⟨0, ?_⟩
      apply E.X₂.isSeparated Y (⊥ : Sieve Y) (cover_of_points _ fun p ↦ (hY.false p).elim)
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

private theorem basicSquare_ring_surjective (X : Object H) (a b : X.D.B) (hab : IsCoprime a b) :
    let d := basicSquare X a b
    ∀ r : d.X₁.D.B, ∃ (p : d.X₂.D.B) (q : d.X₃.D.B),
      d.f₁₂.ring p - d.f₁₃.ring q = r := by
  intro d
  let l := localizationArrow X (a * b)
  have h₁ := basicSquare_fac X a b
  have h₂ : d.f₁₃ ≫ d.f₃₄ = l := d.fac.symm.trans h₁
  let := (localizationArrow X a).ring.toAlgebra
  let := (localizationArrow X b).ring.toAlgebra
  let := (localizationArrow X (a * b)).ring.toAlgebra
  have := locAway X a
  have := locAway X b
  have := locAway X (a * b)
  have h := IsLocalization.Away.mayerVietoris_surjective (Bu := (localizationObject X a).D.B)
    (Bv := (localizationObject X b).D.B) (Buv := (localizationObject X (a * b)).D.B) hab
    (ρu := d.f₁₂.ring) (ρv := d.f₁₃.ring)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₁)
    (fun x ↦ congrArg (fun k : localizationObject X (a * b) ⟶ X ↦ k.ring x) h₂)
  intro r
  obtain ⟨⟨p, q⟩, he⟩ := h r
  exact ⟨p, q, he⟩

private def valAt (F : Crystal H) (T : Object H) : ModuleCat.{u} T.D.B :=
  ((coefficients H).obj F).obj (op T)

private def resAt (F : Crystal H) {T W : Object H} (p : T ⟶ W) :
    valAt F W →ₛₗ[p.ring] valAt F T :=
  ((coefficients H).obj F).restrictₛₗ p.op

private theorem resAt_comp (F : Crystal H) {T U V : Object H} (p : T ⟶ U) (q : U ⟶ V) (x) :
    resAt F p (resAt F q x) = resAt F (p ≫ q) x :=
  (((coefficients H).obj F).map_comp_apply q.op p.op x).symm

private theorem cartesian_induction (F : Crystal H) {U X : Object H} (f : U ⟶ X)
    (C : valAt F U → Prop)
    (hp : ∀ (r : U.D.B) (x : ((coefficients H).obj F).obj (op X)),
      C (r • resAt F f x))
    (ha : ∀ x y, C x → C y → C (x + y)) (z : valAt F U) : C z := by
  let M : ModuleCat X.D.B := ((coefficients H).obj F).obj (op X)
  let N : ModuleCat U.D.B := ((coefficients H).obj F).obj (op U)
  let i : M ⟶ (ModuleCat.restrictScalars f.ring).obj N := ((coefficients H).obj F).map f.op
  let adj := (ModuleCat.extendRestrictScalarsAdj f.ring).homEquiv M N
  have : IsIso (adj.symm i) := (coefficients_isCrystal F).2 f
  let := f.ring.toAlgebra
  let e : U.D.B ⊗[X.D.B] M ≃ₗ[U.D.B] N := (asIso (adj.symm i)).toLinearEquiv
  have he (m : M) : e (1 ⊗ₜ m) = i m :=
    congrArg (fun k : M ⟶ (ModuleCat.restrictScalars f.ring).obj N ↦ k m) (adj.apply_symm_apply i)
  obtain ⟨t, rfl⟩ := e.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have eq : r ⊗ₜ[X.D.B] x = r • (1 ⊗ₜ[X.D.B] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [eq, map_smul, he]
    exact hp _ _

private theorem coeff_patch (F : Crystal H) (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m)) :
    SurjectiveDifference S := by
  intro X a b hab d z
  have law {T W : Object H} (p : T ⟶ W) m :
      e T (S.obj.map p.op m) = resAt F p (e W m) := he _ _ _ _
  suffices ∃ x y, resAt F d.f₁₂ x - resAt F d.f₁₃ y = e d.X₁ z by
    obtain ⟨x,y,h⟩ := this
    refine ⟨(e _).symm x, (e _).symm y, (e _).injective ?_⟩
    erw [map_sub, law, law, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact h
  apply cartesian_induction F (d.f₁₂ ≫ d.f₂₄)
    (fun t ↦ ∃ x y, resAt F d.f₁₂ x - resAt F d.f₁₃ y = t) _ _ (e _ z)
  · intro r m
    obtain ⟨p, q, hpq⟩ := basicSquare_ring_surjective X a b hab r
    refine ⟨p • resAt F d.f₂₄ m, q • resAt F d.f₃₄ m, ?_⟩
    erw [map_smulₛₗ, map_smulₛₗ, resAt_comp, resAt_comp, ← d.fac]
    exact (sub_smul _ _ _).symm.trans (congrArg (· • resAt F (d.f₁₂ ≫ d.f₂₄) m) hpq)
  · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by rw [map_add, map_add]; abel⟩

private theorem exact_sections_of_kernel (E : ShortComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)))
    (hE : E.Exact) [Mono E.f] : LiftsKernelSections E.f E.g := by
  intro X
  let G := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
  exact (ShortComplex.moduleCat_exact_iff _).1
    (hE.map_of_mono_of_preservesKernel G inferInstance inferInstance)

/-- The first kernel has surjective difference maps by quasi-coherence. In each successive
degree the preceding injective term supplies the difference of lifts on the intersection. -/
private theorem resolution_sections_exact (S : Sheaf (zariski H) (ModuleCat.{u+1} A)) (hS : SurjectiveDifference S) (I : InjectiveResolution S)
    (n : ℕ) : LiftsKernelSections (I.cocomplex.d n (n + 1)) (I.cocomplex.d (n + 1) (n + 2)) := by
  apply lifts_of_surjectiveKernelDifference _ (I.exact_succ n)
  induction n with
  | zero =>
    let E := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d
    have : Mono E.f := inferInstanceAs (Mono (I.ι.f 0))
    exact surjectiveKernelDifference_of_exact E.f E.g E.zero (exact_sections_of_kernel E I.exact₀) hS
  | succ n ih =>
    exact surjectiveKernelDifference_of_exact _ _ (I.cocomplex.d_comp_d n (n + 1) (n + 2))
      (lifts_of_surjectiveKernelDifference _ (I.exact_succ n) ih) (injective_patch _)

private theorem resolution_sections_quasiIso (S : Sheaf (zariski H) (ModuleCat.{u+1} A)) (hS : SurjectiveDifference S)
    (I : InjectiveResolution S) (X : Object H) :
    let G := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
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
      (G.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 S (n + 1) (by simp))))).2
    apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp [CochainComplex.next])).2
    exact (ShortComplex.moduleCat_exact_iff _).2 (resolution_sections_exact S hS I n X)

/-- Paper: GB (6.3.3), p. 39. On every affine basis object the sections
of the global injective resolution of a crystal already resolve its sections.
Only the additive restriction law of the realization is needed. -/
theorem crystal_resolution_sections (F : Crystal H) (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (I : InjectiveResolution S) (X : Object H) :
    let G := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) :=
  resolution_sections_quasiIso S (coeff_patch F S e he) I X

/-- Affine acyclicity for a sheaf whose sections on each principal open
are scalar multiples of restrictions. The action of the thickening ring
only needs to be given on an additive model of the sheaf. -/
theorem principal_resolution_sections (P : (Object H)ᵒᵖ ⥤ AddCommGrpCat.{u})
    [∀ T : Object H, Module T.D.B (P.obj (op T))]
    (hsm : ∀ {W T : Object H} (f : W ⟶ T) (r : T.D.B) x,
      P.map f.op (r • x) = f.ring r • P.map f.op x)
    (hl : ∀ {W T : Object H} (f : W ⟶ T) (b : T.D.B), IsRestriction f →
      W.chart.V.1 = T.chart.V.1 → (letI := f.ring.toAlgebra; IsLocalization.Away b W.D.B) →
      ∀ y, ∃ r : W.D.B, ∃ x, y = r • P.map f.op x)
    (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, P.obj (op T) ≃+ S.obj.obj (op T))
    (he : ∀ {W T : Object H} (f : W ⟶ T) x, S.obj.map f.op (e T x) = e W (P.map f.op x))
    (I : InjectiveResolution S) (X : Object H) :
    let G := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj (op X)
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  apply resolution_sections_quasiIso
  intro T a b hab d z
  let f := localizationArrow T (a * b)
  obtain ⟨y, rfl⟩ := (e d.X₁).surjective z
  obtain ⟨r, x, rfl⟩ := hl f (a * b) (localization_restriction _ _)
    (Object.principal_base f (a * b) (fun _ g ↦ factor_localization g (a * b))) (locAway _ _) y
  obtain ⟨p, q, hpq⟩ := basicSquare_ring_surjective T a b hab r
  refine ⟨e d.X₂ (p • P.map d.f₂₄.op x), e d.X₃ (q • P.map d.f₃₄.op x), ?_⟩
  erw [he, he, ← map_sub, hsm, hsm]
  have fac₁ : d.f₁₂ ≫ d.f₂₄ = f := basicSquare_fac T a b
  have fac₂ : d.f₁₃ ≫ d.f₃₄ = f := d.fac.symm.trans fac₁
  have comp {U : Object H} (l : d.X₁ ⟶ U) (g : U ⟶ T) (h : l ≫ g = f) :
      P.map l.op (P.map g.op x) = P.map f.op x := by
    erw [← h, op_comp, Functor.map_comp]
    rfl
  erw [comp _ _ fac₁, comp _ _ fac₂, ← sub_smul, hpq]
  rfl

/-- Restriction of coefficients along a quotient is surjective by the crystal condition. -/
theorem coefficients_surjective (F : Crystal H) {X Y : Object H} (f : X ⟶ Y)
    (hf : Function.Surjective f.ring) :
    Function.Surjective (((coefficients H).obj F).map f.op) := by
  intro y
  apply cartesian_induction F f (fun z ↦ ∃ x, resAt F f x = z) _ _ y
  · intro r x
    obtain ⟨a, rfl⟩ := hf r
    exact ⟨a • (show valAt F Y from x), map_smulₛₗ (resAt F f) a (show valAt F Y from x)⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩

/-- A crystal restricts surjectively along any quotient of thickenings. -/
theorem crystal_sections_surjective (F : Crystal H) (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    {X Y : Object H} (f : X ⟶ Y) (hf : Function.Surjective f.ring) :
    Function.Surjective (S.obj.map f.op) := by
  intro y
  suffices ∃ x, resAt F f x = e X y by
    obtain ⟨x, hx⟩ := this
    refine ⟨(e Y).symm x, (e X).injective ?_⟩
    erw [he, AddEquiv.apply_symm_apply]
    exact hx
  exact coefficients_surjective F f hf (e X y)

end
end Masullo.GlobalCris
