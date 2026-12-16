module

public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! Finite continuous actions of a product with a discrete factor, for Complete IV.1.2.3.1. -/

noncomputable section

namespace Masullo.PartIV.Chapter1.GeometricCompletion

open CategoryTheory PreGaloisCategory ProfiniteGrp ProfiniteCompletion FintypeCatDiscrete

universe u

section Actions

variable {G : Type u} [Group G] [TopologicalSpace G]
  {C : Type*} [Category* C] (U : C ⥤ ContAction FintypeCat.{u} G) [U.IsEquivalence]

local notation "T" => U ⋙ forget₂ (ContAction FintypeCat G) FintypeCat

variable (a : G →ₜ* Aut (U ⋙ forget₂ (ContAction FintypeCat G) FintypeCat))

-- A finite quotient, with its left translation action.
private def regular {K : Type u} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (f : G →* K) (hf : Continuous f) : ContAction FintypeCat.{u} G :=
  ⟨{ V := FintypeCat.of K
     ρ :=
       { toFun := fun g ↦ End.of (FintypeCat.homMk (fun k : K ↦ f g * k))
         map_one' := by ext k; exact (congrArg (· * k) (map_one f)).trans (one_mul k)
         map_mul' := fun g h ↦ by
           ext k
           exact (congrArg (· * k) (map_mul f g h)).trans (mul_assoc _ _ _) } },
   by
     constructor
     have hc : Continuous (fun x : G × K ↦ f x.1 * x.2) :=
       (hf.comp continuous_fst).mul continuous_snd
     change @Continuous (G × K) K (@instTopologicalSpaceProd G K _ ⊥) ⊥ (fun x ↦ f x.1 * x.2)
     rw [← DiscreteTopology.eq_bot (α := K)]
     exact hc⟩

private theorem finite_detect (ha : ∀ g X x, (a g).asIso.hom.app X x =
    ((U.obj X).obj.ρ g).asHom x)
    {K : Type u} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (f : G →* K) (hf : Continuous f) (g : G) (hg : a g = 1) : f g = 1 := by
  let B := U.objPreimage (regular f hf)
  let e := U.objObjPreimageIso (regular f hf)
  let p : ((T).obj B).obj → K := e.hom.hom.hom
  let x : ((T).obj B).obj := e.inv.hom.hom (1 : K)
  have hx : p x = 1 := FintypeCat.inv_hom_id_apply
    ((forget₂ (ContAction FintypeCat G) FintypeCat).mapIso e) _
  have ht := ha g B x
  rw [hg] at ht
  have h : p (((U.obj B).obj.ρ g).asHom x) = f g * p x :=
    ConcreteCategory.congr_hom (e.hom.hom.comm g) x
  rw [← ht] at h
  change p x = _ at h
  rw [hx, mul_one] at h
  exact h.symm

-- Realize the joint permutation image as a regular action. Naturality for
-- evaluation at each point determines every permutation from the image of 1.
private theorem match_family (ha : ∀ g X x, (a g).asIso.hom.app X x =
    ((U.obj X).obj.ρ g).asHom x)
    (b : Aut (T)) {n : ℕ} (X : Fin n → C) :
    ∃ g, ∀ i, autEmbedding (T) (a g) (X i) = autEmbedding (T) b (X i) := by
  let f : G →* ∀ i, Aut ((T).obj (X i)) :=
    MonoidHom.pi fun i ↦ ((Pi.evalMonoidHom _ (X i)).comp (autEmbedding (T))).comp a.toMonoidHom
  have hf : Continuous f := continuous_pi fun i ↦ (continuous_apply (X i)).comp
    ((autEmbedding_isClosedEmbedding (T)).continuous.comp a.continuous)
  let K := f.range
  let Y := regular f.rangeRestrict (hf.subtype_mk _)
  let B := U.objPreimage Y
  let e : U.obj B ≅ Y := U.objObjPreimageIso Y
  let z := e.inv.hom.hom (1 : K)
  have hz : e.hom.hom.hom z = (1 : K) := FintypeCat.inv_hom_id_apply
    ((forget₂ (ContAction FintypeCat G) FintypeCat).mapIso e) _
  let k : K := e.hom.hom.hom (b.asIso.hom.app B z)
  obtain ⟨g, hg⟩ := k.property
  refine ⟨g, fun i ↦ ?_⟩
  ext x
  let applyAt (t : K) := (t.val i).asIso.hom x
  let m : Y ⟶ U.obj (X i) :=
    ⟨⟨FintypeCat.homMk applyAt, fun γ ↦ by
      ext t
      exact ha γ (X i) (applyAt t)⟩⟩
  let w := U.preimage (e.hom ≫ m)
  have hw (y : ((T).obj B).obj) : (T).map w y = applyAt (e.hom.hom.hom y) := by
    change (U.map (U.preimage _)).hom.hom y = _
    rw [U.map_preimage]
    rfl
  have h := FunctorToFintypeCat.naturality (T) (T) b.asIso.hom w z
  rw [hw, hw, hz] at h
  change (b.asIso.hom.app (X i)) x = (k.val i).asIso.hom x at h
  rw [← hg] at h
  exact h.symm

/-- Every finite family of fibre permutations of a natural automorphism can be matched
simultaneously by a single element of the acting group. -/
public theorem dense (ha : ∀ g X x, (a g).asIso.hom.app X x =
    ((U.obj X).obj.ρ g).asHom x) : DenseRange a := by
  apply dense_iff_inter_open.mpr
  rintro O hO ⟨b, hb⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨S, _, ho, hs⟩ := isOpen_pi_iff.mp hW (autEmbedding (T) b) hb
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨g, hg⟩ := match_family U a ha b (fun i ↦ (e.symm i).val)
  refine ⟨a g, hs ?_, g, rfl⟩
  intro X hX
  have h := hg (e ⟨X, hX⟩)
  rw [e.symm_apply_apply] at h
  rw [h]
  exact (ho X hX).2

/-- A compact profinite retract of the acting group embeds into the fibre group. -/
public theorem injective_retract (ha : ∀ g X x, (a g).asIso.hom.app X x =
    ((U.obj X).obj.ρ g).asHom x)
    {I : Type u} [Group I] [TopologicalSpace I] [IsTopologicalGroup I]
    [CompactSpace I] [T2Space I] [TotallyDisconnectedSpace I]
    (i : I →ₜ* G) (t : G →ₜ* I) (ht : ∀ x, t (i x) = x) :
    Function.Injective (fun x ↦ a (i x)) := by
  change Function.Injective (a.toMonoidHom.comp i.toMonoidHom)
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hn
  obtain ⟨N, hN⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr (Ne.symm hn))
  let f := (QuotientGroup.mk' N.toSubgroup).comp t.toMonoidHom
  have hf : Continuous f := (continuous_quot_mk).comp t.continuous
  have h := finite_detect U a ha f hf (i x) hx
  change QuotientGroup.mk (t (i x)) = (1 : I ⧸ N.toSubgroup) at h
  rw [ht, QuotientGroup.eq_one_iff] at h
  exact hN h rfl

end Actions

section Extension

variable {D : Type u} [Group D]

private theorem extend {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (f : D →* P) :
    ∃ l : completion (GrpCat.of D) →ₜ* P, ∀ x : D, l (etaFn (GrpCat.of D) x) = f x := by
  let g : GrpCat.of D ⟶ GrpCat.of P := GrpCat.ofHom f
  exact ⟨(lift (P := ProfiniteGrp.of P) g).hom, fun x ↦
    ConcreteCategory.congr_hom (lift_eta (P := ProfiniteGrp.of P) g) x⟩

-- The category of covers can live in a higher universe. Extend at each finite
-- permutation coordinate and use closedness of the naturality equations.
private theorem extend_aut {C : Type*} [Category* C] (T : C ⥤ FintypeCat.{u}) (f : D →* Aut T) :
    ∃ l : completion (GrpCat.of D) →ₜ* Aut T, ∀ x : D, l (etaFn (GrpCat.of D) x) = f x := by
  let r (X : C) := ((Pi.evalMonoidHom _ X).comp (autEmbedding T)).comp f
  choose u hu using fun X ↦ extend (r X)
  let g := MonoidHom.pi fun X ↦ (u X).toMonoidHom
  have hg : Continuous g := continuous_pi fun X ↦ (u X).continuous
  have hge (x : D) : g (etaFn (GrpCat.of D) x) = autEmbedding T (f x) :=
    funext fun X ↦ hu X x
  have hr (y) : g y ∈ Set.range (autEmbedding T) := by
    refine (denseRange (G := GrpCat.of D)).induction_on
      (p := fun z ↦ g z ∈ Set.range (autEmbedding T)) y
      ((autEmbedding_range_isClosed T).preimage hg) ?_
    intro x
    exact ⟨f x, (hge x).symm⟩
  choose v hv using hr
  have hi := autEmbedding_injective T
  have hc : Continuous v := by
    rw [continuous_induced_rng, show (autEmbedding T) ∘ v = g from funext hv]
    exact hg
  let l : completion (GrpCat.of D) →ₜ* Aut T :=
    { toFun := v
      map_one' := hi (by rw [hv, map_one, map_one])
      map_mul' := fun x y ↦ hi (by rw [hv, map_mul, map_mul, hv, hv])
      continuous_toFun := hc }
  exact ⟨l, fun x ↦ hi ((hv _).trans (hge x))⟩

-- The splitting gives a finite quotient restricting to the identity on N.
private theorem eta_detect {D : Type u} [CommGroup D] (N : Subgroup D) [Finite N]
    (s : D ⧸ N →* D) (hs : ∀ x, QuotientGroup.mk' N (s x) = x) (x : D)
    (hx : QuotientGroup.mk' N x = 1) (he : etaFn (GrpCat.of D) x = 1) : x = 1 := by
  let f := MonoidHom.id D / s.comp (QuotientGroup.mk' N)
  have h (y : D) : f y ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (y / s (QuotientGroup.mk' N y)) = 1
    rw [map_div, hs, div_self']
  let _ : TopologicalSpace N := ⊥
  have _ : DiscreteTopology N := ⟨rfl⟩
  obtain ⟨u, hu⟩ := extend (f.codRestrict N h)
  have e := hu x
  rw [he, map_one] at e
  have hv := congrArg Subtype.val e.symm
  change x / s (QuotientGroup.mk' N x) = 1 at hv
  rwa [hx, map_one, div_one] at hv

end Extension

section Product

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  {C : Type*} [Category* C] {T : C ⥤ FintypeCat.{u}}
  {I : Type u} [CommGroup I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]
  {D : Type u} [CommGroup D]

private theorem commutes (a : G →ₜ* Aut T) (h : DenseRange a) (x y : Aut T) :
    x * y = y * x := by
  refine h.induction_on (p := fun z ↦ z * y = y * z) x
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) ?_
  intro g
  refine h.induction_on (p := fun z ↦ a g * z = z * a g) y
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) ?_
  intro g'
  rw [← map_mul, ← map_mul, mul_comm]

/-- After completion the compact factor still embeds, the discrete factor is completed,
and the kernel of the scalar map is already detected in the compact factor. -/
public theorem product (a : G →ₜ* Aut T) (ha : DenseRange a)
    (p : G →* D) (ρ : Aut T →ₜ* completion (GrpCat.of D))
    (hρ : ∀ g, ρ (a g) = etaFn (GrpCat.of D) (p g))
    (N : Subgroup D) [Finite N] (s : D ⧸ N →* G)
    (i : I →ₜ* G) (hi : Function.Injective (fun x ↦ a (i x)))
    (hs : ∀ x, QuotientGroup.mk' N (p (s x)) = x)
    (hN : ∀ x, QuotientGroup.mk' N (p (i x)) = 1)
    (hG : ∀ g, ∃ x y, i x * s y = g) :
    (∀ x y : Aut T, x * y = y * x) ∧
    ∃ e : Aut T ≃ₜ* I × completion (GrpCat.of (D ⧸ N)),
      (∀ x, e (a (i x)) = (x, 1)) ∧
      ∀ b, ρ b = 1 → ∃ x, b = a (i x) ∧ p (i x) = 1 := by
  let Q := GrpCat.of (D ⧸ N)
  let q := QuotientGroup.mk' N
  obtain ⟨l, hl⟩ := extend_aut T (a.toMonoidHom.comp s)
  obtain ⟨v, hv⟩ := extend ((eta Q).hom.comp q)
  -- The scalar quotient recovers the completed discrete coordinate.
  let w : Aut T →ₜ* completion Q := v.comp ρ
  have hw (g : G) : w (a g) = etaFn Q (q (p g)) := by
    change v (ρ (a g)) = _
    rw [hρ, hv]
    rfl
  have hl' (y : D ⧸ N) : l (etaFn Q y) = a (s y) := hl y
  have hwl (y : completion Q) : w (l y) = y := by
    refine (denseRange (G := Q)).induction_on (p := fun z ↦ w (l z) = z) y
      (isClosed_eq (w.continuous.comp l.continuous) continuous_id) ?_
    intro z
    rw [hl', hw, hs]
  let m : I × completion Q →ₜ* Aut T :=
    { toFun := fun z ↦ a (i z.1) * l z.2
      map_one' := by rw [Prod.fst_one, Prod.snd_one, map_one, map_one, map_one, one_mul]
      map_mul' := fun x y ↦ by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, map_mul, mul_assoc,
          ← mul_assoc (a (i y.1)), commutes a ha (a (i y.1)) (l x.2), mul_assoc, mul_assoc]
      continuous_toFun := (a.continuous.comp (i.continuous.comp continuous_fst)).mul
        (l.continuous.comp continuous_snd) }
  have hm (x : I) (y : completion Q) : w (m (x, y)) = y := by
    change w (a (i x) * l y) = y
    rw [map_mul, hw, hwl, hN]
    exact one_mul y
  have hi' : Function.Injective m := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' := congrArg w h
    rw [hm, hm] at h'
    subst y'
    exact Prod.ext (hi (mul_right_cancel (show a (i x) * l y = a (i x') * l y from h))) rfl
  have sur : Function.Surjective m := by
    intro b
    refine ha.induction_on (p := fun z ↦ z ∈ Set.range m) b
      (isCompact_range m.continuous).isClosed ?_
    intro g
    obtain ⟨x, y, hy⟩ := hG g
    refine ⟨(x, etaFn Q y), ?_⟩
    change a (i x) * l (etaFn Q y) = _
    rw [hl', ← map_mul, hy]
  let e : I × completion Q ≃ₜ* Aut T :=
    { toMulEquiv := MulEquiv.ofBijective m ⟨hi', sur⟩
      continuous_toFun := m.continuous
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := Equiv.ofBijective m ⟨hi', sur⟩) m.continuous }
  have he (x : I) : e (x, 1) = a (i x) := by
    change a (i x) * l 1 = _
    rw [map_one, mul_one]
  refine ⟨commutes a ha, e.symm, fun x ↦ by rw [← he, e.symm_apply_apply], ?_⟩
  intro b hb
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective b
  have hy : y = 1 := (hm x y).symm.trans ((congrArg v hb).trans (map_one v))
  subst y
  rw [he] at hb ⊢
  rw [hρ] at hb
  exact ⟨x, rfl, eta_detect N (p.comp s) hs _ (hN x) hb⟩

end Product

end Masullo.PartIV.Chapter1.GeometricCompletion
