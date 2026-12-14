module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! # Acyclicity on a family of affine opens closed under principal restriction -/

public section
noncomputable section
namespace Masullo.GlobalCris.AffineTests

open AlgebraicGeometry TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}}
local notation "J" => Opens.grothendieckTopology X.carrier
local notation "upN" => ComplexShape.up ℕ

private theorem cover_induction {B : Set X.Opens} (aff : ∀ U ∈ B, IsAffineOpen U)
    (basic : ∀ U ∈ B, ∀ a : Γ(X,U), X.basicOpen a ∈ B)
    {U : X.Opens} (hu : U ∈ B) (s : Sieve U) (hs : s ∈ J U)
    (empty : s (homOfLE bot_le))
    (pair : ∀ (V : X.Opens) (_hv : V ∈ B) (i : V ⟶ U) (a b : Γ(X,V)), IsCoprime a b →
      s (homOfLE (X.basicOpen_le a) ≫ i) → s (homOfLE (X.basicOpen_le b) ≫ i) → s i) :
    s (𝟙 U) := by
  let K : Ideal Γ(X,U) := {
    carrier := {a | s (homOfLE (X.basicOpen_le a))}
    zero_mem' := by
      have e : X.basicOpen (0 : Γ(X,U)) ≤ (⊥ : X.Opens) := (X.basicOpen_zero U).le
      exact s.downward_closed empty (homOfLE e)
    add_mem' := by
      intro a b ha hb
      let i := homOfLE (X.basicOpen_le (a+b))
      let f := X.presheaf.map i.op
      have h : IsUnit (f a + f b) := by
        rw [← map_add]
        exact X.toRingedSpace.isUnit_res_basicOpen (a+b)
      apply pair _ (basic U hu _) i (f a) (f b)
      · obtain ⟨u, hu'⟩ := h
        exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu', u.inv_mul]⟩
      · exact s.downward_closed (show s (homOfLE (X.basicOpen_le a)) from ha)
          (homOfLE ((X.basicOpen_res a i.op).le.trans inf_le_right))
      · exact s.downward_closed (show s (homOfLE (X.basicOpen_le b)) from hb)
          (homOfLE ((X.basicOpen_res b i.op).le.trans inf_le_right))
    smul_mem' := by
      intro a b hb
      exact s.downward_closed (show s (homOfLE (X.basicOpen_le b)) from hb)
        (homOfLE ((X.basicOpen_mul a b).le.trans inf_le_right)) }
  have htop : Ideal.span (K : Set Γ(X,U)) = ⊤ := by
    apply (aff U hu).self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨V, i, hi, hxV⟩ := hs x hx
    obtain ⟨a, ha, hxa⟩ := (aff U hu).exists_basicOpen_le (⟨x, hxV⟩ : V) hx
    have ha' : a ∈ K := s.downward_closed hi (homOfLE ha)
    exact le_iSup (fun a : K ↦ X.basicOpen a.val) ⟨a, ha'⟩ hxa
  rw [Ideal.span_eq] at htop
  have h : (1 : Γ(X,U)) ∈ K := htop ▸ Submodule.mem_top
  exact s.downward_closed (show s (homOfLE (X.basicOpen_le (1 : Γ(X,U)))) from h)
    (homOfLE (X.basicOpen_one (U := U)).ge)

private theorem glue_square (P : Sheaf J AddCommGrpCat.{u}) (sq : Square (X.Opens))
    [Mono sq.f₂₄] [Mono sq.f₃₄] (hp : sq.IsPullback)
    (hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (x : P.obj.obj (op sq.X₂)) (y : P.obj.obj (op sq.X₃))
    (hxy : P.obj.map sq.f₁₂.op x = P.obj.map sq.f₁₃.op y) :
    ∃! z : P.obj.obj (op sq.X₄), P.obj.map sq.f₂₄.op z = x ∧ P.obj.map sq.f₃₄.op z = y := by
  let T := P.obj ⋙ forget AddCommGrpCat.{u}
  have ht : Presieve.IsSheaf J T := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose _ (forget _)).obj P).property
  let f (i : WalkingPair) : pairFunction sq.X₂ sq.X₃ i ⟶ sq.X₄ :=
    i.casesOn sq.f₂₄ sq.f₃₄
  let t (i : WalkingPair) : T.obj (op (pairFunction sq.X₂ sq.X₃ i)) := i.casesOn x y
  have h := (Presieve.isSheafFor_arrows_iff T f).1 ((Presieve.isSheafFor_iff_generate _).2 (ht _ hc))
  have off {W : X.Opens} (l : W ⟶ sq.X₂) (r : W ⟶ sq.X₃)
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
private theorem injective_restrict_surjective (P : Sheaf J AddCommGrpCat.{u})
    [Injective P] {U V : X.Opens} (i : U ⟶ V) [Mono i] : Function.Surjective (P.obj.map i.op) := by
  let q := sheafToPresheaf J AddCommGrpCat.{u}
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
  have (W : (X.Opens)ᵒᵖ) : Mono (j.app W) := MonoCoprod.mono_map'_of_injective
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

private theorem imageSieve_of_exact (E : ShortComplex (Sheaf J AddCommGrpCat.{u}))
    (he : E.Exact) (U : X.Opens) (x : E.X₂.obj.obj (op U)) (hx : E.g.hom.app (op U) x = 0) :
    Presheaf.imageSieve E.f.hom x ∈ J U := by
  let V := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op U)
  let K := ShortComplex.mk E.iCycles E.g E.iCycles_g
  have hK : K.Exact := ShortComplex.exact_of_f_is_kernel _ E.cyclesIsKernel
  have : Mono K.f := inferInstanceAs (Mono E.iCycles)
  have hh := hK.map_of_mono_of_preservesKernel V inferInstance inferInstance
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hh x hx
  have : Epi E.toCycles := he.epi_toCycles
  have : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} := by infer_instance
  have : Sheaf.IsLocallySurjective E.toCycles := (Sheaf.isLocallySurjective_iff_epi' (φ := E.toCycles)).2 inferInstance
  apply (Opens.grothendieckTopology X.carrier).superset_covering _ (Presheaf.imageSieve_mem J E.toCycles.hom y)
  rintro W g ⟨t, ht⟩
  refine ⟨t, ?_⟩
  change E.iCycles.hom.app (op U) y = x at hy
  rw [← E.toCycles_i, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ht, NatTrans.naturality_apply, hy]

variable {P Q N : Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}}


variable {B : Set X.Opens}

private def basicSquare {U : X.Opens} (a b : Γ(X,U)) : Square X.Opens :=
  ⟨homOfLE (inf_le_left : X.basicOpen a ⊓ X.basicOpen b ≤ _), homOfLE inf_le_right,
    homOfLE (X.basicOpen_le a), homOfLE (X.basicOpen_le b), Subsingleton.elim _ _⟩

private theorem basicSquare_pullback {U : X.Opens} (a b : Γ(X,U)) :
    (basicSquare a b).IsPullback := by
  refine Square.IsPullback.mk _ (PullbackCone.IsLimit.mk _
    (fun c ↦ homOfLE (le_inf (leOfHom c.fst) (leOfHom c.snd))) ?_ ?_ ?_)
  all_goals intros; exact Subsingleton.elim _ _

private theorem basicSquare_cover {U : X.Opens} (a b : Γ(X,U)) (h : IsCoprime a b) :
    Sieve.ofTwoArrows (basicSquare a b).f₂₄ (basicSquare a b).f₃₄ ∈ J U := by
  intro x hx
  obtain ⟨c, d, e⟩ := h
  have hy : x ∈ X.basicOpen (c*a + d*b) := by rw [e, X.basicOpen_one]; exact hx
  have hz := X.basicOpen_add_le (c*a) (d*b) hy
  rw [X.basicOpen_mul, X.basicOpen_mul] at hz
  rcases hz with h | h
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, h.2⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, h.2⟩

/-- Every section on the intersection is a difference of sections on the two principal opens. -/
private def SurjectiveDifference (B : Set X.Opens) (P : Sheaf J AddCommGrpCat.{u}) : Prop :=
  ∀ (U : X.Opens), U ∈ B → ∀ (a b : Γ(X,U)), IsCoprime a b →
    let d := basicSquare a b
    ∀ z : P.obj.obj (op d.X₁), ∃ x y, P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

/-- The difference map for a coprime pair is surjective on kernel sections. -/
private def SurjectiveKernelDifference (B : Set X.Opens) (f : P ⟶ Q) : Prop :=
  ∀ (U : X.Opens), U ∈ B → ∀ (a b : Γ(X,U)), IsCoprime a b →
    let d := basicSquare a b
    ∀ z : P.obj.obj (op d.X₁), f.hom.app (op d.X₁) z = 0 →
      ∃ x y, f.hom.app (op d.X₂) x = 0 ∧ f.hom.app (op d.X₃) y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z

private def LiftsKernelSections (B : Set X.Opens) (i : N ⟶ P) (f : P ⟶ Q) : Prop :=
  ∀ (U : X.Opens), U ∈ B → ∀ (x : P.obj.obj (op U)), f.hom.app (op U) x = 0 → ∃ y, i.hom.app (op U) y = x

private theorem injective_patch (P : Sheaf J AddCommGrpCat.{u}) [Injective P] :
    SurjectiveDifference B P := by
  intro U hu a b _ d z
  obtain ⟨x, hx⟩ := injective_restrict_surjective P d.f₁₂ z
  exact ⟨x, 0, by rw [map_zero, sub_zero]; exact hx⟩

private theorem surjectiveKernelDifference_of_exact (basic : ∀ U ∈ B, ∀ a : Γ(X,U), X.basicOpen a ∈ B) (i : N ⟶ P) (f : P ⟶ Q) (w : i ≫ f = 0)
    (h : LiftsKernelSections B i f) (hN : SurjectiveDifference B N) : SurjectiveKernelDifference B f := by
  have zero (U : X.Opens) (x : N.obj.obj (op U)) : f.hom.app _ (i.hom.app _ x) = 0 :=
    congrArg (fun k : N ⟶ Q ↦ k.hom.app (op U) x) w
  intro U hu a b hab d z hz
  have ho : d.X₁ ∈ B := by
    change X.basicOpen a ⊓ X.basicOpen b ∈ B
    rw [← X.basicOpen_mul]
    exact basic U hu _
  obtain ⟨v, rfl⟩ := h _ ho z hz
  obtain ⟨x, y, hxy⟩ := hN U hu a b hab v
  refine ⟨i.hom.app _ x, i.hom.app _ y, zero _ _, zero _ _, ?_⟩
  simpa only [map_sub, NatTrans.naturality_apply] using congrArg (i.hom.app (op d.X₁)) hxy

/-- Correct two local lifts by kernel sections so that they glue over their intersection. -/
private theorem pair_lift (f : P ⟶ Q) (d : Square (X.Opens))
    [Mono d.f₂₄] [Mono d.f₃₄] (hp : d.IsPullback)
    (hc : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ∈ J d.X₄)
    (hf : ∀ z : P.obj.obj (op d.X₁), f.hom.app (op d.X₁) z = 0 →
      ∃ x y, f.hom.app (op d.X₂) x = 0 ∧ f.hom.app (op d.X₃) y = 0 ∧ P.obj.map d.f₁₂.op x - P.obj.map d.f₁₃.op y = z)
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

private theorem lifts_of_surjectiveKernelDifference (aff : ∀ U ∈ B, IsAffineOpen U)
    (basic : ∀ U ∈ B, ∀ a : Γ(X,U), X.basicOpen a ∈ B)
    (E : ShortComplex (Sheaf J AddCommGrpCat.{u})) (he : E.Exact)
    (h : SurjectiveKernelDifference B E.f) : LiftsKernelSections B E.f E.g := by
  intro U hu x hx
  let s := Presheaf.imageSieve E.f.hom x
  have hs : s (𝟙 U) := by
    apply cover_induction aff basic hu s (imageSieve_of_exact E he U x hx)
    · refine ⟨0, ?_⟩
      apply E.X₂.isSeparated ⊥ (⊥ : Sieve ⊥) (fun _ hp ↦ False.elim hp)
      exact fun _ _ hf ↦ hf.elim
    · intro V hv g a b hab
      rintro ⟨v, hw⟩ ⟨w, ht⟩
      apply pair_lift E.f (basicSquare a b) (basicSquare_pullback a b) (basicSquare_cover a b hab)
        (h V hv a b hab) (E.X₂.obj.map g.op x) v w
      · simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hw
        exact hw
      · simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at ht
        exact ht
  obtain ⟨y, hy⟩ := hs
  change E.f.hom.app _ y = E.X₂.obj.map (𝟙 (op U)) x at hy
  rw [E.X₂.obj.map_id] at hy
  exact ⟨y, hy⟩

private theorem resolution_sections_exact (aff : ∀ U ∈ B, IsAffineOpen U)
    (basic : ∀ U ∈ B, ∀ a : Γ(X,U), X.basicOpen a ∈ B)
    (S : Sheaf J AddCommGrpCat.{u}) (hS : SurjectiveDifference B S) (I : InjectiveResolution S)
    (n : ℕ) : LiftsKernelSections B (I.cocomplex.d n (n + 1)) (I.cocomplex.d (n + 1) (n + 2)) := by
  apply lifts_of_surjectiveKernelDifference aff basic _ (I.exact_succ n)
  induction n with
  | zero =>
    let E := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d
    have hm : Mono E.f := inferInstanceAs (Mono (I.ι.f 0))
    exact surjectiveKernelDifference_of_exact basic E.f E.g E.zero
      (fun _ _ x hx ↦ TopCat.Sheaf.sections_exact_of_left_exact I.exact₀ hm x hx) hS
  | succ n ih =>
    exact surjectiveKernelDifference_of_exact basic _ _ (I.cocomplex.d_comp_d n (n + 1) (n + 2))
      (lifts_of_surjectiveKernelDifference aff basic _ (I.exact_succ n) ih) (injective_patch _)

/-- Paper: GB Lemma 6.2.7, p. 36. The difference criterion on coprime
principal pairs implies positive-degree vanishing for every affine open
in a family stable under principal restriction. -/
theorem acyclic (aff : ∀ U ∈ B, IsAffineOpen U)
    (basic : ∀ U ∈ B, ∀ a : Γ(X,U), X.basicOpen a ∈ B)
    (P : Sheaf J AddCommGrpCat.{u})
    (hP : ∀ U ∈ B, ∀ a b : Γ(X,U), IsCoprime a b →
      ∀ z : P.obj.obj (op (X.basicOpen a ⊓ X.basicOpen b)), ∃ x y,
        P.obj.map (homOfLE (inf_le_left : X.basicOpen a ⊓ X.basicOpen b ≤ _)).op x -
        P.obj.map (homOfLE (inf_le_right : X.basicOpen a ⊓ X.basicOpen b ≤ _)).op y = z)
    (I : InjectiveResolution P) (U : X.Opens) (hu : U ∈ B) (j : ℕ) (hj : 0 < j) :
    IsZero ((((sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op U)).mapHomologicalComplex upN).obj
      I.cocomplex).homology j) := by
  cases j with
  | zero => omega
  | succ n =>
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp [CochainComplex.next])).2
    exact (ShortComplex.ab_exact_iff _).2 (resolution_sections_exact aff basic P hP I n U hu)

end Masullo.GlobalCris.AffineTests
