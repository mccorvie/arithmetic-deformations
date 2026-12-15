module

public import Masullo.AppendixA.Globalisation.CosimplicialRings
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.Abelian
import Masullo.AppendixA.Globalisation.TowerResolutions_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 71–72 (TeX lines 4812–4905): local sequences and their towers.
Definition 5.8.2 (`def:i46-resolution-words`, TeX 4812–4835), Definition 5.8.3
(`def:i46-alternating-words`, TeX 4840–4853), Lemma 5.8.4 (`lem:i46-tower-comparison`, TeX
4856–4878), Definition 5.8.5 (`def:i46-tower-roof`, TeX 4880–4887) and Lemma 5.8.6
(`lem:i46-tower-roof`, TeX 4888–4905).

Conventions (whole file).
* `X` is smooth over `S` throughout §5.8 (TeX 4813); the constructions are stated for an arbitrary
  `S`-scheme `f : X → Spec S` (helpers; no paper claim at that level) and every paper claim binds
  `(_hf : Smooth f)`. `𝒦_X` is a model `M : GlobalModel f` of Proposition 5.6.2 (`Sec5i`), a complex
  of sheaves of small `Ŝ`-modules on `(X₀)_ét`, lifted to sheaves of `ShU`-modules (`hatCx`,
  `Sec5n`), `ShU = ULift.{1} Ŝ`.
* As in `Sec5j`–`Sec5m`, the geometric parameter over a chart `U` is an *affine* étale `V → U₀`
  (the affine étale site is a dense subsite of `(U₀)_ét`, Mathlib `Scheme.AffineEtale.sheafEquiv`),
  the chart `U` with its family of presentations is a `FlagChart` (Definition 5.7.9), and
  `M_{−;m,N}` is the restriction of the structure sheaf `𝒪_{q;m,N}` to the flag product `𝓕_{U,I}`.
* Coefficients are `A`-modules, `A = Ŝ`, in the universe of the large sites (`ModuleCat.{1} ShU`).
  The structure sheaves `𝒪_{q;m,N}` of `Sec5l` are formed `S`-linearly; at precision `(m, N)` they
  are killed by `hᵐ` and hence carry a unique compatible `A`-module structure
  (`A/(hᵐ) = S/(hᵐ)`). We quantify over every `A`-linear lift `H` (`IsHatLift`), as in
  `towerHat` (`Sec5n`), extended to all precisions.
* Towers live in the varying-coefficient category: a tower `T` is *killed* when `hᵐ` (`m = n + 1`)
  acts by zero on every term of `T_n` (`IsKilledTower`), i.e. `T_n` is a complex of
  `A_m`-modules. Equivalences of towers are isomorphisms in the localization of the killed towers at
  the objectwise quasi-isomorphisms (`killedQis`), so they remain linear over the varying
  coefficients (localizing among arbitrary `A`-towers would lose this: already at level one
  `0 → A₁ →^h A₂ → A₁ → 0` is nonsplit over `A`, whereas `Ext¹_{A₁}(A₁, A₁) = 0`).
* The tower `{K ⊗^L_A A_m}_m` is represented through compatible quotients of a termwise
  `h`-torsion-free replacement `P → K` (`RepresentsRed`): the quotients `P/hᵐ` form a killed tower
  computing `K ⊗^L_A A_m` (the ordinary mapping cone of `hᵐ` need not be killed termwise). The tower
  index `n` corresponds to `m = n + 1`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.8.2: local sequences and their structure modules -/

section LocalSequences

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.8.2, p. 550, `def:i46-resolution-words`, ADI TeX lines 4819–4826. An étale
covering of `X` by affine charts `U → X` with étale coordinates, in a fixed universe, each with a
chosen family of presentations with chosen equations of `R` (indexed by labels `I_U`) containing the
distinguished polynomial presentation `∗` and the auxiliary étale coordinates and lifts of
Proposition 5.5.7 (`FlagChart`, Definition 5.7.9); the charts are jointly surjective. -/
structure ResolutionCover where
  /-- The index set of the selected charts. -/
  κ : Type 1
  /-- The labels of the presentations chosen on each chart. -/
  I : κ → Type 1
  /-- The selected charts with their families of presentations. -/
  chart : ∀ u, FlagChart f (I u)
  /-- The charts cover `X`. -/
  covers : ∀ x : X, ∃ (u : κ) (y : Spec (CommRingCat.of (chart u).R)), (chart u).chart.base y = x

variable {f} {I : Type 1}

/-- Paper: Complete Definition A.5.8.2, p. 550, display (A.5.8.2). The inclusion `ι_U : Δ_inj → W_U` of the
constant-index sequences, `[n] ↦ (∗, …, ∗)` (`n + 1` entries). -/
@[expose] def constWords (i : I) : DeltaInj ⥤ Word I where
  obj w := ⟨Word.len w, fun _ ↦ i⟩
  map e := ⟨@Word.Hom.emb Unit _ _ e, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.2, p. 550. Currying a presheaf on `A × 𝒫_I` (`𝒫_I = W_Iᵒᵖ`) into a
covariant diagram, indexed by the sequences, of presheaves on `A`. -/
@[expose] def curryWords (A : Type*) [Category* A] (W : Type*) [Category* W] (E : Type*) [Category* E] :
    ((A × Wᵒᵖ)ᵒᵖ ⥤ E) ⥤ (W ⥤ Aᵒᵖ ⥤ E) :=
  (Functor.whiskeringLeft _ _ E).obj (CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv A Wᵒᵖ).inverse) ⋙
    Functor.curry ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp W)

/-- Paper: Complete Definition A.5.8.2, p. 550, display (A.5.8.3). The sequence sheaves `M_{w;m,N}` of a chart,
for all precisions: the presheaf `(V, w) ↦ 𝒪_{q;m,N}(U, T_w, V)` on `𝓕_{U,I}`, lifted to the universe
of the large sites. -/
@[expose] def seqSystem (c : FlagChart f I) :
    Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} SU) :=
  structureSystem f ⋙ (Functor.whiskeringLeft _ _ _).obj c.toSite.op ⋙
    (Functor.whiskeringRight _ _ _).obj liftSU

/-- Paper: Complete Definition A.5.8.2, p. 550, ADI TeX lines 4843–4847 ("on `V → U₀` its sections are
`𝒪_{q;m,N}(U, T_w, V)`"). The value of `M_{w;m,N}` on `V`. -/
theorem seqSystem_obj (c : FlagChart f I) (p : Precision) (V : (fibreSpec c.R).AffineEtale)
    (w : Word I) :
    ((seqSystem c).obj (op p)).obj (op (V, op w)) =
      liftSU.obj (((structureSystem f).obj (op p)).obj (op (c.triple V w))) :=
  rfl

/-- Paper: Complete Definition A.5.8.2, p. 550 (the module (A.5.8.3) is killed by `hᵐ`, so it is an
`A_m`-module, `A_m = A/(hᵐ) = S/(hᵐ)`). An `A`-linear structure `H` on the sequence sheaves of all
precisions: a system of presheaves of `ShU`-modules whose restriction of scalars along `S → Ŝ` is
the system `seqSystem c`. -/
@[expose] def IsHatLift (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) : Prop :=
  Nonempty (H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)

section Sec5qCompletion

open scoped TensorProduct

/-- The finite-precision tensor description transports annihilation by `h ^ m`. -/
private theorem sec5q_structure_torsion (hf : Smooth f) (p : Precision) (T : SiteTriple f)
    (x : ((structureSystem f).obj (op p)).obj (op T)) : (h ^ p.m : S) • x = 0 := by
  obtain ⟨-, hkill, e, hlinear, -, -⟩ := structureSystem_spec f hf
  obtain ⟨s, hs, hM⟩ := hkill p T
  obtain ⟨Cs, _, π, hπ⟩ := exists_etaleLift T.T hs T.V
  have ht (t : Cs ⊗[T.A] structureModule T.T p.m p.N) :
      algebraMap S T.A (h ^ p.m) • t = 0 := by
    refine TensorProduct.inductionOn t (fun c y ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [← TensorProduct.tmul_smul, algebraMap_smul,
        structureModule_torsion (R := T.R) ⟨T.A, T.T⟩ p.m p.N y, TensorProduct.tmul_zero]
    · rw [smul_add, ha, hb, add_zero]
  apply (e (op p) T s Cs π hs hπ hM).injective
  rw [hlinear, ht, map_zero]

/-- The completion map is bijective on a module annihilated by a power of `h`. -/
private theorem sec5q_completion_bijective (M : ModuleCat.{0} S) (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) :
    Function.Bijective (AdicCompletion.of (Ideal.span {h}) M) := by
  let J : Ideal S := Ideal.span {h}
  have hzero : (J ^ m • ⊤ : Submodule S M) = ⊥ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    apply le_bot_iff.mp
    rintro _ ⟨y, -, rfl⟩
    exact (Submodule.mem_bot _).2 (hm y)
  refine AdicCompletion.of_bijective_iff.2 { haus' := ?_, prec' := ?_ }
  · intro x hx
    have hxm := hx m
    rw [hzero] at hxm
    exact SModEq.bot.1 hxm
  · intro g hg
    refine ⟨g m, fun n ↦ ?_⟩
    rcases le_total n m with hn | hn
    · exact hg hn
    · have hgm := hg hn
      rw [hzero] at hgm
      rw [SModEq.bot.1 hgm]
      exact SModEq.refl (g n)

private def sec5q_completion : ModuleCat.{0} S ⥤ ModuleCat.{0} Sh where
  obj M := ModuleCat.of Sh (AdicCompletion (Ideal.span {h}) M)
  map g := ModuleCat.ofHom (AdicCompletion.map (Ideal.span {h}) g.hom)
  map_id M := by
    rw [ModuleCat.hom_id, AdicCompletion.map_id]
    rfl
  map_comp g g' := by
    rw [ModuleCat.hom_comp, ← AdicCompletion.map_comp]
    rfl

private def sec5q_completionMap (M : ModuleCat.{0} S) :
    liftSU.obj M →ₗ[SU] ((sec5q_completion ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn).obj M where
  toFun x := ULift.up (AdicCompletion.of (Ideal.span {h}) M (ULift.down x))
  map_add' x y := ULift.ext (map_add (AdicCompletion.of (Ideal.span {h}) M) (ULift.down x) (ULift.down y))
  map_smul' s x := ULift.ext
    (((AdicCompletion.of (Ideal.span {h}) M).map_smul (downSU s) (ULift.down x)).trans
      (algebraMap_smul Sh (downSU s) _).symm)

private def sec5q_completionUnit :
    liftSU ⟶ (sec5q_completion ⋙ liftHat) ⋙ ModuleCat.restrictScalars hatIn where
  app M := ConcreteCategory.ofHom (C := ModuleCat.{1} SU) (sec5q_completionMap M)
  naturality M N g := by
    ext x
    exact ULift.ext ((AdicCompletion.map_of (Ideal.span {h}) g.hom (ULift.down x)).symm)

private theorem sec5q_completionUnit_isIso (M : ModuleCat.{0} S) (m : ℕ)
    (hm : ∀ x : M, (h ^ m : S) • x = 0) : IsIso (sec5q_completionUnit.app M) := by
  have hb := sec5q_completion_bijective M m hm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y hxy
    exact ULift.ext (hb.1 (congrArg ULift.down hxy))
  · intro y
    obtain ⟨z, hz⟩ := hb.2 (ULift.down y)
    exact ⟨ULift.up z, ULift.ext hz⟩

end Sec5qCompletion

/-- Paper: Complete Definition A.5.8.2, p. 550. For `X` smooth over `S` the sequence sheaves carry an
`A`-linear structure (the values at precision `(m, N)` are `S/(hᵐ)`-modules). -/
theorem exists_hatLift (_hf : Smooth f) (c : FlagChart f I) : ∃ H, IsHatLift c H := by
  let G := structureSystem f ⋙ (Functor.whiskeringLeft _ _ _).obj c.toSite.op
  let H := G ⋙ (Functor.whiskeringRight _ _ _).obj (sec5q_completion ⋙ liftHat)
  let η : seqSystem c ⟶ H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) :=
    { app := fun p ↦ Functor.whiskerLeft (G.obj p) sec5q_completionUnit
      naturality := fun p q u ↦ by
        ext Y : 2
        exact sec5q_completionUnit.naturality ((G.map u).app Y) }
  have (p : Precisionᵒᵖ) : IsIso (η.app p) := by
    have (Y : _) : IsIso ((η.app p).app Y) :=
      sec5q_completionUnit_isIso _ p.unop.m
        (sec5q_structure_torsion _hf p.unop (c.toSite.obj Y.unop))
    exact NatIso.isIso_of_isIso_app _
  have : IsIso η := NatIso.isIso_of_isIso_app _
  exact ⟨H, ⟨(asIso η).symm⟩⟩

section Sec5qUniqueness

/-- Each completed scalar has a polynomial representative modulo `h ^ m`. -/
private theorem sec5q_scalar_approx (m : ℕ) (a : ShU) :
    ∃ (b : SU) (d : ShU), a = hatIn b + hatIn (ULift.up (h ^ m)) * d := by
  let J : Ideal S := Ideal.span {h}
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (J ^ m • ⊤ : Submodule S S)
    (AdicCompletion.eval J S m (ULift.down a))
  have hker : ULift.down a - algebraMap S Sh b ∈ (AdicCompletion.eval J S m).ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hb.symm
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (I := J) (M := S) (Submodule.fg_span_singleton h),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hker
  obtain ⟨d, -, hd⟩ := hker
  refine ⟨ULift.up b, ULift.up d, ULift.ext ?_⟩
  exact eq_add_of_sub_eq' (hd.symm.trans (algebraMap_smul Sh (h ^ m) d).symm)

/-- A lifted finite-precision structure module is still annihilated by `h ^ m`. -/
private theorem sec5q_lift_killed (hf : Smooth f) (p : Precision) (T : SiteTriple f)
    (M : ModuleCat.{1} ShU) (e : (ModuleCat.restrictScalars hatIn).obj M ≅
      liftSU.obj (((structureSystem f).obj (op p)).obj (op T))) (x : M) :
    hatIn (ULift.up (h ^ p.m)) • x = 0 := by
  let s : SU := ULift.up (h ^ p.m)
  have hx : s • e.hom x = 0 :=
    ULift.ext (sec5q_structure_torsion hf p T (ULift.down (e.hom x)))
  have he : e.hom (s • (show (ModuleCat.restrictScalars hatIn).obj M from x)) = e.hom 0 :=
    (e.hom.hom.map_smul s x).trans (hx.trans e.hom.hom.map_zero.symm)
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 he

/-- Restricting scalars is full on maps between modules annihilated by the same power of `h`. -/
private theorem sec5q_lift_hom {M N : ModuleCat.{1} ShU} (m : ℕ)
    (hM : ∀ x : M, hatIn (ULift.up (h ^ m)) • x = 0)
    (hN : ∀ y : N, hatIn (ULift.up (h ^ m)) • y = 0)
    (g : (ModuleCat.restrictScalars hatIn).obj M ⟶ (ModuleCat.restrictScalars hatIn).obj N) :
    ∃ g' : M ⟶ N, (ModuleCat.restrictScalars hatIn).map g' = g := by
  let g' : M →ₗ[ShU] N :=
    { toFun := g
      map_add' := g.hom.map_add
      map_smul' := fun a x ↦ by
        let y : N := g x
        obtain ⟨b, d, ha⟩ := sec5q_scalar_approx m a
        show g (a • x) = a • y
        have hx : a • x = hatIn b • x := by rw [ha, add_smul, mul_smul, hM, add_zero]
        have hy : a • y = hatIn b • y := by rw [ha, add_smul, mul_smul, hN, add_zero]
        rw [hx, hy]
        exact g.hom.map_smul b x }
  exact ⟨ModuleCat.ofHom g', by ext x; rfl⟩

/-- Component lifts through a faithful functor satisfy naturality. -/
private theorem sec5q_lift_natTrans {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : B ⥤ D) [F.Faithful] {P Q : A ⥤ B} (g : P ⋙ F ⟶ Q ⋙ F)
    (h : ∀ a, ∃ f : P.obj a ⟶ Q.obj a, F.map f = g.app a) :
    ∃ g' : P ⟶ Q, ((Functor.whiskeringRight _ _ _).obj F).map g' = g := by
  choose app happ using h
  refine ⟨⟨app, fun a b u ↦ F.map_injective ?_⟩, ?_⟩
  · simp only [Functor.map_comp, happ]
    exact g.naturality u
  · exact NatTrans.ext (funext happ)

end Sec5qUniqueness

/-- Paper: Complete Definition A.5.8.2, p. 550. The `A`-linear structure is unique: for any two lifts with
identifications `α, β` of their underlying `S`-linear systems with `seqSystem c`, there is a unique
isomorphism `H ≅ H'` compatible with `α` and `β` over the fixed underlying system (an `S`-module
killed by `hᵐ` has a unique compatible `Ŝ`-module structure). -/
theorem hatLift_unique (_hf : Smooth f) (c : FlagChart f I)
    (H H' : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (α : H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)
    (β : H' ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c) :
    ∃! e : H ≅ H',
      Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ _).obj
        (ModuleCat.restrictScalars hatIn)) ≪≫ β = α := by
  let F := ModuleCat.restrictScalars.{1} hatIn
  let G := (Functor.whiskeringRight (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ) _ _).obj F
  let G' := (Functor.whiskeringRight Precisionᵒᵖ _ _).obj G
  let δ := α ≪≫ β.symm
  obtain ⟨g, hg⟩ := sec5q_lift_natTrans G δ.hom (fun p ↦
    sec5q_lift_natTrans F (δ.hom.app p) (fun Y ↦ by
      let T := c.toSite.obj Y.unop
      have ha : F.obj ((H.obj p).obj Y) ≅
          liftSU.obj (((structureSystem f).obj p).obj (op T)) := (α.app p).app Y
      have hb : F.obj ((H'.obj p).obj Y) ≅
          liftSU.obj (((structureSystem f).obj p).obj (op T)) := (β.app p).app Y
      exact sec5q_lift_hom p.unop.m (sec5q_lift_killed _hf p.unop T _ ha)
        (sec5q_lift_killed _hf p.unop T _ hb) _))
  have : IsIso (G'.map g) := by
    rw [show G'.map g = δ.hom from hg]
    infer_instance
  have : IsIso g := isIso_of_reflects_iso g G'
  have he : Functor.isoWhiskerRight (asIso g) G ≪≫ β = α := by
    apply Iso.ext
    exact (congrArg (· ≫ β.hom) hg).trans (by simp only [δ, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  refine ⟨asIso g, he, fun e he' ↦ ?_⟩
  apply Iso.ext
  apply G'.map_injective
  apply (cancel_mono β.hom).1
  exact (congrArg Iso.hom he').trans (congrArg Iso.hom he).symm

end LocalSequences

/-! ### Definition 5.8.3: the alternating complex of the constant-index sequences -/

section Alternating

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Definition A.5.8.3, p. 550. The precision poset as a product of the two indices `m` and `N`
(both positive). -/
@[expose] def precPair : ℕ+ᵒᵖ × ℕ+ᵒᵖ ⥤ Precisionᵒᵖ where
  obj x := op (Precision.mk x.1.unop x.2.unop)
  map g := (homOfLE (show Precision.mk _ _ ≤ Precision.mk _ _ from
    Prod.mk_le_mk.2 ⟨leOfHom g.1.unop, leOfHom g.2.unop⟩)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.3, p. 550. The tower index `n ↦ m = n + 1`. -/
@[expose] def shiftPos : ℕᵒᵖ ⥤ ℕ+ᵒᵖ :=
  (Monotone.functor (f := fun n : ℕ ↦ (⟨n + 1, n.succ_pos⟩ : ℕ+))
    (fun _ _ hab ↦ Nat.succ_le_succ hab)).op

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4), `V_{U,m} = lim_N V_{U,m,N}`, for all sequences:
the limit over the factorial precision `N` of an `A`-linear structure `H`, as a tower in
`m ≥ 1`. -/
@[expose] def limTower {A : Type 1} [Category.{0} A] {W : Type 1} [Category.{0} W]
    (H : Precisionᵒᵖ ⥤ ((A × Wᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ ((A × Wᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU) :=
  Functor.curry.obj (precPair ⋙ H) ⋙ lim

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4), `V_{U,m} = ι_U^* M_{−;m,N}` and its limit over
`N`. The tower in `m` of semicosimplicial presheaves `[n] ↦ (V ↦ V_{U,m}(V)([n]))` on the affine
étale site of `U₀`. -/
@[expose] def towerPresheaf (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ DeltaInj ⥤ (fibreSpec c.R).AffineEtaleᵒᵖ ⥤ ModuleCat.{1} ShU :=
  limTower H ⋙ curryWords _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (constWords c.D.star)

section Sec5qTowerSheaves

private theorem sec5q_flagSlice_continuous (R : CommAlgCat.{0} S) (w : Word I) :
    (flagSlice R I w).IsContinuous (Scheme.AffineEtale.topology (fibreSpec R))
      (flagProdTopology R I) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ ⟨?_⟩
  · intro P V T x hx Y₁ Y₂ Z f₁ f₂ g₁ g₂ h₁ h₂ he
    let a₁ : Z.1 ⟶ Y₁ := f₁.1
    let a₂ : Z.1 ⟶ Y₂ := f₂.1
    have he₁ : a₁ ≫ g₁ = a₂ ≫ g₂ := congrArg Prod.fst he
    have he₂ : f₁.2 = f₂.2 := by
      have e : f₁.2 ≫ 𝟙 (op w) = f₂.2 ≫ 𝟙 (op w) := congrArg Prod.snd he
      exact (Category.comp_id f₁.2).symm.trans (e.trans (Category.comp_id f₂.2))
    let j : Z ⟶ (flagSlice R I w).obj Z.1 := (𝟙 Z.1, f₁.2)
    have hj₁ : j ≫ (flagSlice R I w).map a₁ = f₁ :=
      Prod.ext (Category.id_comp _) (Category.comp_id _)
    have hj₂ : j ≫ (flagSlice R I w).map a₂ = f₂ :=
      Prod.ext (Category.id_comp _) ((Category.comp_id _).trans he₂)
    rw [← hj₁, ← hj₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (P.obj.map j.op) (hx a₁ a₂ h₁ h₂ he₁)
  · intro V T hT
    rw [flagProdTopology, GrothendieckTopology.mem_sInf]
    exact fun J hJ ↦ hJ V w T hT

end Sec5qTowerSheaves

/-- Paper: Complete Definition A.5.8.3, p. 550 (the terms of (A.5.8.4) are sheaves on `(U₀)_ét`). For `X` smooth
over `S` and an `A`-linear structure `H`, every `V_{U,m}([n])` is a sheaf on the affine étale site of
`U₀` (a limit of the sheaves `M_{ι[n];m,N}`). -/
theorem towerPresheaf_isSheaf (_hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H) (m : ℕ+ᵒᵖ) (k : DeltaInj) :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology (fibreSpec c.R))
      (((towerPresheaf c H).obj m).obj k) := by
  obtain ⟨α⟩ := _hH
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let K := flagProdTopology c.R I
  let w := (constWords c.D.star).obj k
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{1} ShU)).obj (flagSlice c.R I w).op
  let D := (Functor.curry.obj (precPair ⋙ H)).obj m
  have hH (p : Precisionᵒᵖ) : Presheaf.IsSheaf K (H.obj p) := by
    have : c.toSite.IsContinuous K (siteTopology f) := c.toSite_isContinuous
    have hs : Presheaf.IsSheaf K ((seqSystem c).obj p) :=
      c.toSite.op_comp_isSheaf_of_isSheaf _ _ _ (structureSystem_isSheaf f p)
    have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
    have : PreservesLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) :=
      (ModuleCat.extendRestrictScalarsAdj.{0, 1, 1} hatIn).rightAdjoint_preservesLimits
    have : ReflectsLimitsOfSize.{0, 1} (ModuleCat.restrictScalars.{1} hatIn) :=
      reflectsLimits_of_reflectsIsomorphisms
    exact Presheaf.isSheaf_of_isSheaf_comp K _ (ModuleCat.restrictScalars hatIn)
      ((Presheaf.isSheaf_of_iso_iff (J := K) (α.app p)).2 hs)
  have : (flagSlice c.R I w).IsContinuous J K := sec5q_flagSlice_continuous c.R w
  have hD (N : ℕ+ᵒᵖ) : Presheaf.IsSheaf J ((D ⋙ F).obj N) :=
    (flagSlice c.R I w).op_comp_isSheaf_of_isSheaf J K _ (hH (precPair.obj (m, N)))
  have hlim := isLimitOfPreserves F (limit.isLimit D)
  exact ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J (A := ModuleCat.{1} ShU)) hlim hD

/-- Paper: Complete Definition A.5.8.3, p. 550, display (A.5.8.4). The semicosimplicial sheaves `V_{U,m}` on the
affine étale site of `U₀`, as a tower in `m`. The terms of `towerPresheaf` are sheaves
(`towerPresheaf_isSheaf`); they are placed in the sheaf category by sheafification, which is the
identity on sheaves. -/
@[expose] def towerSheaf (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕ+ᵒᵖ ⥤ DeltaInj ⥤ Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU) :=
  towerPresheaf c H ⋙ (Functor.whiskeringRight _ _ _).obj
    (presheafToSheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))

/-- Paper: Complete Definition A.5.8.3, p. 550, `def:i46-alternating-words`, display (A.5.8.4), TeX lines
4853–4869. The tower `m ↦ L_{U,m} = Alt(V_{U,m})` of nonnegative complexes of sheaves on the affine
étale site of `U₀`, with `Lⁿ_{U,m} = V_{U,m}([n])` and `d = Σ_{a=0}^{n+1} (−1)ᵃ ∂ᵃ` (tower index
`n ↔ m = n + 1`), the alternating complex of the semicosimplicial sheaf `towerSheaf`. -/
@[expose] def locTowerNat (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℕ :=
  shiftPos ⋙ towerSheaf c H ⋙ semiAltFunctor

/-- Paper: Complete Definition A.5.8.3, p. 550. The tower `L_{U,m}` as complexes indexed by `ℤ` (extension by
zero to negative degrees). -/
@[expose] def locTower (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℤ :=
  locTowerNat c H ⋙ ComplexShape.embeddingUpNat.extendFunctor _

end Alternating

/-! ### Derived reduction towers and restriction to a chart -/

section Reduction

/-- Paper: Complete Lemma A.5.8.4, p. 550. The element `h` of `ShU`. -/
@[expose] def hShU : ShU := (ULift.up hSh : ULift.{1} Sh)

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)

/-- Paper: Complete Lemma A.5.8.4 and Definition A.5.8.5, p. 550 ("`C_m` a complex of sheaves of
`A_m`-modules"). A tower `T` of complexes of sheaves of `A`-modules lies in the varying-coefficient
category: `hᵐ` (`m = n + 1`) acts by zero on every term of `T_n`. -/
@[expose] def IsKilledTower : ObjectProperty (ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ) :=
  fun T ↦ ∀ (n : ℕ) (i : ℤ), (hShU ^ (n + 1)) • 𝟙 ((T.obj (op n)).X i) = 0

/-- Paper: Complete Lemmas A.5.8.4 and A.5.8.6, pp. 550, 551. The objectwise quasi-isomorphisms of killed towers,
at which the killed towers are localized (equivalences of towers over the varying coefficients). -/
@[expose] def killedQis : MorphismProperty (IsKilledTower J).FullSubcategory :=
  fun _ _ g ↦ ∀ n, QuasiIso (g.hom.app n)

/-- Paper: Complete Lemma A.5.8.4, display (A.5.8.5), and Definition A.5.8.5, p. 550 ("representing the tower
`𝒦_X ⊗^L_A A_m`"). A tower `C` of nonnegative cochain complexes represents the tower
`{K ⊗^L_A A_m}_m` of derived reductions: `C` is killed (`hᵐ` acts by zero on `C_m`), and there are
a quasi-isomorphism `p : P → K` from a termwise `h`-torsion-free complex `P` and a killed tower `D`
of compatible quotients `π_n : P → D_n` (each `π_n` a cokernel of `hⁿ⁺¹` on `P`), with `C`
isomorphic to `D` in the localization of killed towers at objectwise quasi-isomorphisms. -/
@[expose] def RepresentsRed (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (C : ℕᵒᵖ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ) : Prop :=
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  ∃ (hc : IsKilledTower J (C ⋙ E)) (P : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℤ)
    (p : P ⟶ K) (D : (IsKilledTower J).FullSubcategory) (π : (Functor.const ℕᵒᵖ).obj P ⟶ D.obj),
    QuasiIso p ∧ (∀ i, Mono (hShU • 𝟙 (P.X i))) ∧
    (∀ n : ℕ, ∃ w : ((hShU ^ (n + 1)) • 𝟙 P) ≫ π.app (op n) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (π.app (op n)) w))) ∧
    Nonempty ((killedQis J).Q.obj ⟨C ⋙ E, hc⟩ ≅ (killedQis J).Q.obj D)

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Lemma A.5.8.4, p. 550 ("`(𝒦_X ⊗ A_m)|_{U₀}`"). The functor from the affine étale site of
`U₀` to `(X₀)_ét`, `V ↦ (V → U₀ → X₀)`, is continuous. -/
theorem chartRestrict_isContinuous (c : FlagChart f I) :
    (Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice).IsContinuous
      (Scheme.AffineEtale.topology (fibreSpec c.R)) (EtaleSite.thickening f 0).smallEtaleTopology := by
  let w : Word I := ⟨0, fun _ ↦ c.D.star⟩
  let Q := flagSlice c.R I w ⋙ c.toSite
  have := sec5q_flagSlice_continuous c.R w
  have := c.toSite_isContinuous
  have := siteProj_isContinuous (f := f)
  have : Q.IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R)) (siteTopology f) :=
    Functor.isContinuous_comp _ _ _ (flagProdTopology c.R I) _
  have : (Q ⋙ siteProj f).IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R))
      (EtaleSite.thickening f 0).smallEtaleTopology :=
    Functor.isContinuous_comp Q (siteProj f) _ (siteTopology f) _
  let e : Q ⋙ siteProj f ≅ Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun u ↦ by
      exact (Category.comp_id _).trans ((MorphismProperty.Over.Hom.ext rfl).trans
        (Category.id_comp _).symm))
  exact Functor.isContinuous_of_iso e _ _

/-- Paper: Complete Lemma A.5.8.4, p. 550. Restriction `G ↦ G|_{U₀}` of sheaves of `A`-modules from `(X₀)_ét`
to the affine étale site of `U₀`. -/
@[expose] def chartRestrict (c : FlagChart f I) :
    Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) ⥤
      Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU) :=
  letI := chartRestrict_isContinuous c
  (Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice).sheafPushforwardContinuous
    (ModuleCat.{1} ShU) (Scheme.AffineEtale.topology (fibreSpec c.R))
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Lemma A.5.8.4, p. 550. Restriction to `U₀` is additive (it is exact). -/
theorem chartRestrict_additive (c : FlagChart f I) : (chartRestrict c).Additive := by
  refine ⟨fun {P Q φ ψ} ↦ ?_⟩
  apply Sheaf.hom_ext
  rfl

/-- Paper: Complete Lemma A.5.8.4, p. 550. The complex `𝒦_X|_{U₀}` of sheaves of `A`-modules on the affine
étale site of `U₀`, for a model `M` of `𝒦_X`. -/
@[expose] def restrictedK (M : GlobalModel f) (c : FlagChart f I) :
    CochainComplex (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℤ :=
  letI := chartRestrict_additive c
  ((chartRestrict c).mapHomologicalComplex _).obj ((hatCx _).obj M.I)

end Reduction

/-! ### Lemma 5.8.4: the tower on the distinguished sequences -/

section TowerComparison

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Lemma A.5.8.4, p. 550, `lem:i46-tower-comparison`, display (A.5.8.5), ADI TeX lines 4856–4878.
For `X` smooth over `S`, a model `M` of `𝒦_X`, a selected chart `c` and the `A`-linear structure `H`
of its sequence sheaves, the complexes `L_{U,m}` form a tower with a natural equivalence
`{L_{U,m}}_m ≃ {(𝒦_X ⊗^L_A A_m)|_{U₀}}_m` over the varying coefficients: the tower `L_{U,m}` is
killed and represents the derived reductions of `𝒦_X|_{U₀}` (`RepresentsRed`: it is equivalent, in
the localization of killed towers, to the compatible quotients of an `h`-torsion-free replacement
of `𝒦_X|_{U₀}`). -/
theorem towerComparison (_hf : Smooth f) (M : GlobalModel f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H) :
    RepresentsRed (Scheme.AffineEtale.topology (fibreSpec c.R)) (restrictedK M c)
      (locTowerNat c H) := by
  sorry

end TowerComparison

/-! ### Definition 5.8.5 and Lemma 5.8.6: a common resolution of the two towers -/

section Roof

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Definition A.5.8.5, p. 550, `def:i46-tower-roof`, ADI TeX lines 4880–4887 ("Choose a tower of
nonnegative cochain complexes `C_m` of sheaves of `A_m`-modules on `(X₀)_ét`, whose transition maps
commute on cochains and which represents the tower `𝒦_X ⊗^L_A A_m`. For example, tensor a K-flat
resolution of `𝒦_X` with the quotient maps `A_{m+1} → A_m` and apply the good truncation `τ_{≥0}`
at each level."). For `X` smooth over `S` such a tower exists: a killed tower `C` representing the
derived reductions of `𝒦_X` (`RepresentsRed`). -/
theorem exists_reductionTower (_hf : Smooth f) (M : GlobalModel f) :
    ∃ C, RepresentsRed (EtaleSite.thickening f 0).smallEtaleTopology ((hatCx _).obj M.I) C := by
  sorry

/-- Paper: Complete Definition A.5.8.5, p. 550, display (ADI 5.8.6), ADI TeX lines 4880–4887. A roof
`C_m|_{U₀} → I_{U,m} ← L_{U,m}` of towers of nonnegative cochain complexes of sheaves of
`A_m`-modules on `U₀`: the middle tower is killed (`hᵐ` acts by zero on `I_{U,m}`), both arrows are
maps of towers (cochain maps commuting with the transitions) and objectwise quasi-isomorphisms. -/
structure TowerRoof (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ) where
  /-- The middle tower `I_{U,m}`. -/
  I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU)) ℕ
  /-- The arrow `C_m|_{U₀} → I_{U,m}`. -/
  a : C ⋙ (letI := chartRestrict_additive c; (chartRestrict c).mapHomologicalComplex _) ⟶ I
  /-- The arrow `L_{U,m} → I_{U,m}`. -/
  b : locTowerNat c H ⟶ I
  /-- `a` is an objectwise quasi-isomorphism. -/
  qa : ∀ n, QuasiIso (a.app n)
  /-- `b` is an objectwise quasi-isomorphism. -/
  qb : ∀ n, QuasiIso (b.app n)
  /-- `I_{U,m}` is a complex of `A_m`-modules: `hᵐ` (`m = n + 1`) acts by zero on every term. -/
  kill : ∀ n i : ℕ, (hShU ^ (n + 1)) • 𝟙 ((I.obj (op n)).X i) = 0

/-- Paper: Complete Lemma A.5.8.6, p. 551, `lem:i46-tower-roof`, ADI TeX lines 4888–4905. The claim of Lemma
5.8.6 for a chart `c`, the `A`-linear structure `H` and a tower `C` as in Definition 5.8.5: the towers
`L_{U,m}` and `C_m|_{U₀}` are killed and equivalent in the localization of killed towers at
objectwise quasi-isomorphisms, and every such equivalence `e` is represented by a roof of strict
killed towers (5.8.6): `Q(b) = e ≫ Q(a)`. -/
@[expose] def RoofClaim (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ) : Prop :=
  letI := chartRestrict_additive c
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let E := ComplexShape.embeddingUpNat.extendFunctor (Sheaf J (ModuleCat.{1} ShU))
  let Q := (killedQis J).Q
  let A := (C ⋙ (chartRestrict c).mapHomologicalComplex _) ⋙ E
  ∃ (hl : IsKilledTower J (locTower c H)) (ha : IsKilledTower J A),
    Nonempty (Q.obj ⟨locTower c H, hl⟩ ≅ Q.obj ⟨A, ha⟩) ∧
    ∀ e : Q.obj ⟨locTower c H, hl⟩ ≅ Q.obj ⟨A, ha⟩,
      ∃ (R : TowerRoof c H C) (hi : IsKilledTower J (R.I ⋙ E)),
        Q.map (Y := ⟨R.I ⋙ E, hi⟩) (ObjectProperty.homMk (Functor.whiskerRight R.b E)) =
          e.hom ≫ Q.map (ObjectProperty.homMk (Functor.whiskerRight R.a E))

/-- Paper: Complete Lemma A.5.8.6, p. 551, `lem:i46-tower-roof`, ADI TeX lines 4888–4905 ("The roof (ADI 5.8.6) may be
chosen at the level of towers ... the resulting morphism from `L_U` is represented by a cochain
map"). For `X` smooth over `S`, a model `M`, a chart `c` with `A`-linear structure `H` and a tower
`C` representing `𝒦_X ⊗^L_A A_m`, the roof claim holds (`RoofClaim`). -/
theorem simultaneousRoof (_hf : Smooth f) (M : GlobalModel f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (_hH : IsHatLift c H)
    (C : ℕᵒᵖ ⥤ CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ)
    (_hC : RepresentsRed _ ((hatCx _).obj M.I) C) : RoofClaim c H C := by
  sorry

section Sec5qLocalWitness

open scoped TensorProduct

private theorem sec5q_structure_transition_surjective (hf : Smooth f) (T : SiteTriple f)
    {p q : Precisionᵒᵖ} (u : p ⟶ q) :
    Function.Surjective (((structureSystem f).map u).app (op T)) := by
  obtain ⟨-, hkill, e, -, -, htransition⟩ := structureSystem_spec f hf
  obtain ⟨a, ha, hap⟩ := hkill p.unop T
  obtain ⟨b, -, hbq⟩ := hkill q.unop T
  let s := max a b
  have hs : 1 ≤ s := ha.trans (le_max_left _ _)
  have hp : ∀ x ∈ bIdeal T.T ^ s, ∀ y : structureModule T.T p.unop.m p.unop.N, x • y = 0 :=
    fun x hx ↦ hap x (Ideal.pow_le_pow_right (le_max_left a b) hx)
  have hq : ∀ x ∈ bIdeal T.T ^ s, ∀ y : structureModule T.T q.unop.m q.unop.N, x • y = 0 :=
    fun x hx ↦ hbq x (Ideal.pow_le_pow_right (le_max_right a b) hx)
  obtain ⟨Cs, _, π, hπ⟩ := exists_etaleLift T.T hs T.V
  let ep := e p T s Cs π hs hπ hp
  let eq := e q T s Cs π hs hπ hq
  let g := ((structureSystem f).map u).app (op T)
  let t := transition T.T (Precision.le_of_hom u.unop).1 (Precision.le_of_hom u.unop).2
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨z, rfl⟩ := structureMk_surjective T.T q.unop.m q.unop.N y
    exact ⟨structureMk T.T p.unop.m p.unop.N z, transition_mk T.T _ _ z⟩
  have hmap (y : Cs ⊗[T.A] structureModule T.T p.unop.m p.unop.N) :
      eq (g (ep.symm y)) = LinearMap.lTensor Cs t y := by
    induction y using TensorProduct.inductionOn with
    | tmul c y => exact htransition u T s Cs π hs hπ hq hp c y
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  intro x
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective Cs ht (eq x)
  exact ⟨ep.symm y, eq.injective ((hmap y).trans hy)⟩

private theorem sec5q_hat_transition_surjective (hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (α : H ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars hatIn) ≅ seqSystem c)
    (Y : ((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ) {p q : Precisionᵒᵖ} (u : p ⟶ q) :
    Function.Surjective ((H.map u).app Y) := by
  let T := c.toSite.obj Y.unop
  have hp := ConcreteCategory.bijective_of_isIso ((α.app p).app Y).hom
  have hq := ConcreteCategory.bijective_of_isIso ((α.app q).app Y).hom
  intro y
  obtain ⟨a, ha⟩ := sec5q_structure_transition_surjective hf T u
    (ULift.down (((α.app q).app Y).hom y))
  obtain ⟨x, hx⟩ := hp.2 (ULift.up a)
  refine ⟨x, hq.1 ?_⟩
  have hn := ConcreteCategory.congr_hom (α.hom.naturality_app Y u) x
  exact hn.trans (congrArg (((seqSystem c).map u).app Y : _ → _) hx |>.trans (ULift.ext ha))

private theorem sec5q_limit_projection_surjective (D : ℕ+ᵒᵖ ⥤ ModuleCat.{1} ShU)
    (c : Cone D) (hc : IsLimit c) (hD : ∀ {p q} (u : p ⟶ q), Function.Surjective (D.map u)) :
    Function.Surjective (c.π.app (op 2)) := by
  let s (n : ℕ) : ℕ+ := ⟨n + 2, by omega⟩
  have hs : Monotone s := fun _ _ hle ↦ Nat.add_le_add_right hle 2
  have : hs.functor.Final := (Monotone.final_functor_iff hs).2 (fun n ↦
    ⟨n, (PNat.coe_le_coe _ _).1 (Nat.le_add_right _ _)⟩)
  have : hs.functor.op.Initial := Functor.initial_op_of_final _
  exact Concrete.surjective_π_app_zero_of_surjective_map
    ((Functor.Initial.isLimitWhiskerEquiv hs.functor.op c).symm hc) (fun _ ↦ hD _)

private theorem sec5q_localTower_nonzero (hf : Smooth f) (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (hH : IsHatLift c H) (V : (fibreSpec c.R).AffineEtale)
    (hn : Nontrivial ((c.wordsAt V (Precision.mk 1 2)).obj ⟨0, fun _ ↦ c.D.star⟩)) :
    ¬ IsZero (((locTowerNat c H).obj (op 0)).X 0) := by
  let J := Scheme.AffineEtale.topology (fibreSpec c.R)
  let w := (constWords c.D.star).obj (DeltaInj.mk 0)
  let Y := op (V, op w)
  let D := (Functor.curry.obj (precPair ⋙ H)).obj (op 1)
  let E := (evaluation _ (ModuleCat.{1} ShU)).obj Y
  let K := E.mapCone (limit.cone D)
  let P := ((towerPresheaf c H).obj (op 1)).obj (DeltaInj.mk 0)
  let P' : Sheaf J (ModuleCat.{1} ShU) := ⟨P, towerPresheaf_isSheaf hf c H hH _ _⟩
  obtain ⟨α⟩ := hH
  have hD {p q : ℕ+ᵒᵖ} (u : p ⟶ q) : Function.Surjective ((D ⋙ E).map u) :=
    sec5q_hat_transition_surjective hf c H α Y (precPair.map (𝟙 (op (1 : ℕ+)), u))
  have hs := sec5q_limit_projection_surjective (D ⋙ E) K (isLimitOfPreserves E (limit.isLimit D)) hD
  let U := ((α.app (op (Precision.mk 1 2))).app Y).hom
  have hU := ConcreteCategory.bijective_of_isIso U
  intro hz
  have hz' : IsZero P' := hz.of_iso (sheafificationIso P')
  have h0 : IsZero K.pt := Functor.map_isZero
    ((sheafToPresheaf J (ModuleCat.{1} ShU)) ⋙ (evaluation _ _).obj (op V)) hz'
  have hsub : Subsingleton K.pt := ModuleCat.isZero_iff_subsingleton.1 h0
  have hsurj : Function.Surjective (fun x : K.pt ↦ ULift.down (U (K.π.app (op 2) x))) :=
    ULift.down_surjective.comp (hU.2.comp hs)
  exact @not_subsingleton _ hn hsurj.subsingleton

end Sec5qLocalWitness

/-- Paper: Complete §A.5.8 (joint non-vacuity of Definitions 5.8.2–5.8.5). For the affine line
`X = Spec S[x]` (smooth over `S`) there are a model `M` of `𝒦_X`, a flag chart `c` with two labels,
an `A`-linear structure `H` of its sequence sheaves, a tower `C` as in Definition 5.8.5
(`RepresentsRed`), a killed roof as in (5.8.6), and the first complex `L_{U,1}` is nonzero in degree
zero. -/
theorem localTower_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    ∃ (M : GlobalModel f) (c : FlagChart f (ULift.{1} Bool))
      (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word (ULift.{1} Bool))ᵒᵖ)ᵒᵖ ⥤
        ModuleCat.{1} ShU))
      (C : ℕᵒᵖ ⥤ CochainComplex
        (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ),
      Smooth f ∧ IsHatLift c H ∧
        RepresentsRed (EtaleSite.thickening f 0).smallEtaleTopology ((hatCx _).obj M.I) C ∧
        Nonempty (TowerRoof c H C) ∧
        ¬ IsZero (((locTowerNat c H).obj (op 0)).X 0) := by
  intro f
  obtain ⟨c, -, V, -, -, -, hf, -, -, -, -, -, -, hn⟩ := flag_joint
  obtain ⟨M⟩ := globalEtale hf
  obtain ⟨H, hH⟩ := exists_hatLift hf c
  obtain ⟨C, hC⟩ := exists_reductionTower hf M
  obtain ⟨_, _, ⟨e⟩, he⟩ := simultaneousRoof hf M c H hH C hC
  obtain ⟨R, _, _⟩ := he e
  exact ⟨M, c, H, C, hf, hH, hC, ⟨R⟩, sec5q_localTower_nonzero hf c H hH V hn⟩

end Roof

end Masullo.ADI.Globalization
