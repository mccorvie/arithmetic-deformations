module

public import Masullo.AppendixA.AffineDiagram.CoherentUnit
public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Masullo.AppendixA.Derived.CompletionModel
public import Mathlib.CategoryTheory.Functor.OfSequence
import Masullo.AppendixA.AffineDiagram.CompletedDiagram_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, p. 51: Proposition 4.2.16, the completed affine diagram.

`𝒬 = R lim_m 𝒬_m` is formed concretely from a strict model `K : KanModel Ch` of Proposition 4.2.12:
the levels `𝒬_m` are restricted along `Ŝ → S_m`, the strict transitions of `K` make them a tower
`ℕᵒᵖ → Fun(𝒞, Ch(Ŝ))`, and the derived inverse limit is the Milnor mapping cocone
`fib(1 − shift : ∏_m 𝒬_m → ∏_m 𝒬_m)` taken objectwise, as in Definition 2.4.1 (`Sec2f`). Limits in
the functor category are computed objectwise, as in the printed proof.

Deviation (whole file): the printed limit is taken in `Fun(N𝒞, D_∞(Ŝ))`. We take the Milnor
cocone of the strict tower of cochain functors (which models the homotopy limit and keeps all
compatibilities under composition at the cochain level) and record its image in `D(Ŝ)`. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### The base change `Ŝ → S_m` -/

section Sec4nA

open scoped Pointwise

private theorem sec4n_a_evalₐ_eq_zero_iff (m : ℕ) (x : Sh) :
    AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x = 0 ↔
      x ∈ Ideal.span {algebraMap S Sh h ^ m} := by
  have hfg : (Ideal.span (Set.singleton h) : Ideal S).FG :=
    ⟨{h}, by rw [Finset.coe_singleton]; rfl⟩
  have h1 : AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x = 0 ↔
      AdicCompletion.eval (Ideal.span (Set.singleton h)) S m x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval _ x (by simp), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (by simp), hx, map_zero]
  have hk := AdicCompletion.pow_smul_top_eq_ker_eval (M := S) (n := m) hfg
  have hpow : (Ideal.span (Set.singleton h) : Ideal S) ^ m = Ideal.span {h ^ m} :=
    Ideal.span_singleton_pow h m
  have he : (Ideal.span (Set.singleton h) : Ideal S) ^ m • (⊤ : Submodule S Sh) =
      h ^ m • (⊤ : Submodule S Sh) := by
    rw [hpow, Submodule.ideal_span_singleton_smul]
  rw [h1, ← LinearMap.mem_ker, ← hk, he, Ideal.mem_span_singleton',
    ← map_pow, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, by rw [mul_comm, Algebra.smul_def]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, by rw [mul_comm, Algebra.smul_def]⟩

end Sec4nA

section Base

/-- Paper: Complete Proposition A.4.2.18, p. 521. The reduction `Ŝ = ℤ[[h]] → S_m`, evaluation of the
`h`-adic completion at level `m`. -/
@[expose] def shToSm (m : ℕ) : Sh →+* Sm m :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).toRingHom.comp
    (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m).toRingHom

/-- Paper: Complete Proposition A.4.2.18, p. 521. `shToSm` is compatible with the structure maps from `S`. -/
theorem shToSm_algebraMap (m : ℕ) (s : S) :
    shToSm m (algebraMap S Sh s) = algebraMap S (Sm m) s := by
  change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
    (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m (algebraMap S Sh s)) =
      Ideal.Quotient.mk (Ideal.span {h ^ m}) s
  rw [AlgHom.commutes]
  rfl

/-- Paper: Complete Proposition A.4.2.18, p. 521. The reductions are compatible with the precision steps:
`Ŝ → S_{m+1} → S_m` is `Ŝ → S_m`. -/
theorem shToSm_step (m : ℕ) : shToSm m = (smStep m).comp (shToSm (m + 1)) := by
  ext x
  induction x using AdicCompletion.induction_on with
  | _ f =>
    change Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
        (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m (AdicCompletion.mk _ _ f)) =
      smStep m (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h (m + 1))
        (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) (m + 1) (AdicCompletion.mk _ _ f)))
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk (Ideal.span {h ^ m}) (f m) =
      Ideal.Quotient.mk (Ideal.span {h ^ m}) (f (m + 1))
    have hf := AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_succ m) f
    rw [Submodule.Quotient.eq] at hf
    have hf' := neg_mem hf
    rw [neg_sub] at hf'
    have hf'' : f m - f (m + 1) ∈ Ideal.span (Set.singleton h) ^ m := by
      simpa only [smul_eq_mul, Ideal.mul_top] using hf'
    have key : Ideal.span {h ^ m} = Ideal.span (Set.singleton h) ^ m :=
      (Ideal.span_singleton_pow h m).symm
    rw [Ideal.Quotient.eq, key]
    exact hf''

/-- Paper: Complete Proposition A.4.2.18, p. 521. Non-vacuity: `Ŝ → S_m` is surjective with kernel `(hᵐ)`. -/
theorem shToSm_witness (m : ℕ) : Function.Surjective (shToSm m) ∧
    RingHom.ker (shToSm m) = Ideal.span {algebraMap S Sh h ^ m} := by
  have hx : ∀ x : Sh, shToSm m x = Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)
      (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) m x) := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, hxy⟩ := AdicCompletion.surjective_evalₐ (Ideal.span (Set.singleton h)) m
      ((Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).symm y)
    exact ⟨x, (hx x).trans ((congrArg _ hxy).trans (RingEquiv.apply_symm_apply _ _))⟩
  · ext x
    rw [RingHom.mem_ker, ← sec4n_a_evalₐ_eq_zero_iff]
    constructor
    · intro h0
      exact (Ideal.quotEquivOfEq (Ideal.span_singleton_pow h m)).injective
        (((hx x).symm.trans h0).trans (map_zero _).symm)
    · intro h0
      exact (hx x).trans ((congrArg _ h0).trans (map_zero _))

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The derived reduction `− ⊗^L_Ŝ S_m`. -/
@[expose] def derivedReduction (m : ℕ) :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} (Sm m)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).functor

/-- Paper: Complete Proposition A.4.2.18, p. 521. Restriction of scalars along `Ŝ → S_m` of `ℤ`-indexed
complexes ("we first restrict each `𝒬_m` along `Ŝ → S_m`"). -/
@[expose] def resShZ (m : ℕ) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ModuleCat.restrictScalars (shToSm m)).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Proposition A.4.2.18, p. 521. Termwise extension of scalars `S_m ⊗_Ŝ (−)` of `ℤ`-indexed
complexes. -/
@[expose] def extShZ (m : ℕ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).mapHomologicalComplex (.up ℤ)

section Sec4nB

private theorem sec4n_b_exists_ext (m : ℕ) {M : ModuleCat.{0} Sh} {N : ModuleCat.{0} (Sm m)}
    (β : M ⟶ (ModuleCat.restrictScalars (shToSm m)).obj N) :
    ∃ a : (ModuleCat.extendScalars.{0, 0, 0} (shToSm m)).obj M ⟶ N,
      ∀ x : M, a ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = β x :=
  ⟨(ModuleCat.extendScalars (shToSm m)).map β ≫
    (ModuleCat.extendRestrictScalarsAdj (shToSm m)).counit.app N, fun x ↦
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (shToSm m) N (β x)⟩

end Sec4nB

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("induces the morphism (A.4.2.30) by adjunction"). The
transpose `S_m ⊗_Ŝ X → Y`, `s ⊗ x ↦ s · π(x)`, of a map `π : X → Y` of complexes of
`Ŝ`-modules into a complex of `S_m`-modules. -/
theorem exists_extTranspose (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) :
    ∃! ψ : (extShZ m).obj X ⟶ Y, ∀ (n : ℤ) (x : X.X n),
      ψ.f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = π.f n x := by
  choose a ha using fun n : ℤ ↦ sec4n_b_exists_ext m (M := X.X n) (N := Y.X n) (π.f n)
  refine ⟨{ f := a, comm' := fun i j _ ↦ ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_ },
    ha, fun ψ hψ ↦ HomologicalComplex.hom_ext _ _ fun n ↦
      ModuleCat.ExtendScalars.hom_ext fun x ↦ (hψ n x).trans (ha n x).symm⟩
  have h1 : (a i ≫ Y.d i j) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = Y.d i j (π.f i x) :=
    congrArg (fun z ↦ Y.d i j z) (ha i x)
  have h2 : (((extShZ m).obj X).d i j ≫ a j) ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
      π.f j (X.d i j x) := ha j (X.d i j x)
  have h3 : π.f j (X.d i j x) = Y.d i j (π.f i x) :=
    (congrArg (fun g : X.X i ⟶ ((resShZ m).obj Y).X j ↦ g x) (π.comm i j)).symm
  exact h1.trans (h3.symm.trans h2.symm)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The adjoint transpose of a map into a restriction. -/
def extTranspose (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) :
    (extShZ m).obj X ⟶ Y :=
  (exists_extTranspose m π).exists.choose

/-- Paper: Complete Proposition A.4.2.18, p. 521. `extTranspose` is `1 ⊗ x ↦ π(x)`. -/
theorem extTranspose_spec (m : ℕ) {X : CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Y : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (π : X ⟶ (resShZ m).obj Y) (n : ℤ) (x : X.X n) :
    (extTranspose m π).f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) = π.f n x :=
  (exists_extTranspose m π).exists.choose_spec n x

/-- Paper: Complete Proposition A.4.2.18, p. 521. Restriction along `S_{m+1} → S_m` followed by restriction
along `Ŝ → S_{m+1}` is restriction along `Ŝ → S_m`. -/
@[expose] def resStepShIso (m : ℕ) : resStepZ m ⋙ resShZ (m + 1) ≅ resShZ m :=
  Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp' (shToSm (m + 1)) (smStep m) (shToSm m) (shToSm_step m)).symm
    (.up ℤ)

end Base

/-! ### The Milnor homotopy limit of a tower -/

section Sec4nMilnorHelpers

private theorem sec4n_cone_map_id {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (a : K ⟶ K) (b : L ⟶ L) (ha : a = 𝟙 K) (hb : b = 𝟙 L)
    (comm : φ ≫ b = a ≫ φ) : CochainComplex.mappingCone.map φ φ a b comm = 𝟙 _ := by
  subst ha hb
  exact CochainComplex.mappingCone.map_id φ

private theorem sec4n_cone_map_comp {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (φ₃ : K₃ ⟶ L₃)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (a' : K₂ ⟶ K₃) (b' : L₂ ⟶ L₃) (c : K₁ ⟶ K₃) (d : L₁ ⟶ L₃)
    (hc : c = a ≫ a') (hd : d = b ≫ b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₂ ≫ b' = a' ≫ φ₃) (comm'' : φ₁ ≫ d = c ≫ φ₃) :
    CochainComplex.mappingCone.map φ₁ φ₃ c d comm'' =
      CochainComplex.mappingCone.map φ₁ φ₂ a b comm ≫
        CochainComplex.mappingCone.map φ₂ φ₃ a' b' comm' := by
  subst hc hd
  exact CochainComplex.mappingCone.map_comp φ₁ φ₂ φ₃ a b comm a' b' comm'

end Sec4nMilnorHelpers

section Milnor

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The product `∏_m X_m` of a tower. -/
@[expose] def towerProd (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  ∏ᶜ fun m : ℕ ↦ X.obj (Opposite.op m)

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29), with Definition 2.4.1, p. 9. The
endomorphism `1 − shift` of `∏_m X_m`, `(x_m)_m ↦ (x_m − t(x_{m+1}))_m`, whose mapping fiber is the
derived inverse limit. -/
@[expose] def towerShift (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    towerProd X ⟶ towerProd X :=
  Pi.lift fun m ↦ Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) m -
    Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) (m + 1) ≫ X.map (homOfLE (Nat.le_succ m)).op

/-- Paper: Complete Proposition A.4.2.18, p. 521. `1 − shift` is natural in the tower. -/
theorem towerShift_naturality {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y) :
    towerShift X ≫ Limits.Pi.map (fun m : ℕ ↦ α.app (Opposite.op m)) =
      Limits.Pi.map (fun m : ℕ ↦ α.app (Opposite.op m)) ≫ towerShift Y := by
  apply Limits.Pi.hom_ext
  intro m
  dsimp only [towerShift, towerProd]
  simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π, Preadditive.sub_comp,
    Preadditive.comp_sub, Limits.Pi.lift_comp_π_assoc, Limits.Pi.map_π_assoc, α.naturality]

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The Milnor model
`R lim_m X_m = fib(1 − shift)` of the derived inverse limit of a tower. -/
@[expose] def milnor (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  CochainComplex.mappingCocone (towerShift X)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The map of Milnor limits induced by a map of towers. -/
@[expose] def milnorMap {X Y : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y) :
    milnor X ⟶ milnor Y :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m)) (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
    (towerShift_naturality α))

/-- Paper: Complete Proposition A.4.2.18, p. 521. Milnor limits preserve identities. -/
theorem milnorMap_id (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    milnorMap (𝟙 X) = 𝟙 (milnor X) :=
  (congrArg (fun f ↦ (shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map f)
    (sec4n_cone_map_id (towerShift X)
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (𝟙 X) (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (𝟙 X) (Opposite.op m))
      Limits.Pi.map_id Limits.Pi.map_id (towerShift_naturality (𝟙 X)))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- Paper: Complete Proposition A.4.2.18, p. 521. Milnor limits preserve composition. -/
theorem milnorMap_comp {X Y Z : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (α : X ⟶ Y)
    (β : Y ⟶ Z) : milnorMap (α ≫ β) = milnorMap α ≫ milnorMap β :=
  (congrArg (fun f ↦ (shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map f)
    (sec4n_cone_map_comp (towerShift X) (towerShift Y) (towerShift Z)
      (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ α.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ β.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ β.app (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (α ≫ β) (Opposite.op m))
      (Limits.Pi.map fun m : ℕ ↦ NatTrans.app (α ≫ β) (Opposite.op m))
      (Limits.Pi.map_comp_map _ _).symm (Limits.Pi.map_comp_map _ _).symm
      (towerShift_naturality α) (towerShift_naturality β) (towerShift_naturality (α ≫ β)))).trans
    (CategoryTheory.Functor.map_comp _ _ _)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The Milnor limit as a functor on towers. -/
@[expose] def milnorFunctor :
    (ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj := milnor
  map := milnorMap
  map_id := milnorMap_id
  map_comp := milnorMap_comp

/-- Paper: Complete Proposition A.4.2.18, p. 521. The projection `R lim_n X_n → X_m` of the limit to a level
of the tower. -/
@[expose] def milnorProj (X : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (m : ℕ) :
    milnor X ⟶ X.obj (Opposite.op m) :=
  CochainComplex.mappingCocone.fst (towerShift X) ≫ Pi.π (fun m : ℕ ↦ X.obj (Opposite.op m)) m

end Milnor

/-! ### Proposition 4.2.16 -/

section Completed

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The level `𝒬_m` restricted along `Ŝ → S_m`. -/
@[expose] def levelSh (m : ℕ) : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ := K.G m ⋙ resShZ m

/-- Paper: Complete Proposition A.4.2.18, p. 521. The strict transitions of the tower of restricted levels,
"the ones just constructed by (4.2.21)". -/
@[expose] def stepSh (m : ℕ) : levelSh K (m + 1) ⟶ levelSh K m :=
  Functor.whiskerRight (K.step m) (resShZ (m + 1)) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (K.G m) (resStepShIso m).hom

/-- Paper: Complete Proposition A.4.2.18, p. 521. The tower `(𝒬_m)_m` in `Fun(𝒞, Ch(Ŝ))`. -/
@[expose] def towerSh : ℕᵒᵖ ⥤ (AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :=
  Functor.ofOpSequence (stepSh K)

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The cochain-level completed diagram
`R lim_m 𝒬_m : 𝒞 → Ch(Ŝ)`, the Milnor limit taken objectwise. -/
@[expose] def completedCh : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (towerSh K).flip ⋙ milnorFunctor

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.29). The completed affine diagram
`𝒬 = R lim_m 𝒬_m : 𝒞 → D(Ŝ)`. -/
@[expose] def completedDiagram : AffObj ⥤ DerivedCategory (ModuleCat.{0} Sh) :=
  completedCh K ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.4.2.18, p. 521. The projection of the limiting diagram to the level `m`. -/
@[expose] def completedProj (m : ℕ) (R : AffObj) :
    (completedCh K).obj R ⟶ (resShZ m).obj ((K.G m).obj R) :=
  milnorProj ((towerSh K).flip.obj R) m

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The comparison
`𝒬(R) ⊗^L_Ŝ S_m → 𝒬_m(R)` induced by the projection by adjunction: derived reduction, the
comparison with termwise reduction, and the transpose of the projection. -/
@[expose] def reductionMap (m : ℕ) (R : AffObj) :
    (derivedReduction m).obj ((completedDiagram K).obj R) ⟶ (qm K m).obj R :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToSm m)).comparison.app
      ((completedCh K).obj R) ≫
    DerivedCategory.Q.map (extTranspose m (completedProj K m R))

section Sec4nC1

open CochainComplex HomComplex in
private theorem sec4n_c_fst_nat {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫ CochainComplex.mappingCocone.fst φ₂ =
      CochainComplex.mappingCocone.fst φ₁ ≫ a := by
  ext p : 1
  have hf : ∀ {K L : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : K ⟶ L),
      (mappingCocone.fst φ).f p = (mappingCone.fst φ).1.v (p + -1) p (by lia) := by
    intro K L φ
    simp only [mappingCocone.fst, Int.reduceNeg, HomologicalComplex.neg_f_apply,
      shiftFunctor_obj_X', Cocycle.homOf_f, Cocycle.leftShift_coe,
      Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by lia), shiftFunctor_obj_X, mul_zero,
      Int.reduceSub, mul_neg, neg_mul, one_mul, neg_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, EuclideanDomain.div_self, zero_add, Int.negOnePow_one,
      shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      Units.neg_smul, one_smul]
    rfl
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫ (mappingCocone.fst φ₂).f p =
    (mappingCocone.fst φ₁).f p ≫ a.f p
  rw [hf φ₁, hf φ₂]
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia)
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_fst_v,
      Category.comp_id]
    exact (mappingCone.inl_v_fst_v_assoc φ₁ p (p + -1) (by lia) (a.f p)).symm
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v, comp_zero]
    exact ((mappingCone.inr_f_fst_v_assoc φ₁ (p + -1) p (by lia) (a.f p)).trans zero_comp).symm

end Sec4nC1

section Sec4nC2

private theorem sec4n_c_proj_nat (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (completedCh K).map f ≫ completedProj K m R₂ =
      completedProj K m R₁ ≫ (resShZ m).map ((K.G m).map f) := by
  have h1 := sec4n_c_fst_nat (towerShift ((towerSh K).flip.obj R₁))
    (towerShift ((towerSh K).flip.obj R₂))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
    (towerShift_naturality ((towerSh K).flip.map f))
  have h2 : (completedCh K).map f ≫ completedProj K m R₂ =
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} Sh) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map _ _
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (Limits.Pi.map fun n : ℕ ↦ ((towerSh K).flip.map f).app (Opposite.op n))
          (towerShift_naturality ((towerSh K).flip.map f))) ≫
        CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₂))) ≫
        Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m :=
    (Category.assoc _ _ _).symm
  refine h2.trans ((congrArg (· ≫ Pi.π (fun n : ℕ ↦ ((towerSh K).flip.obj R₂).obj (Opposite.op n)) m)
    h1).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (CochainComplex.mappingCocone.fst (towerShift ((towerSh K).flip.obj R₁)) ≫ ·)
    (Limits.Pi.map_π _ m)).trans ?_
  exact (Category.assoc _ _ _).symm

private theorem sec4n_c_ext_nat (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (extShZ m).map ((completedCh K).map f) ≫ extTranspose m (completedProj K m R₂) =
      extTranspose m (completedProj K m R₁) ≫ (K.G m).map f := by
  refine (exists_extTranspose m
    (completedProj K m R₁ ≫ (resShZ m).map ((K.G m).map f))).unique ?_ ?_
  · intro n x
    have h1 : ((extShZ m).map ((completedCh K).map f)).f n ((1 : Sm m) ⊗ₜ[Sh, shToSm m] x) =
        ((1 : Sm m) ⊗ₜ[Sh, shToSm m] (((completedCh K).map f).f n x)) := rfl
    have h2 := congrArg (fun g ↦ g.f n x) (sec4n_c_proj_nat K m f)
    exact (congrArg (fun y ↦ (extTranspose m (completedProj K m R₂)).f n y) h1).trans
      ((extTranspose_spec m (completedProj K m R₂) n _).trans h2)
  · intro n x
    exact congrArg (fun y ↦ ((K.G m).map f).f n y)
      (extTranspose_spec m (completedProj K m R₁) n x)

end Sec4nC2

/-- Paper: Complete Proposition A.4.2.18, p. 521. The comparison (A.4.2.30) is natural on `𝒞`. -/
theorem reductionMap_naturality (m : ℕ) {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (completedDiagram K ⋙ derivedReduction m).map f ≫ reductionMap K m R₂ =
      reductionMap K m R₁ ≫ (qm K m).map f := by
  have hnat := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
    (shToSm m)).comparison.naturality ((completedCh K).map f)
  have hQ : DerivedCategory.Q.map ((extShZ m).map ((completedCh K).map f)) ≫
      DerivedCategory.Q.map (extTranspose m (completedProj K m R₂)) =
      DerivedCategory.Q.map (extTranspose m (completedProj K m R₁)) ≫
        DerivedCategory.Q.map ((K.G m).map f) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sec4n_c_ext_nat K m f]
  unfold reductionMap
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQ).trans (Category.assoc _ _ _).symm)

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The comparison is an equivalence at every
term ("the calculation at `R` proves it is an equivalence at every term"). The printed
statement is for `m ≥ 1`; for `m = 0` both sides vanish. -/
theorem isIso_reductionMap (m : ℕ) (R : AffObj) : IsIso (reductionMap K m R) := by
  sorry

/-- Paper: Complete Proposition A.4.2.18, p. 521, display (A.4.2.30). The natural equivalence of diagrams
`𝒬 ⊗^L_Ŝ S_m ≃ 𝒬_m`. -/
def completedReduction (m : ℕ) : completedDiagram K ⋙ derivedReduction m ≅ qm K m :=
  NatIso.ofComponents (fun R ↦ @asIso _ _ _ _ (reductionMap K m R) (isIso_reductionMap K m R))
    (fun f ↦ reductionMap_naturality K m f)

/-- Paper: Complete Proposition A.4.2.18, p. 521. The values of `𝒬` are derived `h`-complete (as complexes of
`S`-modules, Definition 2.4.1). -/
theorem completedDiagram_complete (R : AffObj) :
    Derived.Complete (((ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex
      (.up ℤ)).obj ((completedCh K).obj R)) := by
  sorry

/-- Paper: Complete Proposition A.4.2.18, p. 521. At each term `R` with étale coordinates `g`, `𝒬(R)` is
computed by `q-Ω^•_{R,g}`. -/
theorem completedDiagram_obj_iso (R : AffObj) :
    Nonempty ((completedDiagram K).obj R ≅ overHat.obj (Ch.chart R).complex) := by
  sorry

/-- Paper: Complete Proposition A.4.2.18, p. 521. Non-vacuity: on the polynomial line `𝒬(S[x])` and its
reduction `𝒬(S[x]) ⊗^L_Ŝ S₁` are nonzero. -/
theorem completedDiagram_witness : ∃ R : AffObj, ¬ IsZero ((completedDiagram K).obj R) ∧
    ¬ IsZero ((derivedReduction 1).obj ((completedDiagram K).obj R)) := by
  obtain ⟨R, hR⟩ := qm_witness K
  have hiso := isIso_reductionMap K 1 R
  have h2 : ¬ IsZero ((derivedReduction 1).obj ((completedDiagram K).obj R)) := fun hz ↦
    hR (hz.of_iso (@asIso _ _ _ _ (reductionMap K 1 R) hiso).symm)
  have hadd : (derivedReduction 1).Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
      (shToSm 1)).additive
  exact ⟨R, fun hz ↦ h2 ((derivedReduction 1).map_isZero hz), h2⟩

end Completed

end Masullo.ADI.AffineDiagram
