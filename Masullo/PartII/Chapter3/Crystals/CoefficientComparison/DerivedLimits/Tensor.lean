module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.Algebra.Homology.KFlat
public import StacksFrontier.Homology.Perfect.Defs
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Homology.Perfect.Basic
import StacksFrontier.Homology.TensorComplex.SingleTensor
import StacksFrontier.Homology.Tor.KFlatResolutionSingleTensor
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts

/-!
# A perfect tensor model for derived scalar extension

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
We use the finite projective calculation of ADIV §3 with an arbitrary
coefficient diagram. In each degree the tensor functor is a retract
of a finite sum of evaluation functors. This accounts both for preservation
of limits and for injectivity of the resulting diagrams.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {A : Type u} [CommRing A]

private theorem finiteProjective_single (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M] :
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M)) := by
  let P := (CochainComplex.singleFunctor (ModuleCat A) 0).obj M
  have h (i : ℤ) : Module.Finite A (P.X i) ∧ Module.Projective A (P.X i) := by
    by_cases hi : i = 0
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i => (h i).1, fun i => (h i).2, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The quotient A/I is perfect over A. A regular
generator gives a resolution by two copies of A. -/
theorem quotient_perfect {I : Ideal A} (hI : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h}) :
    StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ I) := by
  let U := ModuleCat.of A A
  let Q := ModuleCat.of A (A ⧸ I)
  let S := CochainComplex.singleFunctor (ModuleCat A) 0
  have hQ : StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj (S.obj Q)) := by
    rcases hI with h | ⟨x, hx, h⟩
    · let e := (Submodule.quotEquivOfEqBot I h).symm
      have : Module.Finite A Q := Module.Finite.equiv e
      have : Module.Projective A Q := Module.Projective.of_equiv' e
      exact finiteProjective_single Q
    · let m : U ⟶ U := ModuleCat.ofHom (LinearMap.mulLeft A x)
      let q : U ⟶ Q := ModuleCat.ofHom I.mkQ
      let C := ShortComplex.mk m q (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right x y)))
      have hC : C.ShortExact := by
        apply ModuleCat.shortComplex_shortExact
        · intro y
          change Ideal.Quotient.mk I y = 0 ↔ ∃ z, x * z = y
          rw [Ideal.Quotient.eq_zero_iff_mem, h, Ideal.mem_span_singleton]
          exact exists_congr fun _ => eq_comm
        · exact hx
        · exact I.mkQ_surjective
      have : PreservesFiniteLimits S := inferInstanceAs (PreservesFiniteLimits (HomologicalComplex.single _ (.up ℤ) 0))
      have : PreservesFiniteColimits S := inferInstanceAs (PreservesFiniteColimits (HomologicalComplex.single _ (.up ℤ) 0))
      have : Mono C.f := hC.mono_f
      have : Epi C.g := hC.epi_g
      exact (StacksDraft.Perfect.isPerfect_of_distinguished _ (DerivedCategory.triangleOfSES_distinguished (hC.map S))).1
        (finiteProjective_single U) (finiteProjective_single U)
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨k⟩⟩ := hQ
  exact ⟨P, a, b, ha, hb, hf, hp, ⟨(DerivedCategory.singleFunctorIsoCompQ _ 0).app Q ≪≫ k⟩⟩
end

section
open MonoidalCategory TotalTensorComplex.SingleTensor
variable {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
local notation "E" => ModuleCat.extendScalars q
local notation "U" => ModuleCat.restrictScalars q
local notation "S₀" => Functor.obj U (ModuleCat.of S S)

private def tensorQuotientIso :
    TleftCochain ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (S₀)) ≅
      (E).mapHomologicalComplex (.up ℤ) ⋙ (U).mapHomologicalComplex (.up ℤ) :=
  let e : (E) ⋙ (U) ≅ tensorLeft (S₀) := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  (NatIso.ofComponents (fun K => (singleTensorIso (S₀) K).symm)
    (fun g => (singleTensorIso_naturality (S₀) g).symm)).symm ≪≫
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).symm

private theorem tensorReductionData (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (p : P ⟶ (CochainComplex.singleFunctor _ 0).obj (S₀)) (hp : QuasiIso p) :
    ∃ θ : TleftCochain P ⟶ (E).mapHomologicalComplex (.up ℤ) ⋙ (U).mapHomologicalComplex (.up ℤ),
      ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z) := by
  let F := curriedTensor (ModuleCat.{u} R)
  refine ⟨F.map₂CochainComplex.map p ≫ (tensorQuotientIso q).hom, fun Z hZ => ?_⟩
  erw [NatTrans.comp_app, quasiIso_iff_comp_right _ ((tensorQuotientIso q).hom.app Z)]
  exact CochainComplex.KFlatBifunctor.quasiIso_of_kFlat F Z hZ p hp

end

section
open HomologicalComplex MonoidalCategory Preadditive

variable {V : Type*} [Category* V] [Abelian V]

private theorem injective_sum {ι : Type*} (s : Finset ι) {X : V} {Y : ι → V}
    (p : ∀ i, X ⟶ Y i) (j : ∀ i, Y i ⟶ X)
    (h : ∑ i ∈ s, p i ≫ j i = 𝟙 X) (hi : ∀ i, Injective (Y i)) : Injective X where
  factors {A B} f g hg := by
    refine ⟨∑ i ∈ s, Injective.factorThru (f ≫ p i) g ≫ j i, ?_⟩
    simp only [comp_sum, Injective.comp_factorThru_assoc, Category.assoc]
    rw [← comp_sum, h, Category.comp_id]

/-- A finite family of natural retractions summing to the identity lets us
construct the limiting lift by summing the lifts for the individual functors. -/
private theorem limit_sum {B J : Type*} [Category* B] [Category* J]
    {F : B ⥤ V} {ι : Type*} (s : Finset ι) {G : ι → B ⥤ V}
    (p : ∀ i, F ⟶ G i) (j : ∀ i, G i ⟶ F)
    (h : ∀ X, ∑ i ∈ s, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X))
    (hi : ∀ i, PreservesLimitsOfShape J (G i)) : PreservesLimitsOfShape J F where
  preservesLimit {D} := by
    constructor
    intro c hc
    let L i := isLimitOfPreserves (G i) hc
    let P i := Cone.postcompose (Functor.whiskerLeft D (p i))
    let t (a : Cone (D ⋙ F)) := ∑ i ∈ s, (L i).lift ((P i).obj a) ≫ (j i).app c.pt
    have ht (a : Cone (D ⋙ F)) (k : J) : t a ≫ F.map (c.π.app k) = a.π.app k := by
      dsimp only [t]
      rw [sum_comp]
      simp only [Category.assoc, ← NatTrans.naturality]
      have he (i : ι) : (L i).lift ((P i).obj a) ≫ (G i).map (c.π.app k) =
          a.π.app k ≫ (p i).app (D.obj k) := (L i).fac _ k
      simp only [← Category.assoc, he]
      simp only [Category.assoc, ← comp_sum, h]
      exact Category.comp_id _
    refine ⟨⟨t, ht, ?_⟩⟩
    intro a m hm
    have he (i : ι) : m ≫ (p i).app c.pt = (L i).lift ((P i).obj a) := by
      apply (L i).hom_ext
      intro k
      rw [IsLimit.fac]
      change (m ≫ _) ≫ (G i).map (c.π.app k) = a.π.app k ≫ (p i).app _
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc]
      exact congrArg (· ≫ (p i).app _) (hm k)
    dsimp only [t]
    simp only [← he, Category.assoc, ← comp_sum, h]
    exact (Category.comp_id _).symm

variable {R : Type u} [CommRing R]

private theorem dual_family (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (p : Fin n → (M ⟶ ModuleCat.of R R)) (j : Fin n → (ModuleCat.of R R ⟶ M)),
      ∑ i, p i ≫ j i = 𝟙 M := by
  obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  let a := e.toLinearMap.comp S.mkQ
  obtain ⟨b, hb⟩ := a.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp S.mkQ_surjective))
  refine ⟨n, fun i => ModuleCat.ofHom ((LinearMap.proj i).comp b),
    fun i => ModuleCat.ofHom (a.comp (LinearMap.single R (fun _ => R) i)), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change ∑ i, a (Pi.single i (b x i)) = x
  rw [← map_sum, Finset.univ_sum_single]
  exact DFunLike.congr_fun hb x

private def tensorChange {M N : ModuleCat.{u} R} (a : M ⟶ N) (b : ℤ) :
    HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft M ⟶ HomologicalComplex.eval _ _ b ⋙ tensorLeft N :=
  Functor.whiskerLeft _ ((curriedTensor (ModuleCat.{u} R)).map a)

private theorem tensor_family (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (b : ℤ) :
    let F := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft M
    ∃ (n : ℕ) (p : Fin n → (F ⟶ HomologicalComplex.eval _ _ b)) (j : Fin n → (HomologicalComplex.eval _ _ b ⟶ F)),
      ∀ X, ∑ i, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X) := by
  intro F
  obtain ⟨n, p, j, h⟩ := dual_family M
  let u : HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft (ModuleCat.of R R) ≅
      HomologicalComplex.eval _ _ b :=
    NatIso.ofComponents (fun K => λ_ (K.X b)) (fun g => leftUnitor_naturality (g.f b))
  refine ⟨n, fun i => tensorChange (p i) b ≫ u.hom, fun i => u.inv ≫ tensorChange (j i) b, fun K => ?_⟩
  simp only [NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  change ∑ i, (tensorRight (K.X b)).map (p i) ≫ (tensorRight (K.X b)).map (j i) = 𝟙 _
  simp only [← Functor.map_comp, ← Functor.map_sum, h, CategoryTheory.Functor.map_id]

variable (P : CochainComplex (ModuleCat.{u} R) ℤ)
local notation "ev" => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ)
local notation "T" => curriedTensor (ModuleCat R)

private def summandIn (n i : ℤ) :
    ev (n-i) ⋙ tensorLeft (P.X i) ⟶ TleftCochain P ⋙ ev n where
  app K := ιMapBifunctor P K T _ i (n-i) n (show i + (n-i) = n by omega)
  naturality {K L} g := by
    change _ ≫ _ = _ ≫ (mapBifunctorMap (𝟙 P) g T (.up ℤ)).f n
    erw [ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

private def summandOutApp (n i : ℤ) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((TleftCochain P).obj K).X n ⟶ P.X i ⊗ K.X (n-i) :=
  mapBifunctorDesc (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ) (j := n) fun a b hab =>
    if h : a = i then by
      subst a
      change i + b = n at hab
      obtain rfl : b = n - i := by omega
      exact 𝟙 _
    else 0

private def summandOut (n i : ℤ) :
    TleftCochain P ⋙ ev n ⟶ ev (n-i) ⋙ tensorLeft (P.X i) where
  app K := summandOutApp P n i K
  naturality {K L} g := by
    apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
    intro a b hab
    change _ ≫ (mapBifunctorMap (𝟙 P) g T (.up ℤ)).f n ≫ summandOutApp P n i L =
      _ ≫ summandOutApp P n i K ≫ _
    erw [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    dsimp only [summandOutApp]
    erw [ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc]
    by_cases h : a = i
    · subst a
      change i + b = n at hab
      obtain rfl : b = n - i := by omega
      simp only [↓reduceDIte]
      rfl
    simp only [h, ↓reduceDIte, comp_zero, zero_comp]

/-- The total tensor product in degree n is a finite sum because the left
complex is bounded. Check the identity on every coproduct inclusion. -/
private theorem summand_sum (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r] (n : ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∑ i ∈ Finset.Icc l r, (summandOut P n i).app K ≫ (summandIn P n i).app K =
      𝟙 ((TleftCochain P ⋙ ev n).obj K) := by
  apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
  intro a b hab
  by_cases h : a ∈ Finset.Icc l r
  · erw [Category.comp_id, comp_sum, Finset.sum_eq_single_of_mem a h]
    · change a + b = n at hab
      obtain rfl : b = n - a := by omega
      dsimp only [summandOut, summandOutApp]
      erw [ι_mapBifunctorDesc_assoc]
      simp only [↓reduceDIte]
      rfl
    intro i _ hi
    dsimp only [summandOut, summandOutApp]
    erw [ι_mapBifunctorDesc_assoc]
    simp only [Ne.symm hi, ↓reduceDIte, zero_comp]
  have hz : IsZero (P.X a) := by
    rw [Finset.mem_Icc] at h
    rcases lt_or_ge a l with ha | ha
    · exact P.isZero_of_isStrictlyGE l a ha
    exact P.isZero_of_isStrictlyLE r a (by omega)
  exact ((tensorRight (K.X b)).map_isZero hz).eq_of_src _ _

private theorem tensor_limits (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    (J : Type u) [SmallCategory J] : PreservesLimitsOfShape J (TleftCochain P) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro n
  apply limit_sum (Finset.Icc l r) (summandOut P n) (summandIn P n) (summand_sum P l r n)
  intro i
  obtain ⟨m, p, j, h⟩ := tensor_family (P.X i) (n-i)
  exact limit_sum Finset.univ (G := fun _ => ev (n-i)) p j h (fun _ => inferInstance)

private theorem whisker_injective {B : Type*} [Category* B] {C : Type*} [Category* C]
    (K : C ⥤ B) {F : B ⥤ V} {ι : Type*} (s : Finset ι) {G : ι → B ⥤ V}
    (p : ∀ i, F ⟶ G i) (j : ∀ i, G i ⟶ F)
    (h : ∀ X, ∑ i ∈ s, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X))
    (hi : ∀ i, Injective (K ⋙ G i)) : Injective (K ⋙ F) := by
  refine injective_sum s (fun i => Functor.whiskerLeft K (p i)) (fun i => Functor.whiskerLeft K (j i)) ?_ hi
  refine NatTrans.ext (funext fun x => ?_)
  rw [NatTrans.app_sum]
  exact h (K.obj x)

private theorem tensor_injective (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    {C : Type u} [SmallCategory C] (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ)
    [∀ n, Injective (K.X n)] (n : ℤ) :
    Injective (K.asFunctor ⋙ TleftCochain P ⋙ ev n) := by
  apply whisker_injective K.asFunctor (Finset.Icc l r)
    (summandOut P n) (summandIn P n) (summand_sum P l r n)
  intro i
  obtain ⟨m, p, j, h⟩ := tensor_family (P.X i) (n-i)
  exact whisker_injective K.asFunctor Finset.univ (G := fun _ => ev (n-i)) p j h
    (fun _ => inferInstanceAs (Injective (K.X (n-i))))

private theorem tensor_below (l : ℤ) [P.IsStrictlyGE l]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsStrictlyGE 0] (n : ℤ) (hn : n < l) :
    IsZero (((TleftCochain P).obj K).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
  intro a b hab
  change a + b = n at hab
  rcases lt_or_ge a l with ha | ha
  · exact ((tensorRight (K.X b)).map_isZero (P.isZero_of_isStrictlyGE l a ha)).eq_of_src _ _
  exact ((tensorLeft (P.X a)).map_isZero (K.isZero_of_isStrictlyGE 0 b (by omega))).eq_of_src _ _

end

section
open HomologicalComplex MonoidalCategory
variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

/-- Read a diagram of complexes as a complex of diagrams. Its evaluation
at each index is definitionally the given complex. -/
@[expose] def diagramComplex (K : C ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (C ⥤ ModuleCat.{u} R) ℤ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d n m := { app := fun c => (K.obj c).d n m
             naturality := fun _ _ g => (K.map g).comm n m }
  shape := fun n m h => NatTrans.ext (funext fun c => (K.obj c).shape n m h)
  d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun c => (K.obj c).d_comp_d i j k)

private theorem tensor_kInjective (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    (J : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)] :
    (diagramComplex (J.asFunctor ⋙ TleftCochain P)).IsKInjective := by
  let L := diagramComplex (J.asFunctor ⋙ TleftCochain P)
  have hi (n : ℤ) : Injective (L.X n) := tensor_injective P l r J n
  have hl : L.IsStrictlyGE l := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun c => ?_)
    have : CochainComplex.IsStrictlyGE (J.asFunctor.obj c) 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun m hm => ((evaluation _ _).obj c).map_isZero (J.isZero_of_isStrictlyGE 0 m hm)
    exact (tensor_below P l (J.asFunctor.obj c) n hn).eq_of_src _ _
  exact CochainComplex.isKInjective_of_injective L l

end

section
open MonoidalCategory

/-- A perfect algebra admits a tensor model over the original ring. It
preserves small limits and quasi-isomorphisms, agrees with extension followed
by restriction on K-flat inputs, and takes bounded below injective diagrams
to K-injective diagrams. -/
theorem perfect_tensor_model {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
    (hp : StacksDraft.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars q).obj (ModuleCat.of S S)))) :
    ∃ (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
      (θ : F ⟶ (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ) ⋙
        (ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℤ)),
      (∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g)) ∧
      (∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z)) ∧
      (∀ (T : Type u) [SmallCategory T], PreservesLimitsOfShape T F) ∧
      ∀ {C : Type u} [SmallCategory C] (J : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ)
        [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)], (diagramComplex (J.asFunctor ⋙ F)).IsKInjective := by
  obtain ⟨P, l, r, hl, hr, hfin, hproj, ⟨e⟩⟩ := hp
  have hP (n : ℤ) : Projective (P.X n) := by infer_instance
  have hF (n : ℤ) : Module.Flat R (P.X n) := by infer_instance
  have := CochainComplex.isKProjective_of_projective P r
  obtain ⟨p, hp⟩ := CochainComplex.IsKProjective.Q_map_surjective P
    ((CochainComplex.singleFunctor _ 0).obj ((ModuleCat.restrictScalars q).obj (ModuleCat.of S S))) e.inv
  have hq : QuasiIso p := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hp.symm ▸ inferInstanceAs (IsIso e.inv))
  obtain ⟨θ, hθ⟩ := tensorReductionData q P p hq
  exact ⟨TleftCochain P, θ, fun g hg =>
    CochainComplex.DerivedTensor.quasiIso_tleftCochain_map_of_kFlat P
      (CochainComplex.KFlat.kFlat_of_flat.{u,u} P r) g hg, hθ, fun T _ => tensor_limits P l r T,
    fun J => tensor_kInjective P l r J⟩

end
end Masullo.ADIV.CoefficientReduction
