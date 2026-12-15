module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Finite projective coefficients and transport on the diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

section Diagrams
variable {C : Type v} [Category.{w} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Paper: Complete Definition II.2.2.2.1, p. 161. In a common diagonal chart, compare the
two scalar extensions by passing through its coefficient module, from the
second position to the first. -/
def edgeTransport (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j) :
    (ModuleCat.extendScalars (R.map p₁).hom).obj (M.obj i) ≅
    (ModuleCat.extendScalars (R.map p₀).hom).obj (M.obj i) :=
  letI := hM.2 p₀
  letI := hM.2 p₁
  asIso (chartPullback R M p₁) ≪≫ (asIso (chartPullback R M p₀)).symm

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Repeating a position gives the identity. -/
theorem edgeTransport_refl (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (p : i ⟶ j) :
    edgeTransport R M hM p p = Iso.refl _ := by
  apply Iso.ext
  let _ := hM.2 p
  exact (asIso (chartPullback R M p)).hom_inv_id

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Over the triple diagonal transport from
2 to 1 followed by transport from 1 to 0 equals transport from 2 to 0. -/
theorem edgeTransport_cocycle (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (hM : FiniteCartesian R M)
    {i j : Cᵒᵖ} (p₀ p₁ p₂ : i ⟶ j) :
    edgeTransport R M hM p₁ p₂ ≪≫ edgeTransport R M hM p₀ p₁ =
      edgeTransport R M hM p₀ p₂ := by
  apply Iso.ext
  let _ := hM.2 p₀
  let _ := hM.2 p₁
  let _ := hM.2 p₂
  let e₀ := asIso (chartPullback R M p₀)
  let e₁ := asIso (chartPullback R M p₁)
  let e₂ := asIso (chartPullback R M p₂)
  show (e₂.hom ≫ e₁.inv) ≫ e₁.hom ≫ e₀.inv = e₂.hom ≫ e₀.inv
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- Characterizing lemma for `edgeTransport` (interface, not a paper item).
Transport from the second position to the first, followed by the first
vertex identification, is the second vertex identification. -/
@[reassoc]
theorem edgeTransport_hom_chartPullback (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j) :
    (edgeTransport R M hM p₀ p₁).hom ≫ chartPullback R M p₀ = chartPullback R M p₁ := by
  have := hM.2 p₀
  have := hM.2 p₁
  let e₀ := asIso (chartPullback R M p₀)
  let e₁ := asIso (chartPullback R M p₁)
  change (e₁.hom ≫ e₀.inv) ≫ e₀.hom = e₁.hom
  rw [Category.assoc, e₀.inv_hom_id, Category.comp_id]

/-- Characterizing lemma for `edgeTransport` (interface, not a paper item).
The forward transport is the second vertex identification followed by the
inverse of the first. -/
theorem edgeTransport_hom (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j) :
    (edgeTransport R M hM p₀ p₁).hom =
      letI := hM.2 p₀
      chartPullback R M p₁ ≫ inv (chartPullback R M p₀) := by
  rfl

end Diagrams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

namespace PrismaticOpen

local notation "incl" => ObjectProperty.ι (transportCharts f N)
local notation "O" => crystalRings f N
local notation "O₂" => Functor.op (ObjectProperty.ι (transportCharts f N)) ⋙ crystalRings f N

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. Restriction to the vertices, edges and triples
induces the tensor equivalence on modules and horizontal morphisms.
PrismaticOpen.iConnection_of_transport recovers this presentation from the
normalized edge of Definition 4.1.1. -/
theorem crystals_equiv_connections [Smooth f] :
    ∃ e : (IsBundleCrystal f N).FullSubcategory ≌ (IsIConnection f N).FullSubcategory,
      Nonempty (e.functor ⋙ (IsIConnection f N).ι ≅
        (IsBundleCrystal f N).ι ⋙ PresheafOfModules.pushforward₀OfCommRingCat incl O) ∧
      (IsBundleCrystal f N).IsMonoidal ∧ (IsIConnection f N).IsMonoidal := by
  have : (incl).op.Initial := initial_transport f N
  obtain ⟨e, he⟩ := restriction_equiv incl O (IsBundleCrystal f N).ι
    (fun E => E.property.2) (by
      intro M
      obtain ⟨E, hE, i⟩ := extend_from_faces f N M
      exact ⟨⟨E, cartesian_sheaf f N E hE, hE⟩, i⟩)
  refine ⟨e, he, ?_, finiteCartesian_isMonoidal O₂⟩
  refine { prop_unit := ?_, prop_tensor := ?_ }
  · have h := finiteCartesian_unit O
    exact ⟨cartesian_sheaf f N _ h, h⟩
  · intro M L hM hL
    have h := finiteCartesian_tensor O hM.2 hL.2
    exact ⟨cartesian_sheaf f N _ h, h⟩

end PrismaticOpen

namespace DiagonalChart
variable {f} (C : DiagonalChart f) (a : ℕ)

section

private theorem coefficient_repeat_vertex [Smooth f] (m r : ℕ+) (k : Fin 2) :
    (coefficientMap N C.refines_refl (SimplexCategory.σ (n := 0) 0)
      (le_refl m) (le_refl r)).comp
      (coefficientMap N C.refines_refl (SimplexCategory.const (.mk 0) (.mk 1) k)
        (le_refl m) (le_refl r)) = RingHom.id _ := by
  let i : PrecisionIndex f := ((C, .mk 0), (m, r))
  let j : PrecisionIndex f := ((C, .mk 1), (m, r))
  let p : i ⟶ j := ((𝟙 C, SimplexCategory.const (.mk 0) (.mk 1) k), 𝟙 i.2)
  let s : j ⟶ i := ((𝟙 C, SimplexCategory.σ (n := 0) 0), 𝟙 i.2)
  have hθ : SimplexCategory.const (.mk 0) (.mk 1) k ≫ SimplexCategory.σ (n := 0) 0 =
      𝟙 (SimplexCategory.mk 0) :=
    SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_zero _)
  have h : p ≫ s = 𝟙 i :=
    Prod.ext (Prod.ext (Subsingleton.elim _ _) hθ) (Subsingleton.elim _ _)
  have hcomp := (PrecisionIndex.schemeMap_comp N p s).symm.trans
    ((congrArg (fun u => PrecisionIndex.schemeMap N u) h).trans
      (PrecisionIndex.schemeMap_id N i))
  let pRing := CommRingCat.ofHom (coefficientMap N C.refines_refl
    (SimplexCategory.const (.mk 0) (.mk 1) k) (le_refl m) (le_refl r))
  let sRing := CommRingCat.ofHom (coefficientMap N C.refines_refl
    (SimplexCategory.σ (n := 0) 0) (le_refl m) (le_refl r))
  have hr : pRing ≫ sRing = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]
    exact hcomp
  exact congrArg CommRingCat.Hom.hom hr

private theorem coefficientMap_base [Smooth f] (m r : ℕ+) (k : Fin 2) (z : A) :
    coefficientMap N C.refines_refl (SimplexCategory.const (.mk 0) (.mk 1) k)
      (le_refl m) (le_refl r) (algebraMap A _ z) = algebraMap A _ z := by
  let θ := SimplexCategory.const (.mk 0) (.mk 1) k
  show Ideal.quotientMap _ (envelopeMap N C.refines_refl θ).toRingHom
    (precision_map N C.refines_refl θ (le_refl m) (le_refl r))
    (Ideal.Quotient.mk _ (algebraMap A _ z)) = _
  rw [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) ((envelopeMap N C.refines_refl θ).commutes z)

private theorem cotangent_difference {S T : Type*} [CommRing S] [CommRing T]
    (p₀ p₁ : S →+* T) (H : Ideal T) (hd : ∀ b, p₁ b - p₀ b ∈ H) :
    ∃! d : S →+ H.Cotangent,
      (∀ b, ∃ h : p₁ b - p₀ b ∈ H, d b = H.toCotangent ⟨p₁ b - p₀ b, h⟩) ∧
      ∀ b c, d (b * c) = p₀ b • d c + p₀ c • d b := by
  let δ : S →+ H :=
    { toFun := fun b => ⟨p₁ b - p₀ b, hd b⟩
      map_zero' := Subtype.ext (by simp only [map_zero, sub_zero]; rfl)
      map_add' := fun b c => Subtype.ext (by
        show p₁ (b + c) - p₀ (b + c) = (p₁ b - p₀ b) + (p₁ c - p₀ c)
        rw [map_add, map_add]
        abel) }
  let d := H.toCotangent.toAddMonoidHom.comp δ
  refine ⟨d, ⟨fun b => ⟨hd b, rfl⟩, ?_⟩, ?_⟩
  · intro b c
    show H.toCotangent (δ (b * c)) = p₀ b • H.toCotangent (δ c) + p₀ c • H.toCotangent (δ b)
    rw [← map_smul H.toCotangent, ← map_smul H.toCotangent, ← map_add, Ideal.toCotangent_eq]
    show (p₁ (b * c) - p₀ (b * c)) -
      (p₀ b * (p₁ c - p₀ c) + p₀ c * (p₁ b - p₀ b)) ∈ H ^ 2
    rw [map_mul, map_mul]
    have hprod : (p₁ b - p₀ b) * (p₁ c - p₀ c) ∈ H ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hd b) (hd c)
    convert hprod using 1
    ring
  · intro e he
    ext b
    obtain ⟨_, heq⟩ := he.1 b
    exact heq

private theorem module_cotangent_difference {S T M V : Type*} [CommRing S] [CommRing T]
    [AddCommGroup M] [Module S M] [AddCommGroup V] [Module T V]
    (p₀ p₁ : S →+* T) (H : Ideal T) (hd : ∀ b, p₁ b - p₀ b ∈ H)
    (v₀ : M →ₛₗ[p₀] V) (v₁ : M →ₛₗ[p₁] V) :
    let HN : Submodule T V := H • ⊤
    let HsqN : Submodule T V := H ^ 2 • ⊤
    (∀ x, v₁ x - v₀ x ∈ HN) →
    ∃ conn : M →+ V ⧸ HsqN,
      (∀ x, conn x = HsqN.mkQ (v₁ x - v₀ x) ∧ conn x ∈ HN.map HsqN.mkQ) ∧
      ∀ b x, conn (b • x) = p₀ b • conn x + (p₁ b - p₀ b) • HsqN.mkQ (v₀ x) := by
  intro HN HsqN hv
  let conn := HsqN.mkQ.toAddMonoidHom.comp (v₁.toAddMonoidHom - v₀.toAddMonoidHom)
  refine ⟨conn, fun x => ⟨rfl, Submodule.mem_map_of_mem (hv x)⟩, ?_⟩
  intro b x
  have hmem : (p₁ b - p₀ b) • (v₁ x - v₀ x) ∈ HsqN := by
    show _ ∈ H ^ 2 • (⊤ : Submodule T V)
    rw [pow_two]
    exact (Submodule.smul_assoc H H (⊤ : Submodule T V)).symm ▸
      Submodule.smul_mem_smul (hd b) (hv x)
  have hzero : HsqN.mkQ ((p₁ b - p₀ b) • (v₁ x - v₀ x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero HsqN).mpr hmem
  have hsplit : v₁ (b • x) - v₀ (b • x) =
      p₀ b • (v₁ x - v₀ x) + (p₁ b - p₀ b) • v₀ x +
        (p₁ b - p₀ b) • (v₁ x - v₀ x) := by
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
    simp only [smul_sub, sub_smul]
    abel
  show HsqN.mkQ (v₁ (b • x) - v₀ (b • x)) =
    p₀ b • HsqN.mkQ (v₁ x - v₀ x) + (p₁ b - p₀ b) • HsqN.mkQ (v₀ x)
  rw [hsplit, map_add, map_add, map_smul, map_smul, hzero, add_zero]

end

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The first-order difference over A takes
values in the ordinary conormal of the repeating-position map. On products
it satisfies Leibniz with scalars acting through the first position. For a
normalized pair of semilinear vertex evaluations in the common edge module,
the difference modulo H² lands in HV/H²V and satisfies the connection rule. -/
theorem integral_differential [Smooth f] (m r : ℕ+) :
    let p := fun (i : Fin 2) => coefficientMap N C.refines_refl
      (SimplexCategory.const (.mk 0) (.mk 1) i) (le_refl m) (le_refl r)
    let s := coefficientMap N C.refines_refl (SimplexCategory.σ (n := 0) 0) (le_refl m) (le_refl r)
    let H := RingHom.ker s
    (∃! d : C.coefficient 0 N m r →+ H.Cotangent,
      (∀ b, ∃ h : p 1 b - p 0 b ∈ H, d b = H.toCotangent ⟨p 1 b - p 0 b, h⟩) ∧
      (∀ z : A, d (algebraMap A _ z) = 0) ∧
      ∀ b c, d (b*c) = p 0 b • d c + p 0 c • d b) ∧
    ∀ (M : ModuleCat.{u} (C.coefficient 0 N m r)) (V : ModuleCat.{u} (C.coefficient 1 N m r))
      (vertex : ∀ i : Fin 2, M →ₛₗ[p i] V),
      let HN : Submodule (C.coefficient 1 N m r) V := H • ⊤
      let HsqN : Submodule (C.coefficient 1 N m r) V := H ^ 2 • ⊤
      (∀ x, vertex 1 x - vertex 0 x ∈ HN) →
      ∃ conn : M →+ V ⧸ HsqN,
        (∀ x, conn x = HsqN.mkQ (vertex 1 x - vertex 0 x) ∧ conn x ∈ HN.map HsqN.mkQ) ∧
        ∀ b x, conn (b • x) = p 0 b • conn x + (p 1 b - p 0 b) • HsqN.mkQ (vertex 0 x) := by
  intro p s H
  have hs (k : Fin 2) (b : C.coefficient 0 N m r) : s (p k b) = b :=
    DFunLike.congr_fun (coefficient_repeat_vertex N C m r k) b
  have hd (b : C.coefficient 0 N m r) : p 1 b - p 0 b ∈ H := by
    show s (p 1 b - p 0 b) = 0
    rw [map_sub, hs, hs, sub_self]
  obtain ⟨d, ⟨hval, hmul⟩, huniq⟩ := cotangent_difference (p 0) (p 1) H hd
  refine ⟨⟨d, ⟨hval, ?_, hmul⟩, fun e he => huniq e ⟨he.1, he.2.2⟩⟩, ?_⟩
  · intro z
    obtain ⟨h, he⟩ := hval (algebraMap A _ z)
    rw [he, Ideal.toCotangent_eq_zero]
    show p 1 (algebraMap A _ z) - p 0 (algebraMap A _ z) ∈ H ^ 2
    exact (sub_eq_zero.mpr ((coefficientMap_base N C m r 1 z).trans
      (coefficientMap_base N C m r 0 z).symm)) ▸ (H ^ 2).zero_mem
  · intro M V vertex
    exact module_cotangent_difference (p 0) (p 1) H hd (vertex 0) (vertex 1)

section

open CategoryTheory.Limits
open scoped TensorProduct

variable {R : Type u} [CommRing R]

private def quotientRings (F : System R) : ℕᵒᵖ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (R ⧸ F.level i.unop)
  map g := CommRingCat.ofHom (Ideal.Quotient.factor (F.anti (leOfHom g.unop)))
  map_id i := CommRingCat.hom_ext (Ideal.Quotient.factor_eq (S := F.level i.unop))
  map_comp g h := CommRingCat.hom_ext
    (Ideal.Quotient.factor_comp (F.anti (leOfHom g.unop)) (F.anti (leOfHom h.unop))).symm

private def quotientRingCone (F : System R) : Cone (quotientRings F) where
  pt := CommRingCat.of F.limit
  π :=
    { app := fun i => CommRingCat.ofHom ((Pi.evalRingHom (fun n => R ⧸ F.level n) i.unop).comp
        F.limit.subtype)
      naturality := fun {i j} g => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact (F.compat x (leOfHom g.unop)).symm }

private def quotientRingConeIsLimit (F : System R) : IsLimit (quotientRingCone F) where
  lift c :=
    let φ : c.pt →+* F.limit :=
      { toFun := fun x => ⟨fun n => c.π.app (op n) x,
          TauCeti.mem_ringTowerLimit.mpr (fun n => by
            have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
              (c.π.naturality (homOfLE (Nat.le_succ n)).op)) x
            exact h.symm)⟩
        map_zero' := Subtype.ext (funext fun n => map_zero (c.π.app (op n)).hom)
        map_one' := Subtype.ext (funext fun n => map_one (c.π.app (op n)).hom)
        map_add' := fun x y => Subtype.ext (funext fun n => map_add (c.π.app (op n)).hom x y)
        map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (c.π.app (op n)).hom x y) }
    CommRingCat.ofHom φ
  fac _ _ := rfl
  uniq c g hg := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Subtype.ext
    funext n
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg (op n))) x

private theorem sequence_module_limit_unique (K : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (V : ModuleCat.{u} R) (b : ∀ k, V ⟶ K.obj (op k))
    (hb : ∀ k (x : V), K.map (homOfLE (Nat.le_succ k)).op (b (k+1) x) = b k x) :
    ∃! h : V ⟶ limit K, ∀ k (x : V), limit.π K (op k) (h x) = b k x := by
  let c : Cone K :=
    ⟨V, NatTrans.ofOpSequence b (fun k => by
      show 𝟙 V ≫ b k = b (k+1) ≫ K.map (homOfLE (Nat.le_succ k)).op
      rw [Category.id_comp]
      apply ModuleCat.hom_ext
      exact LinearMap.ext (fun x => (hb k x).symm))⟩
  have hc (k : ℕ) (x : V) : limit.π K (op k) (limit.lift K c x) = b k x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (limit.lift_π c (op k))) x
  refine ⟨limit.lift K c, hc, fun g hg => ?_⟩
  apply limit.hom_ext
  intro j
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => (hg j.unop x).trans (hc j.unop x).symm)

private theorem system_finiteProjective_effective (F : System R)
    (hnil : ∀ k, RingHom.ker (F.step k) ≤ nilradical (R ⧸ F.level (k+1))) :
    let B := fun k => R ⧸ F.level k
    let π := fun k => (Pi.evalRingHom (fun j => B j) k).comp F.limit.subtype
    ∀ (M : ∀ k, ModuleCat.{u} (B k)) (t : ∀ k, M (k+1) ⟶ (ModuleCat.restrictScalars (F.step k)).obj (M k)),
      (∀ k, Module.Finite (B k) (M k) ∧ Module.Projective (B k) (M k)) →
      (∀ k, IsIso (((ModuleCat.extendRestrictScalarsAdj (F.step k)).homEquiv _ _).symm (t k))) →
      ∃ L : ModuleCat.{u} F.limit, Module.Finite F.limit L ∧ Module.Projective F.limit L ∧
        ∃ e : ∀ k, (ModuleCat.extendScalars (π k)).obj L ≅ M k, (∀ k (x : L),
          t k (((ModuleCat.extendRestrictScalarsAdj (π (k+1))).homEquiv _ _) (e (k+1)).hom x) =
            ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (e k).hom x) ∧
          ∀ (V : ModuleCat.{u} F.limit) (b : ∀ k, V ⟶ (ModuleCat.restrictScalars (π k)).obj (M k)),
            (∀ k (x : V), t k (b (k+1) x) = b k x) →
            ∃! h : V ⟶ L, ∀ k (x : V),
              ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (e k).hom (h x) = b k x := by
  intro B π M t hfin hcart
  let M' (k : ℕ) := (ModuleCat.restrictScalars (π k)).obj (M k)
  let t' (k : ℕ) : M' (k+1) ⟶ M' k :=
    ModuleCat.ofHom (X := M' (k+1)) (Y := M' k)
      { toFun := t k
        map_add' := map_add (t k).hom
        map_smul' := fun z x => by
          show (t k) (π (k+1) z • x) = π k z • (t k) x
          exact (map_smul (t k).hom (π (k+1) z) (show M (k+1) from x)).trans
            (congrArg (fun r : B k => r • (t k) x) (F.compat z (Nat.le_succ k))) }
  let K := Functor.ofOpSequence t'
  let L := limit K
  let Mstruct (k : ℕ) : Module (B k) (K.obj (op k)) := (M k).isModule
  have hscalar (k : ℕ) :
      letI := Mstruct k
      letI := (π k).toAlgebra
      IsScalarTower F.limit (B k) (K.obj (op k)) := by
    let _ : Module (B k) (K.obj (op k)) := Mstruct k
    let _ : Algebra F.limit (B k) := (π k).toAlgebra
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hstep (k : ℕ) : K.map (homOfLE (Nat.le_succ k)).op = t' k :=
    Functor.ofOpSequence_map_homOfLE_succ t' k
  have hd (k : ℕ) (x : K.obj (op (k+1))) : t k x = K.map (homOfLE (Nat.le_succ k)).op x := by
    rw [hstep]
    rfl
  have hflat (k : ℕ) : Module.Finite (B k) (M k) ∧ Module.Flat (B k) (M k) :=
    let _ := (hfin k).2
    ⟨(hfin k).1, Module.Flat.of_projective⟩
  obtain ⟨hLfinite, hLprojective, hL⟩ :=
    finiteProjective_limit_of_finiteFlat_of_isBaseChange (quotientRings F) (quotientRingCone F)
      (quotientRingConeIsLimit F) K Mstruct hscalar t hd
      (fun k => ⟨Ideal.Quotient.factor_surjective (F.anti (Nat.le_succ k)), hnil k⟩) (hfin 0) hflat
      (fun k => scalar_extension_tmul (F.step k) (t k) (hcart k))
  choose e he using hL
  let E (k : ℕ) : (ModuleCat.extendScalars (π k)).obj L ≅ M k := (e k).toModuleIso
  have hE (k : ℕ) (x : L) :
      ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (E k).hom x =
        limit.π K (op k) x :=
    (he k (1 : B k) x).trans (one_smul (B k) (show M k from limit.π K (op k) x))
  refine ⟨L, hLfinite, hLprojective, E, ?_, ?_⟩
  · intro k x
    rw [hE, hE, hd]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (limit.w K (homOfLE (Nat.le_succ k)).op)) x
  · intro V b hb
    let b' (k : ℕ) : V ⟶ K.obj (op k) := b k
    obtain ⟨g, hg, huniq⟩ := sequence_module_limit_unique K V b' (fun k x =>
      (hd k (b' (k+1) x)).symm.trans (hb k x))
    exact ⟨g, fun k x => (hE k _).trans (hg k x),
      fun g' hg' => huniq g' (fun k x => (hE k _).symm.trans (hg' k x))⟩

private theorem precision_step_nil [Smooth f] (hc : G.IsICrystalline) (k : ℕ) :
    let F := C.precisionSystem a N
    RingHom.ker (F.step k) ≤ nilradical ((C.envelope a N) ⧸ F.level (k+1)) := by
  intro F
  let m := k.succPNat
  let m' := (k+1).succPNat
  obtain ⟨ε, hs, hk, hp⟩ := pdEnvelope_residue C a
  have hu := augmentation_comp_quotient N C a m' m' ε hs hk hp
  have hl := augmentation_comp_quotient N C a m m ε hs hk hp
  have hf : (augmentation N C a m m).comp (F.step k) = augmentation N C a m' m' := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro y
    exact (DFunLike.congr_fun hl y).trans (DFunLike.congr_fun hu y).symm
  intro x hx
  apply mem_nilradical.mpr
  apply augmentation_nil N C a hc m' m' x
  apply RingHom.mem_ker.mpr
  exact (DFunLike.congr_fun hf x).symm.trans
    ((congrArg (augmentation N C a m m) (RingHom.mem_ker.mp hx)).trans (map_zero _))

end

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Effectivity on the cofinal tower of diagonal
precisions. The isomorphisms intertwine the given transition maps on all
elements of the lifted module and exhibit it as their inverse limit. -/
theorem finiteProjective_effective [Smooth f] (_hc : G.IsICrystalline) :
    let F := C.precisionSystem a N
    let B := fun k => (C.envelope a N) ⧸ F.level k
    let π := fun k => (Pi.evalRingHom (fun j => B j) k).comp F.limit.subtype
    ∀ (M : ∀ k, ModuleCat.{u} (B k)) (t : ∀ k, M (k+1) ⟶ (ModuleCat.restrictScalars (F.step k)).obj (M k)),
      (∀ k, Module.Finite (B k) (M k) ∧ Module.Projective (B k) (M k)) →
      (∀ k, IsIso (((ModuleCat.extendRestrictScalarsAdj (F.step k)).homEquiv _ _).symm (t k))) →
      ∃ L : ModuleCat.{u} F.limit, Module.Finite F.limit L ∧ Module.Projective F.limit L ∧
        ∃ e : ∀ k, (ModuleCat.extendScalars (π k)).obj L ≅ M k, (∀ k (x : L),
          t k (((ModuleCat.extendRestrictScalarsAdj (π (k+1))).homEquiv _ _) (e (k+1)).hom x) =
            ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (e k).hom x) ∧
          ∀ (V : ModuleCat.{u} F.limit) (b : ∀ k, V ⟶ (ModuleCat.restrictScalars (π k)).obj (M k)),
            (∀ k (x : V), t k (b (k+1) x) = b k x) →
            ∃! h : V ⟶ L, ∀ k (x : V),
              ((ModuleCat.extendRestrictScalarsAdj (π k)).homEquiv _ _) (e k).hom (h x) = b k x := by
  exact system_finiteProjective_effective (C.precisionSystem a N) (precision_step_nil N C a _hc)

section

open scoped TensorProduct ChangeOfRings

private theorem iso_app_of_sum_of_retractions {K : Type v} [Category.{w} K] [Preadditive K]
    {L : Type*} [Category L] [Preadditive L]
    {F F' : K ⥤ L} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    {ι : Type*} [Fintype ι] {P : K} (D : ι → K)
    (p : ∀ l, P ⟶ D l) (i : ∀ l, D l ⟶ P)
    (h : ∑ l, p l ≫ i l = 𝟙 P) [∀ l, IsIso (τ.app (D l))] : IsIso (τ.app P) := by
  let g (l : ι) := F'.map (p l) ≫ inv (τ.app (D l)) ≫ F.map (i l)
  refine ⟨⟨∑ l, g l, ?_, ?_⟩⟩
  · calc
      τ.app P ≫ ∑ l, g l = ∑ l, F.map (p l ≫ i l) := by
        rw [Preadditive.comp_sum]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [← Category.assoc, ← τ.naturality (p l), Category.assoc,
          IsIso.hom_inv_id_assoc, ← F.map_comp]
      _ = 𝟙 _ := by rw [← F.map_sum, h, F.map_id]
  · calc
      (∑ l, g l) ≫ τ.app P = ∑ l, F'.map (p l ≫ i l) := by
        rw [Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [g]
        rw [Category.assoc, Category.assoc, τ.naturality (i l),
          IsIso.inv_hom_id_assoc, ← F'.map_comp]
      _ = 𝟙 _ := by rw [← F'.map_sum, h, F'.map_id]

private theorem iso_app_projective_of_iso_regular
    {B : Type u} [CommRing B] {L : Type*} [Category L] [Preadditive L]
    {F F' : ModuleCat.{u} B ⥤ L} [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (P : ModuleCat.{u} B) [Module.Finite B P] [Module.Projective B P]
    [IsIso (τ.app (ModuleCat.of B B))] : IsIso (τ.app P) := by
  classical
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective B P
  let U := ModuleCat.of B (Fin n → B)
  let proj (j : Fin n) : U ⟶ ModuleCat.of B B := ModuleCat.ofHom (LinearMap.proj j)
  let incl (j : Fin n) : ModuleCat.of B B ⟶ U :=
    ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) j)
  have hu : ∑ j, proj j ≫ incl j = 𝟙 U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, proj, incl]
    exact LinearMap.sum_single_apply (fun _ : Fin n => B) x
  let _ : IsIso (τ.app U) := iso_app_of_sum_of_retractions τ (fun _ => ModuleCat.of B B) proj incl hu
  have hh : (∑ _ : Unit, ModuleCat.ofHom i ≫ ModuleCat.ofHom p) = 𝟙 P := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact ModuleCat.hom_ext hi
  exact iso_app_of_sum_of_retractions τ (fun _ : Unit => U) (fun _ => ModuleCat.ofHom i)
    (fun _ => ModuleCat.ofHom p) hh

private theorem scalar_square_comparison {A₁ A₂ B₁ B₂ : Type u}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    (i : A₁ →+* B₁) (q : A₁ →+* A₂) (p : B₁ →+* B₂) (j : A₂ →+* B₂)
    (h : p.comp i = j.comp q) :
    ∃ κ : ModuleCat.restrictScalars.{u} i ⋙ ModuleCat.extendScalars q ⟶
        ModuleCat.extendScalars p ⋙ ModuleCat.restrictScalars j,
      ∀ (M : ModuleCat.{u} B₁) (x : M),
        κ.app M ((1 : A₂) ⊗ₜ[A₁,q] (x : (ModuleCat.restrictScalars i).obj M)) =
          ((1 : B₂) ⊗ₜ[B₁,p] x : (ModuleCat.extendScalars p).obj M) := by
  let V := ModuleCat.restrictScalars.{u} i
  let W := ModuleCat.extendScalars.{u,u,u} p ⋙ ModuleCat.restrictScalars j
  let s : ModuleCat.restrictScalars.{u} p ⋙ V ≅
      ModuleCat.restrictScalars j ⋙ ModuleCat.restrictScalars q :=
    (ModuleCat.restrictScalarsComp i p).symm ≪≫ ModuleCat.restrictScalarsComp' q j _ h
  let adj := (ModuleCat.extendRestrictScalarsAdj q).whiskerRight (ModuleCat.{u} B₁)
  let η : V ⟶ W ⋙ ModuleCat.restrictScalars q :=
    Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj p).unit V ≫
      Functor.whiskerLeft (ModuleCat.extendScalars p) s.hom
  let κ := (adj.homEquiv V W).symm η
  refine ⟨κ, fun M x => ?_⟩
  have hh := (adj.homEquiv V W).apply_symm_apply η
  rw [Adjunction.homEquiv_unit] at hh
  have hm := NatTrans.congr_app hh M
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) x

private def restrict_regular_iso (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] :
    (ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T) ≅ ModuleCat.of S T :=
  (AddEquiv.toLinearEquiv
    (M := ↑((ModuleCat.restrictScalars (algebraMap S T)).obj (ModuleCat.of T T))) (M₂ := T)
    (by rfl) (fun s x => (Algebra.smul_def s (show T from x)).symm)).toModuleIso

private theorem extend_scalars_additive {S T : Type u} [CommRing S] [CommRing T] (p : S →+* T) :
    (ModuleCat.extendScalars.{u,u,u} p).Additive := by
  constructor
  intro U V f g
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  show (ModuleCat.extendScalars p).map (f + g) ((1 : T) ⊗ₜ[S,p] x) =
    (ModuleCat.extendScalars p).map f ((1 : T) ⊗ₜ[S,p] x) +
      (ModuleCat.extendScalars p).map g ((1 : T) ⊗ₜ[S,p] x)
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.ExtendScalars.map_tmul]
  let _ : Module S T := Module.compHom T p
  exact TensorProduct.tmul_add (1 : T) (f x) (g x)

private theorem completedReduction_base_square [Smooth f] (hc : G.IsICrystalline) :
    let B := C.completedEnvelope a N
    let D := C.completedPD a
    (C.completedReduction a N).comp (algebraMap A B) =
      (algebraMap (A ⧸ G.I) D).comp (Ideal.Quotient.mk G.I) := by
  intro B D
  obtain ⟨e, he⟩ := C.completed_fibre a N hc
  apply RingHom.ext
  intro z
  have h := Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A ⧸ G.I) (B := B) z
  exact (he (algebraMap A B z)).symm.trans
    ((congrArg e h.symm).trans (e.commutes (Ideal.Quotient.mk G.I z)))

private theorem completed_scalar_comparison [Smooth f] (hc : G.IsICrystalline) :
    let B := C.completedEnvelope a N
    let D := C.completedPD a
    let Vr := ModuleCat.restrictScalars.{u} (algebraMap A B)
    let Wr := ModuleCat.extendScalars.{u,u,u} (C.completedReduction a N) ⋙
      ModuleCat.restrictScalars (algebraMap (A ⧸ G.I) D)
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    ∃ τ : (Vr ⋙ S) ⋙ derivedReduction G ⟶ Wr ⋙ T, IsIso (τ.app (ModuleCat.of B B)) := by
  intro B D Vr Wr S T
  let q := Ideal.Quotient.mk G.I
  let i := algebraMap A B
  let p := C.completedReduction a N
  let j := algebraMap (A ⧸ G.I) D
  have hs : p.comp i = j.comp q := completedReduction_base_square N C a hc
  obtain ⟨κ, hκ⟩ := scalar_square_comparison i q p j hs
  let F := ModuleCat.extendScalars.{u,u,u} q
  let _ : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let DE := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q
  let S₀ := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let comparison : S ⋙ derivedReduction G ⟶ F ⋙ T :=
    Functor.whiskerLeft S₀ DE.comparison ≫ Functor.whiskerRight
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom DerivedCategory.Q
  let τ : (Vr ⋙ S) ⋙ derivedReduction G ⟶ Wr ⋙ T :=
    Functor.whiskerLeft Vr comparison ≫ Functor.whiskerRight κ T
  let U := ModuleCat.of B B
  let eA : Vr.obj U ≅ ModuleCat.of A B := restrict_regular_iso A B
  let eP : (ModuleCat.extendScalars p).obj U ≅ ModuleCat.of D D :=
    let _ := p.toAlgebra
    (TensorProduct.AlgebraTensorModule.rid B D D).toModuleIso
  let eD : Wr.obj U ≅ ModuleCat.of (A ⧸ G.I) D :=
    (ModuleCat.restrictScalars j).mapIso eP ≪≫ restrict_regular_iso (A ⧸ G.I) D
  let k := (C.tensorMap_exists a N).exists.choose
  have hk : κ.app U ≫ eD.hom = F.map eA.hom ≫ k := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h : k ((1 : A ⧸ G.I) ⊗ₜ[A,q] eA.hom x) = p x :=
      (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply k (eA.hom x)).symm.trans
        ((C.tensorMap_exists a N).exists.choose_spec x)
    calc
      (κ.app U ≫ eD.hom) ((1 : A ⧸ G.I) ⊗ₜ[A,q] x) =
          eD.hom (κ.app U ((1 : A ⧸ G.I) ⊗ₜ[A,q] x)) := rfl
      _ = eD.hom ((1 : D) ⊗ₜ[B,p] x) := congrArg eD.hom (hκ U x)
      _ = p x := mul_one (p x)
      _ = k ((1 : A ⧸ G.I) ⊗ₜ[A,q] eA.hom x) := h.symm
      _ = (F.map eA.hom ≫ k) ((1 : A ⧸ G.I) ⊗ₜ[A,q] x) := rfl
  have hn : (derivedReduction G).map (S.map eA.hom) ≫ comparison.app (ModuleCat.of A B) =
      comparison.app (Vr.obj U) ≫ T.map (F.map eA.hom) := comparison.naturality eA.hom
  have hbase : τ.app U ≫ T.map eD.hom =
      (derivedReduction G).map (S.map eA.hom) ≫ C.derivedFibreMap a N := by
    have horig : comparison.app (ModuleCat.of A B) ≫ T.map k = C.derivedFibreMap a N :=
      Category.assoc _ _ _
    rw [← horig]
    show (comparison.app (Vr.obj U) ≫ T.map (κ.app U)) ≫ T.map eD.hom =
      (derivedReduction G).map (S.map eA.hom) ≫ comparison.app (ModuleCat.of A B) ≫ T.map k
    rw [Category.assoc, ← T.map_comp, hk, T.map_comp, ← Category.assoc, ← hn, Category.assoc]
  let _ := C.derivedFibreMap_isIso a N hc
  exact ⟨τ, IsIso.of_isIso_fac_right hbase⟩

end

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On a completed chart the derived fibre of a
finite projective coefficient is its ordinary extension to the completed PD
envelope, placed in degree zero. -/
theorem projective_derived_fibre [Smooth f] (_hc : G.IsICrystalline)
    (M : ModuleCat.{u} (C.completedEnvelope a N))
    [Module.Finite (C.completedEnvelope a N) M] [Module.Projective (C.completedEnvelope a N) M] :
    let B := C.completedEnvelope a N
    let D := C.completedPD a
    let V := (ModuleCat.restrictScalars (algebraMap A B)).obj M
    let W := (ModuleCat.extendScalars (C.completedReduction a N)).obj M
    Nonempty ((derivedReduction G).obj ((DerivedCategory.singleFunctor _ 0).obj V) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars (algebraMap (A ⧸ G.I) D)).obj W)) := by
  intro B D V W
  obtain ⟨τ, hτ⟩ := completed_scalar_comparison N C a _hc
  let _ : (derivedReduction G).Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)).additive
  let _ := extend_scalars_additive (C.completedReduction a N)
  let _ : IsIso (τ.app M) := iso_app_projective_of_iso_regular τ M
  exact ⟨asIso (τ.app M)⟩

end DiagonalChart

section Reduction
open Crystalline
variable {f} (C : DiagonalChart f)
variable (S : CrisBase (botDPRing (A ⧸ G.I)))

attribute [local instance] CrystalSpace.smooth

section
variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The residue maps from the prismatic chart
sections to the PD thickening, via ordinary PD reduction. -/
def FibreTest.scalar (t : FibreTest B C S ρ) :
    (PrismaticOpen.crystalRings B.toBase B.normalization).obj (op t.site) →+* t.tuple.thick.B :=
  let φ := t.tuple.lift.toRingHom.comp (C.reduction t.tuple.degree.len B.normalization)
  (Ideal.Quotient.lift _ φ (fun _ hx => t.compatible.2.2 hx)).comp (Scheme.ΓSpecIso _).hom.hom

/-- The scalar map on a section represented by an envelope element. -/
theorem FibreTest.scalar_apply (t : FibreTest B C S ρ)
    (x : C.envelope t.tuple.degree.len B.normalization) :
    t.scalar ((Scheme.ΓSpecIso (CommRingCat.of (C.coefficient t.tuple.degree.len
      B.normalization t.tuple.m t.tuple.r))).inv (Ideal.Quotient.mk _ x)) =
      t.tuple.lift (C.reduction t.tuple.degree.len B.normalization x) := by
  have h (R : CommRingCat.{u}) (y : R) :
      (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv y) = y :=
    congrArg (fun k => k y) (Scheme.ΓSpecIso R).inv_hom_id
  let φ := t.tuple.lift.toRingHom.comp (C.reduction t.tuple.degree.len B.normalization)
  exact congrArg (Ideal.Quotient.lift (C.precisionIdeal t.tuple.degree.len B.normalization
    t.tuple.m t.tuple.r) φ (fun _ hx => t.compatible.2.2 hx))
    (h (CommRingCat.of (C.coefficient t.tuple.degree.len B.normalization
      t.tuple.m t.tuple.r)) (Ideal.Quotient.mk _ x))

end

variable {N C S} {ρ : S.R ≃+* Γ(X, C.U)}

local notation "bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal f N)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The affine crystalline realization compares
evaluation on every list of lifts. Its isomorphisms commute with morphisms
of thickenings and substitutions of lists, in particular with edge transport. -/
@[expose] def AffineReduction [Smooth f]
    [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R] (F : bundle) (ρ : S.R ≃+* Γ(X, C.U)) (E : Crystal S) :=
  { value : ∀ t : FibreTest (N.space f) C S ρ,
    (ModuleCat.extendScalars t.scalar).obj (F.obj.obj (op t.site)) ≅ E.value t.tuple.thick //
    ∀ (s t : FibreTest (N.space f) C S ρ) (p : t.site ⟶ s.site) (q : s.tuple.thick ⟶ t.tuple.thick)
      (_h : t.scalar.comp ((PrismaticOpen.crystalRings f N).map p.op).hom =
        q.hom.toRingHom.comp s.scalar) (x : F.obj.obj (op s.site)),
    ((ModuleCat.extendRestrictScalarsAdj t.scalar).homEquiv _ _ (value t).hom) (F.obj.map p.op x) =
      E.obj.map q.op.op (((ModuleCat.extendRestrictScalarsAdj s.scalar).homEquiv _ _ (value s).hom) x) }

namespace AffineCharts

section
open ChartDescent
variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

/-- The scalar map on a fibre test is evaluation of the same list on its thickening. -/
private theorem points_scalar (T : Cris S) :
    points (B := B) (C := C) (S := S) (ρ := ρ) FibreTest.site FibreTest.scalar T =
      pt (T := T) (ρ := ρ) (C := C) := by
  funext s
  let φ := s.raw.tuple.lift.toRingHom.comp (C.reduction s.a.len B.normalization)
  have hφ : Ideal.Quotient.lift (C.precisionIdeal s.a.len B.normalization s.m s.r)
      φ (fun _ hx => s.raw.compatible.2.2 hx) = s.value := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    exact congrArg (fun k : (C.pdEnvelope s.a.len).object ⟶ T.B =>
      k.toRingHom (C.reduction s.a.len B.normalization x))
      (LiftedChart.lift_mk (B := B) (C := C) (S := S) (m := s.m) (r := s.r) s.k)
  exact congrArg (fun g : C.coefficient s.a.len B.normalization s.m s.r →+* T.B =>
    Point.mk (R := PrismaticOpen.crystalRings B.toBase B.normalization)
      (B := CommRingCat.of T.B) (op s.site) (g.comp (Scheme.ΓSpecIso _).hom.hom)) hφ

end

end AffineCharts

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On each affine open the reduction is a finite
projective GB crystal. On every smooth framed presentation it has an integrable
pd quasi-nilpotent connection, with the specified values on all factorial levels. -/
theorem affine_reduction_exists [Smooth f]
    [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R] (_hc : G.IsICrystalline) (F : bundle) (ρ : S.R ≃+* Γ(X, C.U))
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (A ⧸ G.I)) S.R) = openScalars f C.U) :
    ∃ E : Crystal S, Nonempty (AffineReduction F ρ E) ∧
      (∀ T : Cris S, Module.Finite T.B (E.value T) ∧ Module.Projective T.B (E.value T)) ∧
      ∀ (T : CrystalPresentation S) (frame : T.Frame), ∃ M : CrystalMIC frame,
        ∃ e : ∀ n, M.system.level n ≃ₗ[(T.fiber n).B] E.value (T.fiber n),
          ∀ n x, ((e n).toLinearMap.rTensor (T.fiber n).Omega) (M.connection.eval n x) =
            E.connection (T.fiber n) (e n (M.system.proj n x)) := by
  obtain ⟨E, hE, hfin⟩ := AffineCharts.existence (B := N.space f) (C := C)
    (S := S) (ρ := ρ) FibreTest.site FibreTest.scalar hρ
    (AffineCharts.points_scalar (B := N.space f) (C := C) (S := S) (ρ := ρ)) F.property.2
  refine ⟨E, hE, hfin, fun T frame => ?_⟩
  obtain ⟨e, i, _, hi, _⟩ := crystals_equiv_integrable_connections T frame
  exact ⟨e.functor.obj E, i E, hi E⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. An affine crystalline realization is unique
up to the unique isomorphism respecting the evaluation isomorphisms. -/
theorem affine_reduction_unique [Smooth f]
    [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R] (_hc : G.IsICrystalline) (F : bundle) (ρ : S.R ≃+* Γ(X, C.U))
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (A ⧸ G.I)) S.R) = openScalars f C.U)
    {E E' : Crystal S} (P : AffineReduction F ρ E) (P' : AffineReduction F ρ E') :
    ∃! e : E ≅ E', ∀ t : FibreTest (N.space f) C S ρ, (P.1 t).hom ≫
      e.hom.hom.app (op (op t.tuple.thick)) = (P'.1 t).hom := by
  exact AffineCharts.uniqueness (B := N.space f) (C := C) (S := S) (ρ := ρ)
    FibreTest.site FibreTest.scalar hρ
    (AffineCharts.points_scalar (B := N.space f) (C := C) (S := S) (ρ := ρ)) F.property.2 P P'

section Factorial
open ChartDescent
variable [Smooth f] [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R]
local notation "R" => unopUnop _ ⋙ Cris.structureFunctor (S := S)

private def finiteCrystals (S : CrisBase (botDPRing (A ⧸ G.I)))
    [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R] : ObjectProperty (Crystal S) :=
  fun E => ∀ T : Cris S, Module.Finite T.B (E.value T) ∧ Module.Projective T.B (E.value T)

private theorem crystal_cartesian (E : (finiteCrystals S).FullSubcategory) :
    FiniteCartesian (R) E.obj.obj :=
  ⟨fun Y => E.property Y.unop.unop, fun {_ _} q =>
    (congrArg IsIso (chartPullback_eq (R) E.obj.obj q)).mpr (E.obj.property q.unop.unop)⟩

private def finiteCrystalOf {M : PresheafOfModulesOfCommRing.{u} (R)}
    (hM : FiniteCartesian (R) M) : (finiteCrystals S).FullSubcategory :=
  ⟨⟨M, fun {_ _} q => by
    have h := hM.2 q.op.op
    rw [chartPullback_eq] at h
    exact h⟩, fun T => hM.1 (op (op T))⟩

end Factorial

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Finite projective GB crystals are equivalent
to finite projective stratifications on all factorial quotients of the PD
diagonals of an affine presentation. The functor is evaluation on those
thickenings. It takes every arrow and every horizontal morphism to its
actual restriction. The equivalence is on the special fibre for arbitrary I. -/
theorem affine_special_fibre_equivalence [Smooth f]
    [Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R] (_N : Normalization G) (_hc : G.IsICrystalline)
    (ρ : S.R ≃+* Γ(X, C.U))
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (A ⧸ G.I)) S.R) = openScalars f C.U) :
    let J := SimplexCategory × ℕ+ᵒᵈ
    let D := fun i : J => C.pdEnvelope i.1.len
    let P : ObjectProperty (Crystal S) := fun E =>
      ∀ T : Cris S, Module.Finite T.B (E.value T) ∧ Module.Projective T.B (E.value T)
    ∃ (V : J ⥤ Cris S) (π : ∀ i, (D i).object ⟶ (V.obj i).B),
      (∀ i, let n := OrderDual.ofDual i.2
        Function.Surjective (π i).toRingHom ∧
        RingHom.ker (π i).toRingHom = truncationIdeal (D i).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n ∧
        (π i).toRingHom.comp (D i).structureMap.toRingHom = algebraMap (botDPRing (A ⧸ G.I)) (V.obj i).B ∧
        (ρ.toRingHom.comp (V.obj i).augmentation.toRingHom).comp
          ((π i).toRingHom.comp (D i).algebraMap.toRingHom) =
            MvPolynomial.eval₂Hom (openScalars f C.U) (fun x => x.2.val)) ∧
      (∀ {i j : J} (t : i ⟶ j) (x : Fin (i.1.len+1) × C.V),
        (V.map t).hom ((π i).toRingHom ((D i).algebraMap.toRingHom (MvPolynomial.X x))) =
          (π j).toRingHom ((D j).algebraMap.toRingHom (MvPolynomial.X (t.1.toOrderHom x.1, x.2)))) ∧
      let R := unopUnop _ ⋙ Cris.structureFunctor (S := S)
      let Q : ObjectProperty _ := FiniteCartesian (V.op.op ⋙ R)
      let coeff (E : P.FullSubcategory) : PresheafOfModulesOfCommRing.{u} R := E.obj.obj
      ∃ e : P.FullSubcategory ≌ Q.FullSubcategory,
        Nonempty (e.functor ⋙ Q.ι ≅ P.ι ⋙ ObjectProperty.ι (IsCrystal (S := S)) ⋙
          PresheafOfModules.pushforward₀OfCommRingCat V.op R) ∧
        Q.IsMonoidal ∧ ∀ E₁ E₂ : P.FullSubcategory, ∃ E : P.FullSubcategory,
          Nonempty (coeff E ≅ coeff E₁ ⊗ coeff E₂) := by
  obtain ⟨V, π, hπ, hmap, hV, trivialize⟩ :=
    FactorialCharts.presentation (B := _N.space f) (C := C) (S := S) (ρ := ρ) hρ
  let R := unopUnop _ ⋙ Cris.structureFunctor (S := S)
  let U : (finiteCrystals S).FullSubcategory ⥤ PresheafOfModulesOfCommRing.{u} R :=
    (finiteCrystals S).ι ⋙ ObjectProperty.ι (IsCrystal (S := S))
  have : U.Full := ⟨fun {_ _} g => ⟨ObjectProperty.homMk (ObjectProperty.homMk g), rfl⟩⟩
  have : U.Faithful := ⟨fun {_ _ _ _} h => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)⟩
  obtain ⟨e, he⟩ := restriction_equiv V.op R U (fun E => crystal_cartesian E) (by
    intro M
    obtain ⟨E, hE, i⟩ := ChartDescent.extend_of_trivial V.op R M.property (by
      intro Y F _
      exact trivialize Y.unop.unop F)
    exact ⟨finiteCrystalOf (S := S) hE, i⟩)
  refine ⟨V, π, hπ, hmap, e, he, finiteCartesian_isMonoidal _, fun E L => ?_⟩
  exact ⟨finiteCrystalOf (S := S) (finiteCartesian_tensor R (crystal_cartesian E)
    (crystal_cartesian L)), ⟨Iso.refl _⟩⟩

end Reduction

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Effectivity ingredient in the proof.
Restriction of finite projective cartesian systems on the joint diagram
to the positive powers and to the completed charts gives equivalences. -/
theorem adic_lifts [Smooth f] (_hc : G.IsICrystalline) :
    let J := (DiagonalChart f × SimplexCategory) × (WithTop ℕ+)ᵒᵈ
    let B := fun i : J => i.1.1.completedEnvelope i.1.2.len N
    let P : ObjectProperty Jᵒᵖ := fun j => (OrderDual.ofDual j.unop.2) ≠ ⊤
    let Q : ObjectProperty Jᵒᵖ := fun j => (OrderDual.ofDual j.unop.2) = ⊤
    ∃ (R : (Jᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}) (π : ∀ i : J, B i →+* R.obj (op (op i))),
      (∀ i, Function.Surjective (π i)) ∧
      (∀ i, (OrderDual.ofDual i.2) = ⊤ → RingHom.ker (π i) = ⊥) ∧
      (∀ (i : J) (k : ℕ+), (OrderDual.ofDual i.2) = (k : WithTop ℕ+) →
        RingHom.ker (π i) = (G.I.map (algebraMap A (B i))) ^ k.val) ∧
      (∀ {i j : J} (t : i ⟶ j), ((R.map t.op.op).hom).comp (π i) =
        (π j).comp (DiagonalChart.completedMap N (leOfHom t.1.1) t.1.2)) ∧
      ∀ T ∈ ({P, Q} : Set (ObjectProperty Jᵒᵖ)),
        ∃ e : (ObjectProperty.FullSubcategory (FiniteCartesian R)) ≌ (ObjectProperty.FullSubcategory (FiniteCartesian (T.ι.op ⋙ R))),
          Nonempty (e.functor ⋙ (ObjectProperty.ι (FiniteCartesian (T.ι.op ⋙ R))) ≅
            (ObjectProperty.ι (FiniteCartesian R)) ⋙ PresheafOfModules.pushforward₀OfCommRingCat T.ι R) := by
  exact ⟨AdicDiagram.system f N, AdicDiagram.projection f N,
    AdicDiagram.projection_surjective f N, AdicDiagram.ker_top f N, AdicDiagram.ker_finite f N,
    fun {_ _} t => AdicDiagram.projection_natural f N t, AdicDiagram.restriction f N⟩

/-- Paper: Complete Example II.3.4.2.2, p. 185. On the integral affine line the component
of the connection with matrix dT is derivative plus identity. Its iterates on
the generator never become divisible by 2. -/
theorem line_nonconvergent :
    let θ := fun p : Polynomial ℤ => Polynomial.derivative p + p
    (∀ k, θ^[k] 1 = 1) ∧ ∀ k, ¬ ∃ p : Polynomial ℤ, θ^[k] 1 = 2 • p := by
  intro θ
  have hone (k : ℕ) : θ^[k] (1 : Polynomial ℤ) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      show Polynomial.derivative (1 : Polynomial ℤ) + 1 = 1
      rw [Polynomial.derivative_one, zero_add]
  refine ⟨hone, ?_⟩
  rintro k ⟨p, hp⟩
  have h := congrArg (Polynomial.evalRingHom (0 : ℤ)) ((hone k).symm.trans hp)
  simp only [two_smul, map_one, map_add] at h
  omega

namespace IntegralLine
open Crystalline
section
variable {R : Type} [CommRing R] (K : Type) [CommRing K] [Algebra (botDPRing R) K]
local notation "A₀" => botDPRing R

private def base : CrisBase (A₀) where
  R := K
  extends_pd := by
    let a := algebraMap (A₀) K
    have hb : (A₀).ideal.map a = ⊥ := Ideal.map_bot
    exact (by rw [hb]; exact ⟨_, AffineCharts.isDPMorphism_bot (botDPRing K) a⟩ :
      ∃ δ : DividedPowers ((A₀).ideal.map a), (A₀).dividedPowers.IsDPMorphism δ a)

private def self : Cris (base (R := R) K) where
  B := botDPRing K
  alg := (inferInstance : Algebra (A₀) K)
  compatible := by
    let a : (A₀) →+* (botDPRing K) := algebraMap (A₀) K
    let T := botDPRing K
    have he : T.ideal + (A₀).ideal.map a = T.ideal :=
      (congrArg (fun I : Ideal T => T.ideal + I) (Ideal.map_bot (f := a))).trans (add_zero _)
    exact (by rw [he]; exact ⟨T.dividedPowers, AffineCharts.isDPMorphism_bot T a,
      (DividedPowers.DPMorphism.id _).isDPMorphism⟩ :
      ∃ δ : DividedPowers (T.ideal + (A₀).ideal.map a),
        (A₀).dividedPowers.IsDPMorphism δ a ∧ T.dividedPowers.IsDPMorphism δ (RingHom.id _))
  augmentation := AlgHom.id (A₀) K
  surjective := Function.surjective_id
  ker_eq := RingHom.ker_coe_equiv (RingEquiv.refl K)
  bounded := ⟨1, 1, by
    rw [PNat.one_coe, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
    rfl⟩
end

private theorem nontrivial_conormal {R : Type} [CommRing R] {H : Ideal R} {x : H}
    (hx : H.toCotangent x ≠ 0) : Nontrivial R := by
  by_contra! h
  exact hx ((congrArg H.toCotangent (Subsingleton.elim x 0)).trans (map_zero _))

private theorem nontrivial_unit {R T : Type} [CommRing R] [CommRing T] [Nontrivial T]
    (a : R →+* T) (M : ModuleCat.{0} T)
    (i : (ModuleCat.extendScalars a).obj (ModuleCat.of R R) ≅ M) : Nontrivial M := by
  let _ := a.toAlgebra
  let _ : Module R T := Module.compHom T a
  let e : (ModuleCat.extendScalars a).obj (ModuleCat.of R R) ≅ ModuleCat.of T T :=
    (TensorProduct.AlgebraTensorModule.rid R T T).toModuleIso
  exact (e.symm ≪≫ i).toLinearEquiv.injective.nontrivial

private theorem prism :
    ∃ (G : GlobalPrism ℤ) (_ : Normalization G), G.I = ⊥ ∧ G.IsICrystalline := by
  obtain ⟨G, _, hI, hb, _, hj⟩ := crystallineGlobalPrism_exists
  let e := (Ideal.quotEquivOfEq hI).trans (RingEquiv.quotientBot ℤ)
  let N : Normalization G :=
    { bounded := hb
      noetherian := inferInstance
      complete := by rw [hI]; infer_instance
      principal := Or.inl hI
      torsionFree := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
      adams_I := fun _ _ => by rw [hI, Ideal.map_bot]
      d := fun p => p.val
      generates := fun p => (hj p).1.symm
      residue := fun p => map_natCast (Ideal.Quotient.mk _) _ }
  refine ⟨G, N, hI, fun r _ => Set.finite_empty.subset ?_⟩
  exact fun p hp => (hp ((hj p).1.le.trans le_sup_left)).elim

private theorem unit_evaluation {G : GlobalPrism ℤ} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I))) [Smooth g] (N : Normalization G)
    (hc : G.IsICrystalline) (C : DiagonalChart g)
    (S : CrisBase (botDPRing (ℤ ⧸ G.I))) [Algebra.FiniteType (botDPRing (ℤ ⧸ G.I)) S.R]
    (ρ : S.R ≃+* Γ(Y, C.U)) (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (ℤ ⧸ G.I)) S.R) =
      openScalars g C.U) (T : Cris S) [Nontrivial T.B] :
    ∃ F : (PrismaticOpen.IsBundleCrystal g N).FullSubcategory,
      F.obj = PresheafOfModules.unit _ ∧ Nonempty (CoefficientSheaf F) ∧
      ∃ (E : Crystal S) (t : FibreTest (N.space g) C S ρ), Nonempty (AffineReduction F ρ E) ∧
        t.tuple.degree.len = 1 ∧ Nontrivial (E.value t.tuple.thick) := by
  let F : (PrismaticOpen.IsBundleCrystal g N).FullSubcategory :=
    ⟨PresheafOfModules.unit _, (PrismaticOpen.unit_isBundleCrystal g N).1⟩
  refine ⟨F, rfl, ⟨⟨PrismaticOpen.structureModules g N, Iso.refl _, fun _ _ _ => rfl⟩⟩, ?_⟩
  obtain ⟨E, ⟨P⟩, _⟩ := affine_reduction_exists (C := C) hc F ρ hρ
  obtain ⟨s, hs⟩ := AffineCharts.edge_test (B := N.space g) (C := C) (S := S) (ρ := ρ) hρ T
  have : Nontrivial s.raw.tuple.thick.B := inferInstanceAs (Nontrivial T.B)
  exact ⟨E, s.raw, ⟨P⟩, hs, nontrivial_unit s.raw.scalar _ (P.val s.raw)⟩
end IntegralLine

/-- Paper: Complete Example II.3.4.2.2, p. 185. On the integral affine line the unit crystal
is nonzero and its vertex maps differ at second precision. The second
divided power of their difference gives a nonzero 2-torsion conormal class. -/
theorem unit_transport_witness :
    ∃ (G : GlobalPrism ℤ) (N : Normalization G) (e : (ℤ ⧸ G.I) ≃+* ℤ),
      G.I = ⊥ ∧ G.IsICrystalline ∧
      let f := Spec.map (CommRingCat.ofHom ((Polynomial.C : ℤ →+* Polynomial ℤ).comp e.toRingHom))
      ∃ hs : Smooth f, letI := hs
        PrismaticOpen.IsBundleCrystal f N (PresheafOfModules.unit _) ∧
        PrismaticOpen.IsIConnection f N (PresheafOfModules.unit _) ∧
        ∃ C : DiagonalChart f, C.U = ⊤ ∧ Nontrivial (C.completedPD 1) ∧
          (let D := C.pdEnvelope 1
           let H := RingHom.ker (DiagonalChart.completedPDMap C.refines_refl (SimplexCategory.σ (n := 0) 0))
           ∃ v : C.V, C.V = {v.val} ∧
             let t := fun i : Fin 2 => D.algebraMap.toRingHom (MvPolynomial.X (i,v))
             let z := (pdSystem D.object.dividedPowers).of (D.object.dividedPowers.dpow 2 (t 1 - t 0))
             ∃ hz : z ∈ H, H.toCotangent ⟨z,hz⟩ ≠ 0 ∧ (2 : ℕ) • H.toCotangent ⟨z,hz⟩ = 0) ∧
          DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 0)
            (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ≠
          DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 1)
            (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ∧
          ∃ (S : CrisBase (Crystalline.botDPRing (ℤ ⧸ G.I)))
            (hS : Algebra.FiniteType (Crystalline.botDPRing (ℤ ⧸ G.I)) S.R), letI := hS
            ∃ (ρ : S.R ≃+* Γ(Spec (CommRingCat.of (Polynomial ℤ)), C.U)) (F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory),
              ρ.toRingHom.comp (algebraMap (Crystalline.botDPRing (ℤ ⧸ G.I)) S.R) = openScalars f C.U ∧
              F.obj = PresheafOfModules.unit _ ∧ Nonempty (CoefficientSheaf F) ∧
              ∃ (E : Crystal S) (t : FibreTest (N.space f) C S ρ), Nonempty (AffineReduction F ρ E) ∧
                t.tuple.degree.len = 1 ∧ Nontrivial (E.value t.tuple.thick) := by
  classical
  obtain ⟨G, N, hI, hc⟩ := IntegralLine.prism
  let e := (Ideal.quotEquivOfEq hI).trans (RingEquiv.quotientBot ℤ)
  let g := IntegralLine.lineMap e
  let C := IntegralLine.lineChart e
  have hs : Smooth g := IntegralLine.lineSmooth e
  obtain ⟨h₁, h₂⟩ := PrismaticOpen.unit_isBundleCrystal g N
  obtain ⟨hz, hd⟩ := IntegralLine.line_classes e N hI
  refine ⟨G, N, e, hI, hc, hs, h₁, h₂, C, rfl, ?_, hz, hd, ?_⟩
  · obtain ⟨_, _, _, hn, _⟩ := hz
    exact IntegralLine.nontrivial_conormal hn
  · let a := (Polynomial.C : ℤ →+* Polynomial ℤ).comp e.toRingHom
    let : Algebra (Crystalline.botDPRing (ℤ ⧸ G.I)) (Polynomial ℤ) := a.toAlgebra
    let S := IntegralLine.base (R := ℤ ⧸ G.I) (Polynomial ℤ)
    have ht : (Polynomial.C : ℤ →+* Polynomial ℤ).FiniteType :=
      (RingHom.finiteType_algebraMap (A := ℤ) (B := Polynomial ℤ)).mpr inferInstance
    have hS : Algebra.FiniteType (Crystalline.botDPRing (ℤ ⧸ G.I)) S.R :=
      ht.comp (RingHom.FiniteType.of_surjective e.toRingHom e.surjective)
    let ρ : S.R ≃+* Γ(Spec (CommRingCat.of (Polynomial ℤ)), C.U) := IntegralLine.lineSections.symm
    have hρ : ρ.toRingHom.comp (algebraMap (Crystalline.botDPRing (ℤ ⧸ G.I)) S.R) =
        openScalars g C.U := RingHom.ext fun x => (IntegralLine.lineScalars e x).symm
    let T : Cris S := IntegralLine.self (R := ℤ ⧸ G.I) (Polynomial ℤ)
    have : Nontrivial T.B := inferInstanceAs (Nontrivial (Polynomial ℤ))
    obtain ⟨F, hF, hE⟩ := IntegralLine.unit_evaluation g N hc C S ρ hρ T
    exact ⟨S, hS, ρ, F, hρ, hF, hE⟩

/-- Paper: Complete Example II.3.4.2.3, p. 185. A finite étale cover gives a sheaf of
finite étale algebras with cartesian transitions. At each whole chart,
scalar extension by the actual augmentation recovers the sections of the
cover on the inverse image of its residual affine open. -/
theorem finiteEtale_crystal [Smooth f] (_hc : G.IsICrystalline)
    {Z : Scheme.{u}} (p : Z ⟶ X) [IsFinite p] [Etale p] :
    let R := PrismaticOpen.crystalRings f N
    ∃ (S : (PrismaticOpen N f)ᵒᵖ ⥤ CommRingCat.{u}) (η : R ⟶ S),
      Presheaf.IsSheaf (PrismaticOpen.topology f N) S ∧
      (∀ i, letI := (η.app i).hom.toAlgebra
        Module.Finite (R.obj i) (S.obj i) ∧ Algebra.Etale (R.obj i) (S.obj i)) ∧
      (∀ {i j} (t : i ⟶ j), IsPushout (η.app i) (R.map t) (S.map t) (η.app j)) ∧
      ∀ i : PrecisionIndex f,
        let C := i.1.1
        let t : PrismaticOpen N f := ⟨i, ⊤⟩
        let ε := (DiagonalChart.augmentation N C i.1.2.len i.2.1 i.2.2).comp (Scheme.ΓSpecIso _).hom.hom
        ∃ φ : S.obj (op t) ⟶ Γ(Z, p ⁻¹ᵁ C.U),
          IsPushout (η.app (op t)) (CommRingCat.ofHom ε) φ (p.app C.U) := by
  obtain ⟨T, a, he, ht, hp⟩ := CoverCharts.lift_whole f N p (CoverCharts.residue_nil f N _hc)
  obtain ⟨S, η, hη, htr, e⟩ := CoverCharts.extend_opens f N T a he ht
  refine ⟨S, η, CoverCharts.sheaf f N η hη htr, fun i => ⟨(hη i).1, (hη i).2⟩, htr, fun i => ?_⟩
  obtain ⟨φ, hφ⟩ := hp i
  obtain ⟨u, hu⟩ := e i
  refine ⟨u.inv ≫ φ, hφ.of_iso (Iso.refl _) u (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · exact hu.trans (Category.id_comp _).symm
  · let b := CommRingCat.ofHom (CoverCharts.residue f N i)
    exact (Category.comp_id b).trans (Category.id_comp b).symm
  · exact (Category.comp_id φ).trans (u.hom_inv_id_assoc φ).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end Masullo.ADIV
