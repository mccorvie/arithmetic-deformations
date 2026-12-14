module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.CechFrobenius
public import Masullo.PartI.Chapter3.Absolute.Frobenius.CompletedZigzag
public import Masullo.PartI.Chapter3.Absolute.Frobenius.DerivedAction

/-! Complete I.3.5.2.2. Comparing the two augmentations of the affine total. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PrimeSquare
open CategoryTheory Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" q ")" => Functor.mapHomologicalComplex (modulePrimeCompletion q) (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem descend {C : Type*} [Category* C] (σ : C ⥤ C)
    {L K T Z Y : C} (j : L ⟶ K) (a : K ⟶ T) (b : Z ⟶ T) (c : Z ⟶ Y)
    (e : L ⟶ Y) (l : L ⟶ σ.obj L) (t : T ⟶ σ.obj T)
    (z : Z ⟶ σ.obj Z) (y : Y ⟶ σ.obj Y)
    (hb : IsIso b) (he : ∃ m : T ⟶ Y, b ≫ m = c ∧ e = j ≫ a ≫ m)
    (hl : (j ≫ a) ≫ t = l ≫ σ.map (j ≫ a))
    (hz : b ≫ t = z ≫ σ.map b) (hy : c ≫ y = z ≫ σ.map c) :
    l ≫ σ.map e = e ≫ y := by
  obtain ⟨m, hm, rfl⟩ := he
  have ht : t ≫ σ.map m = m ≫ y := by
    apply (cancel_epi b).mp
    rw [← Category.assoc, hz, Category.assoc, ← σ.map_comp, hm,
      ← Category.assoc b, hm, hy]
  rw [← Category.assoc j, σ.map_comp, ← Category.assoc, ← hl,
    Category.assoc, ht]
  simp only [Category.assoc]

variable (p : Nat.Primes) {d k : ℕ} {B : Type} [CommRing B] [Algebra S B]
  (F : FramedPresentation d k B)

local notation "σ" => ModuleCat.restrictScalars (qPow (p : ℕ))
private theorem iota_iso :
    IsIso ((Qh).map ((P(p)).map ((Hh).map F.presentation.iota))) := by
  exact ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff _ _)).mpr (quasiIso_completed_iota p F.presentation)

private theorem normalized_square (A : SmoothZ) (φ : red(B) ≃+* A.obj)
    (l : (Qh).obj ((P(p)).obj ((Hh).obj F.L)) ⟶
      (σ).mapDerivedCategory.obj ((Qh).obj ((P(p)).obj ((Hh).obj F.L))))
    (t : (Qh).obj ((P(p)).obj ((Hh).obj F.presentation.affineTotal)) ⟶ (σ).mapDerivedCategory.obj ((Qh).obj ((P(p)).obj ((Hh).obj F.presentation.affineTotal))))
    (hl : ((Qh).map ((P(p)).map ((Hh).map F.comparison)) ≫ (Qh).map ((P(p)).map ((Hh).map F.presentation.eta))) ≫ t = l ≫
      (σ).mapDerivedCategory.map ((Qh).map ((P(p)).map ((Hh).map F.comparison)) ≫ (Qh).map ((P(p)).map ((Hh).map F.presentation.eta))))
    (hz : (Qh).map ((P(p)).map ((Hh).map F.presentation.iota)) ≫ t = derivedAction p (cechFrobenius p F.presentation) ≫
      (σ).mapDerivedCategory.map ((Qh).map ((P(p)).map ((Hh).map F.presentation.iota)))) :
    let e := completedFramedEquiv p F A φ
    l ≫ (σ).mapDerivedCategory.map e.hom =
      e.hom ≫ derivedAction p ((envelopeFrobenius p).normalizedMap A) := by
  intro e
  have hy := derivedAction_square p (lastArrowToCompletedCommon p F.presentation A φ)
    (cechFrobenius p F.presentation) ((envelopeFrobenius p).normalizedMap A)
    (cechFrobenius_lastArrow p F.presentation A φ)
  exact descend (σ).mapDerivedCategory ((Qh).map ((P(p)).map ((Hh).map F.comparison))) ((Qh).map ((P(p)).map ((Hh).map F.presentation.eta))) ((Qh).map ((P(p)).map ((Hh).map F.presentation.iota)))
    ((Qh).map (lastArrowToCompletedCommon p F.presentation A φ)) e.hom
    (l) t
    (derivedAction p (cechFrobenius p F.presentation))
    (derivedAction p ((envelopeFrobenius p).normalizedMap A))
    (iota_iso p F)
    (completedFramedEquiv_spec p F A φ) hl hz hy

/-- Paper: Proposition I.3.5.2.2, p. 101. The comparison is Frobenius
equivariant if a semilinear action on the completed total commutes with
its two augmentations in the derived category. Neither local equation
mentions the common object, its comparison isomorphism or its Frobenius. -/
theorem intertwining_of_total (A : SmoothZ) (φ : red(B) ≃+* A.obj)
    (t : (Qh).obj ((P(p)).obj ((Hh).obj F.presentation.affineTotal)) ⟶ (σ).mapDerivedCategory.obj ((Qh).obj ((P(p)).obj ((Hh).obj F.presentation.affineTotal))))
    (hl : ((Qh).map ((P(p)).map ((Hh).map F.comparison)) ≫ (Qh).map ((P(p)).map ((Hh).map F.presentation.eta))) ≫ t = derivedAction p (JacksonFrobenius.cochain p F) ≫
      (σ).mapDerivedCategory.map ((Qh).map ((P(p)).map ((Hh).map F.comparison)) ≫ (Qh).map ((P(p)).map ((Hh).map F.presentation.eta))))
    (hz : (Qh).map ((P(p)).map ((Hh).map F.presentation.iota)) ≫ t = derivedAction p (cechFrobenius p F.presentation) ≫
      (σ).mapDerivedCategory.map ((Qh).map ((P(p)).map ((Hh).map F.presentation.iota)))) :
    let e := completedFramedEquiv p F A φ
    let Lp := (P(p)).obj ((Hh).obj F.L)
    let Cp := normalize (completedCommon p A)
    DerivedCategory.Q.map (framedJacksonFrobenius p F) ≫
        (σ).mapDerivedCategoryFactors.inv.app (Lp.extend ComplexShape.embeddingUpNat) ≫
        (σ).mapDerivedCategory.map e.hom =
      e.hom ≫ DerivedCategory.Q.map ((envelopeFrobenius p).cochainMap A) ≫
        (σ).mapDerivedCategoryFactors.inv.app (Cp.extend ComplexShape.embeddingUpNat) := by
  intro e Lp Cp
  have hh := normalized_square p F A φ (derivedAction p (JacksonFrobenius.cochain p F)) t hl hz
  refine Eq.trans (Category.assoc (DerivedCategory.Q.map (framedJacksonFrobenius p F))
    ((σ).mapDerivedCategoryFactors.inv.app (Lp.extend ComplexShape.embeddingUpNat))
    ((σ).mapDerivedCategory.map e.hom)).symm ?_
  exact ((congrArg (· ≫ (σ).mapDerivedCategory.map e.hom)
    (derivedAction_framed p F)).symm.trans hh).trans
    (congrArg (e.hom ≫ ·) (derivedAction_common p (envelopeFrobenius p) A))

end Masullo.ADII.Scholze.PrimeSquare
