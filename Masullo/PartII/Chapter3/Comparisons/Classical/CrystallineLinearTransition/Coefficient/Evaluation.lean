module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Sections


/-!
Direct and successive restrictions of the coefficient sheaf on the small sites.
-/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance compositionFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "cf" => (g ≫ Iso.inv (DividedPowerScheme.specClosedFiberIso (DividedPowerRing.of D P γ)))
local notation "nilp" => fibre_nilpotent p g (Ideal.mem_span_singleton_self _)

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n

local notation "ι" n => inclusion p γ g n


variable (n : ℕ)

local notation "b" => pAdicLevelTransitionScheme P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S (T (n+1)))))))) (op ⊤))
local notation "J" => smallTopology (T n)
local notation "j" => stepInclusion p γ g n
local notation:max "sc" k:arg => finiteScalars p γ g k
local notation:max "L" k:arg => restrict p γ g k ⋙ coefficients (T k)



local notation "A₀" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S (T n))))))) (op ⊤))

/-- Base-linear value at one object of the finite site. -/
@[expose] def levelModule (M : ModuleSheaf B) (X : (CrystallineThickening (T n))ᵒᵖ) : ModuleCat.{u+1} A₀ :=
  ((coefficients (T n)).obj ((restrict p γ g n).obj M)).obj.obj X

/-- The abelian group at the same thickening on the full site. -/
@[expose] def levelGroup (M : ModuleSheaf B) (X : (CrystallineThickening (T n))ᵒᵖ) : AddCommGrpCat.{u+1} :=
  ((toAbelianSheaf B).obj M).obj.obj ((ι n).op.obj X)

/-- The two evaluations have the same underlying group. -/
@[expose] def levelAb (M : ModuleSheaf B) (X : (CrystallineThickening (T n))ᵒᵖ) : (ab A₀).obj (levelModule p γ g n M X) ≅ levelGroup p γ g n M X :=
  Iso.refl (levelGroup p γ g n M X)


theorem levelAb_smul (M : ModuleSheaf B) (X : (CrystallineThickening (T n))ᵒᵖ) (d : D) :
    ((levelModule p γ g n M X).smul ((sc n) d)).asHom ≫ (levelAb p γ g n M X).hom =
      (levelAb p γ g n M X).hom ≫ ((toAbelianSheaf B).map
        (baseSmul B ((CrystallineTower.scalars p γ g) d) M)).hom.app ((ι n).op.obj X) := by
  erw [levelAb, Iso.refl_hom, Category.comp_id]

section

variable {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] (q : A₁ →+* A₂)
  (a : D →+* A₁) (a' : D →+* A₂) (M : ModuleCat.{u+1} A₁) (N : ModuleCat.{u+1} A₂)
  {X Y' : AddCommGrpCat.{u+1}} (e : (ab A₁).obj M ≅ X) (e' : (ab A₂).obj N ≅ Y')
  (k : X ⟶ Y')
  (dM : D → (X ⟶ X)) (dN : D → (Y' ⟶ Y'))

/-- Transport a compatible family of scalar actions along additive identifications. -/
@[expose] def linearize (hm : ∀ d, (M.smul (a d)).asHom ≫ e.hom = e.hom ≫ dM d)
    (hn : ∀ d, (N.smul (a' d)).asHom ≫ e'.hom = e'.hom ≫ dN d)
    (hk : ∀ d, k ≫ dN d = dM d ≫ k) (hs : Function.Surjective a) (he : a' = q.comp a) :
    M ⟶ (ModuleCat.restrictScalars q).obj N :=
  ModuleCat.homMk (e.hom ≫ k ≫ e'.inv) fun x => by
    obtain ⟨d, rfl⟩ := hs x
    change _ ≫ (N.smul (q (a d))).asHom = _
    rw [← show a' d = q (a d) from DFunLike.congr_fun he d]
    apply (cancel_mono e'.hom).mp
    erw [Category.assoc, hn, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hk,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc (M.smul _).asHom, hm, Category.assoc]

end

/-- Linear restriction along a morphism between included thickenings. -/
@[expose] def coefficientAt (M : ModuleSheaf B)
    (X : (CrystallineThickening (T n))ᵒᵖ) (Y' : (CrystallineThickening (T (n+1)))ᵒᵖ)
    (k : (ι n).obj X.unop ⟶ (ι (n+1)).obj Y'.unop)
    (h : Function.Surjective (sc (n+1))) (he : sc n = (r).comp (sc (n+1))) :
    levelModule p γ g (n+1) M Y' ⟶ (ModuleCat.restrictScalars r).obj (levelModule p γ g n M X) :=
  linearize r (sc (n+1)) (sc n) _ _ (levelAb p γ g (n+1) M Y') (levelAb p γ g n M X)
    (((toAbelianSheaf B).obj M).obj.map k.op) _ _
    (levelAb_smul p γ g (n+1) M Y') (levelAb_smul p γ g n M X)
    (fun d => ((toAbelianSheaf B).map
      (baseSmul B ((CrystallineTower.scalars p γ g) d) M)).hom.naturality k.op) h he

/-- The linear restriction acts by the original presheaf map. -/
theorem coefficientAt_forget (M : ModuleSheaf B)
    (X : (CrystallineThickening (T n))ᵒᵖ) (Y' : (CrystallineThickening (T (n+1)))ᵒᵖ)
    (k : (ι n).obj X.unop ⟶ (ι (n+1)).obj Y'.unop)
    (h : Function.Surjective (sc (n+1))) (he : sc n = (r).comp (sc (n+1))) :
    (ab R).map (coefficientAt p γ g n M X Y' k h he) =
      ((toAbelianSheaf B).obj M).obj.map k.op := by
  change (𝟙 _ ≫ ((toAbelianSheaf B).obj M).obj.map k.op ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]


local notation "c" => stepComparison p γ g n

private theorem ab_square {A : Type u} [CommRing A] {X Y Z W : ModuleCat.{u+1} A}
    {f : X ⟶ Y} {g : Z ⟶ W} {a : X ⟶ Z} {b₀ : Y ⟶ W}
    {a' : (ab A).obj X ⟶ (ab A).obj Z} {b₀' : (ab A).obj Y ⟶ (ab A).obj W}
    (ha : (ab A).map a = a') (hb : (ab A).map b₀ = b₀')
    (h : (ab A).map f ≫ b₀' = a' ≫ (ab A).map g) : f ≫ b₀ = a ≫ g := by
  apply (ab A).map_injective
  rw [Functor.map_comp, Functor.map_comp, ha, hb, h]


/-- The change of finite level as a map of linear presheaves, determined
on every thickening by the original sheaf. -/
@[expose] def coefficientPresheaf (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) (M : ModuleSheaf B) :
    (j).op ⋙ ((L (n+1)).obj M).obj ⟶ ((L n).obj M).obj ⋙ ModuleCat.restrictScalars r where
  app X := coefficientAt p γ g n M X ((j).op.obj X) ((c) X.unop) h he
  naturality X Y' k := by
    refine ab_square (coefficientAt_forget p γ g n M X ((j).op.obj X) ((c) X.unop) h he)
      (coefficientAt_forget p γ g n M Y' ((j).op.obj Y') ((c) Y'.unop) h he) ?_
    let a : (ι n) ⟶ j ⋙ (ι (n+1)) :=
      ⟨c, fun _ _ f => stepComparison_natural p γ g n f⟩
    exact (Functor.whiskerRight (NatTrans.op a) ((toAbelianSheaf B).obj M).obj).naturality k

/-- Naturality with respect to a homomorphism on the full site. -/
theorem coefficientPresheaf_natural (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) {M N : ModuleSheaf B} (f : M ⟶ N)
    (X : (CrystallineThickening (T n))ᵒᵖ) :
    ((L (n+1)).map f).hom.app ((j).op.obj X) ≫ (coefficientPresheaf p γ g n h he N).app X =
      (coefficientPresheaf p γ g n h he M).app X ≫
        (ModuleCat.restrictScalars r).map (((L n).map f).hom.app X) := by
  refine ab_square (coefficientAt_forget p γ g n M X ((j).op.obj X) ((c) X.unop) h he)
    (coefficientAt_forget p γ g n N X ((j).op.obj X) ((c) X.unop) h he) ?_
  exact (((toAbelianSheaf B).map f).hom.naturality ((c) X.unop).op).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
