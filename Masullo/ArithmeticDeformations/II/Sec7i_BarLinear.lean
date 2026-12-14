module

public import Masullo.ArithmeticDeformations.II.Sec7g_AdditiveNormalization
public import Masullo.ArithmeticDeformations.II.Sec7i_BarAffine
import Masullo.ArithmeticDeformations.II.Sec7i_BarLinear_Imports

/-!
# Cochain comparisons for the bar on affine charts

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955).

The normalized diagonal and the total of the bar of normalized coefficients
both map to the alternating diagonal. These are natural transformations of
complexes on the whole base category. The bar degree is the outer degree
in the simple complex. We also treat changes of the coefficient presheaf
before totalization.
-/

noncomputable section
namespace Masullo.ADII.Descent.BarLinear

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine AffineBar

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Δ" => SimplexCategory
local notation "Algs" => (CommAlgCat Sh : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat Sh) ℕ : Type 1)

attribute [local instance] cochainProducts

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D] (U : C ⥤ D)

section Products

variable {E A : Type 1} [Category.{0} E] [Category.{0} A]
  [HasProducts.{0} E] [HasProducts.{0} A] (F : Cᵒᵖ ⥤ E) (L : E ⥤ A)

/-- Compare applying a functor to each bar product with taking the bar of
the composite. Both simplex operators and base pullbacks respect the projections. -/
@[expose] public def productComparison :
    bar U F ⋙ (Functor.whiskeringRight Δ E A).obj L ⟶ bar U (F ⋙ L) where
  app Y :=
    { app a := piComparison L (coeff F : Index U Y.unop a → E)
      naturality := by
        intro a b θ
        apply AffineBar.hom_ext
        intro s
        erw [Category.assoc, piComparison_comp_π, ← L.map_comp, map_π, L.map_comp,
          Category.assoc, map_π, ← Category.assoc, piComparison_comp_π]
        rfl }
  naturality Y Z f := by
    refine NatTrans.ext (funext fun a => ?_)
    apply AffineBar.hom_ext
    intro s
    erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, piComparison_comp_π,
      ← L.map_comp, pullback_π, Category.assoc, pullback_π, piComparison_comp_π]
    rfl

/-- A component of the bar comparison followed by a projection is the
image of that projection. -/
@[reassoc] public theorem productComparison_π {Y : D} {a : Δ} (s : Index U Y a) :
    ((productComparison U F L).app (op Y)).app a ≫ π (F ⋙ L) s = L.map (π F s) :=
  piComparison_comp_π L (coeff F) s

variable {F} {G : Cᵒᵖ ⥤ E}

/-- Change coefficients on every chain using the map at its first vertex. -/
@[expose] public def barMap (τ : F ⟶ G) : bar U F ⟶ bar U G where
  app Y :=
    { app a := Limits.Pi.map (f := coeff F) (g := coeff G)
        (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      naturality := by
        intro a b θ
        apply AffineBar.hom_ext
        intro s
        erw [Category.assoc, Pi.map_π, ← Category.assoc, map_π, Category.assoc,
          τ.naturality, Category.assoc, map_π, Pi.map_π_assoc]
        rfl }
  naturality Y Z f := by
    refine NatTrans.ext (funext fun a => ?_)
    apply AffineBar.hom_ext
    intro s
    dsimp only [NatTrans.comp_app]
    erw [Category.assoc, Pi.map_π, ← Category.assoc, pullback_π, Category.assoc,
      pullback_π, Pi.map_π]
    rfl

/-- Projection after a coefficient change evaluates the given map on that chart. -/
@[reassoc] public theorem barMap_π (τ : F ⟶ G) {Y : D} {a : Δ} (s : Index U Y a) :
    ((barMap U τ).app (op Y)).app a ≫ π G s = π F s ≫ τ.app (op (s.chain.obj 0)) :=
  Pi.map_π (f := coeff F) (g := coeff G) (fun i => τ.app (op (i.chain.obj 0))) s

/-- The product comparison commutes with every change of coefficients. -/
@[reassoc] public theorem productComparison_naturality (τ : F ⟶ G) :
    Functor.whiskerRight (barMap U τ) ((Functor.whiskeringRight Δ E A).obj L) ≫
        productComparison U G L =
      productComparison U F L ≫ barMap U (Functor.whiskerRight τ L) := by
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
  apply AffineBar.hom_ext
  intro s
  change (L.map (((barMap U τ).app Y).app a) ≫ ((productComparison U G L).app Y).app a) ≫ _ =
    (((productComparison U F L).app Y).app a ≫
      ((barMap U (Functor.whiskerRight τ L)).app Y).app a) ≫ _
  erw [Category.assoc, productComparison_π, ← L.map_comp, barMap_π, L.map_comp,
    Category.assoc, barMap_π, productComparison_π_assoc]
  rfl

/-- The bar construction as a functor of the coefficient presheaf. -/
@[expose] public def barFunctor (E : Type 1) [Category.{0} E] [HasProducts.{0} E] :
    (Cᵒᵖ ⥤ E) ⥤ Dᵒᵖ ⥤ Δ ⥤ E where
  obj := bar U
  map := barMap U
  map_id F := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact Limits.Pi.map_id (f := (coeff F : Index U Y.unop a → E))
  map_comp {F G H} τ σ := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact (Limits.Pi.map_comp_map (f := coeff F) (g := coeff G) (h := coeff H)
      (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      (fun s => σ.app (op (s.chain.obj 0)))).symm

end Products

section Coefficients

/-- The functor from presheaves of nonnegative module complexes to
presheaves of complexes on the bases, totalizing in the bar direction. -/
@[expose] public def additiveFunctor (R : Type) [CommRing R] :
    (Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) ⥤
      Dᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  barFunctor U _ ⋙ (Functor.whiskeringRight _ _ _).obj (additiveTotal R)

variable {R : Type} [CommRing R]
local notation "Ch" => (CochainComplex (ModuleCat R) ℕ : Type 1)

-- Exactness of products for modules lets us test the map on cohomology
-- one factor at a time, including when the index type is empty.
private theorem quasiIso_piMap {I : Type} {K L : I → Ch}
    (f : ∀ i, K i ⟶ L i) (hf : ∀ i, QuasiIso (f i)) :
    QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := ModuleCat.{0} R) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete I)
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have (i : I) : IsIso (H.map (f i)) :=
    (quasiIsoAt_iff_isIso_homologyMap (f i) n).mp ((hf i).quasiIsoAt n)
  have : IsIso (H.map (Limits.Pi.map f) ≫ piComparison H L) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map f)) (piComparison H L)

variable {F G : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ} (τ : F ⟶ G)

/-- An objectwise quasi-isomorphism induces a quasi-isomorphism on
the product over chains of any length over any base. -/
public theorem quasiIso_barMap_app (hτ : ∀ X, QuasiIso (τ.app X)) (Y : Dᵒᵖ) (a : Δ) :
    QuasiIso (((barMap U τ).app Y).app a) :=
  quasiIso_piMap (K := coeff F) (L := coeff G)
    (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
    (fun s => hτ (op (s.chain.obj 0)))

/-- Paper: Theorem 7.3.1, p. 16. The total bar construction sends
objectwise quasi-isomorphisms of presheaves to objectwise quasi-isomorphisms. -/
public theorem quasiIso_additiveFunctor_map (hτ : ∀ X, QuasiIso (τ.app X)) (Y : Dᵒᵖ) :
    QuasiIso (((additiveFunctor U R).map τ).app Y) :=
  quasiIso_additiveTotal_map ((barMap U τ).app Y) (quasiIso_barMap_app U τ hτ Y)

/-- Transfer an invariant predicate along a quasi-isomorphism of coefficient presheaves. -/
public theorem transfer_coefficients (hτ : ∀ X, QuasiIso (τ.app X))
    (P : (Dᵒᵖ ⥤ Ch) → Prop)
    (hP : ∀ {K L : Dᵒᵖ ⥤ Ch} (f : K ⟶ L), (∀ Y, QuasiIso (f.app Y)) → (P K ↔ P L)) :
    P (bar U F ⋙ additiveTotal R) ↔ P (bar U G ⋙ additiveTotal R) :=
  hP ((additiveFunctor U R).map τ) (quasiIso_additiveFunctor_map U τ hτ)

end Coefficients

section Diagonal

local notation "rows" => Functor.whiskeringRight Δ (Δ ⥤ Algs) Cx
local notation "diagAlg" => Functor.obj (Functor.whiskeringLeft _ _ Algs) (Functor.diag Δ)
local notation "mods" => (forget₂ Algs (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh))
local notation "moduleDiagram" =>
  (Functor.uncurry ⋙ Functor.obj (Functor.whiskeringRight (Δ × Δ) _ _) mods)

-- The three forward arrows on the simple-complex side of diagonalTotalNatIso.
private def rowInclusion :
    (rows).obj normalization ⋙ additiveTotal Sh ⟶
      (rows).obj alternatingModuleCochains ⋙ additiveTotal Sh :=
  Functor.whiskerRight ((rows).map normalizationInclusion) (additiveTotal Sh)

private theorem quasiIso_rowInclusion (B : Δ ⥤ Δ ⥤ Algs) :
    QuasiIso (rowInclusion.app B) :=
  quasiIso_additiveTotal_map (Functor.whiskerLeft B normalizationInclusion)
    (fun a => quasiIso_normalizationInclusion (B.obj a))

private def curryIso :
    (rows).obj alternatingModuleCochains ⋙ additiveTotal Sh ≅
      moduleDiagram ⋙ EilenbergZilber.simple Sh :=
  Functor.isoWhiskerRight Functor.currying.unitIso
    ((rows).obj alternatingModuleCochains ⋙ additiveTotal Sh)

/-- Paper: Theorem 7.3.1, p. 16. Include the normalized rows into alternating
cochains, apply the currying unit and compare the simple complex with the
alternating diagonal by Eilenberg–Zilber. -/
public def rowsToDiagonal :
    (rows).obj normalization ⋙ additiveTotal Sh ⟶
      Functor.uncurry ⋙ diagAlg ⋙ alternatingModuleCochains :=
  rowInclusion ≫ curryIso.hom ≫
    Functor.whiskerLeft moduleDiagram (EilenbergZilber.comparison Sh)

/-- The comparison works for every bicosimplicial algebra. -/
public theorem quasiIso_rowsToDiagonal (B : Δ ⥤ Δ ⥤ Algs) :
    QuasiIso (rowsToDiagonal.app B) :=
  quasiIso_comp (hφ := quasiIso_rowInclusion B)
    (hφ' := quasiIso_comp (curryIso.hom.app B) _
      (hφ' := EilenbergZilber.comparison_quasiIso ((moduleDiagram).obj B))) _ _

variable (F : Cᵒᵖ ⥤ Δ ⥤ Algs)

/-- Normalization commutes with the products in every bar degree, naturally
for all operators and maps of bases. -/
public theorem productComparison_normalization_isIso :
    IsIso (productComparison U F normalization) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro Y
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro a
  let := Higher.normalization_preservesProducts (Index U Y.unop a)
    (fun X i => normalizeMap_apply_val (Pi.π X i))
  exact inferInstanceAs (IsIso (piComparison normalization (coeff F : Index U Y.unop a → _)))

attribute [local instance] productComparison_normalization_isIso

/-- Paper: Theorem 7.3.1, p. 16. The additive bar of normalized coefficients
maps naturally to the alternating diagonal of the algebra bar. Only the
product comparison needs to be inverted. -/
public def totalToDiagonal :
    bar U (F ⋙ normalization) ⋙ additiveTotal Sh ⟶
      AffineBar.diagonal U F ⋙ alternatingModuleCochains :=
  Functor.whiskerRight (asIso (productComparison U F normalization)).inv (additiveTotal Sh) ≫
    Functor.whiskerLeft (bar U F) rowsToDiagonal

/-- The additive comparison is a quasi-isomorphism over every base. -/
public theorem quasiIso_totalToDiagonal (Y : Dᵒᵖ) :
    QuasiIso ((totalToDiagonal U F).app Y) :=
  quasiIso_comp ((additiveTotal Sh).map ((asIso (productComparison U F normalization)).inv.app Y))
    _ (hφ' := quasiIso_rowsToDiagonal ((bar U F).obj Y))

/-- Precomposing with the product comparison recovers exactly the
comparison on the bicosimplicial algebra of bar products. -/
public theorem productComparison_totalToDiagonal :
    Functor.whiskerRight (productComparison U F normalization) (additiveTotal Sh) ≫
        totalToDiagonal U F =
      Functor.whiskerLeft (bar U F) rowsToDiagonal :=
  (Functor.isoWhiskerRight (asIso (productComparison U F normalization))
    (additiveTotal Sh)).hom_inv_id_assoc (Functor.whiskerLeft (bar U F) rowsToDiagonal)

-- Cancel the product comparison in the two naturality squares.
private theorem cancel_square {A : Type*} [Category* A] {X Y Z X' Y' Z' : A}
    {p : X ⟶ Y} [Epi p] {p' : X' ⟶ Y'} {w : X ⟶ Z} {w' : X' ⟶ Z'}
    {t : Y ⟶ Z} {t' : Y' ⟶ Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (hp : f ≫ p' = p ≫ g) (hw : f ≫ w' = w ≫ h)
    (e : p ≫ t = w) (e' : p' ≫ t' = w') : g ≫ t' = t ≫ h := by
  apply (cancel_epi p).mp
  rw [← Category.assoc, ← hp, Category.assoc, e', hw, ← Category.assoc, e]

/-- The total comparison commutes with maps of cosimplicial algebra coefficients
as an equality of natural transformations of complexes. -/
public theorem totalToDiagonal_naturality {F G : Cᵒᵖ ⥤ Δ ⥤ Algs} (τ : F ⟶ G) :
    Functor.whiskerRight (barMap U (Functor.whiskerRight τ normalization)) (additiveTotal Sh) ≫
        totalToDiagonal U G =
      totalToDiagonal U F ≫ Functor.whiskerRight (barMap U τ)
        (Functor.uncurry ⋙ diagAlg ⋙ alternatingModuleCochains) := by
  have hp := congrArg (fun f => Functor.whiskerRight f (additiveTotal Sh))
    (productComparison_naturality U normalization τ)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at hp
  exact cancel_square hp (Functor.whiskerLeft_comp_whiskerRight (barMap U τ) rowsToDiagonal).symm
    (productComparison_totalToDiagonal U F) (productComparison_totalToDiagonal U G)

/-- The two natural cochain maps to the alternating diagonal transfer
any predicate invariant under objectwise quasi-isomorphisms. -/
public theorem transfer_bar (P : (Dᵒᵖ ⥤ Cx) → Prop)
    (hP : ∀ {G H : Dᵒᵖ ⥤ Cx} (τ : G ⟶ H), (∀ Y, QuasiIso (τ.app Y)) → (P G ↔ P H)) :
    P (AffineBar.diagonal U F ⋙ normalization) ↔
      P (bar U (F ⋙ normalization) ⋙ additiveTotal Sh) :=
  (hP (Functor.whiskerLeft (AffineBar.diagonal U F) normalizationInclusion)
    (fun Y => quasiIso_normalizationInclusion ((AffineBar.diagonal U F).obj Y))).trans
      (hP (totalToDiagonal U F) (quasiIso_totalToDiagonal U F)).symm

end Diagonal

/-- Paper: Theorem 7.3.1, p. 16. On all schemes, any predicate invariant
under natural objectwise quasi-isomorphisms holds for the normalized bar
diagonal exactly when it holds for the additive bar of the affine cochains. -/
public theorem transfer (P : (Scheme.{0}ᵒᵖ ⥤ Cx) → Prop)
    (hP : ∀ {G H : Scheme.{0}ᵒᵖ ⥤ Cx} (τ : G ⟶ H),
      (∀ Y, QuasiIso (τ.app Y)) → (P G ↔ P H)) :
    P (AffineBar.diagonal SmallCharts.U BarAffine.coefficients ⋙ normalization) ↔
      P (bar SmallCharts.U (SmallCharts.equiv.leftOp.functor ⋙ cochains) ⋙ additiveTotal Sh) :=
  transfer_bar SmallCharts.U BarAffine.coefficients P hP

end Masullo.ADII.Descent.BarLinear
