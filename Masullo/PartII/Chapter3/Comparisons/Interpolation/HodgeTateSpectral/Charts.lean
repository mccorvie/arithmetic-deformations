module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Natural
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-!
# Restriction of the affine Hodge–Tate complexes

Use Čech–Alexander resolutions for the diagram of complexes. Their universal
property makes the restriction maps compose strictly. Evaluation on the
Adams diagonals, where the completed forms comparison is available, is a
quasi-isomorphism after taking the Cartier fibre.
-/

noncomputable section

namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open AlgebraicGeometry CategoryTheory HomologicalComplex PrimeComparison
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

local notation "A₀" => A ⧸ G.I

section Affine

variable {N : Normalization G} {p : Nat.Primes}

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "Y" R:arg => adamsPullback G R p
local notation "coord" R:arg => pullbackCoordinate G R p

private def reduce {T : Type u} [CommRing T] (I : Ideal T) :
    CosimplicialObject (CommAlgCat.{u} T) ⥤ CochainComplex (ModuleCat.{u} (T ⧸ I)) ℕ :=
  (Functor.whiskeringRight SimplexCategory _ _).obj (cartierFibre I) ⋙ affineCochains _

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R'] [Algebra (A ⧸ G.I) R'']
    {V : Chart G R} {V' : Chart G R'} {V'' : Chart G R''}

private structure Model (N : Normalization G) (V : Chart G R) (p : Nat.Primes) where
  F : MarkedDiagram N V p
  D : MarkedDiagram N V p
  hF : F.IsCechAlexander
  hD : D.IsAdamsDiagonal
  ev : F.algebras ⟶ D.algebras
  hev : IsEvaluation (F := F) (D := D) ev

private def model (N : Normalization G) (V : Chart G R) (p : Nat.Primes) : Model N V p :=
  let h := resolutions_exist N V p
  let h' := h.choose_spec
  let α := evaluation_existsUnique h.choose h'.choose h'.choose_spec.1
  ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, α.exists.choose, α.exists.choose_spec⟩

namespace Model

variable (M : Model N V p) (M' : Model N V' p) (M'' : Model N V'' p)
    (ρ : R →ₐ[A ⧸ G.I] R')

private def Respects (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators)
    (f : M.F.algebras ⟶ M'.F.algebras) : Prop :=
  ∃ r : Y R →ₐ[C] Y R', (∀ x, r ((coord R) x) = (coord R') (ρ x)) ∧
    Restricts ρ hρ r M.F M'.F f

private theorem respects_unique (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators)
    {f g : M.F.algebras ⟶ M'.F.algebras}
    (hf : M.Respects M' ρ hρ f) (hg : M.Respects M' ρ hρ g) : f = g := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  have : IsAdicComplete P (Y R') := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := Y R'), Ideal.map_span,
      Set.image_singleton, map_natCast]
    exact HodgeTateZero.pullback_complete R' p
  have hrs : r = s := AlgHom.ext fun x =>
    LinearMap.congr_fun (HodgeTateForms.functions_ext r.toLinearMap s.toLinearMap
      (fun x => (hr x).trans (hs x).symm)) x
  subst s
  apply NatTrans.ext
  funext a
  let Q : Marking (R := R) N p (M'.F.algebras.obj a) :=
    { M'.F.point a with
      mark := (M'.F.point a).mark.comp r.toRingHom
      over := fun b => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, r.commutes]
        exact (M'.F.point a).over b }
  exact (M.hF a _ Q (fun i => (f.app a).hom (M.F.lift a i)) (fun i =>
    ((hf a).2.1 _ _ (M.F.residue a i).symm).symm)).unique
      ⟨⟨(hf a).1, (hf a).2.1⟩, fun _ => rfl⟩
      ⟨⟨(hg a).1, (hg a).2.1⟩, fun i => ((hg a).2.2 i).trans ((hf a).2.2 i).symm⟩

private theorem restrictions (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) :
    ∃ f : M.F.algebras ⟶ M'.F.algebras, M.Respects M' ρ hρ f ∧
      ∃ (r : Y R →ₐ[C] Y R') (d : M.D.algebras ⟶ M'.D.algebras),
        Restricts ρ hρ r M.D M'.D d ∧ M.ev ≫ d = f ≫ M'.ev := by
  obtain ⟨r, f, d, hr, hf, hd, _, h⟩ :=
    evaluation_restriction ρ hρ M.F M.D M'.F M'.D M.hF M.hD M'.hF M'.hD M.ev M.hev M'.ev M'.hev
  exact ⟨f, ⟨r, hr, hf⟩, r, d, hd, h⟩

private def res (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) : M.F.algebras ⟶ M'.F.algebras :=
  (M.restrictions M' ρ hρ).choose

private theorem res_id (σ : R →ₐ[A₀] R) (hσ : ∀ v ∈ V.generators, σ v ∈ V.generators)
    (h : ∀ x, σ x = x) : M.res M σ hσ = 𝟙 _ := by
  apply M.respects_unique M σ hσ (M.restrictions M σ hσ).choose_spec.1
  refine ⟨AlgHom.id _ _, fun x => congrArg (coord R) (h x).symm, fun a =>
    ⟨fun _ => rfl, fun _ _ hy => hy, fun i => ?_⟩⟩
  exact congrArg (M.F.lift a) (Prod.ext rfl (Subtype.ext (h _).symm))

private theorem res_comp (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators)
    (τ : R' →ₐ[A₀] R'') (hτ : ∀ v ∈ V'.generators, τ v ∈ V''.generators)
    (σ : R →ₐ[A₀] R'') (hσ : ∀ v ∈ V.generators, σ v ∈ V''.generators)
    (h : ∀ x, σ x = τ (ρ x)) :
    M.res M'' σ hσ = M.res M' ρ hρ ≫ M'.res M'' τ hτ := by
  apply M.respects_unique M'' σ hσ (M.restrictions M'' σ hσ).choose_spec.1
  obtain ⟨r, hr, hf⟩ := (M.restrictions M' ρ hρ).choose_spec.1
  obtain ⟨s, hs, hg⟩ := (M'.restrictions M'' τ hτ).choose_spec.1
  refine ⟨s.comp r, fun x => by rw [AlgHom.comp_apply, hr, hs, h], fun a => ?_⟩
  refine ⟨fun x => ?_, fun y z hy => (hg a).2.1 _ _ ((hf a).2.1 y z hy), fun i => ?_⟩
  · exact (congrArg (fun z => ((M'.res M'' τ hτ).app a).hom z) ((hf a).1 x)).trans
      ((hg a).1 _)
  · exact (congrArg (fun z => ((M'.res M'' τ hτ).app a).hom z) ((hf a).2.2 i)).trans
      (((hg a).2.2 _).trans (congrArg (M''.F.lift a) (Prod.ext rfl (Subtype.ext (h _).symm))))

local notation "W" R:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))

open HodgeTateCup in
private theorem oriented_bijective (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (continuous M.D M.hD n) := by
  let := (completedResidue G p).toAlgebra
  have h := (diagonalFibreHomologyIso M.D n).toLinearEquiv.bijective.comp
    (comparison_bijective p M.D M.hD n)
  have he := funext (comparison_untwist M.D M.hD n)
  rw [show (⇑(diagonalFibreHomologyIso M.D n).toLinearEquiv ∘ ⇑(comparison M.D M.hD n)) =
    (⇑(continuous M.D M.hD n) ∘ ⇑(untwist R N p n)) from he] at h
  exact (Function.Bijective.of_comp_iff _ (untwist R N p n).bijective).mp h

private def diagonal (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ModuleCat.of C (W R n) ≅ ((reduce J).obj M.D.algebras).homology n :=
  letI := (completedResidue G p).toAlgebra
  (LinearEquiv.ofBijective _ (M.oriented_bijective n)).toModuleIso

private def evaluation (n : ℕ) :
    ((reduce J).obj M.F.algebras).homology n ≅ ((reduce J).obj M.D.algebras).homology n :=
  have : QuasiIso ((reduce J).map M.ev) :=
    p_comparison_cartierFibre M.F M.D M.hF M.hD M.ev M.hev
  isoOfQuasiIsoAt ((reduce J).map M.ev) n

private def cohomology (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ModuleCat.of C (W R n) ≅ ((reduce J).obj M.F.algebras).homology n :=
  letI := (completedResidue G p).toAlgebra
  M.diagonal n ≪≫ (M.evaluation n).symm

private theorem cohomology_natural (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ModuleCat.ofHom (HodgeTateCup.restrict ρ n P) ≫ (M'.cohomology n).hom =
      (M.cohomology n).hom ≫ homologyMap ((reduce J).map (M.res M' ρ hρ)) n := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨r, d, hd, hw⟩ := (M.restrictions M' ρ hρ).choose_spec.2
  have hs : (M.evaluation n).hom ≫ homologyMap ((reduce J).map d) n =
      homologyMap ((reduce J).map (M.res M' ρ hρ)) n ≫ (M'.evaluation n).hom :=
    let H := (reduce J) ⋙ homologyFunctor _ _ n
    (H.map_comp _ _).symm.trans ((congrArg H.map hw).trans (H.map_comp _ _))
  apply (cancel_mono (M'.evaluation n).hom).mp
  dsimp only [cohomology, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, ← hs, Iso.inv_hom_id_assoc]
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    (HodgeTateCup.continuous_natural M.D M'.D ρ d r M.hD M'.hD hρ hd n x).symm)

/-- The comparison used by the spectral sequence takes exterior products to
Alexander–Whitney cup products already on the Čech–Alexander resolution. -/
private theorem cohomology_mul (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W R i) (y : W R j),
      (M.cohomology (i+j)).hom (HodgeTateCup.completedWedge A₀ R (p.val : C) i j x y) =
        HodgeTateCup.cup (M.F.algebras ⋙ cartierFibre J) (rfl : i+j = i+j)
          ((M.cohomology i).hom x) ((M.cohomology j).hom y) := by
  let := (completedResidue G p).toAlgebra
  intro x y
  have he (n : ℕ) (z : W R n) :
      homologyMap ((reduce J).map M.ev) n ((M.cohomology n).hom z) = (M.diagonal n).hom z :=
    (M.evaluation n).inv_hom_id_apply _
  apply (M.evaluation (i+j)).toLinearEquiv.injective
  rw [show ⇑(M.evaluation (i+j)).toLinearEquiv =
    ⇑(homologyMap ((reduce J).map M.ev) (i+j)) from rfl]
  rw [he]
  refine Eq.trans ?_ (HodgeTateCup.cup_natural (M.F.algebras ⋙ cartierFibre J)
    (Functor.whiskerRight M.ev (cartierFibre J)) (rfl : i+j = i+j)
    ((M.cohomology i).hom x) ((M.cohomology j).hom y)).symm
  exact (HodgeTateCup.continuous_wedge M.D M.hD i j x y).trans
    (congrArg₂ (fun x y => HodgeTateCup.cup (M.D.algebras ⋙ cartierFibre J) (rfl : i+j = i+j) x y) (he i x).symm (he j y).symm)

end Model

end Affine

section Charts

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
    (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Sections on the affine
open of a diagonal chart with the structure homomorphism from the base. -/
@[expose] public def chartRing (U : DiagonalChart f) : CommAlgCat.{u} A₀ :=
  letI := (openScalars f U.U).toAlgebra
  CommAlgCat.of A₀ Γ(X, U.U)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The algebra map for
a refinement, including the case of enlarging the set of generators. -/
@[expose] public def chartMap {U V : DiagonalChart f} (i : U ⟶ V) :
    chartRing f U →ₐ[A₀] chartRing f V :=
  let h := (show U.Refines V from leOfHom i).subset
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun x => by
      change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
        X.presheaf.map (homOfLE (le_top : U.U ≤ ⊤)).op ≫
        X.presheaf.map (homOfLE h).op) x = _
      rw [← X.presheaf.map_comp]
      rfl }

variable [Smooth f]

/-- The coordinate ring of a chart is a smooth algebra over the given base. -/
public theorem chart_smooth (U : DiagonalChart f) : Algebra.Smooth A₀ (chartRing f U) := by
  change (openScalars f U.U).Smooth
  have hle : U.U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hs : RingHom.Smooth (f.appLE ⊤ U.U hle).hom :=
    HasRingHomProperty.appLE @Smooth f ‹Smooth f› ⟨⊤, isAffineOpen_top _⟩ ⟨U.U, U.affine⟩ hle
  have hcomp : openScalars f U.U =
      (f.appLE ⊤ U.U hle).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A₀)).inv.hom := by
    rw [openScalars, ← CommRingCat.hom_comp]
    congr 1
  rw [hcomp]
  exact RingHom.Smooth.propertyIsLocal.respectsIso.2 _
    ((Scheme.ΓSpecIso (CommRingCat.of A₀)).symm.commRingCatIsoToRingEquiv) hs


/-- The actual toric polynomial structure of a diagonal chart, viewed as
a primewise chart. Thus the uncompleted envelope agrees definitionally
with the one used in the site diagram. -/
@[expose] public def envelopeChart (U : DiagonalChart f) : Chart G (chartRing f U) where
  smooth := chart_smooth f U
  generators := U.V
  generate := by
    let := (openScalars f U.U).toAlgebra
    have h : (MvPolynomial.aeval (R := A₀)
        (Subtype.val : U.V → Γ(X, U.U))).range = ⊤ :=
      (AlgHom.range_eq_top _).mpr U.generates
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype,
      Finset.setOfPred_mem] at h
    exact h
  toric := fun a => U.polynomialLambda a N
  adams := fun a k hk => (U.lambda_exists a N).exists.choose_spec ⟨k, Nat.pos_of_ne_zero hk⟩

private theorem members {U V : DiagonalChart f} (i : U ⟶ V) :
    ∀ v ∈ (envelopeChart f N U).generators, chartMap f i v ∈ (envelopeChart f N V).generators :=
  (show U.Refines V from leOfHom i).members

local notation "M" U:arg => model N (envelopeChart f N U) p

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The diagram of affine
Čech–Alexander algebras over the completed base before reduction. -/
public def resolutionDiagram : DiagonalChart f ⥤ CosimplicialObject (CommAlgCat.{u} B) where
  obj U := (M U).F.algebras
  map {U V} i := (M U).res (M V) (chartMap f i) (members f N i)
  map_id U := (M U).res_id _ _ (fun x => by
    change (X.presheaf.map (𝟙 (Opposite.op U.U))) x = x
    rw [X.presheaf.map_id]
    rfl)
  map_comp {U V W} i j := (M U).res_comp (M V) (M W) _ _ _ _ _ _ (fun x => by
    let h := (show U.Refines V from leOfHom i).subset
    let k := (show V.Refines W from leOfHom j).subset
    change (X.presheaf.map ((homOfLE h).op ≫ (homOfLE k).op)) x = _
    rw [X.presheaf.map_comp]
    rfl)

/-- The Adams diagonals can be chosen together with the evaluations and
substitutions on the unraised coordinates. Each evaluation is an integral
quasi-isomorphism on alternating cochains. -/
public theorem evaluatedDiagonals :
    let forgetAlg := forget₂ (CommAlgCat.{u} B) (AlgCat.{u} B) ⋙
      forget₂ (AlgCat.{u} B) (ModuleCat.{u} B)
    ∃ (D : ∀ U, MarkedDiagram N (envelopeChart f N U) p)
      (hD : ∀ U, (D U).IsAdamsDiagonal)
      (α : ∀ U, (resolutionDiagram f N p).obj U ⟶ (D U).algebras),
      (∀ U, QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} B)).map
        (Functor.whiskerRight (α U) forgetAlg))) ∧
      ∀ {U V : DiagonalChart f} (i : U ⟶ V),
        ∃ d : (D U).algebras ⟶ (D V).algebras,
          α U ≫ d = (resolutionDiagram f N p).map i ≫ α V ∧
          ∀ (a : SimplexCategory) (v : Fin (a.len+1) × U.V),
            (d.app a).hom ((D U).polynomialMap (hD U) a (MvPolynomial.X v)) =
              (D V).polynomialMap (hD V) a (MvPolynomial.X
                (v.1, ⟨chartMap f i v.2.val, (show U.Refines V from leOfHom i).members
                  v.2.val v.2.property⟩)) := by
  intro F
  refine ⟨fun U => (M U).D, fun U => (M U).hD, fun U => (M U).ev,
    fun U => p_comparison _ _ (M U).hF (M U).hD _ (M U).hev, ?_⟩
  intro U V i
  let m := M U
  let n := M V
  let h := members f N i
  obtain ⟨r, k, d, hr, hk, _, hd, he⟩ := evaluation_restriction (chartMap f i) h
    m.F m.D n.F n.D m.hF m.hD n.hF n.hD m.ev m.hev n.ev n.hev
  have eq : k = m.res n (chartMap f i) h :=
    m.respects_unique n _ h ⟨r, hr, hk⟩ (m.restrictions n (chartMap f i) h).choose_spec.1
  refine ⟨d, he.trans (congrArg (· ≫ n.ev) eq), hd⟩

/-- The value on each chart is a Čech–Alexander resolution with the specified generators. -/
public theorem resolutionDiagram_affine (U : DiagonalChart f) :
    ∃ (V : Chart G (chartRing f U)) (D : MarkedDiagram N V p),
      V.generators = U.V ∧ D.IsCechAlexander ∧ (resolutionDiagram f N p).obj U = D.algebras :=
  ⟨_, (M U).F, rfl, (M U).hF, rfl⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The diagram of alternating
cochains on the Cartier fibres of affine Čech–Alexander resolutions. -/
@[expose] public def chartCochains : DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} C) ℕ :=
  resolutionDiagram f N p ⋙
    (Functor.whiskeringRight SimplexCategory _ _).obj (cartierFibre J) ⋙ affineCochains C

/-- Each value of the diagram computes the derived Cartier fibre of
an Adams diagonal on the given open with its specified generators. -/
public theorem chartCochains_affine (U : DiagonalChart f) :
    ∃ (V : Chart G (chartRing f U)) (D : MarkedDiagram N V p),
      V.generators = U.V ∧ D.IsAdamsDiagonal ∧
      Nonempty ((scalarExtension (Ideal.Quotient.mk J)).obj (affineComplex D.algebras) ≅
        DerivedCategory.Q.obj (((chartCochains f N p).obj U).extend ComplexShape.embeddingUpNat)) := by
  let m := M U
  have : QuasiIso ((reduce J).map m.ev) :=
    p_comparison_cartierFibre m.F m.D m.hF m.hD m.ev m.hev
  refine ⟨_, m.D, rfl, m.hD,
    ⟨diagonalFibreIso m.D ≪≫ (asIso (DerivedCategory.Q.map
      (extendMap ((reduce J).map m.ev) ComplexShape.embeddingUpNat))).symm⟩⟩

local notation "W" U:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[chartRing f U]^n (KaehlerDifferential A₀ (chartRing f U))))

private theorem chart_natural {U V : DiagonalChart f} (i : U ⟶ V) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ModuleCat.ofHom (HodgeTateCup.restrict (chartMap f i) n P) ≫ ((M V).cohomology n).hom =
      ((M U).cohomology n).hom ≫
        (chartCochains f N p ⋙ homologyFunctor _ _ n).map i := by
  let := (completedResidue G p).toAlgebra
  exact (M U).cohomology_natural (M V) (chartMap f i) (members f N i) n

private def viaIso {I D : Type*} [Category* I] [Category* D] (Y₁ : I ⥤ D)
    (obj : I → D) (map : ∀ {U V : I}, (U ⟶ V) → (obj U ⟶ obj V))
    (e : ∀ U, obj U ≅ Y₁.obj U)
    (nat : ∀ {U V} (i : U ⟶ V), map i ≫ (e V).hom = (e U).hom ≫ Y₁.map i) : I ⥤ D where
  obj := obj
  map := map
  map_id U := by
    rw [← cancel_mono (e U).hom, nat, Y₁.map_id, Category.comp_id, Category.id_comp]
  map_comp {U V Z} i k := by
    rw [← cancel_mono (e Z).hom, nat, Y₁.map_comp, Category.assoc,
      nat k, ← Category.assoc, ← Category.assoc, nat i]

private def formsViaCohomology (j : ℕ) : DiagonalChart f ⥤ ModuleCat.{u} C :=
  letI := (completedResidue G p).toAlgebra
  viaIso (chartCochains f N p ⋙ homologyFunctor _ _ j)
    (fun U => ModuleCat.of C (W U j))
    (fun i => ModuleCat.ofHom (HodgeTateCup.restrict (chartMap f i) j P))
    (fun U => (M U).cohomology j) (fun i => chart_natural f N p i j)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Continuous forms in
degree `j` on the chart category. Restriction is completed base change
of the pullback of exterior powers. The conormal is oriented by `N.d p`. -/
@[expose] public def chartForms (j : ℕ) : DiagonalChart f ⥤ ModuleCat.{u} C :=
  letI := (completedResidue G p).toAlgebra
  { obj := fun U => ModuleCat.of C (W U j)
    map := fun i => ModuleCat.ofHom (HodgeTateCup.restrict (chartMap f i) j P)
    map_id := by exact fun U => (formsViaCohomology f N p j).map_id U
    map_comp := by exact fun i k => (formsViaCohomology f N p j).map_comp i k }

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The oriented Hodge–Tate
isomorphism as an isomorphism of diagrams, compatible with all refinements. -/
public def chartFormsIso (j : ℕ) :
    chartForms f N p j ≅ chartCochains f N p ⋙ homologyFunctor _ _ j :=
  NatIso.ofComponents (fun U => (M U).cohomology j) (fun i => chart_natural f N p i j)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. On every refinement of
affine opens, the natural comparison of the actual complexes used for the
spectral sequence identifies the wedge with the Alexander–Whitney product.
The normalized equation orients the dual powers of the conormal. -/
public theorem chartFormsIso_mul (U : DiagonalChart f) (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W U i) (y : W U j),
      (chartFormsIso f N p (i+j)).hom.app U
        (HodgeTateCup.completedWedge A₀ (chartRing f U) (p.val : C) i j x y) =
      HodgeTateCup.cup ((resolutionDiagram f N p).obj U ⋙ cartierFibre J)
        (rfl : i+j = i+j)
        ((chartFormsIso f N p i).hom.app U x)
        ((chartFormsIso f N p j).hom.app U y) := by
  let := (completedResidue G p).toAlgebra
  exact (M U).cohomology_mul i j

end Charts

end Masullo.ADIV.Interpolation.HodgeTateSpectral
