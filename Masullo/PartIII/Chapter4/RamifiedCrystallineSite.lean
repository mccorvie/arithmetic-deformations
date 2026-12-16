module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Mathlib.CategoryTheory.Functor.Currying
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite_Imports

/-! Complete §§III.4.2.3.2–III.4.2.3.5, pp. 316–320. The embedding comparison and affine correspondence between crystals and connection operators. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open scoped TensorProduct Simplicial

section EmbeddingComparison

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section PushforwardAndBerthelot

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.3.4, p. 318. The uniform factorial bound at index `r + 1`
on the ideal sheaf of a thickening. -/
def AtBound {X : Over (specB H)} (T : RamifiedCrisObj M X) (r : ℕ) : Prop :=
  ∀ V : T.T.left.Opens,
    letI : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
    (T.dpow V).factorialFiltration (r+1) = ⊥

/-- Paper: Complete III.4.2.3.4, p. 318. The bounded thickenings representing tuples of lifts,
with the universal arrows for changes of level, vertex and étale chart. These data depend
only on the embedding. -/
structure EmbeddingEnvelopeDiagram {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) where
  diagram : ((ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) ⥤ (RamifiedCrisObj M X)ᵒᵖ
  baseIso (i : (ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) :
    (diagram.obj i).unop.U ≅ i.2.unop
  vertex (i : (ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) :
    Fin (i.1.2.len + 1) → ((diagram.obj i).unop.T ⟶ Y.obj)
  bound (i) : AtBound M (diagram.obj i).unop i.1.1.unop
  over_embedding (i k) :
    (diagram.obj i).unop.i ≫ (vertex i k).left = (diagram.obj i).unop.U.hom ≫ j.left
  universal (i) (Z : RamifiedCrisObj M X) (hz : AtBound M Z i.1.1.unop)
      (u : Z.U ⟶ i.2.unop) (q : Fin (i.1.2.len + 1) → (Z.T ⟶ Y.obj))
      (hq : ∀ k, Z.i ≫ (q k).left = Z.U.hom ≫ j.left) :
    ∃! f : Z ⟶ (diagram.obj i).unop, f.u ≫ (baseIso i).hom = u ∧ ∀ k, f.t ≫ vertex i k = q k
  map_base {i i'} (f : i ⟶ i') :
    (diagram.map f).unop.u ≫ (baseIso i).hom = (baseIso i').hom ≫ f.2.unop
  map_vertex {i i'} (f : i ⟶ i') (k : Fin (i.1.2.len + 1)) :
    (diagram.map f).unop.t ≫ vertex i k = vertex i' (f.1.2.toOrderHom k)

/-- Paper: Complete III.4.2.3.4, p. 318. Existence of the representing tower for the embedding. -/
theorem exists_embeddingEnvelopeDiagram {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    Nonempty (EmbeddingEnvelopeDiagram M j) := by sorry

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation on the representing thickenings identifies
the entire diagram of étale sheaves with the crystal values. -/
def IsEmbeddingEnvelopeTower' {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) (ℳ : RamifiedCrisCrystal M X)
    (tower : ℕᵒᵖ ⥤ CosimplicialObject
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) : Prop :=
  Nonempty (Functor.uncurry.obj (Functor.uncurry.obj tower ⋙
    sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj)

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation of a crystalline sheaf on one fixed
representing diagram, with étale sheafification on each chart presheaf. -/
def embeddingEnvelopeTowerFunctor {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      (ℕᵒᵖ ⥤ CosimplicialObject
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :=
  sheafToPresheaf (ramifiedCrisTopology M X) _ ⋙
    (Functor.whiskeringLeft _ _ _).obj D.diagram ⋙ Functor.curry ⋙
    (Functor.whiskeringRight _ _ _).obj (presheafToSheaf X.left.smallEtaleTopology _) ⋙
    Functor.curry

/-- Paper: Complete III.4.2.3.4, p. 318. The diagram of crystal values already satisfies
étale descent, so the tower recovers those values and all their arrows. -/
theorem embeddingEnvelopeTower_spec {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) (ℳ : RamifiedCrisCrystal M X) :
    IsEmbeddingEnvelopeTower' M D ℳ ((embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf) := by sorry

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. A map of coefficient
sheaves gives a map of normalized towers by evaluation on the fixed diagram. -/
def embeddingNormalizedTowerFunctor {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      (ℕᵒᵖ ⥤ DerivedCategory
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :=
  embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some ⋙
    (Functor.whiskeringRight _ _ _).obj
      (normalizedCosimplicialSheafFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. The canonical inverse system of
normalized cochain complexes `r ↦ N(ℳ^•_{r+1})` in `D(X_ét, B)` for a closed immersion
`X ↪ Y` (`Y` smooth) and a quasi-coherent crystal `ℳ`. -/
def embeddingNormalizedTower {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    ℕᵒᵖ ⥤ DerivedCategory
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :=
  (embeddingNormalizedTowerFunctor M j hj).obj ℳ.sheaf

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation of the normalized envelope tower on an
étale chart `U → X`. -/
def embeddingTowerSections {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) (U : X.left.Etale) :
    ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℕ :=
  ((embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some).obj ℳ.sheaf) ⋙
    normalizedCosimplicialSheafFunctor ⋙
    (sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Paper: Complete Theorem III.4.2.3.2 (Comparison with the complex of divided differences),
(III.4.2.3.9), p. 318. For a closed immersion `X ↪ Y` with `Y` smooth over `B` and a
quasi-coherent crystal `ℳ` on `Cris_A(X/B)`, `R u_* ℳ ≃ R lim_r N(ℳ^•_r)` in `D(X_ét, B)`.
The Milnor comparison maps commute with maps of crystal coefficients. -/
theorem ramifiedCris_embedding_comparison {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    let towerFunctor := embeddingNormalizedTowerFunctor M j hj
    let stages (ℳ : RamifiedCrisCrystal M X) (r : ℕ) :=
      (towerFunctor.obj ℳ.sheaf).obj (op r)
    ∃ (hp : ∀ ℳ : RamifiedCrisCrystal M X, HasProduct (stages ℳ))
      (p : ∀ ℳ : RamifiedCrisCrystal M X,
        letI := hp ℳ
        ramifiedCrisPushforward M ℳ.sheaf ⟶ ∏ᶜ stages ℳ),
      (∀ ℳ : RamifiedCrisCrystal M X,
        letI := hp ℳ
        let K := ramifiedCrisPushforward M ℳ.sheaf
        ∃ δ : (∏ᶜ stages ℳ) ⟶ K⟦(1 : ℤ)⟧, Triangle.mk (p ℳ)
          (Pi.lift (f := stages ℳ) (P := ∏ᶜ stages ℳ) fun r : ℕ ↦ Pi.π (stages ℳ) r -
            Pi.π (stages ℳ) (r + 1) ≫
              (towerFunctor.obj ℳ.sheaf).map (homOfLE (Nat.le_succ r)).op)
          δ ∈ distTriang (DerivedCategory
            (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))))) ∧
      ∀ {ℳ 𝒩 : RamifiedCrisCrystal M X} (α : ℳ.sheaf ⟶ 𝒩.sheaf),
        letI := hp ℳ
        letI := hp 𝒩
        (ramifiedCrisPushforwardDerivedFunctor M X).map α ≫ p 𝒩 =
          p ℳ ≫ Limits.Pi.map (f := stages ℳ) (g := stages 𝒩) (fun r : ℕ ↦
            (towerFunctor.map α).app (op r)) := by sorry

/-- Paper: Complete Theorem III.4.2.3.2 (hypercohomology), p. 318. Global étale hypercohomology
of `R u_* ℳ` (hence of `R lim_r N(ℳ^•_r)`) computes the ramified crystalline cohomology
`RΓ(Cris_A(X/B), ℳ)`. -/
theorem ramifiedCris_embedding_hypercohomology {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let Γét := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op Xid)
    let tower := embeddingNormalizedTower M j hj ℳ
    ∃ (hp : HasProduct (fun r : ℕ ↦ tower.obj (op r))) (I : CochainComplex
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℕ),
      letI := hp
      Pretriangulated.IsDerivedLimit tower (DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      (∀ n, Injective (I.X n)) ∧
      Nonempty (ramifiedCrisPushforward M ℳ.sheaf ≅
        DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      Nonempty (DerivedCategory.Q.obj
        (((Γét.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
          ComplexShape.embeddingUpNat) ≅
        ramifiedCrisSheafCohomology M X ℳ.sheaf) := by sorry

/-- Paper: Complete Theorem III.4.2.3.2 (smooth coordinate complex), p. 318. For `X = Y = Spec R`
smooth affine with étale coordinates `t : FrameTaylor f` and the structure crystal `𝒪`, the
inverse limit of the normalized complexes on `Spec R` is isomorphic to `dividedDiffComplex M t`. -/
theorem ramifiedCris_smooth_coordinate_complex {l : ℕ} (R : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj} (t : FrameTaylor f) :
    let X : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
    let Xid : X.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.obj.left) inferInstance
    Nonempty (lim.obj
        (embeddingTowerSections M (𝟙 X.obj) inferInstance
          (ramifiedCrisStructureCrystal M X.obj) Xid) ≅
      ((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (dividedDiffComplex M t)) := by sorry

/-- Paper: Complete Theorem III.4.2.3.2 (affine closed immersions), pp. 318–319.
For `X = Spec R ↪ Y = Spec P` with an étale frame on the smooth ambient scheme, the
degree-zero limit for the structure crystal is the completed envelope of `X` in `Y`.
The degree-zero limit for a crystal is a module over this envelope. In both cases
the operators are the coefficients of second-to-first transport in the divided
monomials of the ambient coordinate differences. The crystal's normalized limit
is the divided-difference complex for these operators. -/
theorem ramifiedCris_closedImmersion_coordinate_complex {l : ℕ}
    {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (P : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] P.obj} (t : FrameTaylor f)
    {X : Over (specB H)}
    (_hX : X = Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op))
    (j : X ⟶ (specBFunctor H).obj (op P)) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    let Y : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let D := (exists_embeddingEnvelopeDiagram M (Y := Y) j hj).some
    let index (r : ℕᵒᵖ) (a : SimplexCategory) := ((r, a), op Xid)
    let T (r a : ℕ) := (D.diagram.obj (index (op r) ⦋a⦌)).unop
    let vertexZero := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op Xid)) ⋙ D.diagram
    let thickening : RamifiedCrisObj M X ⥤ Scheme :=
      { obj := fun A ↦ A.T.left
        map := fun g ↦ g.t.left
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let rings := vertexZero ⋙ thickening.op ⋙ Scheme.Γ
    let Dhat := lim.obj rings
    let tower := fun C ↦ embeddingTowerSections M (Y := Y) j hj C Xid
    let K := lim.obj (tower ℳ)
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let N := res.obj (K.X 0)
    let vertexMap (r : ℕ) (k : Fin 2) : T r 1 ⟶ T r 0 :=
      (D.diagram.map (show index (op r) ⦋0⦌ ⟶ index (op r) ⦋1⦌ from
        ((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋1⦌ k), 𝟙 (op Xid)))).unop
    let ambientSections : P.obj →+* Γ(Y.obj.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
        (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    let monomial (r : ℕ) (ν : Fin l → ℕ) : Γ((T r 1).T.left, ⊤) :=
      letI : Algebra (𝓞 H) Γ((T r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      ∏ i, ((T r 1).dpow ⊤).dpow (ν i)
        ((D.vertex (index (op r) ⦋1⦌) 1).left.appTop (ambientSections (f (MvPolynomial.X i))) -
          (D.vertex (index (op r) ⦋1⦌) 0).left.appTop (ambientSections (f (MvPolynomial.X i))))
    ∃ (ambient : P.obj →+* Dhat)
      (e : tower ℳ ⋙ HomologicalComplex.eval _ _ 0 ≅ vertexZero ⋙ ℳ.sheaf.obj),
      letI : Algebra (𝓞 H) Dhat := (ambient.comp (algebraMap (𝓞 H) P.obj)).toAlgebra
      letI : Module P.obj Dhat := Module.compHom Dhat ambient
      let project (r : ℕ) (x : N) :=
        (e.hom.app (op r)) (((limit.π (tower ℳ) (op r)).f 0) x)
      ∃ (action : Module Dhat N),
        letI := action
        letI : Module P.obj N := Module.compHom N ambient
        ∃ (_ : IsScalarTower (𝓞 H) P.obj Dhat) (_ : IsScalarTower (𝓞 H) P.obj N)
          (_ : IsScalarTower (𝓞 H) Dhat N)
          (connD : RamifiedConnectionOperators M t.ofFrameTaylor Dhat)
          (conn : RamifiedConnectionOperators M t.ofFrameTaylor N),
          Nonempty ((ModuleCat.uliftFunctor.{1, 0} (𝓞 H)).obj (ModuleCat.of (𝓞 H) Dhat) ≅
            res.obj ((lim.obj (tower (ramifiedCrisStructureCrystal M X))).X 0)) ∧
          (∀ (r : ℕ) (b : P.obj),
            limit.π rings (op r) (ambient b) =
              (D.vertex (index (op r) ⦋0⦌) 0).left.appTop (ambientSections b)) ∧
          (∀ (r : ℕ) (b : Dhat) (x : N),
            project r (b • x) = (ℳ.modStruct (T r 0)).smul (limit.π rings (op r) b) (project r x)) ∧
          (∀ (ν : Fin l → ℕ) (b : Dhat) (x : N),
            conn.op ν (b • x) =
              ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
                (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) •
                  (connD.op (fun i ↦ (p i).1) b • conn.op (fun i ↦ (p i).2) x)) ∧
          (∀ (r : ℕ) (b : Dhat),
            let term (ν : Fin l → ℕ) := monomial r ν *
              (vertexMap r 0).t.left.appTop (limit.π rings (op r) (connD.op ν b))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              (vertexMap r 1).t.left.appTop (limit.π rings (op r) b) = ∑ ν ∈ s, term ν) ∧
          (∀ (r : ℕ) (x : N),
            letI := ℳ.modStruct (T r 1)
            let term (ν : Fin l → ℕ) := monomial r ν •
              ℳ.sheaf.obj.map (vertexMap r 0).op (project r (conn.op ν x))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              ℳ.sheaf.obj.map (vertexMap r 1).op (project r x) = ∑ ν ∈ s, term ν) ∧
          Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≅
            dividedDiffComplexWithConn M conn) := by sorry

section CrystalOperators

variable {l : ℕ} {R : (smoothBAlgebras H).FullSubcategory}
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj} (t : FrameTaylor f)
local notation "Xr" => (Over.mk (Scheme.Spec.map
  (op (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)))) : Over (specB H))
local notation "O" => trivialRamifiedCrisObj M Xr
local notation "σ" => (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R.obj))))

/-- Paper: Complete III.4.2.3.5, pp. 319–320. A module in the crystal's universe
with its connection operators in the given global frame. -/
structure WithOps where
  N : ModuleCat.{1} R.obj
  base : Module (𝓞 H) N
  tower : letI := base; IsScalarTower (𝓞 H) R.obj N
  conn : letI := base; letI := tower; RamifiedConnectionOperators M t.ofFrameTaylor N

/-- Paper: Complete III.4.2.3.5, (III.4.2.3.10), p. 319. Evaluation on the
identity thickening identifies the module and the second-to-first Taylor transport. -/
structure Matches (C : RamifiedCrisCrystal M Xr) (A : WithOps M t) where
  e : A.N ≃+ C.sheaf.obj.obj (op O)
  linear (b : R.obj) (x : A.N) :
    e (b • x) = (C.modStruct O).smul (σ b) (e x)
  transport (T : RamifiedCrisObj M Xr) (p q : T ⟶ O) (r : ℕ)
      (_ : AtBound M T r) (x : A.N) :
    letI := C.modStruct T
    letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let z := fun j ↦ σ (f (MvPolynomial.X j))
    let d := fun j ↦ q.t.left.appTop (z j) - p.t.left.appTop (z j)
    letI := A.base
    letI := A.tower
    let term := fun ν : Fin l → ℕ ↦
      (∏ j, (T.dpow ⊤).dpow (ν j) (d j)) •
        C.sheaf.obj.map p.op (e (A.conn.op ν x))
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
      C.sheaf.obj.map q.op (e x) = ∑ ν ∈ s, term ν

/-- Paper: Complete III.4.2.3.4–III.4.2.3.5, pp. 319–320. On a smooth framed affine,
crystals and modules with connection operators correspond, and horizontal maps give
unique crystal maps. The global equivalence by divided diagonals on p. 319 and the
comparison over an arbitrary `B₀` require further site constructions. -/
theorem crystalComparison :
    (∀ C : RamifiedCrisCrystal M Xr, ∃ A, Nonempty (Matches M t C A)) ∧
    (∀ A : WithOps M t, ∃ C, Nonempty (Matches M t C A)) ∧
    ∀ {C D : RamifiedCrisCrystal M Xr} {A B : WithOps M t}
      (a : Matches M t C A) (b : Matches M t D B) (u : A.N →ₗ[R.obj] B.N),
      letI := A.base
      letI := A.tower
      letI := B.base
      letI := B.tower
      (∀ ν x, u (A.conn.op ν x) = B.conn.op ν (u x)) ↔
      ∃! v : C.sheaf ⟶ D.sheaf,
        (∀ x, v.hom.app (op O) (a.e x) = b.e (u x)) ∧
        ∀ (T : RamifiedCrisObj M Xr) (s : Γ(T.T.left, ⊤)) (x : C.sheaf.obj.obj (op T)),
          letI := C.modStruct T
          letI := D.modStruct T
          v.hom.app (op T) (s • x) = s • v.hom.app (op T) x := by sorry

/-- Paper: Complete Theorem III.4.2.3.2 and (III.4.2.3.10), pp. 318–319.
On an affine identity embedding the normalized envelope tower with crystal
coefficients is the complex of divided differences for the matched operators. -/
theorem ramifiedCris_coefficient_coordinate_complex (C : RamifiedCrisCrystal M Xr)
    (A : WithOps M t) (_ : Matches M t C A) :
    letI := A.base
    letI := A.tower
    let X : (smoothBSchemes H).FullSubcategory := ⟨Xr,
      (specBFunctor_obj H (op R)) ▸ specBFunctor_smooth H R⟩
    let Xid : (Xr).left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 (Xr).left) inferInstance
    let res := ModuleCat.restrictScalars (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (lim.obj (embeddingTowerSections M (Y := X) (𝟙 Xr) (isClosedImmersion_id (Xr).left) C Xid))) ≅
      dividedDiffComplexWithConn M A.conn) := by sorry

end CrystalOperators

end PushforwardAndBerthelot

end EmbeddingComparison

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

section PolynomialLineWitness

private theorem polynomialLine_differential_ne_zero
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) :
    ∃ u : dividedDiffCochains M (MvPolynomial (Fin 1) (𝓞 H)) 1 0,
      dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) 0 u ≠ 0 := by
  let R := MvPolynomial (Fin 1) (𝓞 H)
  obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := 1)
    (MvPolynomial.X (R := 𝓞 H) (0 : Fin 1))
  dsimp only at hu
  let ν : NonzeroMultiIndex 1 := ⟨fun _ ↦ 1, fun h ↦ Nat.one_ne_zero (congrFun h 0)⟩
  have hshift : t.ofFrameTaylor.lift 0 (MvPolynomial.X 0) =
      PowerSeries.C (MvPolynomial.X 0) + PowerSeries.X := by
    change t.lift 0 (MvPolynomial.X 0) = _
    have h := t.shift 0 0
    rw [AlgHom.id_apply, ite_eq_left (rfl : (0 : Fin 1) = 0)] at h
    exact h
  have hdir : frameTaylorDir t.ofFrameTaylor 0 1 (MvPolynomial.X 0) = (1 : R) := by
    rw [frameTaylorDir]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
      hshift, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, Nat.one_ne_zero, ite_false,
      ite_true, zero_add]
  have hpartial : frameTaylorPartial t.ofFrameTaylor ν.1 (MvPolynomial.X 0) = (1 : R) := by
    simpa only [ν, frameTaylorPartial, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.foldr_cons, List.foldr_nil, LinearMap.comp_apply, LinearMap.id_apply] using hdir
  refine ⟨u, fun h ↦ one_ne_zero (α := R) ?_⟩
  have hcoeff := dividedDiffDifferential_deg0 M t.ofFrameTaylor u ν
  rw [h, dividedDiffCochainsCoeff_zero, hu, hpartial] at hcoeff
  simpa only [multiScalarFactorial, Fin.prod_univ_one, ν, scalarFactorial_one, one_smul]
    using hcoeff.symm

private theorem polynomialLine_zeroSection {H : Type} [Field H] [NumberField H] :
    let R := MvPolynomial (Fin 1) (𝓞 H)
    let X : Over (specB H) := Over.mk
      (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op)
    let X₀ : Over (specB H) := Over.mk
      (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H))).op)
    ∃ (atZero : R →ₐ[𝓞 H] 𝓞 H) (j : X₀ ⟶ X),
      atZero (MvPolynomial.X 0) = 0 ∧
      j.left = Scheme.Spec.map (CommRingCat.ofHom atZero.toRingHom).op ∧
      IsClosedImmersion j.left ∧ ¬ IsIso j.left := by
  intro R X X₀
  let atZero : R →ₐ[𝓞 H] 𝓞 H := MvPolynomial.aeval (fun _ ↦ 0)
  let f := CommRingCat.ofHom atZero.toRingHom
  let j : X₀ ⟶ X := Over.homMk (Scheme.Spec.map f.op) (by
    have h : CommRingCat.ofHom (algebraMap (𝓞 H) R) ≫ f =
        CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      exact atZero.commutes b
    change Scheme.Spec.map f.op ≫ Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op =
        Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H))).op
    rw [← Scheme.Spec.map_comp, ← op_comp, h])
  have hz : atZero (MvPolynomial.X 0) = 0 := MvPolynomial.aeval_X _ _
  refine ⟨atZero, j, hz, rfl, IsClosedImmersion.spec_of_surjective f ?_, fun hj ↦ ?_⟩
  · intro b
    exact ⟨algebraMap (𝓞 H) R b, (atZero.commutes b).trans (Algebra.algebraMap_self_apply b)⟩
  · have : IsIso (Scheme.Spec.map f.op) := hj
    have : IsIso f.op := isIso_of_reflects_iso _ Scheme.Spec
    have : IsIso f := inferInstanceAs (IsIso f.op.unop)
    exact (MvPolynomial.X_ne_zero (R := 𝓞 H) (σ := Fin 1) 0)
      ((ConcreteCategory.bijective_of_isIso f).1 (hz.trans (map_zero atZero).symm))

end PolynomialLineWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §§III.4.2.3.2–III.4.2.3.5:
over `F = H = ℚ` at any rational prime `p`, on the affine line `R = B[x]` with its canonical
étale frame `f = id : B[x] → B[x]`, `FrameTaylor f` exists, `trivialConnectionOperators M t`
satisfies `∇_1(x) = 1 ≠ 0`, `dividedDiffDifferential` sends the 0-cochain `x` to a nonzero
1-cochain, and `Cris_A(Spec R / B)` is inhabited by `trivialRamifiedCrisObj` with a nontrivial
structure crystal. The zero section of the line gives a proper closed immersion
with the same ambient frame and with functorial resolutions on its crystalline site. -/
theorem ramifiedCrystallineSite_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (R : (smoothBAlgebras ℚ).FullSubcategory)
      (f : MvPolynomial (Fin 1) (𝓞 ℚ) →ₐ[𝓞 ℚ] R.obj) (t : FrameTaylor f),
      let X : (smoothBSchemes ℚ).FullSubcategory :=
        ⟨Over.mk (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj)))),
          (specBFunctor_obj ℚ (op R)) ▸ specBFunctor_smooth ℚ R⟩
      let T := trivialRamifiedCrisObj M X.obj
      let C := ramifiedCrisStructureCrystal M X.obj
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      v.asIdeal.absNorm = p ∧
      v.asIdeal.LiesOver v.asIdeal ∧
      (1 : R.obj) ≠ 0 ∧ Function.Bijective f ∧
      (∃ u : dividedDiffCochains M R.obj 1 0,
        dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) 0 u ≠ 0) ∧
      ContainsRamifiedCrisCover M T ⊤ ∧
      (∃ D : EmbeddingEnvelopeDiagram M (Y := X) (𝟙 X.obj),
        IsEmbeddingEnvelopeTower' M D C ((embeddingEnvelopeTowerFunctor M D).obj C.sheaf)) ∧
      (∃ A, Nonempty (Matches M t C A)) ∧
      (let X₀ : Over (specB ℚ) :=
          Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (𝓞 ℚ))).op)
        ∃ (atZero : R.obj →ₐ[𝓞 ℚ] (𝓞 ℚ)) (j : X₀ ⟶ X.obj),
          atZero (f (MvPolynomial.X 0)) = 0 ∧
          j.left = Scheme.Spec.map (CommRingCat.ofHom atZero.toRingHom).op ∧
          IsClosedImmersion j.left ∧ ¬ IsIso j.left ∧
          Nonempty (Resolutions
            (Sheaf (ramifiedCrisTopology M X₀) (ModuleCat.{1} (ULift.{1} (𝓞 ℚ)))))) := by
  obtain ⟨g, c, v, s, M, _, _, _, _, hnorm, _, _, _, _, _, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  let P := MvPolynomial (Fin 1) (𝓞 ℚ)
  have hsmooth : Algebra.Smooth (𝓞 ℚ) P := ⟨inferInstance, inferInstance⟩
  let R : (smoothBAlgebras ℚ).FullSubcategory := ⟨CommAlgCat.of (𝓞 ℚ) P, hsmooth⟩
  let f : MvPolynomial (Fin 1) (𝓞 ℚ) →ₐ[𝓞 ℚ] R.obj := AlgHom.id (𝓞 ℚ) P
  let t : FrameTaylor f :=
    (frameTaylor_existsUnique f (RingHom.Etale.of_bijective Function.bijective_id)).1.some
  refine ⟨g, c, M, v, R, f, t, (specBFunctor_obj ℚ (op R)).symm, hnorm, s.liesOver,
    one_ne_zero, Function.bijective_id, polynomialLine_differential_ne_zero M t, ?_, ?_, ?_, ?_⟩
  · let X : Over (specB ℚ) := Over.mk
      (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj))))
    intro x
    refine ⟨_, 𝟙 _, trivial, ⟨?_, ?_⟩, ⟨x, ?_⟩⟩
    · change Etale (𝟙 X.left)
      infer_instance
    · exact IsPullback.of_id_fst
    · change (𝟙 X.left : X.left ⟶ X.left).base x = x
      rw [Scheme.Hom.id_base]
      rfl
  · let X : (smoothBSchemes ℚ).FullSubcategory := ⟨Over.mk
        (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj)))),
        (specBFunctor_obj ℚ (op R)) ▸ specBFunctor_smooth ℚ R⟩
    obtain ⟨D⟩ := exists_embeddingEnvelopeDiagram M (Y := X) (𝟙 X.obj)
      (isClosedImmersion_id X.obj.left)
    exact ⟨D, embeddingEnvelopeTower_spec M D _⟩
  · exact (crystalComparison M t).1 _
  · obtain ⟨atZero, j, hz, hj, hclosed, hproper⟩ := polynomialLine_zeroSection (H := ℚ)
    exact ⟨atZero, j, hz, hj, hclosed, hproper, exists_ramifiedCrisResolutions M _⟩

end NonVacuityWitness

end Masullo.ADIII
