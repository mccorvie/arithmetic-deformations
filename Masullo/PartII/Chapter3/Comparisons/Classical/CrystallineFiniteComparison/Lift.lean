module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLiftSite.Geometry
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Geometry
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Global
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BasePrecision

/-!
ADIV 5.3.1. The comparison on the source side is the global derived limit
of ordinary Kähler de Rham cochains of affine opens on the chosen lifting.
The pointwise refinement argument is adapted from ADIV §3.2 in Sec3.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "R" m:arg => S ⧸ Iₚ ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

open scoped Classical

private theorem chart_neighborhood [Smooth f] (N : Normalization G) (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ C : DiagonalChart f, x ∈ C.U ∧ C.U ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x) hx V.isOpen
  obtain ⟨C, rfl⟩ := diagonalChart_exists (f := f) N U hU
  exact ⟨C, hxU, hUV⟩

/-- On an affine subopen we can include the restrictions of both sets
of generators in a single finite presentation. -/
private theorem chart_refinement (C D E : DiagonalChart f) (h : E.U ≤ C.U ⊓ D.U) :
    ∃ H : DiagonalChart f, H.U = E.U ∧ C.Refines H ∧ D.Refines H := by
  let a : Γ(X, C.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_left)).op
  let b : Γ(X, D.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_right)).op
  let V := E.V ∪ (C.V.image a ∪ D.V.image b)
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars f E.U) (Subtype.val : V → Γ(X, E.U))) := by
    intro z
    obtain ⟨p, hp⟩ := E.generates z
    refine ⟨MvPolynomial.rename j p, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  refine ⟨⟨E.U, E.affine, V, hv⟩, rfl, ⟨h.trans inf_le_left, ?_⟩, ⟨h.trans inf_le_right, ?_⟩⟩
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a hv))
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hv))


/-- Each point of a scheme over X has a filtered family of chart opens.
Here charts include the generators and the arrows are genuine refinements. -/
public theorem chartOpens_filtered [Smooth f] (N : Normalization G)
    {Y : Scheme.{u}} (v : Y ⟶ X) (x : Y) :
    IsFiltered {c : DiagonalChart f // x ∈ ((chartOpens f v).obj c).unop} where
  nonempty := by
    obtain ⟨C,hC,_⟩ := chart_neighborhood f N ⊤ (v x) trivial
    exact ⟨⟨C,hC⟩⟩
  cocone_objs C D := by
    obtain ⟨E,hx,he⟩ :=
      chart_neighborhood f N (C.val.U ⊓ D.val.U) (v x) ⟨C.property,D.property⟩
    obtain ⟨H,hH,hi,hj⟩ := chart_refinement f C.val D.val E he
    exact ⟨⟨H,show v x ∈ H.U by rwa [hH]⟩, homOfLE hi, homOfLE hj, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

local notation:max "q" m:arg => RingHom.comp (red m) ρ
local notation:max "l" m:arg => Spec.map (CommRingCat.ofHom (q m))
local notation:max "g" m:arg => pullback.fst f (l m)
local notation:max "h" m:arg => pullback.snd f (l m)
local notation:max "r" m:arg => chartOpens f (g m)

/-- Relative de Rham cochains of the actual rings of sections of the
inverse-image opens on the lift. -/
@[expose] public def liftForms (m : ℕ) :
    DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  (r m ⋙ ringsOn (h m)) ⋙ formsFunctor (R m)

/-- The tensor product description agrees as a diagram with the geometric one. -/
public def liftFormsIso (m : ℕ) : finiteForms p f m ≅ liftForms p f m :=
  Functor.isoWhiskerRight (chartRingsIso f (q m)) (formsFunctor (R m))

variable [Smooth f]

/-- The comparison with geometric sections on every chart. -/
@[expose] public def toLiftForms (m : ℕ) : chartPD p f N m ⟶ liftForms p f m :=
  pdToDeRham p f N m ≫ (liftFormsIso p f m).hom

private theorem post {T : Type u} [CommRing T] {U V W : CochainComplex (ModuleCat.{u} T) ℕ}
    (a : U ⟶ V) (b : V ≅ W) (ha : QuasiIso a) : QuasiIso (a ≫ b.hom) :=
  (quasiIso_iff_comp_right a b.hom).mpr ha

/-- The comparison on actual inverse images is a quasi-isomorphism. -/
public theorem toLiftForms_quasiIso (m : ℕ) (C : DiagonalChart f) :
    QuasiIso ((toLiftForms p f N m).app C) :=
  post ((pdToDeRham p f N m).app C) ((liftFormsIso p f m).app C)
    (pdToDeRham_quasiIso p f N m C)

/-- Derived limit on the affine opens of the lifting. -/
@[expose] public def liftSections (m : ℕ) : DerivedCategory (ModuleCat.{u} (R m)) :=
  sectionsOfComplex (assemble (liftForms p f m))

/-- Paper: ADIV 5.3.1, p. 30. The global comparison with the ordinary
relative Kähler complex on affine opens of the lift, over the quotient base. -/
public def pdLiftIso {m : ℕ} (K : InjectiveResolution (PD m)) :
    pdSections p f N K ≅ liftSections p f m :=
  simplexSectionsIso K ≪≫ sectionsIso (assembleMap (D := PD m) (toLiftForms p f N m))
    (assembleMap_quasiIso (D := PD m) (toLiftForms p f N m) (toLiftForms_quasiIso p f N m))

section Reduction

variable {m n : ℕ}
local notation:max "step" i:arg => Ideal.Quotient.factorPow Iₚ i
local notation:max "res" i:arg => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (step i)) (ComplexShape.up ℕ)

/-- Reduction of forms on the lifted opens, via the tensor product description. -/
@[expose] public def liftFormsStep (i : n ≤ m) :
    liftForms p f m ⟶ liftForms p f n ⋙ res i :=
  (liftFormsIso p f m).inv ≫ finiteFormsStep p f i ≫
    Functor.whiskerRight (liftFormsIso p f n).hom (res i)

/-- The PD comparison commutes with reduction on the geometric charts. -/
public theorem toLiftForms_reduction (i : n ≤ m) :
    chartPDStep p N i f ≫ Functor.whiskerRight (toLiftForms p f N n) (res i) =
      toLiftForms p f N m ≫ liftFormsStep p f i := by
  unfold toLiftForms liftFormsStep
  erw [Functor.whiskerRight_comp, ← Category.assoc, pdToDeRham_reduction p f N i,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

local notation:max "φ" i:arg => liftMap ρ f (Ideal.pow_le_pow_right (I := Iₚ) i)
local notation:max "DRing" z:arg => Functor.comp (r z) (ringsOn (h z))

/-- A lifted affine chart is the inverse image of the same chart at higher precision. -/
public theorem liftMap_chart (i : n ≤ m) (C : DiagonalChart f) :
    g n ⁻¹ᵁ C.U ≤ (φ i) ⁻¹ᵁ (g m ⁻¹ᵁ C.U) := by
  change _ ≤ ((φ i) ≫ g m) ⁻¹ᵁ C.U
  rw [liftMap_fst]

/-- Reduction on the geometric complexes applies the scheme map to every function
in an ordered wedge. -/
public theorem liftFormsStep_wedge (i : n ≤ m) (C : DiagonalChart f) {d : ℕ}
    (x : Fin (d+1) → (DRing m).obj C) :
    ((liftFormsStep p f i).app C).f d (wedge (R m) x) =
      wedge (R n) (T := (DRing n).obj C) (fun j =>
        (φ i).appLE _ _ (liftMap_chart p f i C) (x j)) := by
  let := (q m).toAlgebra
  let := (step i).toAlgebra
  let := (q n).toAlgebra
  have : IsScalarTower A₀ (R m) (R n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := (chartRingsIso f (q m)).inv.app C
  let c := (chartRingsIso f (q n)).hom.app C
  let z := (finiteFormsStep p f i).app C
  refine (congrArg (fun t => (formsMap c.hom).f d (z.f d t))
    (formsMap_wedge b.hom x)).trans ?_
  refine (congrArg ((formsMap c.hom).f d)
    (scalar_wedge (A := A₀) (step i) ((chartRings f).obj C) d (b.hom ∘ x))).trans ?_
  refine (formsMap_wedge c.hom _).trans (congrArg (wedge (R n)) (funext fun j => ?_))
  refine (chartRingsIso_reduction f (q m) (step i) (φ i) (liftMap_fst _ _ _)
    (liftMap_snd _ _ _) C (liftMap_chart p f i C) (b (x j))).trans ?_
  exact congrArg ((φ i).appLE _ _ (liftMap_chart p f i C))
    (ConcreteCategory.congr_hom ((chartRingsIso f (q m)).app C).inv_hom_id (x j))

/-- On the actual complex of chart diagrams the alternating map of PD
reductions intertwines the comparison and geometric pullback. -/
public theorem assembled_reduction (i : n ≤ m) :
    simplexStep (step i) (pdReduction p f N i) ≫
        (((Functor.whiskeringRight (DiagonalChart f) _ _).obj
          (ModuleCat.restrictScalars (step i))).mapHomologicalComplex _).map
            (assembleMap (D := PD n) (toLiftForms p f N n)) =
      assembleMap (D := PD m) (toLiftForms p f N m) ≫
        assembleStep (step i) (liftFormsStep p f i) := by
  apply HomologicalComplex.hom_ext
  intro d
  refine NatTrans.ext (funext fun C => ?_)
  change _ ≫ (ModuleCat.restrictScalars (step i)).map
    (((assembleMap (D := PD n) (toLiftForms p f N n)).f d).app C) =
    ((assembleMap (D := PD m) (toLiftForms p f N m)).f d).app C ≫
      ((liftFormsStep p f i).app C).f d
  erw [assembleMap_app (D := PD n) (toLiftForms p f N n) d C,
    assembleMap_app (D := PD m) (toLiftForms p f N m) d C]
  exact congrArg (fun z => z.f d) (NatTrans.congr_app (toLiftForms_reduction p f N i) C)

end Reduction

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
