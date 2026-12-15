module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionComparison.Precision

/-!
# Reduction of the h-factorial completion of the prime-power fractions

Complete (2026-12-13), Theorem II.1.5.3.2, p. 154, `2:thm:diag-fibre`,
lines 12883–12903, on the diagonal charts of Definition II.1.6.1.1.
Take s = 1 in Proposition II.1.5.3.1, then use the finite quotient
identifications and the uniform cofinality theorem on F.

The normalization and chart arrows are those of ADIV v1, Definitions 2.1.1
(i)–(ii) and 3.1.3. In particular the base is I-adically complete.
ADIV v1, Theorem 3.2.3, p. 17, starts with a two-parameter completion of E.
Here the input is D(P,K) = lim F/Gᵣ. The target is the same classical
factorial PD completion. Only the prime-power algebra is used.
-/

public section
noncomputable section

namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory CochainComplex.DerivedExtensionScalars
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
universe u

/-- The underlying module of a commutative algebra, placed in degree zero. -/
@[expose] def FactorialLimit.inDegreeZero (A : Type u) [CommRing A] :
    CommAlgCat.{u} A ⥤ DerivedCategory (ModuleCat.{u} A) :=
  forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A) ⋙
    DerivedCategory.singleFunctor (ModuleCat.{u} A) 0

namespace DiagonalChart
open FactorialLimit

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section Diagrams
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- Paper: Complete Proposition II.1.5.3.1, pp. 153–154. In all degrees at once,
derived reduction to A/Iˢ is the limit of the rings F/(Gᵣ + IˢF) in
degree zero. The maps on the left are induced from the substitutions on F. -/
def fractionPowerDerivedIso [Smooth f] (s : ℕ+) :
    fractionFactorialDiagram f N ⋙ inDegreeZero A ⋙
        (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).functor ≅
      fractionReducedDiagram f N (G.I ^ s.val) ⋙ inDegreeZero (A ⧸ G.I ^ s.val) :=
  NatIso.ofComponents (fun i => i.1.fractionFactorialDerived i.2.len N s)
    (fun g => fractionFactorialDerived_natural N (leOfHom g.1) g.2 s)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The natural equivalence (II.1.5.3.3)
in D(A₀), on all affine charts and simplex degrees of the smooth scheme.
Its second step uses the algebra comparison from the reduced fraction tower
to the given completion for r! J^[r]. -/
def fractionDerivedDiagramIso [Smooth f] (hc : G.IsICrystalline) :
    fractionFactorialDiagram f N ⋙ inDegreeZero A ⋙ derivedReduction G ≅
      completedPDDiagram f ⋙ inDegreeZero (A ⧸ G.I) := by
  let P (L : Ideal A) := fractionFactorialDiagram f N ⋙ inDegreeZero A ⋙
      (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk L)).functor ≅
    fractionReducedDiagram f N L ⋙ inDegreeZero (A ⧸ L)
  let e : P G.I := Eq.mp (congrArg P (pow_one G.I)) (fractionPowerDerivedIso f N 1)
  exact e ≪≫ Functor.isoWhiskerRight (fractionReducedDiagramIso f N hc) (inDegreeZero (A ⧸ G.I))

end Diagrams

section

/-- Naturality of the comparison from derived to ordinary extension of
scalars carries a square of ordinary tensor maps to the derived category. -/
private theorem lift_square {M M' : ModuleCat.{u} A} {V V' : ModuleCat.{u} (A ⧸ G.I)}
    (u : M ⟶ M') (v : V ⟶ V')
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ V)
    (k' : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M' ⟶ V')
    (h : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map u ≫ k' = k ≫ v) :
    (derivedReduction G).map ((DerivedCategory.singleFunctor _ 0).map u) ≫ liftReduction k' =
      liftReduction k ≫ (DerivedCategory.singleFunctor _ 0).map v := by
  let q := Ideal.Quotient.mk G.I
  let E := ModuleCat.extendScalars.{u,u,u} q
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
  let α : S ⋙ derivedReduction G ⟶ E ⋙ T :=
    Functor.whiskerLeft (CochainComplex.singleFunctor (ModuleCat.{u} A) 0)
        (totalDerivedExtensionScalars.{u,u,0} q).comparison ≫
      Functor.whiskerRight (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom
        DerivedCategory.Q
  have hn : (derivedReduction G).map (S.map u) ≫ α.app M' =
      α.app M ≫ T.map (E.map u) := α.naturality u
  have hl {P : ModuleCat.{u} A} {Q : ModuleCat.{u} (A ⧸ G.I)} (t : E.obj P ⟶ Q) :
      liftReduction (G := G) t = α.app P ≫ T.map t := (Category.assoc _ _ _).symm
  rw [hl, hl, ← Category.assoc, hn, Category.assoc, Category.assoc, ← T.map_comp,
    ← T.map_comp, h]

end

section AtChart
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
local notation "D" => C.fractionFactorialLimit a N
local notation "A₀" => A ⧸ G.I

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. In each degree the actual
h-factorial limit of F has derived special fibre the completed PD envelope
concentrated in degree zero. -/
def fractionDerivedComparison [Smooth f] (hc : G.IsICrystalline) :
    (derivedReduction G).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).obj
        (ModuleCat.of A₀ (C.completedPD a)) :=
  (fractionDerivedDiagramIso f N hc).app (C, SimplexCategory.mk a)

/-- The comparison to ordinary tensor product is invertible for D(P,K),
including when I = 0. This uses the colon estimate before cofinality. -/
theorem fractionComparison_discrete [Smooth f] : Toric.reductionDiscrete G D := by
  let P (L : Ideal A) := IsIso
    ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk L)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D)))
  exact Eq.mp (congrArg P (pow_one G.I)) (C.fractionFactorial_discrete a N 1)

/-- The map obtained by lifting the explicit A₀-algebra isomorphism
`fractionTensorComparison` along derived-to-ordinary base change is an
isomorphism. Its effect on 1 ⊗ x is given by `fractionFactorialToPD_apply`. -/
theorem fractionTensorComparison_lift_isIso [Smooth f] (hc : G.IsICrystalline) :
    IsIso (liftReduction (G := G) (M := ModuleCat.of A D)
      (T := ModuleCat.of A₀ (C.completedPD a))
      (C.fractionTensorComparison a N hc).toLinearEquiv.toModuleIso.hom) := by
  let q := Ideal.Quotient.mk G.I
  let W := totalDerivedExtensionScalars.{u,u,0} q
  let E := ModuleCat.extendScalars.{u,u,u} q
  let M := ModuleCat.of A D
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  let i := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).app M
  let k : E.obj M ≅ ModuleCat.of A₀ (C.completedPD a) :=
    (C.fractionTensorComparison a N hc).toLinearEquiv.toModuleIso
  have : IsIso (W.comparison.app K) := C.fractionComparison_discrete a N
  exact (asIso (W.comparison.app K) ≪≫ DerivedCategory.Q.mapIso i ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).mapIso k).isIso_hom

/-- The canonical derived comparison obtained from the tensor identification
factors via the map to the two-precision completion and ADIV v1, (3.2.5). -/
theorem fractionToCompleted_derived [Smooth f] (hc : G.IsICrystalline) :
    (derivedReduction G).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (C.fractionToCompleted a N).toLinearMap)) ≫ C.derivedFibreMap a N =
    liftReduction (G := G) (M := ModuleCat.of A D) (T := ModuleCat.of A₀ (C.completedPD a))
      (C.fractionTensorComparison a N hc).toLinearEquiv.toModuleIso.hom := by
  let q := Ideal.Quotient.mk G.I
  let E := ModuleCat.extendScalars.{u,u,u} q
  let M := ModuleCat.of A D
  let M' := ModuleCat.of A (C.completedEnvelope a N)
  let V := ModuleCat.of A₀ (C.completedPD a)
  let u : M ⟶ M' := ModuleCat.ofHom (C.fractionToCompleted a N).toLinearMap
  let k : E.obj M ⟶ V := (C.fractionTensorComparison a N hc).toLinearEquiv.toModuleIso.hom
  let k' : E.obj M' ⟶ V := (C.tensorMap_exists a N).exists.choose
  have hk : E.map u ≫ k' = k ≫ 𝟙 V := by
    rw [Category.comp_id]
    apply ((ModuleCat.extendRestrictScalarsAdj q).homEquiv M V).injective
    rw [Adjunction.homEquiv_naturality_left]
    ext x
    change ((ModuleCat.extendRestrictScalarsAdj q).homEquiv M' V k')
      (C.fractionToCompleted a N x) = C.fractionTensorComparison a N hc (1 ⊗ₜ[A] x)
    exact ((C.tensorMap_exists a N).exists.choose_spec _).trans
      ((C.fractionToCompleted_reduction a N x).trans
        (C.fractionTensorComparison_one_tmul a N hc x).symm)
  have hs := lift_square (G := G) u (𝟙 V) k k' hk
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hs
  exact hs

/-- The actual comparison between the completions of the two editions
becomes an isomorphism after derived reduction modulo I. -/
theorem fractionToCompleted_derived_isIso [Smooth f] (hc : G.IsICrystalline) :
    IsIso ((derivedReduction G).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (C.fractionToCompleted a N).toLinearMap))) := by
  have := C.derivedFibreMap_isIso a N hc
  have := C.fractionTensorComparison_lift_isIso a N hc
  exact IsIso.of_isIso_fac_right (C.fractionToCompleted_derived a N hc)

end AtChart

section Naturality
variable {C C' : DiagonalChart f} {a b : SimplexCategory} (N : Normalization G)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Naturality in D(A₀) for every
restriction retaining the generators and every simplicial map. These include
enlargements of the generating set, cofaces and codegeneracies. -/
theorem fractionDerivedComparison_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    (derivedReduction G).map (S.map (ModuleCat.ofHom (fractionFactorialMap N g θ).toLinearMap)) ≫
        (C'.fractionDerivedComparison b.len N hc).hom =
      (C.fractionDerivedComparison a.len N hc).hom ≫
        S'.map (ModuleCat.ofHom (completedPDAlgMap g θ).toLinearMap) := by
  let t : (C, a) ⟶ (C', b) := (homOfLE g, θ)
  exact (fractionDerivedDiagramIso f N hc).hom.naturality t

/-- The lift of the specified algebra comparison itself is natural for
the same chart and simplex maps. -/
theorem fractionTensorComparison_lift_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
    let k (B : DiagonalChart f) (n : ℕ) :=
      liftReduction (G := G) (M := ModuleCat.of A (B.fractionFactorialLimit n N))
        (T := ModuleCat.of (A ⧸ G.I) (B.completedPD n))
        (B.fractionTensorComparison n N hc).toLinearEquiv.toModuleIso.hom
    (derivedReduction G).map (S.map (ModuleCat.ofHom (fractionFactorialMap N g θ).toLinearMap)) ≫
        k C' b.len = k C a.len ≫ T.map (ModuleCat.ofHom (completedPDAlgMap g θ).toLinearMap) :=
  lift_square (G := G) (ModuleCat.ofHom (fractionFactorialMap N g θ).toLinearMap)
    (ModuleCat.ofHom (completedPDAlgMap g θ).toLinearMap)
    (C.fractionTensorComparison a.len N hc).toLinearEquiv.toModuleIso.hom
    (C'.fractionTensorComparison b.len N hc).toLinearEquiv.toModuleIso.hom
    (fractionTensorComparison_natural N hc g θ)

end Naturality

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. There is a natural isomorphism
of diagrams in D(A₀) whose component at every chart and degree is the
canonical derived comparison followed by the explicit algebra identification.
By `fractionTensorComparison_one_tmul` and `fractionFactorialToPD_apply`,
this identification reduces the F/Gᵣ representative at each order r. -/
theorem fractionComparison (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : Normalization G) (hc : G.IsICrystalline) :
    ∃ e : fractionFactorialDiagram f N ⋙ inDegreeZero A ⋙ derivedReduction G ≅
        completedPDDiagram f ⋙ inDegreeZero (A ⧸ G.I),
      ∀ (C : DiagonalChart f) (a : SimplexCategory), e.hom.app (C, a) =
        liftReduction (G := G) (M := ModuleCat.of A (C.fractionFactorialLimit a.len N))
          (T := ModuleCat.of (A ⧸ G.I) (C.completedPD a.len))
          (C.fractionTensorComparison a.len N hc).toLinearEquiv.toModuleIso.hom := by
  let k (i : DiagonalChart f × SimplexCategory) :=
    liftReduction (G := G) (M := ModuleCat.of A (i.1.fractionFactorialLimit i.2.len N))
      (T := ModuleCat.of (A ⧸ G.I) (i.1.completedPD i.2.len))
      (i.1.fractionTensorComparison i.2.len N hc).toLinearEquiv.toModuleIso.hom
  have hi (i : DiagonalChart f × SimplexCategory) : IsIso (k i) :=
    i.1.fractionTensorComparison_lift_isIso i.2.len N hc
  exact ⟨NatIso.ofComponents (fun i => @asIso _ _ _ _ (k i) (hi i))
    (fun g => fractionTensorComparison_lift_natural N hc (leOfHom g.1) g.2), fun _ _ => rfl⟩

end DiagonalChart
end Masullo.ADIV
