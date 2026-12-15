module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionComparison.Tower

/-!
# Diagrams of h-factorial limits, reduced coefficients and completed PD envelopes

Complete (2026-12-13), II.1.5.1 and II.1.6.1, pp. 152 and 154–155.
The arrows are the chart refinements of ADIV v1, Definition 3.1.3, p. 15,
together with arbitrary maps in the simplex category. All three diagrams
use the substitutions on the corresponding rings.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory FactorialLimit
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section AtChart
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a N
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. D(P,K) as an A-algebra.
The n-th coordinate belongs to F/G_{n+1}. -/
@[expose] def fractionFactorialLimit : CommAlgCat.{u} A :=
  letI := limitAlgebra T A
  CommAlgCat.of A (T).limit

/-- The levelwise reduction of the same tower, over the quotient base.
For L = Iˢ these are the coefficients F/(Gᵣ + IˢF) of (II.1.5.3.2). -/
@[expose] def fractionReducedLimit (L : Ideal A) : CommAlgCat.{u} (A ⧸ L) :=
  letI := reducedAlgebra T L
  CommAlgCat.of (A ⧸ L) ((T).addIdeal (L.map (algebraMap A F))).limit

end AtChart

section Arrows
variable {C C' C'' : DiagonalChart f} {a b c : SimplexCategory} (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a.len N
local notation "T'" => C'.fractionFactorialSystem b.len N

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. Substitution on D(P,K)
applies the map on prime-power fractions order by order. -/
@[expose] def fractionFactorialMap (g : C.Refines C') (θ : a ⟶ b) :
    C.fractionFactorialLimit a.len N →ₐ[A] C'.fractionFactorialLimit b.len N :=
  limitMap T T' (fractionMap N g θ) (fractionFactorialSystem_map N g θ)

/-- The map on compatible families at fixed base precision. -/
@[expose] def fractionReducedMap (L : Ideal A) (g : C.Refines C') (θ : a ⟶ b) :
    C.fractionReducedLimit a.len N L →ₐ[A ⧸ L] C'.fractionReducedLimit b.len N L :=
  reducedMap T L T' (fractionMap N g θ) (fractionFactorialSystem_map N g θ)

/-- Projection of a substitution at factorial order n+1. -/
theorem fractionFactorialMap_apply (g : C.Refines C') (θ : a ⟶ b)
    (x : C.fractionFactorialLimit a.len N) (n : ℕ) :
    (fractionFactorialMap N g θ x).val n =
      Ideal.quotientMap _ _ (fractionFactorialSystem_map N g θ n) (x.val n) :=
  limitMap_apply T T' _ (fractionFactorialSystem_map N g θ) x n

/-- Projection of a substitution after levelwise reduction. -/
theorem fractionReducedMap_apply (L : Ideal A) (g : C.Refines C') (θ : a ⟶ b)
    (x : C.fractionReducedLimit a.len N L) (n : ℕ) :
    (fractionReducedMap N L g θ x).val n = Ideal.quotientMap _ _
      (map_level_sup T L T' (fractionMap N g θ) (fractionFactorialSystem_map N g θ) n)
      (x.val n) :=
  reducedMap_apply T L T' _ (fractionFactorialSystem_map N g θ) x n

/-- The given map on completed PD envelopes as an A₀-algebra homomorphism. -/
@[expose] def completedPDAlgMap (g : C.Refines C') (θ : a ⟶ b) :
    C.completedPD a.len →ₐ[A ⧸ G.I] C'.completedPD b.len :=
  { completedPDMap g θ with commutes' := completedPDMap_commutes g θ }

/-- Substitution preserves the coefficient homomorphism from H_A, including
when distinct generators acquire the same restriction. -/
theorem fractionFactorialMap_scalars (g : C.Refines C') (θ : a ⟶ b)
    (x : (coefficientSystem N).limit) :
    fractionFactorialMap N g θ (C.fractionFactorialScalars a.len N x) =
      C'.fractionFactorialScalars b.len N x := by
  apply Subtype.ext
  funext n
  refine (limitMap_apply T T' _ (fractionFactorialSystem_map N g θ)
    (C.fractionFactorialScalars a.len N x) n).trans ?_
  rw [fractionFactorialScalars_apply, fractionFactorialScalars_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) ((fractionMap N g θ).commutes y)

section

private theorem factorial_id (C : DiagonalChart f) (a : SimplexCategory)
    (x : C.fractionFactorialLimit a.len N) :
    fractionFactorialMap N C.refines_refl (𝟙 a) x = x := by
  apply Subtype.ext
  funext n
  rw [fractionFactorialMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (fractionMap_id N C a) y)

private theorem factorial_comp (g : C.Refines C') (h : C'.Refines C'')
    (θ : a ⟶ b) (η : b ⟶ c) (x : C.fractionFactorialLimit a.len N) :
    fractionFactorialMap N (g.trans h) (θ ≫ η) x =
      fractionFactorialMap N h η (fractionFactorialMap N g θ x) := by
  apply Subtype.ext
  funext n
  simp only [fractionFactorialMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (fractionMap_comp N g h θ η) y)

private theorem reduced_id (L : Ideal A) (C : DiagonalChart f) (a : SimplexCategory)
    (x : C.fractionReducedLimit a.len N L) :
    fractionReducedMap N L C.refines_refl (𝟙 a) x = x := by
  apply Subtype.ext
  funext n
  rw [fractionReducedMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (fractionMap_id N C a) y)

private theorem reduced_comp (L : Ideal A) (g : C.Refines C') (h : C'.Refines C'')
    (θ : a ⟶ b) (η : b ⟶ c) (x : C.fractionReducedLimit a.len N L) :
    fractionReducedMap N L (g.trans h) (θ ≫ η) x =
      fractionReducedMap N L h η (fractionReducedMap N L g θ x) := by
  apply Subtype.ext
  funext n
  simp only [fractionReducedMap_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (fractionMap_comp N g h θ η) y)

private def renameIndex (g : C.Refines C') (θ : a ⟶ b) :
    Fin (a.len+1) × C.V → Fin (b.len+1) × C'.V :=
  fun i => (θ.toOrderHom i.1, ⟨(X.presheaf.map (homOfLE g.subset).op) i.2,
    g.members _ i.2.property⟩)

private theorem pd_id (C : DiagonalChart f) (a : SimplexCategory) :
    (pdMap_exists C.refines_refl (𝟙 a)).exists.choose = RingHom.id _ := by
  refine (pdMap_exists C.refines_refl (𝟙 a)).unique
    (pdMap_exists C.refines_refl (𝟙 a)).exists.choose_spec
    ⟨(DividedPowers.DPMorphism.id _).isDPMorphism, ?_⟩
  have he : renameIndex C.refines_refl (𝟙 a) = id := by
    funext i
    refine Prod.ext rfl (Subtype.ext ?_)
    change (X.presheaf.map (𝟙 (Opposite.op C.U))) i.2.val = i.2.val
    rw [X.presheaf.map_id]
    rfl
  change _ = (C.pdEnvelope a.len).algebraMap.toRingHom.comp
    (MvPolynomial.rename (R := A ⧸ G.I) (renameIndex C.refines_refl (𝟙 a))).toRingHom
  rw [he, MvPolynomial.rename_id]
  rfl

private theorem pd_comp (g : C.Refines C') (h : C'.Refines C'')
    (θ : a ⟶ b) (η : b ⟶ c) :
    (pdMap_exists (g.trans h) (θ ≫ η)).exists.choose =
      (pdMap_exists h η).exists.choose.comp (pdMap_exists g θ).exists.choose := by
  refine (pdMap_exists (g.trans h) (θ ≫ η)).unique
    (pdMap_exists (g.trans h) (θ ≫ η)).exists.choose_spec
    ⟨(pdMap_exists h η).exists.choose_spec.1.comp _ (pdMap_exists g θ).exists.choose_spec.1, ?_⟩
  have he : renameIndex (g.trans h) (θ ≫ η) = renameIndex h η ∘ renameIndex g θ := by
    funext i
    refine Prod.ext rfl (Subtype.ext ?_)
    change (X.presheaf.map ((homOfLE g.subset).op ≫ (homOfLE h.subset).op)) i.2.val = _
    rw [X.presheaf.map_comp]
    rfl
  refine RingHom.ext fun p => ?_
  refine (congrArg (pdMap_exists h η).exists.choose
    (RingHom.congr_fun (pdMap_exists g θ).exists.choose_spec.2 p)).trans ?_
  refine (RingHom.congr_fun (pdMap_exists h η).exists.choose_spec.2
    (MvPolynomial.rename (renameIndex g θ) p)).trans ?_
  exact congrArg (C''.pdEnvelope c.len).algebraMap.toRingHom
    ((MvPolynomial.rename_rename (renameIndex g θ) (renameIndex h η) p).trans
      (congrArg (fun k => MvPolynomial.rename k p) he.symm))

private theorem completed_id (C : DiagonalChart f) (a : SimplexCategory)
    (x : C.completedPD a.len) : completedPDAlgMap C.refines_refl (𝟙 a) x = x := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (pd_le (pdMap_exists C.refines_refl (𝟙 a)).exists.choose_spec.1 n)
    (x.val n) = _
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, pd_id]
  rfl

private theorem completed_comp (g : C.Refines C') (h : C'.Refines C'')
    (θ : a ⟶ b) (η : b ⟶ c) (x : C.completedPD a.len) :
    completedPDAlgMap (g.trans h) (θ ≫ η) x = completedPDAlgMap h η (completedPDAlgMap g θ x) := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (pd_le (pdMap_exists (g.trans h) (θ ≫ η)).exists.choose_spec.1 n)
    (x.val n) = Ideal.quotientMap _ _ (pd_le (pdMap_exists h η).exists.choose_spec.1 n)
      (Ideal.quotientMap _ _ (pd_le (pdMap_exists g θ).exists.choose_spec.1 n) (x.val n))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, pd_comp g h θ η]
  rfl

end
end Arrows

section Diagrams
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
local notation "Pairs" => DiagonalChart f × SimplexCategory

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The h-factorial completions of F
in every degree, functorial in both variables. -/
@[expose] def fractionFactorialDiagram : Pairs ⥤ CommAlgCat.{u} A where
  obj i := i.1.fractionFactorialLimit i.2.len N
  map g := ConcreteCategory.ofHom (C := CommAlgCat A) (fractionFactorialMap N (leOfHom g.1) g.2)
  map_id i := by exact CommAlgCat.hom_ext (AlgHom.ext (factorial_id N i.1 i.2))
  map_comp g h := by
    exact CommAlgCat.hom_ext (AlgHom.ext (factorial_comp N (leOfHom g.1) (leOfHom h.1) g.2 h.2))

/-- The diagram obtained by reducing the finite terms before taking limits. -/
@[expose] def fractionReducedDiagram (L : Ideal A) : Pairs ⥤ CommAlgCat.{u} (A ⧸ L) where
  obj i := i.1.fractionReducedLimit i.2.len N L
  map g := ConcreteCategory.ofHom (C := CommAlgCat (A ⧸ L)) (fractionReducedMap N L (leOfHom g.1) g.2)
  map_id i := by exact CommAlgCat.hom_ext (AlgHom.ext (reduced_id N L i.1 i.2))
  map_comp g h := by
    exact CommAlgCat.hom_ext (AlgHom.ext (reduced_comp N L (leOfHom g.1) (leOfHom h.1) g.2 h.2))

/-- The classical factorial PD diagram. Its functor laws follow from
uniqueness on the ordinary PD envelope, independently of the prism orientation. -/
@[expose] def completedPDDiagram : Pairs ⥤ CommAlgCat.{u} (A ⧸ G.I) where
  obj i := i.1.completedPD i.2.len
  map g := ConcreteCategory.ofHom (C := CommAlgCat (A ⧸ G.I)) (completedPDAlgMap (leOfHom g.1) g.2)
  map_id i := by exact CommAlgCat.hom_ext (AlgHom.ext (completed_id i.1 i.2))
  map_comp g h := by
    exact CommAlgCat.hom_ext (AlgHom.ext (completed_comp (leOfHom g.1) (leOfHom h.1) g.2 h.2))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The passage from the levelwise
reduced coefficients to the PD completion is natural as an algebra map. -/
def fractionReducedDiagramIso [Smooth f] (hc : G.IsICrystalline) :
    fractionReducedDiagram f N G.I ≅ completedPDDiagram f := by
  refine NatIso.ofComponents (fun i => ?_) ?_
  · letI := reducedAlgebra (i.1.fractionFactorialSystem i.2.len N) G.I
    exact CommAlgCat.isoMk (i.1.fractionReducedEquiv i.2.len N hc)
  · intro i j g
    exact CommAlgCat.hom_ext (AlgHom.ext
      (fractionReducedEquiv_natural N hc (leOfHom g.1) g.2))

/-- The isomorphism of diagrams at a chart uses the levelwise reduction map. -/
theorem fractionReducedDiagramIso_apply [Smooth f] (hc : G.IsICrystalline)
    (i : Pairs) (x : i.1.fractionReducedLimit i.2.len N G.I) :
    (fractionReducedDiagramIso f N hc).hom.app i x =
      i.1.fractionReducedEquiv i.2.len N hc x := by
  rfl

end Diagrams

end Masullo.ADIV.DiagonalChart
