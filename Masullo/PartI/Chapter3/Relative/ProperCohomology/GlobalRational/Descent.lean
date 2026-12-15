module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Diagrams
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Polynomial
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Total

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1).
Complete, Theorem I.3.5.5.1, p. 108, (I.3.5.5.2).
Compatible rational towers after finite Mayer–Vietoris descent. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {A R : Type} [CommRing A] [CommRing R] {t : A} {ι : R →+* A}
  {I J : Type*} [Category* I] [Category* J]

section Restrict

private theorem compatible_restrict {V : ℕ → (ModuleCat.{0} R)} {r : ∀ n, V (n+1) ⟶ V n}
    {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    {W : ℕ → I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ}
    {d : ∀ n, W (n+1) ⟶ W n}
    (h : Compatible V r X W d) (F : J ⥤ I) :
    Compatible V r (F ⋙ X) (fun n => F ⋙ W n) (fun n => Functor.whiskerLeft F (d n)) := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨fun n => Functor.whiskerLeft F (u n), fun n j => hu n (F.obj j), fun n => ?_⟩
  exact congrArg (Functor.whiskerLeft F) (e n)

/-- Restrict both sides of the comparison along the same chart diagram. -/
theorem Paired.restrict {X : I ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    {Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Paired t ι X Y) (F : J ⥤ I) : Paired t ι (F ⋙ X) (F ⋙ Y) := by
  obtain ⟨hc, W, d, u, v⟩ := h
  exact ⟨fun n j => hc n (F.obj j), _, _, compatible_restrict u F, compatible_restrict v F⟩

end Restrict

section Step

private theorem compatible_step {V : ℕ → (ModuleCat.{0} R)} {r : ∀ n, V (n+1) ⟶ V n}
    {X : I × WalkingCospan ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    {W : ℕ → I × WalkingCospan ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ}
    {d : ∀ n, W (n+1) ⟶ W n} (h : Compatible V r X W d) :
    Compatible V r ((step I (ModuleCat.{0} R)).obj X) (fun n => (step I (ModuleCat.{0} ℚ)).obj (W n))
      (fun n => (step I (ModuleCat.{0} ℚ)).map (d n)) := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨fun n => (stepIso (tensorQ (V n)) X).hom ≫ (step I (ModuleCat.{0} ℚ)).map (u n), ?_, ?_⟩
  · intro n i
    rw [NatTrans.comp_app]
    have := step_quasi (u n) (hu n) i
    infer_instance
  · intro n
    rw [Category.assoc, ← Functor.map_comp, e, Functor.map_comp, ← Category.assoc,
      stepIso_trans (tensorMap (r n)) X, Category.assoc]

/-- Both the derived comparison test and the chain maps with their precision
squares descend through one entire family of two-open covers. -/
theorem Paired.mayer {X : I × WalkingCospan ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    {Y : I × WalkingCospan ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Paired t ι X Y) :
    Paired t ι ((step I (ModuleCat.{0} A)).obj X) ((step I (ModuleCat.{0} R)).obj Y) := by
  obtain ⟨hc, W, d, u, v⟩ := h
  refine ⟨fun n i => ?_, _, _, compatible_step u, compatible_step v⟩
  let Z := (Functor.curry.obj X).obj i
  exact comparison_fibre _ (Z.map WalkingCospan.Hom.inl) (Z.map WalkingCospan.Hom.inr)
    (hc n (i,.left)) (hc n (i,.right)) (hc n (i,.one))

end Step

section Evaluation

private theorem tensorIsoAt {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    {W : ℕ → I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ}
    {d : ∀ n, W (n+1) ⟶ W n} (h : Leg t ι X W d) (i : I) :
    Nonempty (tensorTower t ι (X.obj i) ⋙ Q ≅
      Functor.ofOpSequence (X := fun n => (W n).obj i) (fun n => (d n).app i) ⋙ Q) := by
  obtain ⟨u, hu, e⟩ := h
  let a : tensorTower t ι (X.obj i) ⟶
      Functor.ofOpSequence (X := fun n => (W n).obj i) (fun n => (d n).app i) :=
    NatTrans.ofOpSequence (fun n => (u n).app i) (by
      intro n
      simp only [tensorTower, Functor.ofOpSequence_map_homOfLE_succ]
      exact congrArg (fun g => g.app i) (e n).symm)
  have hi (n : ℕᵒᵖ) : IsIso ((Functor.whiskerRight a Q).app n) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hu n.unop i)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight a Q)
  exact ⟨asIso (Functor.whiskerRight a Q)⟩

/-- Read a paired diagram at one object. This gives the isomorphism of
derived towers, including all transition maps over the rationals. -/
theorem Paired.comparison {X : I ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    {Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Paired t ι X Y) (i : I) (π : A →+* R) (ht : IsRegular t)
    (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    {K : DerivedCategory (ModuleCat.{0} A)} {L : DerivedCategory (ModuleCat.{0} R)}
    (e : Q.obj (X.obj i) ≅ K) (f : Q.obj (Y.obj i) ≅ L) :
    RationalComparison t K L := by
  obtain ⟨hc, W, d, u, v⟩ := h
  obtain ⟨a⟩ := derivedTower t ht (X.obj i) K e (fun n => hc n i)
  obtain ⟨b⟩ := tensorIsoAt u i
  obtain ⟨c⟩ := tensorIsoAt v i
  obtain ⟨z⟩ := polynomial t ι π ht hs hk (Y.obj i) L f
  exact ⟨a ≪≫ b ≪≫ c.symm ≪≫ z⟩

end Evaluation
end Masullo.ADII.Scholze.Projectivity.GlobalRational
