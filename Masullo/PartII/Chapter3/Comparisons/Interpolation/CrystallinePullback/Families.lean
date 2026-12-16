module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.2.1, p. 208. Work with indexed coordinates through base
change. Different coordinates can specialize to the same function. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {I J : Type u}

/-- Preservation of the δ-operation and residue point, tested on representatives. -/
@[expose] def Respects {C D : CommAlgCat.{u} T} (X : RelativeMark p R C)
    (Y : RelativeMark p R D) (f : C ⟶ D) : Prop :=
  (∀ x, f.hom (X.delta.delta x) = Y.delta.delta (f.hom x)) ∧
  ∀ r x, X.mark r = Ideal.Quotient.mk _ x → Y.mark r = Ideal.Quotient.mk _ (f.hom x)

/-- Composition preserves both the δ-structure and the residue point. -/
theorem Respects.comp {C D E : CommAlgCat.{u} T} {X : RelativeMark p R C}
    {Y : RelativeMark p R D} {Z : RelativeMark p R E} {f : C ⟶ D} {g : D ⟶ E}
    (hf : Respects X Y f) (hg : Respects Y Z g) : Respects X Z (f ≫ g) :=
  ⟨fun x => (congrArg g.hom (hf.1 x)).trans (hg.1 _),
   fun r x hx => hg.2 r _ (hf.2 r x hx)⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A representing object for an
indexed family of lifts, allowing repeated functions on the special fibre. -/
structure Model (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {I : Type u} (v : I → R) where
  ring : CommAlgCat.{u} T
  point : RelativeMark p R ring
  x : I → ring
  residue (i : I) : Ideal.Quotient.mk _ (x i) = point.mark (v i)
  universal (Q : CommAlgCat.{u} T) (Z : RelativeMark p R Q) (w : I → Q)
      (hw : ∀ i, Ideal.Quotient.mk _ (w i) = Z.mark (v i)) :
    ∃! f : ring ⟶ Q, Respects point Z f ∧ ∀ i, f.hom (x i) = w i

variable {v : I → R} {w : J → R}

/-- Marked maps from a representing ring are determined by the chosen lifts. -/
theorem Model.ext (M : Model p v) {Q : CommAlgCat.{u} T} {Z : RelativeMark p R Q}
    {f g : M.ring ⟶ Q} (hf : Respects M.point Z f) (hg : Respects M.point Z g)
    (h : ∀ i, f.hom (M.x i) = g.hom (M.x i)) : f = g :=
  (M.universal Q Z (fun i => g.hom (M.x i))
    (fun i => (hg.2 _ _ (M.residue i).symm).symm)).unique ⟨hf, h⟩ ⟨hg, fun _ => rfl⟩

/-- Represent the family once for each vertex. -/
@[expose] def copies (v : I → R) (a : SimplexCategory) : Fin (a.len+1) × I → R :=
  fun i => v i.2

/-- Cosimplicial diagram with its universal objects in every degree. -/
structure Family (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T] {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {I : Type u} (v : I → R) where
  atDeg (a : SimplexCategory) : Model p (copies v a)

namespace Family

variable (D : Family p v) (E : Family p w)

/-- A simplex operator uniquely determines the corresponding marked map. -/
theorem step {a b : SimplexCategory} (θ : a ⟶ b) :
    ∃! f : (D.atDeg a).ring ⟶ (D.atDeg b).ring,
      Respects (D.atDeg a).point (D.atDeg b).point f ∧
      ∀ i, f.hom ((D.atDeg a).x i) = (D.atDeg b).x (θ.toOrderHom i.1, i.2) :=
  (D.atDeg a).universal _ (D.atDeg b).point _ (fun i => (D.atDeg b).residue (θ.toOrderHom i.1, i.2))

/-- Substitution of vertices is forced by the representing property. -/
@[expose] def rings : CosimplicialObject (CommAlgCat.{u} T) where
  obj a := (D.atDeg a).ring
  map θ := (D.step θ).exists.choose
  map_id a := (D.step (𝟙 a)).unique (D.step _).exists.choose_spec
    ⟨⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl⟩
  map_comp {a b c} θ ψ := by
    apply (D.step (θ ≫ ψ)).unique (D.step _).exists.choose_spec
    have h := (D.step θ).exists.choose_spec
    have k := (D.step ψ).exists.choose_spec
    exact ⟨h.1.comp k.1, fun i => (congrArg (D.step ψ).exists.choose.hom (h.2 i)).trans (k.2 _)⟩

/-- The cosimplicial maps preserve the point and substitute vertices in the lifts. -/
theorem step_spec {a b : SimplexCategory} (θ : a ⟶ b) :
    Respects (D.atDeg a).point (D.atDeg b).point (D.rings.map θ) ∧
      ∀ i, (D.rings.map θ).hom ((D.atDeg a).x i) = (D.atDeg b).x (θ.toOrderHom i.1, i.2) :=
  (D.step θ).exists.choose_spec

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For a generating set these
representing objects give the required marked Čech–Alexander diagram. -/
@[expose] def toCech {s : Finset R} (F : Family p (fun i : s => i.val))
    (hs : Algebra.adjoin (T ⧸ H) (s : Set R) = ⊤) : RelativeCech p R where
  generators := s
  generates := hs
  rings := F.rings
  point a := (F.atDeg a).point
  lifts a := (F.atDeg a).x
  residue a := (F.atDeg a).residue
  substitution θ := (F.step_spec θ).2
  natural_delta θ := (F.step_spec θ).1.1
  universal a Q Z t ht := by
    obtain ⟨f, ⟨hf, hx⟩, hu⟩ := (F.atDeg a).universal Q Z t ht
    exact ⟨f, ⟨hf.1, hx, hf.2⟩, fun g hg => hu g ⟨⟨hg.1, hg.2.2⟩, hg.2.1⟩⟩

open Opposite SSet AlgebraicTopology HomologicalComplex
local notation "U" => forget₂ (CommAlgCat T) (AlgCat T) ⋙ forget₂ (AlgCat T) (ModuleCat T)

private theorem exists_map :
    ∃ f : D.rings ⟶ E.rings, ∀ a, Respects (D.atDeg a).point (E.atDeg a).point (f.app a) := by
  choose z hz using fun i : I =>
    Ideal.Quotient.mk_surjective ((E.atDeg ⦋0⦌).point.mark (v i))
  let l (a : SimplexCategory) (i : Fin (a.len+1) × I) : (E.atDeg a).ring :=
    (E.rings.map (SimplexCategory.const ⦋0⦌ a i.1)).hom (z i.2)
  have hl (a : SimplexCategory) (i : Fin (a.len+1) × I) :
      Ideal.Quotient.mk _ (l a i) = (E.atDeg a).point.mark (copies v a i) :=
    ((E.step_spec _).1.2 _ _ (hz i.2).symm).symm
  choose f hf using fun a => ((D.atDeg a).universal _ (E.atDeg a).point (l a) (hl a)).exists
  refine ⟨⟨f, ?_⟩, fun a => (hf a).1⟩
  intro a b θ
  apply (D.atDeg a).ext ((D.step_spec θ).1.comp (hf b).1) ((hf a).1.comp (E.step_spec θ).1)
  intro i
  refine (congrArg (f b).hom ((D.step_spec θ).2 i)).trans (((hf b).2 _).trans ?_)
  refine Eq.trans ?_ (congrArg (E.rings.map θ).hom ((hf a).2 i).symm)
  exact congrArg (fun k : E.rings.obj ⦋0⦌ ⟶ E.rings.obj b => k.hom (z i.2))
    (E.rings.map_comp (SimplexCategory.const ⦋0⦌ a i.1) θ)

private theorem contraction {C : Type*} [Category* C] (W : CommAlgCat.{u} T ⥤ C) (f : D.rings ⟶ D.rings)
    (hf : ∀ a, Respects (D.atDeg a).point (D.atDeg a).point (f.app a)) :
    ∃ h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) →
        ((D.rings ⋙ W).obj a ⟶ (D.rings ⋙ W).obj a),
      (∀ ⦃a b⦄ (θ : a ⟶ b) (s : (Δ[1] : SSet.{0}).obj (op b)),
        (D.rings ⋙ W).map θ ≫ h b s = h a ((Δ[1] : SSet.{0}).map θ.op s) ≫ (D.rings ⋙ W).map θ) ∧
      (∀ a, h a (stdSimplex.const 1 0 (op a)) = W.map (f.app a)) ∧
      (∀ a, h a (stdSimplex.const 1 1 (op a)) = 𝟙 _) := by
  let l (a : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op a)) (i : Fin (a.len+1) × I) :=
    if (stdSimplex.objEquiv s).toOrderHom i.1 = 1 then (D.atDeg a).x i
    else (f.app a).hom ((D.atDeg a).x i)
  have hl (a : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op a)) (i : Fin (a.len+1) × I) :
      Ideal.Quotient.mk _ (l a s i) = (D.atDeg a).point.mark (copies v a i) := by
    dsimp only [l]
    by_cases h : (stdSimplex.objEquiv s).toOrderHom i.1 = 1
    · erw [ite_eq_left h]
      exact (D.atDeg a).residue i
    · erw [ite_eq_right h]
      exact ((hf a).2 _ _ ((D.atDeg a).residue i).symm).symm
  choose g hg using fun a s => ((D.atDeg a).universal _ (D.atDeg a).point _ (hl a s)).exists
  refine ⟨fun a s => W.map (g a s), ?_, ?_, ?_⟩
  · intro a b θ s
    let t := (Δ[1] : SSet.{0}).map θ.op s
    refine (W.map_comp (D.rings.map θ) (g b s)).symm.trans
      (Eq.trans ?_ (W.map_comp (g a t) (D.rings.map θ)))
    apply congrArg W.map
    apply (D.atDeg a).ext ((D.step_spec θ).1.comp (hg b s).1)
      ((hg a t).1.comp (D.step_spec θ).1)
    intro i
    refine (congrArg (g b s).hom ((D.step_spec θ).2 i)).trans (((hg b s).2 _).trans ?_)
    refine Eq.trans ?_ (congrArg (D.rings.map θ).hom ((hg a t).2 i).symm)
    dsimp only [l]
    by_cases h : (stdSimplex.objEquiv t).toOrderHom i.1 = 1
    · erw [ite_eq_left h, ite_eq_left h]
      exact ((D.step_spec θ).2 i).symm
    · erw [ite_eq_right h, ite_eq_right h]
      exact (congrArg (f.app b).hom ((D.step_spec θ).2 i).symm).trans
        (congrArg (fun k : D.rings.obj a ⟶ D.rings.obj b => k.hom ((D.atDeg a).x i))
          (f.naturality θ))
  · intro a
    apply congrArg W.map
    apply (D.atDeg a).ext (hg _ _).1 (hf a)
    exact fun i => ((hg _ _).2 i).trans (ite_eq_right (show (0 : Fin 2) ≠ 1 by decide))
  · intro a
    refine Eq.trans ?_ (W.map_id (D.atDeg a).ring)
    apply congrArg W.map
    apply (D.atDeg a).ext (hg _ _).1 ⟨fun _ => rfl, fun _ _ h => h⟩
    exact fun i => ((hg _ _).2 i).trans (ite_eq_left rfl)

/-- A marked comparison which still induces a quasi-isomorphism on
cochains after applying any functor to an abelian category. In particular
this works for localization before the alternating complex. -/
theorem comparison_map {C : Type*} [Category* C] [Abelian C] (W : CommAlgCat.{u} T ⥤ C) :
    ∃ f : D.rings ⟶ E.rings, (∀ a, Respects (D.atDeg a).point (E.atDeg a).point (f.app a)) ∧
      QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f W)) := by
  obtain ⟨f, hf⟩ := D.exists_map E
  obtain ⟨g, hg⟩ := E.exists_map D
  have h : QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f W)) := by
    apply homotopyEquivalences_le_quasiIso _ (.up ℕ)
    apply homotopyEquivalences_alternatingCofaceMapComplex_map
    refine ⟨Functor.whiskerRight g W, ?_, ?_⟩
    · rw [← Functor.whiskerRight_comp]
      exact Relation.EqvGen.rel _ _ (D.contraction W (f ≫ g) (fun a => (hf a).comp (hg a)))
    · rw [← Functor.whiskerRight_comp]
      exact Relation.EqvGen.rel _ _ (E.contraction W (g ≫ f) (fun a => (hg a).comp (hf a)))
  exact ⟨f, hf, h⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Change of generators,
including deletion of repetitions, induces an equivalence of cochains.
Interpolate vertex by vertex using the unique δ-map for each choice of lifts. -/
theorem independent_map :
    ∃ f : ((affineCochains T).obj D.rings).extend ComplexShape.embeddingUpNat ⟶
      ((affineCochains T).obj E.rings).extend ComplexShape.embeddingUpNat, QuasiIso f := by
  obtain ⟨f, _, h⟩ := D.comparison_map E (U)
  let k := extendMap ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f (U)))
    ComplexShape.embeddingUpNat
  exact ⟨k, (quasiIso_extendMap_iff _ _).mpr h⟩

/-- Generator independence in the derived category. -/
theorem independent : Nonempty (affineComplex D.rings ≅ affineComplex E.rings) := by
  obtain ⟨k, hk⟩ := D.independent_map E
  have : IsIso (DerivedCategory.Q.map k) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hk
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Q.map k) this⟩

end Family
end Masullo.ADIV.Interpolation.CrystallinePullback
