module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Bockstein
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Reduction
public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent

/-!
# The étale side of the affine comparison

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, Theorem II.3.8.4.1, pp. 210–211 (`2:eq:p-etale-affine`, lines 17459–17523).

The terminal chart and resolution in `affine_etale` compute the right derived
sections of the constant sheaf on the generic fibre. The successive coefficient
triangles reduce invertibility of compatible maps to the mod-`p` case.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {p : Nat.Primes} {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
  (T : PerfectTarget p N B') (R : Type u) [rRing : CommRing R]
  [rAlgebra : Algebra (A ⧸ G.I) R]

local instance etaleFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance etaleNeZero (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The scheme `Spec(T[1/p])` after completed
base change of the Adams pullback to the residue ring of the perfect prism. -/
@[expose] def genericFibre : Scheme.{u} :=
  let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
  let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
  let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R rRing rAlgebra p
  letI : Algebra C₀ C₁ := T.residue.toAlgebra
  let base := TensorProduct C₀ C₁ Y
  let T₁ := AdicCompletion (Ideal.span {(p.val : base)}) base
  Spec (CommRingCat.of (Localization.Away (p.val : T₁)))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Exact left-hand side of `affine_etale`,
with an arbitrary target. Neither the Čech condition nor a Laurent chart
is needed to remove the choices on the étale side. -/
theorem affine_model_iff (r : ℕ+) (X : DerivedCategory AddCommGrpCat.{u+1}) :
    let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
    let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
    let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R rRing rAlgebra p
    letI : Algebra C₀ C₁ := T.residue.toAlgebra
    let base := TensorProduct C₀ C₁ Y
    let T₁ := AdicCompletion (Ideal.span {(p.val : base)}) base
    let η := Spec (CommRingCat.of (Localization.Away (p.val : T₁)))
    let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p.val ^ r.val))))
    (∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (IsTerminal O) ∧
      let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (Opposite.op O)
      Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ X)) ↔
      Nonempty (value (genericFibre T R) (p.val ^ r.val) ≅ X) :=
  model_iff (genericFibre T R) (p.val ^ r.val) X

/-- The successive coefficient triangle on the actual generic fibre, with
all three terms evaluated on the indicated injective resolutions. -/
theorem affine_triangle (r : ℕ+) :
    let η := genericFibre T R
    let I := coefficientResolution η
    let h := identityTerminal η
    modelTriangle p.val r.val (I (p.val ^ r.val)) (I (p.val ^ (r.val + 1))) (I p.val) h h h ∈
      distTriang (DerivedCategory AddCommGrpCat.{u+1}) := by
  intro η I h
  exact modelTriangle_distinguished p.val r.val (I (p.val ^ r.val))
    (I (p.val ^ (r.val + 1))) (I p.val) h h h

variable {T R} {V : Chart G R} {D : MarkedDiagram N V p}

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A sufficient criterion for the exact
affine conclusion. The comparison maps, their three commuting squares
with a distinguished target triangle at each step and the mod-`p`
isomorphism remain inputs. -/
theorem affine_etale_of_mod_p (L : LaurentChart T D) :
    let η := genericFibre T R
    let X := fun r : ℕ+ => DerivedCategory.Q.obj
      ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj (L.fixedPoints r.val))
    ∀ c : ∀ r : ℕ+, value η (p.val ^ r.val) ⟶ X r,
      IsIso (c 1) → Compatible η p.val X c → ∀ r : ℕ+,
      let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p.val ^ r.val))))
      let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
      let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
      let K := (total.obj (L.laurent ⋙ U)).extend ComplexShape.embeddingUpNat
      let φ := HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U))
        ComplexShape.embeddingUpNat
      let fixed := finiteFixedPoints K φ (p.val ^ r.val)
      ∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (IsTerminal O) ∧
        let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
          (evaluation _ _).obj (Opposite.op O)
        Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
          ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed)) := by
  intro η X c h₁ hc r
  have : IsIso (c r) := isIso_of_mod_p η p.val X c h₁ hc r
  exact (affine_model_iff T R r (X r)).mpr ⟨asIso (c r)⟩

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
