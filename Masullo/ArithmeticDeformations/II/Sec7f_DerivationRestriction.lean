module

public import Masullo.ArithmeticDeformations.II.Sec7f_DerivationLimit
public import Masullo.ArithmeticDeformations.II.Sec7f_LastDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_ColumnRetraction

/-!
# Comparing PD derivations along a map from a completed Čech envelope

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
The scalar action on the target coefficients comes from a PD morphism, which
can send the distinguished copy to any lift. Restricting along the completion
map reduces the comparison to the ordinary envelope. Only the target module
needs to be separated, here by finite projectivity over its own completion.

The column retraction uses the explicit `Column.tensorVertex` inclusions.
We prove their test separately since the public interface for `vertex`
does not expose its tensor formula.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.PDVertical

open CategoryTheory Crystalline

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Env(" A "," n ")" => DividedPowerEnvelope.object (envelope A n)

section Along

variable {B C T : DividedPowerRing.{0}} {M : Type*} [AddCommGroup M] [Module T M]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The Leibniz and divided-power
rules for an additive map with scalar action through a fixed PD morphism. -/
structure IsPDDerivationAlong (f : B ⟶ T) (d : B →+ M) : Prop where
  /-- Both scalars in the product rule act through the same map. -/
  leibniz (x y : B) : d (x * y) = f x • d y + f y • d x
  /-- The coefficient in the chain rule is transported along the PD map. -/
  map_dpow (k : ℕ) (hk : 0 < k) (x : B) (hx : x ∈ B.ideal) :
    d (B.dividedPowers.dpow k x) = f (B.dividedPowers.dpow (k - 1) x) • d x

variable {f : B ⟶ T} {d : B →+ M}

/-- Restriction along a PD morphism preserves both rules. -/
theorem IsPDDerivationAlong.comp (hd : IsPDDerivationAlong f d) (g : C ⟶ B) :
    IsPDDerivationAlong (g ≫ f) (d.comp g.toRingHom.toAddMonoidHom) where
  leibniz x y := by
    change d (g.toRingHom (x * y)) = _
    rw [map_mul]
    exact hd.leibniz _ _
  map_dpow k hk x hx := by
    have hx' : g.toRingHom x ∈ B.ideal := g.ideal_comp (Ideal.mem_map_of_mem _ hx)
    change d (g.toRingHom (C.dividedPowers.dpow k x)) =
      f (g.toRingHom (C.dividedPowers.dpow (k - 1) x)) • d (g.toRingHom x)
    rw [g.isDPMorphism.map_dpow hx, hd.map_dpow k hk _ hx', g.isDPMorphism.map_dpow hx]

private def IsPDDerivationAlong.bundle (hd : IsPDDerivationAlong f d) :
    letI := Module.compHom M f.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) M :=
  letI := Module.compHom M f.toRingHom
  let δ := Derivation.mk' d.toIntLinearMap hd.leibniz
  { toDerivation := δ
    map_ringHom' := δ.map_algebraMap
    map_dpow' := hd.map_dpow }

end Along

section Ordinary

variable {A : SmoothZ} {n : ℕ} {T : DividedPowerRing.{0}}
  {M : Type*} [AddCommGroup M] [Module T M]
  {f : Env(A,n) ⟶ T} {d e : Env(A,n) →+ M}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Compare two derivations along
the same PD map on the ordinary envelope by testing every copy of `A`. -/
theorem vertexDerivationAlong_ext (hd : IsPDDerivationAlong f d) (he : IsPDDerivationAlong f e)
    (h : ∀ i x, d (vertex A i x) = e (vertex A i x)) : d = e := by
  let _ := Module.compHom M f.toRingHom
  have eq : hd.bundle = he.bundle := vertexDerivation_ext h
  exact AddMonoidHom.ext fun x ↦ congrArg (fun δ ↦ δ.toDerivation x) eq

end Ordinary

section Completed

variable {A : SmoothZ} {n : ℕ} {D : DividedPowerRing.{0}}
  {M : Type*} [AddCommGroup M] [Module (pdCompletion D) M]
  [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]
  {f : pdCompletion Env(A,n) ⟶ pdCompletion D}
  {d e : pdCompletion Env(A,n) →+ M}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Continuous derivations along
`f` agree if they agree on the completed images of all vertices. Continuity
of the two additive maps suffices here, independently of continuity of `f`. -/
theorem completedVertexDerivation_ext
    (hd : IsPDDerivationAlong f d) (he : IsPDDerivationAlong f e)
    (cd : ModuleContinuous Env(A,n) D d) (ce : ModuleContinuous Env(A,n) D e)
    (h : ∀ i x, d (toPDCompletion _ (vertex A i x)) = e (toPDCompletion _ (vertex A i x))) :
    d = e := by
  have eq := vertexDerivationAlong_ext (hd.comp (toPDCompletion _)) (he.comp (toPDCompletion _)) h
  exact AddMonoidHom.ext (congrFun (continuous_ext cd ce (DFunLike.congr_fun eq)))

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. For two derivations constant
on the old copies only the distinguished copy remains to be tested. -/
theorem completedLastDerivation_ext
    (hd : IsPDDerivationAlong f d) (he : IsPDDerivationAlong f e)
    (cd : ModuleContinuous Env(A,n) D d) (ce : ModuleContinuous Env(A,n) D e)
    (od : ∀ (i : Fin n) x, d (toPDCompletion _ (vertex A i.castSucc x)) = 0)
    (oe : ∀ (i : Fin n) x, e (toPDCompletion _ (vertex A i.castSucc x)) = 0)
    (hlast : ∀ x, d (toPDCompletion _ (vertex A (Fin.last n) x)) =
      e (toPDCompletion _ (vertex A (Fin.last n) x))) : d = e := by
  refine completedVertexDerivation_ext hd he cd ce ?_
  exact Fin.lastCases hlast (fun i x ↦ (od i x).trans (oe i x).symm)

end Completed

section Composition

variable {B T : DividedPowerRing.{0}} {L M : Type*}
  [AddCommGroup L] [Module B L] [AddCommGroup M] [Module T M]

/-- A PD derivation on the target gives a derivation along `f` by restriction. -/
theorem IsPDDerivationAlong.pull (f : B ⟶ T)
    (e : DividedPowerDerivation ℤ T (algebraMap ℤ T) M) :
    IsPDDerivationAlong f (e.toDerivation.toLinearMap.toAddMonoidHom.comp
      f.toRingHom.toAddMonoidHom) := by
  have he : IsPDDerivationAlong (𝟙 T) e.toDerivation.toLinearMap.toAddMonoidHom :=
    ⟨e.leibniz, e.map_dpow⟩
  exact he.comp f

/-- Transporting coefficients semilinearly gives a derivation along `f`. -/
theorem IsPDDerivationAlong.map (f : B ⟶ T) (U : L →ₛₗ[f.toRingHom] M)
    (d : DividedPowerDerivation ℤ B (algebraMap ℤ B) L) :
    IsPDDerivationAlong f (U.toAddMonoidHom.comp d.toDerivation.toLinearMap.toAddMonoidHom) where
  leibniz x y := by
    change U (d (x * y)) = f.toRingHom x • U (d y) + f.toRingHom y • U (d x)
    rw [d.leibniz, map_add, map_smulₛₗ, map_smulₛₗ]
  map_dpow k hk x hx := by
    change U (d _) = f.toRingHom _ • U (d x)
    rw [d.map_dpow k hk x hx, map_smulₛₗ]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Semilinear comparison on
the ordinary Čech envelope with an arbitrary PD target. -/
theorem vertexDerivation_compare {A : SmoothZ} {n : ℕ}
    {N : Type*} [AddCommGroup N] [Module Env(A,n) N]
    {f : Env(A,n) ⟶ T} (U : N →ₛₗ[f.toRingHom] M)
    (d : DividedPowerDerivation ℤ Env(A,n) (algebraMap ℤ _) N)
    (e : DividedPowerDerivation ℤ T (algebraMap ℤ _) M)
    (h : ∀ i x, U (d (vertex A i x)) = e (f (vertex A i x)))
    (z : Env(A,n)) : U (d z) = e (f z) :=
  DFunLike.congr_fun (vertexDerivationAlong_ext
    (IsPDDerivationAlong.map f U d) (IsPDDerivationAlong.pull f e) h) z

end Composition

section Continuity

variable {B D E : DividedPowerRing.{0}} {f : pdCompletion B ⟶ pdCompletion D}

/-- Precomposition by a continuous PD map preserves module continuity. -/
theorem ModuleContinuous.comp {M : Type*} [AddCommGroup M] [Module (pdCompletion E) M]
    {e : pdCompletion D → M} (ce : ModuleContinuous D E e)
    (cf : FactorialContinuous f) : ModuleContinuous B E (fun x ↦ e (f x)) := by
  intro n
  obtain ⟨m, hm⟩ := ce n
  obtain ⟨k, hk⟩ := cf m
  refine ⟨k, fun x y h ↦ hm _ _ ?_⟩
  rw [pdProjection_apply, pdProjection_apply] at h ⊢
  exact hk x y h

/-- A semilinear coefficient map over a continuous PD map preserves continuity
for the projection kernels, with no finiteness assumption on its source. -/
theorem ModuleContinuous.map {L M : Type*} [AddCommGroup L] [Module (pdCompletion B) L]
    [AddCommGroup M] [Module (pdCompletion D) M]
    {d : pdCompletion E → L} (cd : ModuleContinuous E B d)
    (cf : FactorialContinuous f) (U : L →ₛₗ[f.toRingHom] M) :
    ModuleContinuous E D (fun x ↦ U (d x)) := by
  intro n
  obtain ⟨m, hm⟩ := cf n
  obtain ⟨k, hk⟩ := cd m
  refine ⟨k, fun x y h ↦ map_moduleLevel U ?_ (hk x y h)⟩
  intro z hz
  rw [← map_zero (pdProjection B m), pdProjection_apply, pdProjection_apply] at hz
  have he := hm z 0 hz
  rw [← pdProjection_apply, ← pdProjection_apply] at he
  exact he.trans (by rw [show f 0 = 0 from map_zero f.toRingHom, map_zero])

end Continuity

section Comparison

variable {A : SmoothZ} {n : ℕ} {D : DividedPowerRing.{0}}
  {L M : Type*} [AddCommGroup L] [Module (pdCompletion Env(A,n)) L]
  [AddCommGroup M] [Module (pdCompletion D) M]
  [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]
  {f : pdCompletion Env(A,n) ⟶ pdCompletion D}
  (U : L →ₛₗ[f.toRingHom] M)
  (d : DividedPowerDerivation ℤ (pdCompletion Env(A,n)) (algebraMap ℤ _) L)
  (e : DividedPowerDerivation ℤ (pdCompletion D) (algebraMap ℤ _) M)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A semilinear map intertwines
two continuous PD derivations if it does so on the completed vertices. -/
theorem completedVertexDerivation_compare (cf : FactorialContinuous f)
    (cd : ModuleContinuous Env(A,n) Env(A,n) d) (ce : ModuleContinuous D D e)
    (h : ∀ i x, U (d (toPDCompletion _ (vertex A i x))) =
      e (f (toPDCompletion _ (vertex A i x))))
    (z : pdCompletion Env(A,n)) : U (d z) = e (f z) :=
  DFunLike.congr_fun (completedVertexDerivation_ext
    (IsPDDerivationAlong.map f U d) (IsPDDerivationAlong.pull f e)
    (cd.map cf U) (ce.comp cf) h) z

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. When the source derivation
kills all old copies and the target derivation kills their images, compare
on the last copy alone. Its image under `f` need not be a chosen vertex. -/
theorem completedLastDerivation_compare (cf : FactorialContinuous f)
    (cd : ModuleContinuous Env(A,n) Env(A,n) d) (ce : ModuleContinuous D D e)
    (od : ∀ (i : Fin n) x, d (toPDCompletion _ (vertex A i.castSucc x)) = 0)
    (oe : ∀ (i : Fin n) x, e (f (toPDCompletion _ (vertex A i.castSucc x))) = 0)
    (hlast : ∀ x, U (d (toPDCompletion _ (vertex A (Fin.last n) x))) =
      e (f (toPDCompletion _ (vertex A (Fin.last n) x))))
    (z : pdCompletion Env(A,n)) : U (d z) = e (f z) := by
  refine completedVertexDerivation_compare U d e cf cd ce ?_ z
  refine Fin.lastCases hlast ?_
  intro i x
  rw [od, map_zero, oe]

end Comparison

section Limit

variable {A : SmoothZ} {n : ℕ} {D : DividedPowerRing.{0}}
  {L M : Type*} [AddCommGroup L] [Module (pdCompletion Env(A,n)) L]
  [Module.Finite (pdCompletion Env(A,n)) L] [Module.Projective (pdCompletion Env(A,n)) L]
  [AddCommGroup M] [Module (pdCompletion D) M]
  [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]
  {f : pdCompletion Env(A,n) ⟶ pdCompletion D}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. For the continuous extension
of `lastDerivation`, it suffices to compare the prescribed derivation on
`A` and check that the target derivation kills the images of the old copies. -/
theorem limitLastDerivation_compare (U : L →ₛₗ[f.toRingHom] M)
    (δ : letI := Module.compHom L (toPDCompletion Env(A,n)).toRingHom
         letI := Module.compHom L (vertex A (Fin.last n))
         Derivation ℤ A.obj L)
    (e : DividedPowerDerivation ℤ (pdCompletion D) (algebraMap ℤ _) M)
    (cf : FactorialContinuous f) (ce : ModuleContinuous D D e)
    (hold : ∀ (i : Fin n) x, e (f (toPDCompletion _ (vertex A i.castSucc x))) = 0)
    (hlast : ∀ x, U (δ x) = e (f (toPDCompletion _ (vertex A (Fin.last n) x))))
    (z : pdCompletion Env(A,n)) :
    letI := Module.compHom L (toPDCompletion Env(A,n)).toRingHom
    U (limitDerivation Env(A,n) (lastDerivation A n δ) z) = e (f z) := by
  let _ := Module.compHom L (toPDCompletion Env(A,n)).toRingHom
  let d := lastDerivation A n δ
  refine completedLastDerivation_compare U (limitPDDerivation _ d) e cf
    (limitDerivation_continuous _ d) ce ?_ hold ?_ z
  · intro i x
    exact (limitDerivation_of _ d _).trans
      (lastDerivation_vertex_ne_last A n δ _ (Fin.castSucc_ne_last i) x)
  · intro x
    exact (congrArg U ((limitDerivation_of _ d _).trans
      (lastDerivation_vertex_last A n δ x))).trans (hlast x)

end Limit

section TensorVertices

open Column

variable {A : SmoothZ} {n : ℕ}

/-- The explicit tensor inclusions used by the column retraction also
determine PD derivations. The proof uses only the tensor presentation. -/
theorem tensorVertexDerivation_ext {L : Type*} [AddCommGroup L] [Module Env(A,n) L]
    {d e : DividedPowerDerivation ℤ Env(A,n) (algebraMap ℤ _) L}
    (h : ∀ i x, d (tensorVertex A i x) = e (tensorVertex A i x)) : d = e := by
  apply envelopeDerivation_ext (envelope A n)
  intro a
  induction a using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, d.map_add, e.map_add, hx, hy]
  | smul_tprod r v =>
    rw [map_zsmul, map_zsmul, map_zsmul]
    apply congrArg (r • ·)
    induction v using Pi.mulSingle_induction with
    | one =>
      rw [← PiTensorProduct.one_def, map_one, d.toDerivation.map_one_eq_zero,
        e.toDerivation.map_one_eq_zero]
    | mul x y hx hy =>
      rw [← PiTensorProduct.tprod_mul_tprod, map_mul, d.leibniz, e.leibniz, hx, hy]
    | mulSingle i x => exact h i x

variable {D : DividedPowerRing.{0}}
  {M : Type*} [AddCommGroup M] [Module (pdCompletion D) M]
  [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]

/-- Test the two additive maps directly on the completed tensor inclusions
used in the formulas for the column section. -/
theorem completedTensorVertexDerivation_ext
    {f : pdCompletion Env(A,n) ⟶ pdCompletion D}
    {d e : pdCompletion Env(A,n) →+ M}
    (hd : IsPDDerivationAlong f d) (he : IsPDDerivationAlong f e)
    (cd : ModuleContinuous Env(A,n) D d) (ce : ModuleContinuous Env(A,n) D e)
    (h : ∀ i x, d (toPDCompletion _ (tensorVertex A i x)) =
      e (toPDCompletion _ (tensorVertex A i x))) : d = e := by
  let g := toPDCompletion Env(A,n)
  let _ := Module.compHom M (g ≫ f).toRingHom
  have eq : (hd.comp g).bundle = (he.comp g).bundle := tensorVertexDerivation_ext h
  exact AddMonoidHom.ext (congrFun (continuous_ext cd ce
    (fun x ↦ congrArg (fun δ ↦ δ.toDerivation x) eq)))

end TensorVertices

section SectionMap

open Column

variable {A : SmoothZ} {n : ℕ} {P : Type} [CommRing P] {π : P →+* A.obj}
local notation "Mixed(" A "," n "," π ")" => DividedPowerEnvelope.object (mixedEnvelope A n π)

variable {L M : Type*} [AddCommGroup L] [Module (pdCompletion Env(A,n+1)) L]
  [AddCommGroup M] [Module (pdCompletion Mixed(A,n,π)) M]
  [Module.Finite (pdCompletion Mixed(A,n,π)) M] [Module.Projective (pdCompletion Mixed(A,n,π)) M]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. For the alternative column
argument using a presentation of the last copy, the only comparison on that
copy is with the derivative of its smooth lift. -/
theorem completedSection_derivation_compare (hπ : Function.Surjective π)
    (U : L →ₛₗ[(completedSection A n π hπ).toRingHom] M)
    (d : DividedPowerDerivation ℤ (pdCompletion Env(A,n+1)) (algebraMap ℤ _) L)
    (e : DividedPowerDerivation ℤ (pdCompletion Mixed(A,n,π)) (algebraMap ℤ _) M)
    (cd : ModuleContinuous Env(A,n+1) Env(A,n+1) d)
    (ce : ModuleContinuous Mixed(A,n,π) Mixed(A,n,π) e)
    (od : ∀ (i : Fin (n+1)) x, d (toPDCompletion _ (tensorVertex A i.castSucc x)) = 0)
    (oe : ∀ i x, e (toPDCompletion _ (oldVertex A n π i x)) = 0)
    (hlast : ∀ x, U (d (toPDCompletion _ (tensorVertex A (Fin.last (n+1)) x))) =
      e (lastLift A n π hπ x))
    (z : pdCompletion Env(A,n+1)) : U (d z) = e (completedSection A n π hπ z) := by
  have cf := completedSection_continuous A n π hπ
  refine DFunLike.congr_fun (completedTensorVertexDerivation_ext
    (IsPDDerivationAlong.map _ U d) (IsPDDerivationAlong.pull _ e)
    (cd.map cf U) (ce.comp cf) ?_) z
  change ∀ i x, U (d (toPDCompletion _ (tensorVertex A i x))) =
    e (completedSection A n π hπ (toPDCompletion _ (tensorVertex A i x)))
  refine Fin.lastCases ?_ ?_
  · intro x
    rw [completedSection_last, hlast]
  · intro i x
    rw [completedSection_old, od, map_zero, oe]

end SectionMap

end Masullo.ADII.Affine.ClassicalCech.PDVertical
