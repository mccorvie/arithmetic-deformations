module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Evaluation

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Identify the maps supplied by the Taylor Hom equivalence with the usual
tensor, associativity, symmetry and unit maps on the affine basis. All the
intermediate products may be chosen independently.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris FibreConnection
open scoped MonoidalCategory TensorProduct BraidedCategory
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Emb" => EmbeddedChart (selfEmbedding (specialFibreSituation B))
local notation "at₀" i:max => op (op i)

variable {M N : (specialFibreSituation B).X.Modules}
  {d : ZariskiConnection (H := specialFibreSituation B) M}
  {d' : ZariskiConnection (H := specialFibreSituation B) N}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M d T) (A' : TaylorIdentification D N d' T')
variable {A A'} (P : Product A A')

section Morphisms
variable {L L' : (specialFibreSituation B).X.Modules}
  {δ : ZariskiConnection (H := specialFibreSituation B) L}
  {δ' : ZariskiConnection (H := specialFibreSituation B) L'}
  {V V' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  {C : TaylorIdentification D L δ V} {C' : TaylorIdentification D L' δ' V'}
  (Q : Product C C')

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The inverse Hom equivalence sends the
pointwise tensor of completed morphisms to the tensor of horizontal maps. -/
theorem Product.onSections_tensor (f : T ⟶ V) (g : T' ⟶ V') (U : Emb)
    (x : U.sections M) (y : U.sections N) :
    P.identification.onSections Q.identification (f ⊗ₘ g) U (P.pair U x y) =
      Q.pair U (A.onSections C f U x) (A'.onSections C' g U y) := by
  obtain ⟨s⟩ := test_exists U
  let k := P.identification.onSections Q.identification (f ⊗ₘ g) U
  let a := A.onSections C f U
  let b := A'.onSections C' g U
  refine A.specialize_ext s (W := U.sections Q.sheaf) (k.comp ((P.pair U).flip y))
    (((Q.pair U).flip (b y)).comp a) ?_ x
  intro v
  let m := A.specialize s v
  refine A'.specialize_ext s (W := U.sections Q.sheaf) (k.comp (P.pair U m))
    ((Q.pair U (a m)).comp b) ?_ y
  intro w
  exact (congrArg k (P.specialize s v w).symm).trans
    ((P.identification.onSections_specialize Q.identification s (f ⊗ₘ g) _).trans
      ((Q.specialize s (f.app _ v) (g.app _ w)).trans
        (congrArg₂ (fun i j => Q.pair U i j) (A.onSections_specialize C s f v).symm
          (A'.onSections_specialize C' s g w).symm)))

/-- Tensoring the lifts of two given horizontal maps yields their usual
tensor product on sections, with no choice of bases. -/
theorem Product.homEquiv_tensor (f : { f : M ⟶ L // IsHorizontal d δ f })
    (g : { g : N ⟶ L' // IsHorizontal d' δ' g }) (U : Emb)
    (x : U.sections M) (y : U.sections N) :
    P.identification.onSections Q.identification (A.homEquiv C f ⊗ₘ A'.homEquiv C' g) U
      (P.pair U x y) = Q.pair U (f.val.val.app (op U.U.1) x) (g.val.val.app (op U.U.1) y) := by
  refine (P.onSections_tensor Q _ _ U x y).trans ?_
  exact congrArg₂ (fun i j => Q.pair U i j)
    (congrArg (fun h => h.val.val.app (op U.U.1) x) ((A.homEquiv C).symm_apply_apply f))
    (congrArg (fun h => h.val.val.app (op U.U.1) y) ((A'.homEquiv C').symm_apply_apply g))

/-- The symmetry of the completed diagrams is the horizontal swap. -/
theorem Product.onSections_braiding (Q : Product A' A) (U : Emb)
    (x : U.sections M) (y : U.sections N) :
    P.identification.onSections Q.identification (β_ T T').hom U (P.pair U x y) =
      Q.pair U y x := by
  obtain ⟨s⟩ := test_exists U
  let k := P.identification.onSections Q.identification (β_ T T').hom U
  refine A.specialize_ext s (W := U.sections Q.sheaf) (k.comp ((P.pair U).flip y))
    (Q.pair U y) ?_ x
  intro v
  let m := A.specialize s v
  refine A'.specialize_ext s (W := U.sections Q.sheaf) (k.comp (P.pair U m))
    ((Q.pair U).flip m) ?_ y
  intro w
  exact (congrArg k (P.specialize s v w).symm).trans
    ((P.identification.onSections_specialize Q.identification s (β_ T T').hom _).trans
      (Q.specialize s w v))

/-- The associator on completed diagrams acts by reassociation on the
affine sections of the three given modules. -/
theorem Product.onSections_associator {C : TaylorIdentification D L δ V}
    (Q : Product A' C) (X : Product P.identification C) (Y : Product A Q.identification)
    (U : Emb) (x : U.sections M) (y : U.sections N) (z : U.sections L) :
    X.identification.onSections Y.identification (α_ T T' V).hom U
      (X.pair U (P.pair U x y) z) = Y.pair U x (Q.pair U y z) := by
  obtain ⟨s⟩ := test_exists U
  let k := X.identification.onSections Y.identification (α_ T T' V).hom U
  let kz := k.comp ((X.pair U).flip z)
  refine A.specialize_ext s (W := U.sections Y.sheaf) (kz.comp ((P.pair U).flip y))
    ((Y.pair U).flip (Q.pair U y z)) ?_ x
  intro u
  let m := A.specialize s u
  refine A'.specialize_ext s (W := U.sections Y.sheaf) (kz.comp (P.pair U m))
    ((Y.pair U m).comp ((Q.pair U).flip z)) ?_ y
  intro v
  let n := A'.specialize s v
  refine C.specialize_ext s (W := U.sections Y.sheaf) (k.comp (X.pair U (P.pair U m n)))
    ((Y.pair U m).comp (Q.pair U n)) ?_ z
  intro w
  let S := (R).obj (at₀ s.i.1)
  have h₁ := (X.specialize s (u ⊗ₜ[S] v) w).trans
    (congrArg ((X.pair U).flip (C.specialize s w)) (P.specialize s u v))
  have h₂ := (Y.specialize s u (v ⊗ₜ[S] w)).trans
    (congrArg (Y.pair U m) (Q.specialize s v w))
  exact (congrArg k h₁.symm).trans
    ((X.identification.onSections_specialize Y.identification s (α_ T T' V).hom _).trans h₂)

end Morphisms
section Unit
variable {I : TensorUnit D}

/-- The inverse left unitor inserts the distinguished horizontal section. -/
theorem Product.onSections_leftUnitor_inv (P : Product I.identification A)
    (U : Emb) (x : U.sections M) :
    A.onSections P.identification (λ_ T).inv U x = P.pair U (1 : U.base.R) x := by
  obtain ⟨s⟩ := test_exists U
  refine A.specialize_ext s (W := U.sections P.sheaf)
    (A.onSections P.identification (λ_ T).inv U) (P.pair U (1 : U.base.R)) ?_ x
  intro v
  exact (A.onSections_specialize P.identification s (λ_ T).inv v).trans
    ((P.specialize s (1 : (R).obj (at₀ s.i.1)) v).trans
      (congrArg ((P.pair U).flip (A.specialize s v)) (I.specialize_one s)))

/-- The inverse right unitor inserts the same distinguished section. -/
theorem Product.onSections_rightUnitor_inv (P : Product A I.identification)
    (U : Emb) (x : U.sections M) :
    A.onSections P.identification (ρ_ T).inv U x = P.pair U x (1 : U.base.R) := by
  obtain ⟨s⟩ := test_exists U
  refine A.specialize_ext s (W := U.sections P.sheaf)
    (A.onSections P.identification (ρ_ T).inv U) ((P.pair U).flip (1 : U.base.R)) ?_ x
  intro v
  exact (A.onSections_specialize P.identification s (ρ_ T).inv v).trans
    ((P.specialize s v (1 : (R).obj (at₀ s.i.1))).trans
      (congrArg (P.pair U (A.specialize s v)) (I.specialize_one s)))

private theorem inverse_cancel (e : T ≅ T') (U : Emb) (x : U.sections M) :
    A'.onSections A e.inv U (A.onSections A' e.hom U x) = x := by
  have h := A.homEquiv_symm_comp A' A e.hom e.inv
  rw [e.hom_inv_id, A.homEquiv_symm_id] at h
  exact congrArg (fun f => f.val.app (op U.U.1) x) h.symm

/-- The left unitor of the completed diagrams induces scalar multiplication. -/
theorem Product.onSections_leftUnitor (P : Product I.identification A)
    (U : Emb) (r : U.base.R) (x : U.sections M) :
    P.identification.onSections A (λ_ T).hom U (P.pair U r x) = r • x := by
  let k := P.identification.onSections A (λ_ T).hom U
  have h : P.pair U r x = r • P.pair U (1 : U.base.R) x :=
    (congrArg ((P.pair U).flip x) (mul_one r).symm).trans
      (((P.pair U).flip x).map_smul r (1 : U.base.R))
  exact (congrArg k h).trans ((k.map_smul _ _).trans (congrArg (r • ·)
    ((congrArg k (P.onSections_leftUnitor_inv U x).symm).trans
      (inverse_cancel (A := A) (A' := P.identification) (λ_ T).symm U x))))

/-- The right unitor of the completed diagrams induces scalar multiplication. -/
theorem Product.onSections_rightUnitor (P : Product A I.identification)
    (U : Emb) (x : U.sections M) (r : U.base.R) :
    P.identification.onSections A (ρ_ T).hom U (P.pair U x r) = r • x := by
  let k := P.identification.onSections A (ρ_ T).hom U
  have h : P.pair U x r = r • P.pair U x (1 : U.base.R) :=
    (congrArg (P.pair U x) (mul_one r).symm).trans
      ((P.pair U x).map_smul r (1 : U.base.R))
  exact (congrArg k h).trans ((k.map_smul _ _).trans (congrArg (r • ·)
    ((congrArg k (P.onSections_rightUnitor_inv U x).symm).trans
      (inverse_cancel (A := A) (A' := P.identification) (ρ_ T).symm U x))))

end Unit
end Masullo.ADIV.TaylorIdentification
