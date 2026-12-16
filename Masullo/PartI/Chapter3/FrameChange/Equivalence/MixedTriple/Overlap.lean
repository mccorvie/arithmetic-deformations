module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Transport

/-! ADII v1 (9.5.1), p. 30, Complete (I.3.5.7.5), p. 113.
Each pulled comparison gives the prescribed ordinary comparison in
both directions, on all localized vectors. The composite is computed
on the same integral test at every precision.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct


local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace MixedTriple

variable (E : MixedTriple F G H p)

/-- The canonical factorial localization map to the overlap, as an algebra map. -/
public def openAlg (m : ℕ) : Bm(R, m) →ₐ[Ah(R)] C(R, m, p) :=
  { E.openMap m with commutes' := fun a => RingHom.congr_fun (E.diagonal_spec m).2.2.2.1 a }

/-- The overlap map agrees with the one from every pair test. -/
public theorem openAlg_eq {i j : ℕ} {D : ZFrame i R} {D' : ZFrame j R}
    (A : MixedTest D D' p) (m : ℕ) : (E.openAlg m).toRingHom = A.openMap m :=
  A.openMap_unique m (E.openMap m) (E.diagonal_spec m).2.2.2.1

/-- Every algebra map from the factorial localization to the overlap is
the canonical one. -/
public theorem openAlg_unique (m : ℕ) (u : Bm(R, m) →ₐ[Ah(R)] C(R, m, p)) :
    u = E.openAlg m := by
  let A := mixedTest F G p
  have h : u.toRingHom.comp (precMap R m) = r(R, m, p) := RingHom.ext (u.commutes)
  have he := (A.openMap_unique m _ h).trans (E.openAlg_eq A m).symm
  exact AlgHom.ext fun x => RingHom.congr_fun he x

/-- The overlap's structure map is the one induced by the tower. -/
public theorem structure_eq (R : Type) [CommRing R] (m p : ℕ) :
    r(R, m, p) = algebraMap Ah(R) C(R, m, p) := by
  rw [IsScalarTower.algebraMap_eq Ah(R) L(R, m, p) C(R, m, p),
    IsScalarTower.algebraMap_eq Ah(R) Am(R, m) L(R, m, p)]
  rfl

/-- Extend a localized vector to the common rational overlap. -/
@[expose] public def overlap (m : ℕ) (M : ModuleCat.{0} Ah(R)) (x : QObj.precTensor R m M) :
    (extendScalars r(R, m, p)).obj M :=
  (tensorIso _ (structure_eq R m p) M).hom ((E.openAlg m).toLinearMap.rTensor M x)

/-- Generator rule for the common overlap map. -/
public theorem overlap_gen (m : ℕ) (M : ModuleCat.{0} Ah(R)) (v : M) :
    E.overlap m M (QObj.precOf m v) = gen r(R, m, p) M v := by
  have h : (E.openAlg m).toLinearMap.rTensor M ((1 : Bm(R, m)) ⊗ₜ[Ah(R)] v) =
      (1 : C(R, m, p)) ⊗ₜ[Ah(R)] v := by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  exact (congrArg (fun x => (tensorIso _ (structure_eq R m p) M).hom x) h).trans
    (tensorIso_gen _ _ M v)

section Pair

variable {i j : ℕ} {D : ZFrame i R} {D' : ZFrame j R} (P : CanonicalFrameChange D D')
  {a b : Ah(R) →+* E.test.B} (ab : Endpoints E.test D D' a b) {m : ℕ}

private theorem chain {A B C L : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    {u : A →+* B} {v : A →+* C} {w : A →+* L}
    (f : B →+* C) (g : C →+* L) (k : B →+* L) (hu : f.comp u = v)
    (hv : g.comp v = w) (hk : k.comp u = w) (he : g.comp f = k) (M : ModuleCat.{0} A)
    (x : (extendScalars u).obj M) :
    changeScalars g hv M (changeScalars f hu M x) = changeScalars k hk M x := by
  subst k
  exact (changeScalars_comp f g hu hv hk M x).symm

private theorem diag_gen (hm : 0 < m) (ha : (E.diagonal m).comp a = r(R, m, p))
    (hb : (E.diagonal m).comp b = r(R, m, p)) (X : QObj D) (v : (P.equiv.functor.obj X).M) :
    (pull (E.diagonal m) ha hb (P.tested ab)).hom.app X (gen r(R, m, p) _ v) =
      (mixedTest D D' p).openPush m X.M (P.precIso m X (QObj.precOf m v)) := by
  let A := mixedTest D D' p
  have hs := A.toTest_spec ab
  have hc : (P.tested ab).hom.app X (gen b (P.equiv.functor.obj X).M v) =
      changeScalars (A.toTest ab) hs.2.2.1 X.M
        ((P.integral p).hom.app X (gen A.right (P.equiv.functor.obj X).M v)) := by
    rw [P.tested_eq_pull ab]
    exact pull_gen (A.toTest ab) hs.2.2.1 hs.2.2.2 (P.integral p) X v
  refine (pull_gen (E.diagonal m) ha hb (P.tested ab) X v).trans ?_
  exact (congrArg (changeScalars (E.diagonal m) ha X.M) hc).trans
    ((chain (A.toTest ab) (E.diagonal m) (A.diagonal m) hs.2.2.1 ha (A.diagonal_spec m).1
      (E.diagonal_pair m A ab ha hb) X.M _).trans ((P.integral_spec p).2 m hm X v))

/-- Paper: ADII (9.5.1), p. 30. An individual square on the triple,
including the inverse square. The two other edges use the same result
with the corresponding endpoints. -/
public theorem diagonal_square (hm : 0 < m) (ha : (E.diagonal m).comp a = r(R, m, p))
    (hb : (E.diagonal m).comp b = r(R, m, p)) (X : QObj D) :
    let Y := P.equiv.functor.obj X
    let e := pull (E.diagonal m) ha hb (P.tested ab)
    (∀ x : QObj.precTensor R m Y.M,
      e.hom.app X (E.overlap m Y.M x) = E.overlap m X.M (P.precIso m X x)) ∧
    (∀ y : QObj.precTensor R m X.M,
      e.inv.app X (E.overlap m X.M y) = E.overlap m Y.M ((P.precIso m X).symm y)) := by
  intro Y e
  let A := mixedTest D D' p
  have hu : ∃ u : QObj.precTensor R m X.M ⟶
      (restrictScalars (E.openAlg m).toRingHom).obj ((extendScalars r(R, m, p)).obj X.M),
      (∀ v : X.M, u (QObj.precOf m v) = gen r(R, m, p) X.M v) ∧
      ∀ v : Y.M, e.hom.app X (gen r(R, m, p) Y.M v) = u (P.precIso m X (QObj.precOf m v)) := by
    rw [E.openAlg_eq A m]
    exact ⟨A.openPush m X.M, A.openPush_gen m X.M, E.diag_gen P ab hm ha hb X⟩
  obtain ⟨u, hu, he⟩ := hu
  exact overlap_square (M := Y.M) (N := X.M) (E.openAlg m) _ (structure_eq R m p)
    (e.app X) (P.precIso m X) u hu he

end Pair


section Composition

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete (I.3.5.7.5), p. 113. The comparison between the
composite and direct changes of frame on the integral test evaluates
to the composite of the two open isomorphisms followed by the inverse
of the direct one. -/
public theorem comparison_diagonal {m : ℕ} (hm : 0 < m) (X : QObj F)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    let Y := P.equiv.functor.obj X
    let Z := T.equiv.functor.obj X
    let W := Q.equiv.functor.obj Y
    changeScalars (E.diagonal m) (E.diagonal_spec m).2.2.1 Z.M
      ((E.comparison P Q T).hom.app X (gen E.right W.M v)) =
    E.overlap m Z.M ((T.precIso m X).symm
      (P.precIso m X (Q.precIso m Y (QObj.precOf m v)))) := by
  intro Y Z W
  have ha := (E.diagonal_spec m).1
  have hb := (E.diagonal_spec m).2.1
  have hc := (E.diagonal_spec m).2.2.1
  have hP := (E.diagonal_square P E.ab hm ha hb X).1
  have hQ := (E.diagonal_square Q E.bc hm hb hc Y).1
  have hT := (E.diagonal_square T E.ac hm ha hc X).2
  have pP := (pull_apply _ ha hb (P.tested E.ab) X).1
  have pQ := (pull_apply _ hb hc (Q.tested E.bc) Y).1
  have pT := (pull_apply _ ha hc (T.tested E.ac) X).2
  let z := gen E.right W.M v
  let y := (Q.tested E.bc).hom.app Y z
  let x := (P.tested E.ab).hom.app X y
  have hz := (push_gen _ hc W.M v).trans (E.overlap_gen m W.M v).symm
  have hy := (pQ z).symm.trans ((congrArg
    ((pull _ hb hc (Q.tested E.bc)).hom.app Y) hz).trans (hQ (QObj.precOf m v)))
  have hx := (pP y).symm.trans ((congrArg
    ((pull _ ha hb (P.tested E.ab)).hom.app X) hy).trans (hP _))
  exact (pT x).symm.trans ((congrArg
    ((pull _ ha hc (T.tested E.ac)).inv.app X) hx).trans (hT _))

end Composition
end MixedTriple
end Masullo.ADII.Scholze
