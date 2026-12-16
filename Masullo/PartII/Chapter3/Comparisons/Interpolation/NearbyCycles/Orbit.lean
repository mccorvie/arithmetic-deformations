module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Localization
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Extension

/-! Complete II.3.8.4.1. Localized cochains and change of presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles
open CategoryTheory TauCeti PrimeComparison AlgebraicTopology CrystallinePullback

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {D D' : RelativeCech p R} {e : T}

private def orbit (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (e : T) (S : CommAlgCat.{u} T) : Submonoid S :=
  Submonoid.closure (Set.range fun n : ℕ => algebraMap T S ((DeltaRing.frobenius p.val T)^[n] e))

local notation:max "L" a:arg => Localization (orbit p e a)
local notation:max "ι" a:arg => algebraMap a (L a)

variable (p e)
private theorem respectsOrbit {A B : CommAlgCat.{u} T} (f : A ⟶ B) :
    orbit p e A ≤ (orbit p e B).comap f.hom.toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n,rfl⟩
  exact Submonoid.subset_closure ⟨n, (f.hom.commutes _).symm⟩

private def extendOrbit {A B : CommAlgCat.{u} T} (f : A ⟶ B) : L A →+* L B :=
  IsLocalization.map (L B) f.hom.toRingHom (respectsOrbit p e f)

private theorem extendOrbit_apply {A B : CommAlgCat.{u} T} (f : A ⟶ B) (x : A) :
    extendOrbit p e f (ι A x) = ι B (f.hom x) := IsLocalization.map_eq _ _

private def orbitFunctor : CommAlgCat.{u} T ⥤ CommRingCat.{u} where
  obj A := CommRingCat.of (L A)
  map f := CommRingCat.ofHom (extendOrbit p e f)
  map_id A := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L A) (orbit p e A) (RingHom.ext fun x => ?_)
    exact extendOrbit_apply p e _ x
  map_comp {A B C} f g := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L A) (orbit p e A) (RingHom.ext fun x => ?_)
    change extendOrbit p e (f ≫ g) (ι A x) =
      extendOrbit p e g (extendOrbit p e f (ι A x))
    rw [extendOrbit_apply, extendOrbit_apply, extendOrbit_apply]
    rfl


variable {p e} (E : RelativeLaurent D e) (F : RelativeLaurent D' e)

private def stageIso (a : SimplexCategory) :
    (orbitFunctor p e).obj (D.rings.obj a) ≅ E.rings.obj a :=
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  (IsLocalization.algEquiv (orbit p e (D.rings.obj a))
    (L (D.rings.obj a)) (E.rings.obj a)).toRingEquiv.toCommRingCatIso

private theorem stageIso_apply (a : SimplexCategory) (x : D.rings.obj a) :
    (stageIso E a).hom.hom (ι (D.rings.obj a) x) = E.loc a x := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  exact (IsLocalization.algEquiv (orbit p e (D.rings.obj a))
    (L (D.rings.obj a)) (E.rings.obj a)).commutes x

private theorem stageIso_inv (a : SimplexCategory) (x : D.rings.obj a) :
    (stageIso E a).inv.hom (E.loc a x) = ι (D.rings.obj a) x := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  exact (IsLocalization.algEquiv (orbit p e (D.rings.obj a))
    (L (D.rings.obj a)) (E.rings.obj a)).symm.commutes x

private def orbitIso : D.rings ⋙ orbitFunctor p e ≅ E.rings :=
  NatIso.ofComponents (stageIso E) fun {a b} θ => by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L (D.rings.obj a))
      (orbit p e (D.rings.obj a)) (RingHom.ext fun x => ?_)
    change (stageIso E b).hom.hom (extendOrbit p e (D.rings.map θ) (ι (D.rings.obj a) x)) =
      (E.rings.map θ).hom ((stageIso E a).hom.hom (ι (D.rings.obj a) x))
    rw [extendOrbit_apply, stageIso_apply, stageIso_apply, E.natural]

private def liftMap (f : D.rings ⟶ D'.rings) : E.rings ⟶ F.rings :=
  (orbitIso E).inv ≫ Functor.whiskerRight f (orbitFunctor p e) ≫ (orbitIso F).hom

private theorem liftMap_apply (f : D.rings ⟶ D'.rings) (a : SimplexCategory) (x : D.rings.obj a) :
    ((liftMap E F f).app a).hom (E.loc a x) = F.loc a ((f.app a).hom x) := by
  change (stageIso F a).hom.hom (extendOrbit p e (f.app a)
    ((stageIso E a).inv.hom (E.loc a x))) = _
  rw [stageIso_inv, extendOrbit_apply, stageIso_apply]

private theorem liftMap_frob (f : D.rings ⟶ D'.rings)
    (hf : ∀ a, Respects (D.point a) (D'.point a) (f.app a)) :
    E.frob ≫ liftMap E F f = liftMap E F f ≫ F.frob := by
  refine NatTrans.ext (funext fun a => CommRingCat.hom_ext ?_)
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  refine IsLocalization.ringHom_ext (S := E.rings.obj a)
    (orbit p e (D.rings.obj a)) (RingHom.ext fun x => ?_)
  change ((liftMap E F f).app a).hom ((E.frob.app a).hom (E.loc a x)) =
    (F.frob.app a).hom (((liftMap E F f).app a).hom (E.loc a x))
  rw [E.frob_loc, liftMap_apply, liftMap_apply, F.frob_loc]
  let := (D.point a).delta
  let := (D'.point a).delta
  exact congrArg (F.loc a) (DeltaRing.map_frobenius (f.app a).hom (hf a).1 x)


local notation "V" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- A comparison on the actual Laurent rings inducing an equivalence
on alternating cochains and commuting strictly with Frobenius. -/
public theorem equivariant_comparison :
    ∃ f : E.rings ⟶ F.rings, E.frob ≫ f = f ≫ F.frob ∧
      QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f (V))) := by
  obtain ⟨f, hf, h⟩ := marked_comparison D D' (orbitFunctor p e ⋙ V)
  refine ⟨liftMap E F f, liftMap_frob E F f hf, ?_⟩
  have h' : QuasiIso ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight (Functor.whiskerRight f (orbitFunctor p e)) (V))) := h
  rw [liftMap, Functor.whiskerRight_comp, Functor.whiskerRight_comp,
    Functor.map_comp, Functor.map_comp]
  infer_instance


section Indexed

variable (Z : CosimplicialObject (CommAlgCat.{u} T))
    (Y : CosimplicialObject CommRingCat.{u}) (loc : ∀ a, Z.obj a →+* Y.obj a)

private def indexedIso (hl : ∀ a, letI := (loc a).toAlgebra
    IsLocalization (orbit p e (Z.obj a)) (Y.obj a)) (a : SimplexCategory) :
    (orbitFunctor p e).obj (Z.obj a) ≅ Y.obj a :=
  let := (loc a).toAlgebra
  have : IsLocalization (orbit p e (Z.obj a)) (Y.obj a) := hl a
  (IsLocalization.algEquiv (orbit p e (Z.obj a))
    (L (Z.obj a)) (Y.obj a)).toRingEquiv.toCommRingCatIso

private theorem indexedIso_apply (hl : ∀ a, letI := (loc a).toAlgebra
    IsLocalization (orbit p e (Z.obj a)) (Y.obj a)) (a : SimplexCategory) (x : Z.obj a) :
    (indexedIso Z Y loc hl a).hom.hom (ι (Z.obj a) x) = loc a x := by
  let := (loc a).toAlgebra
  have : IsLocalization (orbit p e (Z.obj a)) (Y.obj a) := hl a
  exact (IsLocalization.algEquiv (orbit p e (Z.obj a))
    (L (Z.obj a)) (Y.obj a)).commutes x

/-- From any relative Laurent presentation to the orbit localization of
any other indexed affine presentation. This includes comparison with a
perfect scalar extension of a marked Adams diagram. -/
public theorem indexed_comparison {R' : CommAlgCat.{u} (T ⧸ H)}
    (j : R ⟶ R') (he : H = Ideal.span {e}) (hj : CompleteTests p.val j.hom.toRingHom)
    {I : Type u} {v : I → R'}
    (P : Family p v) (b : P.rings ≅ Z)
    (hl : ∀ a, letI := (loc a).toAlgebra
      IsLocalization (Submonoid.closure (Set.range fun n : ℕ =>
        algebraMap T (Z.obj a) ((DeltaRing.frobenius p.val T)^[n] e))) (Y.obj a))
    (hn : ∀ {a c} (θ : a ⟶ c) x, (Y.map θ).hom (loc a x) = loc c ((Z.map θ).hom x))
    (φ : Y ⟶ Y)
    (hφ : ∀ a x, (φ.app a).hom (loc a ((b.hom.app a).hom x)) =
      loc a ((b.hom.app a).hom
        (@DeltaRing.frobenius p.val _ _ _ (P.atDeg a).point.delta x))) :
    ∃ f : E.rings ⟶ Y, E.frob ≫ f = f ≫ φ ∧
      QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f (V))) := by
  have hl' : ∀ a, letI := (loc a).toAlgebra
      IsLocalization (orbit p e (Z.obj a)) (Y.obj a) := hl
  let d : Z ⋙ orbitFunctor p e ≅ Y := NatIso.ofComponents (indexedIso Z Y loc hl') (by
    intro a c θ
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L (Z.obj a))
      (orbit p e (Z.obj a)) (RingHom.ext fun x => ?_)
    change (indexedIso Z Y loc hl' c).hom.hom (extendOrbit p e (Z.map θ) (ι (Z.obj a) x)) =
      (Y.map θ).hom ((indexedIso Z Y loc hl' a).hom.hom (ι (Z.obj a) x))
    rw [extendOrbit_apply, indexedIso_apply, indexedIso_apply, hn])
  obtain ⟨f, hf, h⟩ := completed_comparison j D he hj P (orbitFunctor p e ⋙ V)
  let g : E.rings ⟶ Y :=
    (orbitIso E).inv ≫ Functor.whiskerRight (f ≫ b.hom) (orbitFunctor p e) ≫ d.hom
  have hg (a : SimplexCategory) (x : D.rings.obj a) :
      (g.app a).hom (E.loc a x) = loc a ((b.hom.app a).hom ((f.app a).hom x)) := by
    change (indexedIso Z Y loc hl' a).hom.hom
      (extendOrbit p e ((f ≫ b.hom).app a) ((stageIso E a).inv.hom (E.loc a x))) = _
    rw [stageIso_inv, extendOrbit_apply, indexedIso_apply]
    rfl
  refine ⟨g, ?_, ?_⟩
  · refine NatTrans.ext (funext fun a => CommRingCat.hom_ext ?_)
    let := (E.loc a).toAlgebra
    have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
    refine IsLocalization.ringHom_ext (S := E.rings.obj a)
      (orbit p e (D.rings.obj a)) (RingHom.ext fun x => ?_)
    change (g.app a).hom ((E.frob.app a).hom (E.loc a x)) =
      (φ.app a).hom ((g.app a).hom (E.loc a x))
    rw [E.frob_loc, hg, hg, hφ]
    apply congrArg (loc a)
    apply congrArg (b.hom.app a).hom
    simp only [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, hf a]
    exact (@DeltaRing.frobenius_apply p.val (P.atDeg a).ring _ _ (P.atDeg a).point.delta
      ((f.app a).hom x)).symm
  · have h' : QuasiIso ((alternatingCofaceMapComplex _).map
        (Functor.whiskerRight (Functor.whiskerRight f (orbitFunctor p e)) (V))) := h
    unfold g
    simp only [Functor.whiskerRight_comp, Functor.map_comp]
    infer_instance

end Indexed

end Masullo.ADIV.Interpolation.NearbyCycles
