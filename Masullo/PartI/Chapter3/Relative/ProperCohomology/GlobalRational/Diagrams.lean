module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Systems
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). Apply the affine zigzags at
positive precisions and promote the equations on the units to equations
of natural maps of rational complexes indexed by the integers. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ
local notation "inc(" B ")" => (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[ℤ] ℚ)
local notation "right(" B ")" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℤ] B ⊗[ℤ] ℚ)
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "t(" R ")" => algebraMap S Ah(R) h
local notation "extN" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "modulo(" t "," n ")" => Ideal.Quotient.mk (Ideal.span (Set.singleton t) ^ (n+1))
local notation "coef(" t "," ι "," n ")" => coeff (RingHom.comp modulo(t,n) ι)
local notation "hc(" F ")" => CategoryTheory.Functor.mapHomologicalComplex F upZ
local notation "hn(" F ")" => CategoryTheory.Functor.mapHomologicalComplex F upN

open CochainComplex.DerivedExtensionScalars

variable {A R B D : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing D]
  {I : Type*} [Category* I]

/-- One leg of a zigzag in diagrams of rational complexes. Commutativity
is required on the chain level, both in the diagrams and between levels. -/
@[expose] def Compatible (V : ℕ → ModuleCat.{0} R) (r : ∀ n, V (n+1) ⟶ V n)
    (X : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (W : ℕ → I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ) (d : ∀ n, W (n+1) ⟶ W n) : Prop :=
  ∃ u : ∀ n, X ⋙ hc(tensorQ (V n)) ⟶ W n,
    (∀ n i, QuasiIso ((u n).app i)) ∧
    ∀ n, u (n+1) ≫ d n =
      Functor.whiskerLeft X ((tensorMap (r n)).mapHomologicalComplex upZ) ≫ u n

/-- Compatibility for the tower of scalar extensions via the given base map. -/
@[expose] def Leg {I : Type*} [Category* I] (t : A) (ι : R →+* A) :=
  Compatible (I := I) (fun n => coef(t,ι,n)) (reduceCoeff t ι)

/-- A pair of diagrams with one common rational comparison diagram at each
positive precision. The first diagram computes derived change of scalars. -/
@[expose] def Paired (t : A) (ι : R →+* A)
    (X : I ⥤ CochainComplex (ModuleCat.{0} A) ℤ) (Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  (∀ n i, IsIso ((totalDerivedExtensionScalars.{0,0,0}
    (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := ℚ) |>.comp modulo(t,n))).comparison.app
      (X.obj i))) ∧
  ∃ (W : ℕ → I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ) (d : ∀ n, W (n+1) ⟶ W n),
    Leg t (RingHom.id A) X W d ∧ Leg t ι Y W d

section Extension

private def extendLeg (H : ModuleCat.{0} R ⥤ ModuleCat.{0} ℚ) [H.Additive]
    {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℕ}
    (u : X ⋙ hn(H) ⟶ W) :
    (X ⋙ (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R))) ⋙ hc(H) ⟶
      W ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ) where
  app i := (mapHomologicalComplexExtendIso H (X.obj i) extN).inv ≫ extendMap (u.app i) extN
  naturality {i j} f := by
    change hc(H).map (extendMap (X.map f) extN) ≫ _ = _ ≫ extendMap (W.map f) extN
    rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
      Category.assoc]
    let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ)
    exact congrArg (_ ≫ ·) ((E.map_comp _ _).symm.trans
      ((congrArg E.map (u.naturality f)).trans (E.map_comp _ _)))

private theorem extendLeg_trans {H K : ModuleCat.{0} R ⥤ ModuleCat.{0} ℚ}
    [H.Additive] [K.Additive] (r : H ⟶ K) {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W V : I ⥤ CochainComplex (ModuleCat.{0} ℚ) ℕ}
    (u : X ⋙ hn(H) ⟶ W) (v : X ⋙ hn(K) ⟶ V) (d : W ⟶ V) (i : I)
    (h : u.app i ≫ d.app i = (r.mapHomologicalComplex upN).app (X.obj i) ≫ v.app i) :
    (extendLeg H u).app i ≫ extendMap (d.app i) extN =
      (r.mapHomologicalComplex upZ).app ((X.obj i).extend extN) ≫ (extendLeg K v).app i := by
  dsimp only [extendLeg]
  rw [Category.assoc, ← Category.assoc ((r.mapHomologicalComplex upZ).app _),
    mapHomologicalComplexExtendIso_inv_naturality_functor, Category.assoc]
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ)
  exact congrArg (_ ≫ ·) ((E.map_comp _ _).symm.trans
    ((congrArg E.map h).trans (E.map_comp _ _)))

end Extension

section ScalarChange

local notation "U(" B ")" => ModuleCat.restrictScalars right(B)
local notation "E(" p "," B ")" => ModuleCat.extendScalars (RingHom.comp inc(B) p)

private def rationalMap (s : B ⊗[ℤ] ℚ →+* D ⊗[ℤ] ℚ) {W : I ⥤ CochainComplex (ModuleCat.{0} (B ⊗[ℤ] ℚ)) ℕ}
    {V : I ⥤ CochainComplex (ModuleCat.{0} (D ⊗[ℤ] ℚ)) ℕ}
    (a : W ⟶ V ⋙ hn(ModuleCat.restrictScalars s)) :
    W ⋙ hn(U(B)) ⟶ V ⋙ hn(U(D)) where
  app i :=
    { f := fun n =>
        let f : (U(B)).obj ((W.obj i).X n) →+ (U(D)).obj ((V.obj i).X n) :=
          ((a.app i).f n).hom.toAddMonoidHom
        ModuleCat.ofHom (X := (U(B)).obj ((W.obj i).X n)) (Y := (U(D)).obj ((V.obj i).X n))
          (f.toRatLinearMap)
      comm' := fun j k _ => by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => DFunLike.congr_fun
          (congrArg ModuleCat.Hom.hom ((a.app i).comm j k)) x }
  naturality i j f := by
    ext n : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => DFunLike.congr_fun
      (congrArg (fun g => (g.f n).hom) (a.naturality f)) x

private def rationalLeg (p : R →+* B) {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} (B ⊗[ℤ] ℚ)) ℕ}
    (u : X ⋙ hn(E(p,B)) ⟶ W) : X ⋙ hn(tensorQ (coeff p)) ⟶ W ⋙ hn(U(B)) :=
  Functor.whiskerLeft X (NatIso.mapHomologicalComplex (tensorIso p) upN).hom ≫
    Functor.whiskerRight u hn(U(B))

private theorem rationalLeg_quasi (p : R →+* B) {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} (B ⊗[ℤ] ℚ)) ℕ}
    (u : X ⋙ hn(E(p,B)) ⟶ W) (i : I) (hu : QuasiIso (u.app i)) :
    QuasiIso ((extendLeg (tensorQ (coeff p)) (rationalLeg p u)).app i) := by
  have h : QuasiIso ((rationalLeg p u).app i) := by
    have : QuasiIso (hn(U(B)).map (u.app i)) := by infer_instance
    exact inferInstanceAs (QuasiIso
      ((NatIso.mapHomologicalComplex (tensorIso p) upN).hom.app (X.obj i) ≫ hn(U(B)).map (u.app i)))
  have := (quasiIso_extendMap_iff _ extN).mpr h
  dsimp only [extendLeg]
  infer_instance

private theorem rationalLeg_trans {p : R →+* B} {q : R →+* D}
    (r : coeff p ⟶ coeff q) (s : B ⊗[ℤ] ℚ →+* D ⊗[ℤ] ℚ)
    (hr : ∀ b : B, s (inc(B) b) = inc(D) (r b))
    {X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} (B ⊗[ℤ] ℚ)) ℕ}
    {V : I ⥤ CochainComplex (ModuleCat.{0} (D ⊗[ℤ] ℚ)) ℕ}
    (u : X ⋙ hn(E(p,B)) ⟶ W) (v : X ⋙ hn(E(q,D)) ⟶ V)
    (a : W ⟶ V ⋙ hn(ModuleCat.restrictScalars s)) (i : I)
    (h : ∀ n (x : (X.obj i).X n), (a.app i).f n ((u.app i).f n
        ((ModuleCat.extendRestrictScalarsAdj (inc(B).comp p)).unit.app _ x)) =
      (v.app i).f n ((ModuleCat.extendRestrictScalarsAdj (inc(D).comp q)).unit.app _ x)) :
    (extendLeg _ (rationalLeg p u)).app i ≫ extendMap ((rationalMap s a).app i) extN =
      (tensorComplex ((X.obj i).extend extN)).map r ≫ (extendLeg _ (rationalLeg q v)).app i := by
  apply extendLeg_trans (tensorMap r)
  ext n : 1
  exact tensorIso_transition r s hr ((u.app i).f n) ((v.app i).f n) ((a.app i).f n)
    (((rationalMap s a).app i).f n) (fun _ => rfl) (h n)

local notation "quot(" t "," n ")" => A ⧸ Ideal.span (Set.singleton t) ^ (n+1)
local notation "base(" t "," ι "," n ")" => RingHom.comp modulo(t,n) ι
local notation "ratQ(" t "," n ")" => quot(t,n) ⊗[ℤ] ℚ

private theorem leg_of_units (t : A) (ι : R →+* A)
    (X : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (W : ∀ n : ℕ, I ⥤ CochainComplex (ModuleCat.{0} ratQ(t,n)) ℕ)
    (s : ∀ n : ℕ, ratQ(t,n+1) →+* ratQ(t,n))
    (a : ∀ n, W (n+1) ⟶ W n ⋙ hn(ModuleCat.restrictScalars (s n)))
    (u : ∀ n, X ⋙ hn(E(base(t,ι,n),quot(t,n))) ⟶ W n)
    (hu : ∀ n i, QuasiIso ((u n).app i))
    (hs : ∀ n (b : quot(t,n+1)), s n (inc(quot(t,n+1)) b) =
      inc(quot(t,n)) (reduceCoeff t ι n b))
    (ht : ∀ n i k (x : (X.obj i).X k),
      ((a n).app i).f k (((u (n+1)).app i).f k
        ((ModuleCat.extendRestrictScalarsAdj (inc(quot(t,n+1)).comp base(t,ι,n+1))).unit.app _ x)) =
      ((u n).app i).f k
        ((ModuleCat.extendRestrictScalarsAdj (inc(quot(t,n)).comp base(t,ι,n))).unit.app _ x)) :
    Leg t ι (X ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R))
      (fun n => W n ⋙ hn(U(quot(t,n))) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ))
      (fun n => Functor.whiskerRight (rationalMap (s n) (a n))
        (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ))) := by
  refine ⟨fun n => extendLeg _ (rationalLeg base(t,ι,n) (u n)),
    fun n i => rationalLeg_quasi base(t,ι,n) (u n) i (hu n i), fun n => ?_⟩
  apply NatTrans.ext
  funext i
  exact rationalLeg_trans (p := base(t,ι,n+1)) (q := base(t,ι,n))
    (reduceCoeff t ι n) (s n) (hs n) (u (n+1)) (u n) (a n) i (ht n i)

local notation "res(" t "," m ")" => A ⧸ (Ideal.span (Set.singleton t) ^ m)
local notation "prec(" t "," m ")" =>
  RingHom.comp inc(res(t,m)) (Ideal.Quotient.mk (Ideal.span (Set.singleton t) ^ m))

private def reduction (t : A) (m : ℕ) :
    res(t,m+1) ⊗[ℤ] ℚ →+* res(t,m) ⊗[ℤ] ℚ :=
  (Algebra.TensorProduct.map
    ((Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))).toIntAlgHom)
    (AlgHom.id ℤ ℚ)).toRingHom

private theorem paired_aux (t : A) (ι : R →+* A)
    (X : I ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
    (Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (hg :
      let B := fun m : ℕ => res(t,m) ⊗[ℤ] ℚ
      let f := fun m : ℕ => prec(t,m)
      let g := fun m => (f m).comp ι
      let η := fun {P C : Type} [CommRing P] [CommRing C] (a : P →+* C) =>
        (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit
      (∀ m E, IsIso ((totalDerivedExtensionScalars.{0,0,0} (f m)).comparison.app
        ((X.obj E).extend extN))) ∧
      ∃ (W : ∀ m : ℕ, I ⥤ CochainComplex (ModuleCat.{0} (B m)) ℕ)
        (u : ∀ m, X ⋙ hn(ModuleCat.extendScalars (f m)) ⟶ W m)
        (v : ∀ m, Y ⋙ hn(ModuleCat.extendScalars (g m)) ⟶ W m),
        (∀ m E, QuasiIso ((u m).app E) ∧ QuasiIso ((v m).app E)) ∧
        ∀ m, ∃ a : W (m+1) ⟶ W m ⋙ hn(ModuleCat.restrictScalars (reduction t m)),
          ∀ E n,
            (∀ x : (X.obj E).X n,
              (a.app E).f n (((u (m+1)).app E).f n (((η (f (m+1))).app _) x)) =
                ((u m).app E).f n (((η (f m)).app _) x)) ∧
            (∀ x : (Y.obj E).X n,
              (a.app E).f n (((v (m+1)).app E).f n (((η (g (m+1))).app _) x)) =
                ((v m).app E).f n (((η (g m)).app _) x))) :
    Paired t ι (X ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} A))
      (Y ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R)) := by
  obtain ⟨hc, W, u, v, huv, ht⟩ := hg
  choose a ha using ht
  refine ⟨fun n i => hc (n+1) i, fun n =>
      W (n+1) ⋙ hn(U(quot(t,n))) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ),
    fun n => Functor.whiskerRight (rationalMap (reduction t (n+1)) (a (n+1)))
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℚ)), ?_, ?_⟩
  · exact leg_of_units t (RingHom.id A) X (fun n => W (n+1))
      (fun n => reduction t (n+1)) (fun n => a (n+1)) (fun n => u (n+1))
      (fun n i => (huv (n+1) i).1) (fun _ _ => rfl)
      (fun n i k => (ha (n+1) i k).1)
  · exact leg_of_units t ι Y (fun n => W (n+1))
      (fun n => reduction t (n+1)) (fun n => a (n+1)) (fun n => v (n+1))
      (fun n i => (huv (n+1) i).2) (fun _ _ => rfl)
      (fun n i k => (ha (n+1) i k).2)

end ScalarChange

section Affine

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The comparison on smooth algebras
gives a single pair of diagrams with compatible towers over the rationals. -/
theorem paired_of_rational
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
    (hg : RationalDiagrams G) :
    Paired t(R) (constIncl R)
      (G ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Ah(R)))
      (relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R)) := by
  exact paired_aux t(R) (constIncl R) G (relDeRham R) hg

end Affine

end Masullo.ADII.Scholze.Projectivity.GlobalRational
