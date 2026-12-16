module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComparisons
import Masullo.PartII.Chapter3.Comparisons.Classical.FormsBaseChange
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Derived comparisons for a relative model

ADII v1, Theorem 9.3.1, pp. 26–27, (9.3.1).
Complete, Theorem I.3.5.5.1, pp. 107–108, (I.3.5.5.2).

We derive both legs of the rational zigzag into the same intermediate
complex at each precision. Its transition is obtained by adjunction.
The comparison for reduction need not be inverted on that complex.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory HomologicalComplex DerivedCategory CochainComplex.DerivedExtensionScalars
open Masullo.ADII.Higher
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "ι" => ComplexShape.embeddingUpNat
local notation "extN(" A ")" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat A)
local notation "F(" f ")" => ModuleCat.extendScalars f
local notation "Fℕ(" f ")" => Functor.mapHomologicalComplex (F(f)) (ComplexShape.up ℕ)
local notation "Fℤ(" f ")" => Functor.mapHomologicalComplex (F(f)) (ComplexShape.up ℤ)
local notation "Uℕ(" f ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f)
  (ComplexShape.up ℕ)
local notation "adj(" f ")" => ModuleCat.extendRestrictScalarsAdj f
local notation "D(" f ")" => totalDerivedExtensionScalars f
local notation "compD(" f "," g ")" => totalDerivedExtensionScalarsComp f g

namespace ModelAssembly

section Cochains

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)

private theorem module_square {M : ModuleCat.{0} A} {W : ModuleCat.{0} B} {V : ModuleCat.{0} C}
    (u : (F(f)).obj M ⟶ W) (v : (F(g.comp f)).obj M ⟶ V)
    (t : W ⟶ (ModuleCat.restrictScalars g).obj V)
    (h : ∀ x : M, t (u ((adj(f)).unit.app M x)) = v ((adj(g.comp f)).unit.app M x)) :
    (F(g)).map u ≫ ((adj(g)).homEquiv W V).symm t =
      (ModuleCat.extendScalarsComp f g).inv.app M ≫ v := by
  rw [← cancel_epi ((ModuleCat.extendScalarsComp f g).hom.app M), Iso.hom_inv_id_app_assoc]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have gen : (ModuleCat.extendScalarsComp f g).hom.app M ((adj(g.comp f)).unit.app M x) =
      (adj(g)).unit.app _ ((adj(f)).unit.app M x) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x
  change ((adj(g)).homEquiv W V).symm t ((F(g)).map u
    ((ModuleCat.extendScalarsComp f g).hom.app M ((adj(g.comp f)).unit.app M x))) = _
  rw [gen]
  exact (ConcreteCategory.congr_hom (((adj(g)).homEquiv W V).apply_symm_apply t)
    (u ((adj(f)).unit.app M x))).trans (h x)

variable {K : CochainComplex (ModuleCat.{0} A) ℕ}
    {W : CochainComplex (ModuleCat.{0} B) ℕ} {V : CochainComplex (ModuleCat.{0} C) ℕ}

/-- Transpose a restriction-of-scalars transition in each degree. -/
private def transpose (t : W ⟶ (Uℕ(g)).obj V) : (Fℕ(g)).obj W ⟶ V where
  f n := ((adj(g)).homEquiv _ _).symm (t.f n)
  comm' i j _ := by
    simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d]
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ (t.comm i j)

/-- Extend a map out of a scalar extension to the integer indexing. -/
private def intMap (u : (Fℕ(f)).obj K ⟶ W) : (Fℤ(f)).obj (K.extend ι) ⟶ W.extend ι :=
  (mapHomologicalComplexExtendIso (F(f)) K ι).inv ≫ extendMap u ι

private def component (u : (Fℕ(f)).obj K ⟶ W) (i : Option ℕ) :
    (F(f)).obj (extend.X K i) ⟶ extend.X W i :=
  (extendMapXIso (F(f)) K i).inv ≫ extend.mapX u i

private theorem component_some (u : (Fℕ(f)).obj K ⟶ W) (n : ℕ) :
    component f u (some n) = u.f n := by
  exact Category.id_comp (u.f n)

/-- The equations on the two units give the scalar tower square on complexes,
including all the zero terms inserted in negative degrees. -/
private theorem intMap_square (u : (Fℕ(f)).obj K ⟶ W) (v : (Fℕ(g.comp f)).obj K ⟶ V)
    (t : W ⟶ (Uℕ(g)).obj V)
    (h : ∀ n (x : K.X n), t.f n (u.f n ((adj(f)).unit.app _ x)) =
      v.f n ((adj(g.comp f)).unit.app _ x)) :
    (Fℤ(g)).map (intMap f u) ≫ intMap g (transpose g t) =
      (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (.up ℤ)).inv.app
        (K.extend ι) ≫ intMap (g.comp f) v := by
  have aux (i : Option ℕ) :
      (F(g)).map (component f u i) ≫ component g (transpose g t) i =
        (ModuleCat.extendScalarsComp f g).inv.app (extend.X K i) ≫ component (g.comp f) v i := by
    cases i with
    | none =>
      exact ((F(g)).map_isZero ((F(f)).map_isZero (extend.isZero_X K rfl))).eq_of_src _ _
    | some n =>
      rw [component_some, component_some, component_some]
      exact module_square f g (u.f n) (v.f n) (t.f n) (h n)
  apply HomologicalComplex.hom_ext
  intro i
  exact aux ((ι).r i)

end Cochains

section Derived

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    {K : CochainComplex (ModuleCat.{0} A) ℕ}
    {W : CochainComplex (ModuleCat.{0} B) ℕ} {V : CochainComplex (ModuleCat.{0} C) ℕ}

/-- The derived map attached to a cochain map out of a termwise extension. -/
private def liftMap (u : (Fℕ(f)).obj K ⟶ W) :
    (D(f)).functor.obj (Q.obj (K.extend ι)) ⟶ Q.obj (W.extend ι) :=
  (D(f)).comparison.app (K.extend ι) ≫ Q.map (intMap f u)

private theorem liftMap_isIso (u : (Fℕ(f)).obj K ⟶ W)
    (hc : IsIso ((D(f)).comparison.app (K.extend ι))) (hu : QuasiIso u) :
    IsIso (liftMap f u) := by
  have := (quasiIso_extendMap_iff u ι).mpr hu
  have hi : QuasiIso (intMap f u) := by
    unfold intMap
    infer_instance
  exact IsIso.comp_isIso' hc ((isIso_Q_map_iff_quasiIso _ _).mpr hi)

/-- Naturality of the comparison for the second extension and the defining
composition identity for the derived comparison lift a single leg of the square. -/
private theorem liftMap_comp (u : (Fℕ(f)).obj K ⟶ W) (v : (Fℕ(g.comp f)).obj K ⟶ V)
    (t : W ⟶ (Uℕ(g)).obj V)
    (h : ∀ n (x : K.X n), t.f n (u.f n ((adj(f)).unit.app _ x)) =
      v.f n ((adj(g.comp f)).unit.app _ x)) :
    (D(g)).functor.map (liftMap f u) ≫ liftMap g (transpose g t) =
      (compD(f,g)).hom.app (Q.obj (K.extend ι)) ≫ liftMap (g.comp f) v := by
  have hq : (extensionOfScalarsComplexGeneral.{0,0,0} g).map (intMap f u) ≫
        Q.map (intMap g (transpose g t)) =
      (extensionOfScalarsComplexComp.{0,0} f g).inv.app (K.extend ι) ≫
        Q.map (intMap (g.comp f) v) := by
    change Q.map ((Fℤ(g)).map (intMap f u)) ≫ _ =
      Q.map ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) (.up ℤ)).inv.app
        (K.extend ι)) ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp, intMap_square f g u v t h]
  have hn := (totalDerivedExtensionScalars.{0,0,0} g).comparison.naturality (intMap f u)
  change (D(g)).functor.map (Q.map (intMap f u)) ≫ _ =
    _ ≫ (extensionOfScalarsComplexGeneral.{0,0,0} g).map (intMap f u) at hn
  unfold liftMap
  erw [Functor.map_comp, Category.assoc, ← Category.assoc _ _ (Q.map (intMap g _)), hn,
    Category.assoc, hq, ← Category.assoc _ _ (Q.map (intMap (g.comp f) v)),
    reassoc_of% totalDerivedExtensionScalarsComp_comparison f g (K.extend ι)]
  exact Category.assoc _ _ _

end Derived

section Diagrams

variable {I : Type*} [Category* I] {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {X : I ⥤ CochainComplex (ModuleCat.{0} A) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} B) ℕ}

private def intLeg (u : X ⋙ Fℕ(f) ⟶ W) :
    (X ⋙ extN(A)) ⋙ Fℤ(f) ⟶ W ⋙ extN(B) where
  app i := intMap f (u.app i)
  naturality {i j} a := by
    change (Fℤ(f)).map (extendMap (X.map a) ι) ≫ _ = _ ≫ extendMap (W.map a) ι
    unfold intMap
    rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
      Category.assoc]
    let E := extN(B)
    exact congrArg (_ ≫ ·) ((E.map_comp _ _).symm.trans
      ((congrArg E.map (u.naturality a)).trans (E.map_comp _ _)))

/-- Derive a natural leg and invert it using only the objectwise hypotheses. -/
private def legIso (u : X ⋙ Fℕ(f) ⟶ W)
    (hc : ∀ i, IsIso ((D(f)).comparison.app ((X.obj i).extend ι))) (hu : ∀ i, QuasiIso (u.app i)) :
    X ⋙ extN(A) ⋙ Q ⋙ (D(f)).functor ≅ W ⋙ extN(B) ⋙ Q := by
  let a : X ⋙ extN(A) ⋙ Q ⋙ (D(f)).functor ⟶ W ⋙ extN(B) ⋙ Q :=
    Functor.whiskerLeft (X ⋙ extN(A)) (D(f)).comparison ≫ Functor.whiskerRight (intLeg f u) Q
  have ha (i : I) : IsIso (a.app i) := liftMap_isIso f (u.app i) (hc i) (hu i)
  have := NatIso.isIso_of_isIso_app a
  exact asIso a

private def quasiIsoNat {P T : I ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    (κ : P ⟶ T) (hκ : ∀ i, QuasiIso (κ.app i)) : P ⋙ Q ≅ T ⋙ Q := by
  let a := Functor.whiskerRight κ Q
  have ha (i : I) : IsIso (a.app i) := (isIso_Q_map_iff_quasiIso _ _).mpr (hκ i)
  have := NatIso.isIso_of_isIso_app a
  exact asIso a

private def quasiIsoNatExtend {Y : I ⥤ CochainComplex (ModuleCat.{0} A) ℕ}
    (v : X ⟶ Y) (hv : ∀ i, QuasiIso (v.app i)) :
    X ⋙ extN(A) ⋙ Q ≅ Y ⋙ extN(A) ⋙ Q :=
  quasiIsoNat (Functor.whiskerRight v (extN(A))) fun i =>
    (quasiIso_extendMap_iff (v.app i) ι).mpr (hv i)

end Diagrams

section Squares

/-- Both legs use the same transition on their common target. Cancelling the
lower right leg therefore gives the desired square for the zigzag. -/
private theorem zigzag_square {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {X Y W : C} {X' Y' W' : D}
    (a : X ≅ W) (b : Y ≅ W) (a' : X' ≅ W') (b' : Y' ≅ W')
    (p : T.obj X ⟶ X') (q : T.obj Y ⟶ Y') (s : T.obj W ⟶ W')
    (ha : T.map a.hom ≫ s = p ≫ a'.hom) (hb : T.map b.hom ≫ s = q ≫ b'.hom) :
    T.map (a.hom ≫ b.inv) ≫ q = p ≫ a'.hom ≫ b'.inv := by
  rw [← cancel_mono b'.hom, Category.assoc, ← hb, ← Category.assoc, ← T.map_comp,
    Category.assoc, b.inv_hom_id, Category.comp_id, ha, Category.assoc,
    Category.assoc, b'.inv_hom_id, Category.comp_id]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)

/-- Precompose the upper and lower legs with the same derived map via
naturality of the scalar tower isomorphism. -/
private theorem precompose_square {P K : DerivedCategory (ModuleCat.{0} A)}
    {W : DerivedCategory (ModuleCat.{0} B)} {V : DerivedCategory (ModuleCat.{0} C)}
    (k : P ⟶ K) (u : (D(f)).functor.obj K ⟶ W) (v : (D(g.comp f)).functor.obj K ⟶ V)
    (s : (D(g)).functor.obj W ⟶ V)
    (h : (D(g)).functor.map u ≫ s = (compD(f,g)).hom.app K ≫ v) :
    (D(g)).functor.map ((D(f)).functor.map k ≫ u) ≫ s =
      (compD(f,g)).hom.app P ≫ (D(g.comp f)).functor.map k ≫ v := by
  have hn := (compD(f,g)).hom.naturality k
  rw [Functor.comp_map] at hn
  rw [Functor.map_comp, Category.assoc, h, ← Category.assoc, hn, Category.assoc]

end Squares

section Pair

variable {I : Type*} [Category* I] {A R B C : Type} [CommRing A] [CommRing R]
    [CommRing B] [CommRing C]
    {P : I ⥤ DerivedCategory (ModuleCat.{0} A)}
    {X : I ⥤ CochainComplex (ModuleCat.{0} A) ℕ}
    {Y : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    {W : I ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {V : I ⥤ CochainComplex (ModuleCat.{0} C) ℕ}
    (k : P ≅ X ⋙ extN(A) ⋙ Q) (f : A →+* B) (b : R →+* B)
    (u : X ⋙ Fℕ(f) ⟶ W) (v : Y ⋙ Fℕ(b) ⟶ W)

private def pairIso
    (hx : ∀ i, IsIso ((D(f)).comparison.app ((X.obj i).extend ι)))
    (hy : ∀ i, IsIso ((D(b)).comparison.app ((Y.obj i).extend ι)))
    (h : ∀ i, QuasiIso (u.app i) ∧ QuasiIso (v.app i)) :
    P ⋙ (D(f)).functor ≅ Y ⋙ extN(R) ⋙ Q ⋙ (D(b)).functor :=
  (Functor.isoWhiskerRight k (D(f)).functor ≪≫ legIso f u hx (fun i => (h i).1)) ≪≫
    (legIso b v hy (fun i => (h i).2)).symm

private theorem pairIso_comp
    (hx : ∀ i, IsIso ((D(f)).comparison.app ((X.obj i).extend ι)))
    (hy : ∀ i, IsIso ((D(b)).comparison.app ((Y.obj i).extend ι)))
    (h : ∀ i, QuasiIso (u.app i) ∧ QuasiIso (v.app i))
    (g : B →+* C) (f' : A →+* C) (b' : R →+* C)
    (hf : g.comp f = f') (hb : g.comp b = b')
    (u' : X ⋙ Fℕ(f') ⟶ V) (v' : Y ⋙ Fℕ(b') ⟶ V)
    (hx' : ∀ i, IsIso ((D(f')).comparison.app ((X.obj i).extend ι)))
    (hy' : ∀ i, IsIso ((D(b')).comparison.app ((Y.obj i).extend ι)))
    (h' : ∀ i, QuasiIso (u'.app i) ∧ QuasiIso (v'.app i))
    (i : I) (t : W.obj i ⟶ (Uℕ(g)).obj (V.obj i))
    (ht : ∀ n,
      (∀ x : (X.obj i).X n, t.f n ((u.app i).f n ((adj(f)).unit.app _ x)) =
        (u'.app i).f n ((adj(f')).unit.app _ x)) ∧
      (∀ x : (Y.obj i).X n, t.f n ((v.app i).f n ((adj(b)).unit.app _ x)) =
        (v'.app i).f n ((adj(b')).unit.app _ x))) :
    (D(g)).functor.map ((pairIso k f b u v hx hy h).hom.app i) ≫
        (compD(b,g)).hom.app (Q.obj ((Y.obj i).extend ι)) ≫
          eqToHom (congrArg (fun a => (D(a)).functor.obj (Q.obj ((Y.obj i).extend ι))) hb) =
      (compD(f,g)).hom.app (P.obj i) ≫
        eqToHom (congrArg (fun a => (D(a)).functor.obj (P.obj i)) hf) ≫
          (pairIso k f' b' u' v' hx' hy' h').hom.app i := by
  subst f' b'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  let a := Functor.isoWhiskerRight k (D(f)).functor ≪≫ legIso f u hx (fun j => (h j).1)
  let a' := Functor.isoWhiskerRight k (D(g.comp f)).functor ≪≫
    legIso (g.comp f) u' hx' (fun j => (h' j).1)
  let c := legIso b v hy (fun j => (h j).2)
  let c' := legIso (g.comp b) v' hy' (fun j => (h' j).2)
  refine zigzag_square (D(g)).functor (a.app i) (c.app i) (a'.app i) (c'.app i)
    ((compD(f,g)).hom.app (P.obj i)) ((compD(b,g)).hom.app (Q.obj ((Y.obj i).extend ι)))
    (liftMap g (transpose g t)) ?_ ?_
  · exact precompose_square f g (k.hom.app i) (liftMap f (u.app i)) (liftMap (g.comp f) (u'.app i))
      _ (liftMap_comp f g (u.app i) (u'.app i) t fun n => (ht n).1)
  · exact liftMap_comp b g (v.app i) (v'.app i) t fun n => (ht n).2

end Pair

/-- Smoothness gives bounded flat forms, so the comparison works for
every coefficient map, including the one to precision zero. -/
private theorem forms_comparison {R B : Type} [CommRing R] [CommRing B] (b : R →+* B)
    (E : (smoothAlgebras R).FullSubcategory) :
    IsIso ((D(b)).comparison.app (((relDeRham R).obj E).extend ι)) := by
  have : Algebra.Smooth R E.obj := E.property
  exact (D(b)).comparison_isIso_of_kFlat _ (Masullo.ADIV.PrimeComparison.deRhamComplex_kFlat R E.obj)

end ModelAssembly

open ModelAssembly
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
    (Knat : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)

/-- Paper: ADII Theorem 9.3.1, pp. 26–27, (9.3.1), and Complete,
Theorem I.3.5.5.1, pp. 107–108, (I.3.5.5.2). The affine diagram comparisons
and the framed calculation for the nonnegative complex imply all the
derived affine assertions for the chain algebra functor. -/
theorem isRelativeComplex_of_diagrams
    (hrat : RationalDiagrams Knat)
    (haug : ∀ E, IsIso ((D(constAug R)).comparison.app ((Knat.obj E).extend ι)))
    (hfibre : ∃ (W : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
        (u : Knat ⋙ Fℕ(constAug R) ⟶ W) (v : relDeRham R ⟶ W),
        ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E))
    (hκ : ∃ κ : K ⋙ ChainAlgebra.evaluation _ ⟶ Knat ⋙ extN(Ah(R)), ∀ E, QuasiIso (κ.app E))
    (hframe : ∀ (E : (smoothAlgebras R).FullSubcategory) {e : ℕ} (L : RelFrame d e R E.obj),
      L.base = F → Nonempty (Q.obj ((Knat.obj E).extend ι) ≅ Q.obj (L.relComplex.extend ι))) :
    IsRelativeComplex F K := by
  obtain ⟨κ, hk⟩ := hκ
  let k : (K ⋙ ChainAlgebra.evaluation _) ⋙ Q ≅ Knat ⋙ extN(Ah(R)) ⋙ Q := quasiIsoNat κ hk
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, u, v, h⟩ := hfibre
    exact ⟨Functor.isoWhiskerRight k (D(constAug R)).functor ≪≫
      legIso (constAug R) u haug (fun E => (h E).1) ≪≫
      (quasiIsoNatExtend v (fun E => (h E).2)).symm⟩
  · intro E e L hL
    obtain ⟨a⟩ := hframe E L hL
    exact ⟨k.app E ≪≫ a⟩
  · obtain ⟨hc, W, u, v, h, ht⟩ := hrat
    let b := fun m => (ratPrecMap R m).comp (constIncl R)
    refine ⟨fun m => pairIso k (ratPrecMap R m) (b m) (u m) (v m) (hc m)
      (forms_comparison (b m)) (h m), fun m E => ?_⟩
    obtain ⟨t, ht⟩ := ht m
    exact pairIso_comp k (ratPrecMap R (m+1)) (b (m+1)) (u (m+1)) (v (m+1)) (hc (m+1))
      (forms_comparison (b (m+1))) (h (m+1)) (ratPrecRed R m) (ratPrecMap R m) (b m)
      (ratPrecRed_comp_ratPrecMap R m) (ratPrecRed_comp_const R m) (u m) (v m) (hc m)
      (forms_comparison (b m)) (h m) E (t.app E) (ht E)

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Theorem 9.3.1, pp. 26–27, and Complete, Theorem
I.3.5.5.1, pp. 107–108. Assemble the relative model and its global
projectivity assertion from the five cochain conditions of the model
and the framed calculation on the nonnegative complex. -/
theorem isRelativeComplexModel_and_properProjective_of_diagrams
    (hrat : RationalDiagrams Knat)
    (hcomplete : ∀ E, IsDerivedComplete (hIdeal(Ah(R))) (Q.obj ((Knat.obj E).extend ι)))
    (haug : ∀ E, IsIso ((D(constAug R)).comparison.app ((Knat.obj E).extend ι)))
    (hfibre : ∃ (W : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
        (u : Knat ⋙ Fℕ(constAug R) ⟶ W) (v : relDeRham R ⟶ W),
        ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E))
    (hκ : ∃ κ : K ⋙ ChainAlgebra.evaluation _ ⟶ Knat ⋙ extN(Ah(R)), ∀ E, QuasiIso (κ.app E))
    (hframe : ∀ (E : (smoothAlgebras R).FullSubcategory) {e : ℕ} (L : RelFrame d e R E.obj),
      L.base = F → Nonempty (Q.obj ((Knat.obj E).extend ι) ≅ Q.obj (L.relComplex.extend ι))) :
    IsRelativeComplexModel F K Knat ∧ ProperProjective Knat := by
  have hm : IsRelativeComplexModel F K Knat :=
    ⟨isRelativeComplex_of_diagrams F K Knat hrat haug hfibre hκ hframe,
      hrat, hcomplete, haug, hfibre, hκ⟩
  exact ⟨hm, properProjective_of_model hm⟩


namespace ModelAssembly

section Integral

variable {A R B C : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    {P : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℤ}
    {X : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ}
    (κ : P ⟶ X ⋙ extN(A)) (hκ : ∀ E, QuasiIso (κ.app E))
    (i : R →+* A) (f : A →+* B)
    (u : X ⋙ Fℕ(f) ⟶ relDeRham R ⋙ Fℕ(f.comp i))
    (hx : ∀ E, IsIso ((D(f)).comparison.app ((X.obj E).extend ι)))
    (hu : ∀ E, QuasiIso (u.app E))

/-- Derive a strict comparison with relative forms. The coefficient
ring may be an integral precision ring. Smoothness ensures the forms
side computes derived base change for every coefficient map. -/
def derivedForms :
    P ⋙ Q ⋙ (D(f)).functor ≅ relDeRham R ⋙ extN(R) ⋙ Q ⋙ (D(f.comp i)).functor :=
  pairIso (quasiIsoNat κ hκ) f (f.comp i) u (𝟙 _) hx (forms_comparison _)
    (fun E => ⟨hu E, by change QuasiIso (𝟙 _); infer_instance⟩)

/-- Characterize the transition of the derived comparison by the
strict square on generators. The further coefficient change need not
be flat, nor computed termwise on the intermediate complex. -/
theorem derivedForms_comp (g : B →+* C) (f' : A →+* C) (hf : g.comp f = f')
    (u' : X ⋙ Fℕ(f') ⟶ relDeRham R ⋙ Fℕ(f'.comp i))
    (hx' : ∀ E, IsIso ((D(f')).comparison.app ((X.obj E).extend ι)))
    (hu' : ∀ E, QuasiIso (u'.app E)) (E : (smoothAlgebras R).FullSubcategory)
    (t : (relDeRham R ⋙ Fℕ(f.comp i)).obj E ⟶ (Uℕ(g)).obj ((relDeRham R ⋙ Fℕ(f'.comp i)).obj E))
    (ht : ∀ n,
      (∀ x : (X.obj E).X n, t.f n ((u.app E).f n ((adj(f)).unit.app _ x)) =
        (u'.app E).f n ((adj(f')).unit.app _ x)) ∧
      (∀ x : ((relDeRham R).obj E).X n, t.f n ((adj(f.comp i)).unit.app _ x) =
        (adj(f'.comp i)).unit.app _ x)) :
    (D(g)).functor.map ((derivedForms κ hκ i f u hx hu).hom.app E) ≫
        (compD(f.comp i,g)).hom.app (Q.obj (((relDeRham R).obj E).extend ι)) ≫
          eqToHom (congrArg (fun a => (D(a)).functor.obj (Q.obj (((relDeRham R).obj E).extend ι)))
            (show g.comp (f.comp i) = f'.comp i from congrArg (fun a => RingHom.comp a i) hf)) =
      (compD(f,g)).hom.app (Q.obj (P.obj E)) ≫
        eqToHom (congrArg (fun a => (D(a)).functor.obj (Q.obj (P.obj E))) hf) ≫
          (derivedForms κ hκ i f' u' hx' hu').hom.app E := by
  exact pairIso_comp (quasiIsoNat κ hκ) f (f.comp i) u (𝟙 _) hx (forms_comparison _)
    (fun U => ⟨hu U, by change QuasiIso (𝟙 _); infer_instance⟩)
    g f' (f'.comp i) hf (congrArg (fun a => RingHom.comp a i) hf)
    u' (𝟙 _) hx' (forms_comparison _)
    (fun U => ⟨hu' U, by change QuasiIso (𝟙 _); infer_instance⟩) E t ht

end Integral

end ModelAssembly

end Masullo.ADII.Scholze
