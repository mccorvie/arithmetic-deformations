module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom_Imports

/-!
ADII v1, Theorem 7.2.1 (`thm:infty`, pp. 14–15) uses a resolution of the constant
diagram on Δ to compute the underlying totalization. Here the weight is a parameter.
For an unbounded input the Hom complex uses all families of components in each
total degree. Its cohomology is computed by maps into shifts in the homotopy
category, so invariance requires no convergence argument.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CochainComplex CochainComplex.HomComplex HomologicalComplex

variable {R : Type} [CommRing R]

section Hom

variable {C : Type*} [Category* C] [Abelian C] [Linear R C]
variable {K K' L L' : CochainComplex C ℤ}

variable (R)

/-- Postcompose a cochain by a map of complexes. -/
def homPostcomp (K : CochainComplex C ℤ) (f : L ⟶ L') :
    linearHomComplex R K L ⟶ linearHomComplex R K L' where
  f n := ModuleCat.ofHom {
    toFun z := z.comp (Cochain.ofHom f) (add_zero n)
    map_add' _ _ := Cochain.add_comp ..
    map_smul' _ _ := Cochain.smul_comp .. }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => δ_comp_ofHom z f j

/-- Precompose a cochain by a map of complexes. -/
def homPrecomp (u : K' ⟶ K) (L : CochainComplex C ℤ) :
    linearHomComplex R K L ⟶ linearHomComplex R K' L where
  f n := ModuleCat.ofHom {
    toFun z := (Cochain.ofHom u).comp z (zero_add n)
    map_add' _ _ := Cochain.comp_add ..
    map_smul' _ _ := Cochain.comp_smul .. }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => δ_ofHom_comp u z j

variable {R}

theorem homPostcomp_f_v (K : CochainComplex C ℤ) (f : L ⟶ L') (n : ℤ)
    (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q) :
    Cochain.v ((homPostcomp R K f).f n z) p q hpq = z.v p q hpq ≫ f.f q :=
  (Cochain.comp_zero_cochain_v z (Cochain.ofHom f) p q hpq).trans
    (congrArg (z.v p q hpq ≫ ·) (Cochain.ofHom_v f q))

theorem homPrecomp_f_v (u : K' ⟶ K) (L : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q) :
    Cochain.v ((homPrecomp R u L).f n z) p q hpq = u.f p ≫ z.v p q hpq :=
  (Cochain.zero_cochain_comp_v (Cochain.ofHom u) z p q hpq).trans
    (congrArg (· ≫ z.v p q hpq) (Cochain.ofHom_v u p))

section Functoriality

private theorem linearHom_ext {φ ψ : linearHomComplex R K L ⟶ linearHomComplex R K' L'}
    (h : ∀ (n : ℤ) (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q),
      Cochain.v (φ.f n z) p q hpq = Cochain.v (ψ.f n z) p q hpq) : φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun z => Cochain.ext _ _ (h n z))

theorem homPostcomp_id (K L : CochainComplex C ℤ) :
    homPostcomp R K (𝟙 L) = 𝟙 _ := by
  apply linearHom_ext
  intro n z p q hpq
  rw [homPostcomp_f_v, id_f, Category.comp_id]
  rfl

theorem homPostcomp_comp (K : CochainComplex C ℤ) {L'' : CochainComplex C ℤ}
    (f : L ⟶ L') (g : L' ⟶ L'') :
    homPostcomp R K (f ≫ g) = homPostcomp R K f ≫ homPostcomp R K g := by
  apply linearHom_ext
  intro n z p q hpq
  rw [homPostcomp_f_v, comp_f, comp_f, ModuleCat.comp_apply, homPostcomp_f_v,
    homPostcomp_f_v, Category.assoc]

theorem homPrecomp_id (K L : CochainComplex C ℤ) :
    homPrecomp R (𝟙 K) L = 𝟙 _ := by
  apply linearHom_ext
  intro n z p q hpq
  rw [homPrecomp_f_v, id_f, Category.id_comp]
  rfl

theorem homPrecomp_comp {K'' : CochainComplex C ℤ} (u : K'' ⟶ K') (v : K' ⟶ K)
    (L : CochainComplex C ℤ) :
    homPrecomp R (u ≫ v) L = homPrecomp R v L ≫ homPrecomp R u L := by
  apply linearHom_ext
  intro n z p q hpq
  rw [homPrecomp_f_v, comp_f, comp_f, ModuleCat.comp_apply, homPrecomp_f_v,
    homPrecomp_f_v, Category.assoc]

theorem homPrecomp_naturality (u : K' ⟶ K) (f : L ⟶ L') :
    homPostcomp R K f ≫ homPrecomp R u L' = homPrecomp R u L ≫ homPostcomp R K' f := by
  apply linearHom_ext
  intro n z p q hpq
  simp only [comp_f, ModuleCat.comp_apply, homPrecomp_f_v, homPostcomp_f_v, Category.assoc]

end Functoriality

section Invariance

local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
open CohomologyClass

/-- Left orthogonality to acyclic complexes says precisely that postcomposition
with a quasi-isomorphism is bijective on maps out of the weight up to homotopy. -/
private theorem postcomp_bijective (K : CochainComplex C ℤ) [K.IsKProjective]
    (f : L ⟶ L') (hf : QuasiIso f) :
    Function.Bijective (fun g : (Q).obj K ⟶ (Q).obj L => g ≫ (Q).map f) := by
  have h := IsKProjective.leftOrthogonal K
  rw [← ObjectProperty.isColocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact h ((Q).map f) ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf)

/-- Compare the induced map on module cohomology with a bijection of homotopy
classes. It suffices to check their agreement on cocycle representatives. -/
private theorem quasiIsoAt_of_bijective
    (φ : linearHomComplex R K L ⟶ linearHomComplex R K' L') (n : ℤ)
    (ψ : Cocycle K L n → Cocycle K' L' n)
    (hψ : ∀ z, (ψ z).val = φ.f n z.val)
    (f : ((Q).obj K ⟶ (Q).obj (L⟦n⟧)) → ((Q).obj K' ⟶ (Q).obj (L'⟦n⟧)))
    (hf : Function.Bijective f)
    (h : ∀ z, (Q).map (Cocycle.equivHomShift.symm (ψ z)) =
      f ((Q).map (Cocycle.equivHomShift.symm z))) :
    QuasiIsoAt φ n := by
  let γ := (shortComplexFunctor _ _ n).map φ
  let A := linearLeftHomologyData R K L n
  let B := linearLeftHomologyData R K' L' n
  let g : CohomologyClass K L n → CohomologyClass K' L' n :=
    ShortComplex.leftHomologyMap' γ A B
  have hg (z : Cocycle K L n) : g (mk z) = mk (ψ z) := by
    have hcy : ShortComplex.cyclesMap' γ A B z = ψ z := by
      apply Cocycle.ext
      rw [hψ]
      exact ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i γ A B) z
    exact (ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' γ A B) z).trans
      (congrArg mk hcy)
  have eq : toHom ∘ g = f ∘ toHom := by
    funext x
    obtain ⟨z, rfl⟩ := x.mk_surjective
    simp only [Function.comp_apply, hg, toHom_mk]
    exact h z
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff_isIso_leftHomologyMap' γ A B,
    ConcreteCategory.isIso_iff_bijective]
  apply ((toHom_bijective K' L' n).of_comp_iff' g).mp
  rw [eq]
  exact hf.comp (toHom_bijective K L n)

variable (R)

/-- The Hom complex out of a K-projective complex preserves quasi-isomorphisms. -/
theorem quasiIso_homPostcomp (K : CochainComplex C ℤ) [K.IsKProjective]
    (f : L ⟶ L') (hf : QuasiIso f) :
    QuasiIso (homPostcomp R K f) := by
  refine (quasiIso_iff _).2 fun n => quasiIsoAt_of_bijective _ n
    (fun z => z.postcomp f) (fun _ => rfl) _
    (postcomp_bijective K (f⟦n⟧') ((quasiIso_shift_iff f n).2 hf)) ?_
  intro z
  rw [Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]

/-- Homotopy equivalent source complexes give quasi-isomorphic Hom complexes. -/
theorem quasiIso_homPrecomp (e : HomotopyEquiv K' K) (L : CochainComplex C ℤ) :
    QuasiIso (homPrecomp R e.hom L) := by
  refine (quasiIso_iff _).2 fun n => quasiIsoAt_of_bijective _ n
    (fun z => z.precomp e.hom) (fun _ => rfl) _
    (HomotopyCategory.isoOfHomotopyEquiv e).symm.homFromEquiv.bijective ?_
  intro z
  rw [Cocycle.equivHomShift_symm_precomp, Functor.map_comp]
  rfl

end Invariance

end Hom

section Transpose

/-- View a cosimplicial cochain complex as a cochain complex of cosimplicial modules. -/
@[expose] def transpose (R : Type) [CommRing R] :
    (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤
      CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ where
  obj X := {
    X n := X ⋙ HomologicalComplex.eval _ _ n
    d i j := Functor.whiskerLeft X (dNatTrans _ _ i j)
    shape i j hij := NatTrans.ext (funext fun a => (X.obj a).shape i j hij)
    d_comp_d' i j k _ _ := NatTrans.ext (funext fun a => (X.obj a).d_comp_d i j k) }
  map f := {
    f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
    comm' i j _ := NatTrans.ext (funext fun a => (f.app a).comm i j) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

@[simp] theorem transpose_obj_X_obj (n : ℤ) (a : SimplexCategory) :
    (((transpose R).obj X).X n).obj a = (X.obj a).X n := rfl

@[simp] theorem transpose_obj_X_map (n : ℤ) {a b : SimplexCategory} (u : a ⟶ b) :
    (((transpose R).obj X).X n).map u = (X.map u).f n := rfl

@[simp] theorem transpose_obj_d_app (i j : ℤ) (a : SimplexCategory) :
    (((transpose R).obj X).d i j).app a = (X.obj a).d i j := rfl

variable {X} {Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

@[simp] theorem transpose_map_f_app (f : X ⟶ Y) (n : ℤ) (a : SimplexCategory) :
    (((transpose R).map f).f n).app a = (f.app a).f n := rfl

/-- Evaluation of the transposed map is the given map of complexes at that simplex. -/
theorem quasiIso_transpose_map_iff (f : X ⟶ Y) :
    QuasiIso ((transpose R).map f) ↔ ∀ a, QuasiIso (f.app a) :=
  HomologicalComplex.quasiIso_iff_evaluation _

end Transpose

section Total

variable (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)
variable {K' K'' : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
variable {Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

/-- Paper: Theorem 7.2.1, p. 14. The weighted total of an unbounded
cosimplicial complex. The intended weight resolves the constant diagram on Δ.
As for `linearHomComplex`, implicit reducibility lets the component formulas
rewrite nested maps on cochains. -/
@[expose, implicit_reducible] def total :
    (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤
      CochainComplex (ModuleCat.{0} R) ℤ where
  obj X := linearHomComplex R K ((transpose R).obj X)
  map f := homPostcomp R K ((transpose R).map f)
  map_id X := homPostcomp_id K ((transpose R).obj X)
  map_comp f g := homPostcomp_comp K ((transpose R).map f) ((transpose R).map g)

theorem total_obj :
    (total K).obj X = linearHomComplex R K ((transpose R).obj X) := rfl

theorem total_obj_X (n : ℤ) :
    ((total K).obj X).X n = ModuleCat.of R (Cochain K ((transpose R).obj X) n) := rfl

theorem total_obj_d_apply (n m : ℤ) (z : Cochain K ((transpose R).obj X) n) :
    ((total K).obj X).d n m z = δ n m z := rfl

/-- The component in bidegree `(p,q)` at the simplex `a`. -/
@[expose] def projection (n p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    ((total K).obj X).X n →ₗ[R] ((K.X p).obj a ⟶ (X.obj a).X q) where
  toFun z := (Cochain.v z p q hpq).app a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection_apply (n p q : ℤ) (hpq : p + n = q) (a : SimplexCategory)
    (z : ((total K).obj X).X n) :
    projection K X n p q hpq a z = (Cochain.v z p q hpq).app a := rfl

/-- At a simplex the differential on degree `n` cochains is the sum of
postcomposition by the input differential and precomposition by the weight
differential with sign `(-1)^(n+1)`. -/
theorem projection_d (n : ℤ) (z : ((total K).obj X).X n)
    (p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    projection K X (n + 1) p (q + 1) (by omega) a (((total K).obj X).d n (n + 1) z) =
      projection K X n p q hpq a z ≫ (X.obj a).d q (q + 1) +
      (n + 1).negOnePow • (K.d p (p + 1)).app a ≫
        projection K X n (p + 1) (q + 1) (by omega) a z :=
  NatTrans.congr_app (δ_v n (n + 1) rfl z p (q + 1) (by omega) q (p + 1) (by omega) rfl) a

variable {X}

theorem total_map_f_v (f : X ⟶ Y) (n : ℤ) (z : Cochain K ((transpose R).obj X) n)
    (p q : ℤ) (hpq : p + n = q) :
    Cochain.v (((total K).map f).f n z) p q hpq =
      z.v p q hpq ≫ ((transpose R).map f).f q :=
  homPostcomp_f_v K ((transpose R).map f) n z p q hpq

theorem total_map_f_v_app (f : X ⟶ Y) (n : ℤ) (z : Cochain K ((transpose R).obj X) n)
    (p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    (Cochain.v (((total K).map f).f n z) p q hpq).app a =
      (z.v p q hpq).app a ≫ (f.app a).f q :=
  NatTrans.congr_app (total_map_f_v K f n z p q hpq) a

theorem projection_total_map (f : X ⟶ Y) (n : ℤ) (z : ((total K).obj X).X n)
    (p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    projection K Y n p q hpq a (((total K).map f).f n z) =
      projection K X n p q hpq a z ≫ (f.app a).f q :=
  total_map_f_v_app K f n z p q hpq a

/-- A K-projective weight sends every objectwise quasi-isomorphism to a
quasi-isomorphism of weighted totals, with no boundedness condition on the diagrams. -/
theorem quasiIso_total_map [K.IsKProjective] (f : X ⟶ Y) (hf : ∀ a, QuasiIso (f.app a)) :
    QuasiIso ((total K).map f) :=
  quasiIso_homPostcomp R K ((transpose R).map f) ((quasiIso_transpose_map_iff f).2 hf)

/-- Apply weighted totalization with a bounded above complex of projective diagrams. -/
theorem quasiIso_total_map_of_projective (d : ℤ) [K.IsStrictlyLE d]
    [∀ n, Projective (K.X n)] (f : X ⟶ Y) (hf : ∀ a, QuasiIso (f.app a)) :
    QuasiIso ((total K).map f) := by
  have : K.IsKProjective := isKProjective_of_projective K d
  exact quasiIso_total_map K f hf

variable {K}

/-- A map of weights acts contravariantly and naturally in the input diagram. -/
@[expose] def precomp (u : K' ⟶ K) : total K ⟶ total K' where
  app X := homPrecomp R u ((transpose R).obj X)
  naturality _ _ f := homPrecomp_naturality u ((transpose R).map f)

@[simp] theorem precomp_id (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ) :
    precomp (𝟙 K) = 𝟙 (total K) :=
  NatTrans.ext (funext fun X => homPrecomp_id K ((transpose R).obj X))

theorem precomp_comp (u : K'' ⟶ K') (v : K' ⟶ K) :
    precomp (u ≫ v) = precomp v ≫ precomp u :=
  NatTrans.ext (funext fun X => homPrecomp_comp u v ((transpose R).obj X))

/-- Weighted totalization as a functor of both variables. -/
@[expose] def totalBifunctor (R : Type) [CommRing R] :
    (CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)ᵒᵖ ⥤
      (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤
        CochainComplex (ModuleCat.{0} R) ℤ where
  obj K := total K.unop
  map u := precomp u.unop
  map_id K := precomp_id K.unop
  map_comp u v := precomp_comp v.unop u.unop

variable (X)

theorem precomp_app_f_v (u : K' ⟶ K) (n : ℤ) (z : Cochain K ((transpose R).obj X) n)
    (p q : ℤ) (hpq : p + n = q) :
    Cochain.v (((precomp u).app X).f n z) p q hpq = u.f p ≫ z.v p q hpq :=
  homPrecomp_f_v u ((transpose R).obj X) n z p q hpq

theorem precomp_app_f_v_app (u : K' ⟶ K) (n : ℤ) (z : Cochain K ((transpose R).obj X) n)
    (p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    (Cochain.v (((precomp u).app X).f n z) p q hpq).app a =
      (u.f p).app a ≫ (z.v p q hpq).app a :=
  NatTrans.congr_app (precomp_app_f_v X u n z p q hpq) a

theorem projection_precomp (u : K' ⟶ K) (n : ℤ) (z : ((total K).obj X).X n)
    (p q : ℤ) (hpq : p + n = q) (a : SimplexCategory) :
    projection K' X n p q hpq a (((precomp u).app X).f n z) =
      (u.f p).app a ≫ projection K X n p q hpq a z :=
  precomp_app_f_v_app X u n z p q hpq a

/-- Homotopy equivalence of weights gives a quasi-isomorphism for every diagram. -/
theorem quasiIso_precomp_app (e : HomotopyEquiv K' K) :
    QuasiIso ((precomp e.hom).app X) :=
  quasiIso_homPrecomp R e ((transpose R).obj X)

end Total

end Masullo.ADII.Higher.Weighted
