module

public import Masullo.ArithmeticDeformations.IV.Sec5_Comparison
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-! ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).

Elementary cosimplicial polynomial diagram and split evaluation bridge to
`HasCofaceFactorization` in `Sec5_Comparison`.

For a cosimplicial commutative `B`-algebra `D` and an index type `W`, the
cosimplicial `B`-algebra `vertexPolynomialDiagram W D` has degree-`a` term
`MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)`, with maps induced by
mapping coefficients along `D` and reindexing the vertex coordinate along
`SimplexCategory`. Constant polynomials give a natural section `s` and
evaluation at `0` gives a natural retraction `q` with `s ≫ q = 𝟙 D`.

Any compatible family of ring homomorphisms `F.obj a →+* P a` induces a natural
morphism `j' : F ⟶ vertexPolynomialDiagram W D` with `j' ≫ q = α`. Together
with coface bases for `j'` and `s` after forgetting to `ModuleCat B`, this
yields `HasCofaceFactorization` for `α` whiskered to `ModuleCat B`. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory Simplicial

universe u

section Diagram

variable {B : Type u} [CommRing B] (W : Type u) (D : CosimplicialObject (CommAlgCat.{u} B))

local notation "forgetAlg" => forget₂ (CommAlgCat B) (AlgCat B) ⋙
  forget₂ (AlgCat B) (ModuleCat B)

/-- Cosimplicial commutative `B`-algebra whose degree-`a` term is the polynomial ring
`MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)`, with structure maps acting by
mapping coefficients along `D` and reindexing the vertex coordinate `Fin (a.len + 1)`. -/
@[expose] def vertexPolynomialDiagram : CosimplicialObject (CommAlgCat.{u} B) where
  obj a := CommAlgCat.of B (MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
  map {a b} θ := CommAlgCat.ofHom
    (((MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)).restrictScalars B).comp
      (MvPolynomial.mapAlgHom (D.map θ).hom))
  map_id a := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    change MvPolynomial.rename (Prod.map (Prod.map (SimplexCategory.Hom.toOrderHom (𝟙 a)) id) id)
      (MvPolynomial.map (D.map (𝟙 a)).hom.toRingHom p) = p
    rw [D.map_id, CommAlgCat.hom_id]
    have hmap : MvPolynomial.map (AlgHom.id B (D.obj a)).toRingHom p = p := MvPolynomial.map_id p
    rw [hmap]
    have hρ :
        Prod.map (Prod.map (SimplexCategory.Hom.toOrderHom (𝟙 a)) (id : W → W)) (id : ℕ → ℕ) =
          id := by
      ext ⟨⟨i, w⟩, k⟩ <;> rfl
    rw [hρ, MvPolynomial.rename_id]
    rfl
  map_comp {a b c} θ η := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    change MvPolynomial.rename (Prod.map (Prod.map (θ ≫ η).toOrderHom id) id)
        (MvPolynomial.map (D.map (θ ≫ η)).hom.toRingHom p) =
      MvPolynomial.rename (Prod.map (Prod.map η.toOrderHom id) id)
        (MvPolynomial.map (D.map η).hom.toRingHom
          (MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
            (MvPolynomial.map (D.map θ).hom.toRingHom p)))
    rw [MvPolynomial.map_rename, MvPolynomial.rename_rename, MvPolynomial.map_map,
      D.map_comp, CommAlgCat.hom_comp]
    rfl

/-- Degree-`a` object of `vertexPolynomialDiagram W D`. -/
theorem vertexPolynomialDiagram_obj (a : SimplexCategory) :
    (vertexPolynomialDiagram W D).obj a =
      CommAlgCat.of B (MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :=
  rfl

/-- Action of a cosimplicial map of `vertexPolynomialDiagram W D` on an arbitrary polynomial. -/
theorem vertexPolynomialDiagram_map_apply {a b : SimplexCategory} (θ : a ⟶ b)
    (p : MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :
    ((vertexPolynomialDiagram W D).map θ).hom p =
      MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
        (MvPolynomial.map (D.map θ).hom.toRingHom p) :=
  rfl

/-- Action of a coface map of `vertexPolynomialDiagram W D` on an arbitrary polynomial. -/
theorem vertexPolynomialDiagram_δ_apply {n : ℕ} (i : Fin (n + 2))
    (p : MvPolynomial ((Fin (n + 1) × W) × ℕ) (D.obj ⦋n⦌)) :
    ((vertexPolynomialDiagram W D).δ i).hom p =
      MvPolynomial.rename (Prod.map (Prod.map (SimplexCategory.δ i).toOrderHom id) id)
        (MvPolynomial.map (D.δ i).hom.toRingHom p) :=
  rfl

/-- Action of a cosimplicial map of `vertexPolynomialDiagram W D` on a constant polynomial. -/
theorem vertexPolynomialDiagram_map_C {a b : SimplexCategory} (θ : a ⟶ b) (x : D.obj a) :
    ((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.C x) =
      MvPolynomial.C ((D.map θ).hom x) := by
  rw [vertexPolynomialDiagram_map_apply, MvPolynomial.map_C, MvPolynomial.rename_C]
  rfl

/-- Action of a cosimplicial map of `vertexPolynomialDiagram W D` on a polynomial variable. -/
theorem vertexPolynomialDiagram_map_X {a b : SimplexCategory} (θ : a ⟶ b)
    (i : Fin (a.len + 1)) (w : W) (k : ℕ) :
    ((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.X ((i, w), k)) =
      MvPolynomial.X ((θ.toOrderHom i, w), k) := by
  rw [vertexPolynomialDiagram_map_apply, MvPolynomial.map_X, MvPolynomial.rename_X]
  rfl

/-- Action of a cosimplicial map of `vertexPolynomialDiagram W D` on a bundled variable index. -/
theorem vertexPolynomialDiagram_map_X_var {a b : SimplexCategory} (θ : a ⟶ b)
    (v : (Fin (a.len + 1) × W) × ℕ) :
    ((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.X v) =
      MvPolynomial.X (Prod.map (Prod.map θ.toOrderHom id) id v) := by
  rw [vertexPolynomialDiagram_map_apply, MvPolynomial.map_X, MvPolynomial.rename_X]

/-- Natural inclusion of `D` into `vertexPolynomialDiagram W D` as constant polynomials `C`. -/
@[expose] def vertexPolynomialSection : D ⟶ vertexPolynomialDiagram W D where
  app a := CommAlgCat.ofHom { MvPolynomial.C with commutes' := fun _ => rfl }
  naturality {a b} θ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change MvPolynomial.C ((D.map θ).hom x) =
      ((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.C x)
    exact (vertexPolynomialDiagram_map_C W D θ x).symm

/-- Elementwise formula for `vertexPolynomialSection W D`. -/
theorem vertexPolynomialSection_app_apply (a : SimplexCategory) (x : D.obj a) :
    ((vertexPolynomialSection W D).app a).hom x = MvPolynomial.C x :=
  rfl

/-- Natural retraction from `vertexPolynomialDiagram W D` to `D` given by evaluation at `0`. -/
@[expose] def vertexPolynomialRetraction : vertexPolynomialDiagram W D ⟶ D where
  app a := CommAlgCat.ofHom
    { MvPolynomial.eval (0 : (Fin (a.len + 1) × W) × ℕ → D.obj a) with
      commutes' := fun r => MvPolynomial.eval_C (algebraMap B (D.obj a) r) }
  naturality {a b} θ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro x
      change MvPolynomial.eval 0 (((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.C x)) =
        (D.map θ).hom (MvPolynomial.eval 0 (MvPolynomial.C x))
      rw [vertexPolynomialDiagram_map_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
    · intro v
      change MvPolynomial.eval 0 (((vertexPolynomialDiagram W D).map θ).hom (MvPolynomial.X v)) =
        (D.map θ).hom (MvPolynomial.eval 0 (MvPolynomial.X v))
      rw [vertexPolynomialDiagram_map_X_var, MvPolynomial.eval_X, MvPolynomial.eval_X,
        Pi.zero_apply, Pi.zero_apply, map_zero]

/-- Elementwise formula for `vertexPolynomialRetraction W D`. -/
theorem vertexPolynomialRetraction_app_apply (a : SimplexCategory)
    (p : MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :
    ((vertexPolynomialRetraction W D).app a).hom p = MvPolynomial.eval 0 p :=
  rfl

/-- `vertexPolynomialRetraction W D` sends constant polynomials to their underlying value. -/
theorem vertexPolynomialRetraction_app_C (a : SimplexCategory) (x : D.obj a) :
    ((vertexPolynomialRetraction W D).app a).hom (MvPolynomial.C x) = x :=
  MvPolynomial.eval_C x

/-- `vertexPolynomialRetraction W D` sends every polynomial variable to `0`. -/
theorem vertexPolynomialRetraction_app_X (a : SimplexCategory)
    (v : (Fin (a.len + 1) × W) × ℕ) :
    ((vertexPolynomialRetraction W D).app a).hom (MvPolynomial.X v) = 0 :=
  MvPolynomial.eval_X v

/-- `vertexPolynomialRetraction W D` splits `vertexPolynomialSection W D`. -/
theorem vertexPolynomialSection_comp_retraction :
    vertexPolynomialSection W D ≫ vertexPolynomialRetraction W D = 𝟙 D := by
  ext a : 2
  apply AlgHom.ext
  intro x
  exact MvPolynomial.eval_C x

/-- Degree-`a` object of `vertexPolynomialDiagram W D` after forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_obj (a : SimplexCategory) :
    (vertexPolynomialDiagram W D ⋙ forgetAlg).obj a =
      ModuleCat.of B (MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :=
  rfl

/-- Elementwise formula for cosimplicial maps of `vertexPolynomialDiagram W D` after
forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_map_apply {a b : SimplexCategory} (θ : a ⟶ b)
    (p : MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :
    ((vertexPolynomialDiagram W D ⋙ forgetAlg).map θ) p =
      MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
        (MvPolynomial.map (D.map θ).hom.toRingHom p) :=
  rfl

/-- Elementwise formula for coface maps of `vertexPolynomialDiagram W D` after
forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_δ_apply {n : ℕ} (i : Fin (n + 2))
    (p : MvPolynomial ((Fin (n + 1) × W) × ℕ) (D.obj ⦋n⦌)) :
    (CosimplicialObject.δ (vertexPolynomialDiagram W D ⋙ forgetAlg) i) p =
      MvPolynomial.rename (Prod.map (Prod.map (SimplexCategory.δ i).toOrderHom id) id)
        (MvPolynomial.map (D.δ i).hom.toRingHom p) :=
  rfl

/-- Action on constants of `vertexPolynomialDiagram W D` after forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_map_C {a b : SimplexCategory} (θ : a ⟶ b)
    (x : D.obj a) :
    ((vertexPolynomialDiagram W D ⋙ forgetAlg).map θ) (MvPolynomial.C x) =
      MvPolynomial.C ((D.map θ).hom x) :=
  vertexPolynomialDiagram_map_C W D θ x

/-- Action on variables of `vertexPolynomialDiagram W D` after forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_map_X {a b : SimplexCategory} (θ : a ⟶ b)
    (i : Fin (a.len + 1)) (w : W) (k : ℕ) :
    ((vertexPolynomialDiagram W D ⋙ forgetAlg).map θ) (MvPolynomial.X ((i, w), k)) =
      MvPolynomial.X ((θ.toOrderHom i, w), k) :=
  vertexPolynomialDiagram_map_X W D θ i w k

/-- Action on a bundled variable index of `vertexPolynomialDiagram W D` after
forgetting to `ModuleCat B`. -/
theorem vertexPolynomialDiagram_forgetAlg_map_X_var {a b : SimplexCategory} (θ : a ⟶ b)
    (v : (Fin (a.len + 1) × W) × ℕ) :
    ((vertexPolynomialDiagram W D ⋙ forgetAlg).map θ) (MvPolynomial.X v) =
      MvPolynomial.X (Prod.map (Prod.map θ.toOrderHom id) id v) :=
  vertexPolynomialDiagram_map_X_var W D θ v

/-- Elementwise formula for `vertexPolynomialSection W D` whiskered to `ModuleCat B`. -/
theorem vertexPolynomialSection_forgetAlg_app_apply (a : SimplexCategory) (x : D.obj a) :
    ((Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg).app a) x =
      MvPolynomial.C x :=
  rfl

/-- Elementwise formula for `vertexPolynomialRetraction W D` whiskered to `ModuleCat B`. -/
theorem vertexPolynomialRetraction_forgetAlg_app_apply (a : SimplexCategory)
    (p : MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a)) :
    ((Functor.whiskerRight (vertexPolynomialRetraction W D) forgetAlg).app a) p =
      MvPolynomial.eval 0 p :=
  rfl

/-- `vertexPolynomialRetraction W D` whiskered to `ModuleCat B` sends constants to themselves. -/
theorem vertexPolynomialRetraction_forgetAlg_app_C (a : SimplexCategory) (x : D.obj a) :
    ((Functor.whiskerRight (vertexPolynomialRetraction W D) forgetAlg).app a)
      (MvPolynomial.C x) = x :=
  vertexPolynomialRetraction_app_C W D a x

/-- `vertexPolynomialRetraction W D` whiskered to `ModuleCat B` sends every variable to `0`. -/
theorem vertexPolynomialRetraction_forgetAlg_app_X (a : SimplexCategory)
    (v : (Fin (a.len + 1) × W) × ℕ) :
    ((Functor.whiskerRight (vertexPolynomialRetraction W D) forgetAlg).app a)
      (MvPolynomial.X v) = 0 :=
  vertexPolynomialRetraction_app_X W D a v

/-- Splitting identity `s ≫ q = 𝟙` after whiskering to `ModuleCat B`. -/
theorem vertexPolynomialSection_comp_retraction_forgetAlg :
    Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg ≫
      Functor.whiskerRight (vertexPolynomialRetraction W D) forgetAlg =
      𝟙 (D ⋙ forgetAlg) := by
  rw [← Functor.whiskerRight_comp, vertexPolynomialSection_comp_retraction]
  exact Functor.whiskerRight_id _

end Diagram

section Factorization

variable {B : Type u} [CommRing B] {W : Type u}
  {F D : CosimplicialObject (CommAlgCat.{u} B)}

local notation "forgetAlg" => forget₂ (CommAlgCat B) (AlgCat B) ⋙
  forget₂ (AlgCat B) (ModuleCat B)

/-- Package a compatible family of ring homomorphisms into `vertexPolynomialDiagram W D`
preserving `B`-coefficients as a natural transformation of cosimplicial `B`-algebras. -/
@[expose] def vertexPolynomialHom
    (j : ∀ a : SimplexCategory,
      F.obj a →+* MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = MvPolynomial.C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) =
        MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map (D.map θ).hom.toRingHom (j a z))) :
    F ⟶ vertexPolynomialDiagram W D where
  app a := CommAlgCat.ofHom { j a with commutes' := hb a }
  naturality {a b} θ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    exact hnat θ z

/-- Elementwise formula for `vertexPolynomialHom`. -/
theorem vertexPolynomialHom_app_apply
    (j : ∀ a : SimplexCategory,
      F.obj a →+* MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = MvPolynomial.C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) =
        MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map (D.map θ).hom.toRingHom (j a z)))
    (a : SimplexCategory) (z : F.obj a) :
    ((vertexPolynomialHom j hb hnat).app a).hom z = j a z :=
  rfl

/-- Elementwise formula for `vertexPolynomialHom` after whiskering to `ModuleCat B`. -/
theorem vertexPolynomialHom_forgetAlg_app_apply
    (j : ∀ a : SimplexCategory,
      F.obj a →+* MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = MvPolynomial.C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) =
        MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map (D.map θ).hom.toRingHom (j a z)))
    (a : SimplexCategory) (z : F.obj a) :
    ((Functor.whiskerRight (vertexPolynomialHom j hb hnat) forgetAlg).app a) z = j a z :=
  rfl

/-- Check `j' ≫ vertexPolynomialRetraction W D = α` elementwise by evaluating at `0`. -/
theorem comp_vertexPolynomialRetraction_eq_of_eval {α : F ⟶ D}
    (j' : F ⟶ vertexPolynomialDiagram W D)
    (heval : ∀ (a : SimplexCategory) (z : F.obj a),
      MvPolynomial.eval 0 ((j'.app a).hom z) = (α.app a).hom z) :
    j' ≫ vertexPolynomialRetraction W D = α := by
  ext a : 2
  apply AlgHom.ext
  intro z
  exact heval a z

/-- The natural morphism constructed by `vertexPolynomialHom` factors `α` through
`vertexPolynomialRetraction W D` when evaluation at `0` recovers `α`. -/
theorem vertexPolynomialHom_comp_retraction {α : F ⟶ D}
    (j : ∀ a : SimplexCategory,
      F.obj a →+* MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = MvPolynomial.C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) =
        MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map (D.map θ).hom.toRingHom (j a z)))
    (heval : ∀ (a : SimplexCategory) (z : F.obj a),
      MvPolynomial.eval 0 (j a z) = (α.app a).hom z) :
    vertexPolynomialHom j hb hnat ≫ vertexPolynomialRetraction W D = α :=
  comp_vertexPolynomialRetraction_eq_of_eval (vertexPolynomialHom j hb hnat) heval

/-- A factorization of `α` through `vertexPolynomialDiagram W D` and its zero-evaluation
retraction yields `HasCofaceFactorization` after forgetting to `ModuleCat B`, given coface
bases for `j'` and the constant-polynomial section. -/
theorem hasCofaceFactorization_of_vertexPolynomial {α : F ⟶ D}
    (j' : F ⟶ vertexPolynomialDiagram W D)
    (hq : j' ≫ vertexPolynomialRetraction W D = α)
    (hj : HasCofaceBasis (Functor.whiskerRight j' forgetAlg))
    (hs : HasCofaceBasis (Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg)) :
    HasCofaceFactorization (Functor.whiskerRight α forgetAlg) := by
  refine ⟨vertexPolynomialDiagram W D ⋙ forgetAlg,
    Functor.whiskerRight j' forgetAlg,
    Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg,
    Functor.whiskerRight (vertexPolynomialRetraction W D) forgetAlg,
    hj, hs, vertexPolynomialSection_comp_retraction_forgetAlg W D, ?_⟩
  rw [← Functor.whiskerRight_comp, hq]

/-- Ring-formula specialization of `hasCofaceFactorization_of_vertexPolynomial`. -/
theorem hasCofaceFactorization_of_vertexPolynomialHom {α : F ⟶ D}
    (j : ∀ a : SimplexCategory,
      F.obj a →+* MvPolynomial ((Fin (a.len + 1) × W) × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = MvPolynomial.C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) =
        MvPolynomial.rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map (D.map θ).hom.toRingHom (j a z)))
    (heval : ∀ (a : SimplexCategory) (z : F.obj a),
      MvPolynomial.eval 0 (j a z) = (α.app a).hom z)
    (hj : HasCofaceBasis (Functor.whiskerRight (vertexPolynomialHom j hb hnat) forgetAlg))
    (hs : HasCofaceBasis (Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg)) :
    HasCofaceFactorization (Functor.whiskerRight α forgetAlg) :=
  hasCofaceFactorization_of_vertexPolynomial (vertexPolynomialHom j hb hnat)
    (vertexPolynomialHom_comp_retraction j hb hnat heval) hj hs

end Factorization

end Masullo.ADIV.PrimeComparison
