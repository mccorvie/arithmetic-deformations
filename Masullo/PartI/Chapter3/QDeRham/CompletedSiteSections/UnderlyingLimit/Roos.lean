module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AffineBar
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Comparing the two conventions for cosimplicial replacement

ADII v1, Theorem 8.2.1, p. 18, lines 1142–1149. The affine bar evaluates a
contravariant diagram at the first vertex of each string. Roos cochains
evaluate a covariant diagram at the last vertex. Reverse the strings and
reindex the simplex category by its covariant involution *before* passing
to cochains. This also identifies the endpoint map for every operator.
-/

noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.ChainLimit
open CategoryTheory Limits Opposite Descent.AffineBar
local notation "Δ" => SimplexCategory

section Reversal

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D] (U : J ⥤ D)
  {Y : D} (t : IsTerminal Y)

private def turn (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op

private lemma turn_twice (n : ℕ) : turn n ⋙ (turn n).leftOp = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun i => Fin.rev_rev i) (fun _ _ _ => Subsingleton.elim _ _)

private def strings (a : Δ) : (Fin (a.len + 1) ⥤ Jᵒᵖ) ≃ Index U Y a where
  toFun σ := ⟨turn a.len ⋙ σ.leftOp, t.from _⟩
  invFun s := turn a.len ⋙ s.chain.op
  left_inv σ := by
    change (turn a.len ⋙ (turn a.len).leftOp) ⋙ σ = σ
    rw [turn_twice]; rfl
  right_inv s := by
    have h : turn a.len ⋙ (turn a.len ⋙ s.chain.op).leftOp = s.chain := by
      change (turn a.len ⋙ (turn a.len).leftOp) ⋙ s.chain = s.chain
      rw [turn_twice]; rfl
    exact (congrArg (fun c => (⟨c, t.from _⟩ : Index U Y a)) h).trans
      (congrArg (Index.mk s.chain) (t.hom_ext _ _))

variable {a b : Δ}

private lemma turn_map (θ : a ⟶ b) :
    (SimplexCategory.rev.map θ).toOrderHom.monotone.functor ⋙ turn b.len =
      turn a.len ⋙ θ.toOrderHom.monotone.functor.op :=
  CategoryTheory.Functor.ext (fun i => congrArg op (Fin.rev_rev (θ.toOrderHom i.rev)))
    (fun _ _ _ => Subsingleton.elim _ _)

private lemma strings_restrict (θ : a ⟶ b) (σ : Fin (b.len + 1) ⥤ Jᵒᵖ) :
    (strings U t b σ).restrict (SimplexCategory.rev.map θ) =
      strings U t a (θ.toOrderHom.monotone.functor ⋙ σ) := by
  let s := (strings U t b σ).restrict (SimplexCategory.rev.map θ)
  have h : s.chain = (strings U t a (θ.toOrderHom.monotone.functor ⋙ σ)).chain :=
    congrArg (· ⋙ σ.leftOp) (turn_map θ)
  exact (congrArg (Index.mk s.chain) (t.hom_ext _ (t.from _))).trans
    (congrArg (fun c => (⟨c, t.from _⟩ : Index U Y a)) h)

variable {E : Type 1} [Category.{0} E] [HasProducts.{0} E] (F : Jᵒᵖ ⥤ E)

private lemma edge {n : ℕ} (σ : Fin (n + 1) ⥤ Jᵒᵖ) {i j : Fin (n + 1)} (e : i = j)
    (h : F.obj (σ.obj i) = F.obj (σ.obj j)) :
    F.map (σ.map (homOfLE (Fin.le_last i))) =
      eqToHom h ≫ F.map (σ.map (homOfLE (Fin.le_last j))) := by
  subst j
  exact (Category.id_comp _).symm

private lemma strings_map (θ : a ⟶ b) (σ : Fin (b.len + 1) ⥤ Jᵒᵖ) :
    ((bar U F).obj (op Y)).map (SimplexCategory.rev.map θ) ≫ π F (strings U t b σ) =
      π F (strings U t a (θ.toOrderHom.monotone.functor ⋙ σ)) ≫
        F.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))) := by
  rw [map_π]
  have p := Pi.π_comp_eqToHom (coeff F) (strings_restrict U t θ σ)
  unfold π
  erw [← p, Category.assoc]
  exact congrArg (_ ≫ ·) (edge F σ (Fin.rev_rev (θ.toOrderHom (Fin.last _))) _)

end Reversal

section Comparison

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]
  {D : Type 1} [Category.{0} D] (U : J ⥤ D) {Y : D} (t : IsTerminal Y)
  {E : Type 1} [Category.{0} E] [HasProducts.{0} E] (F : Jᵒᵖ ⥤ E)
  (L : E ⥤ ModuleCat.{0} R)

private def degreeIso (hL : ∀ I : Type, PreservesLimitsOfShape (Discrete I) L) (a : Δ) :
    L.obj (((bar U F).obj (op Y)).obj a) ≅ (Roos.cosimp (F ⋙ L)).obj a :=
  letI := hL (Index U Y a)
  let P := (coeff F : Index U Y a → E)
  let M := fun s => L.obj (P s)
  PreservesProduct.iso L P ≪≫ (Pi.reindex (strings U t a) M).symm ≪≫
    ModuleCat.piIsoPi (M ∘ strings U t a)

private def ev (G : Jᵒᵖ ⥤ ModuleCat.{0} R) (a : Δ) (σ : Fin (a.len + 1) ⥤ Jᵒᵖ) :
    (Roos.cosimp G).obj a ⟶ G.obj (σ.obj (Fin.last a.len)) :=
  ModuleCat.ofHom (LinearMap.proj σ : Roos.Cochains G a.len →ₗ[R] _)

private lemma degreeIso_ev (hL : ∀ I : Type, PreservesLimitsOfShape (Discrete I) L)
    (a : Δ) (σ : Fin (a.len + 1) ⥤ Jᵒᵖ) :
    (degreeIso U t F L hL a).hom ≫ ev (F ⋙ L) a σ = L.map (π F (strings U t a σ)) := by
  let M := fun s : Index U Y a => L.obj (coeff F s)
  dsimp only [degreeIso, Iso.trans_hom, Iso.symm_hom, PreservesProduct.iso_hom, ev]
  erw [Category.assoc, Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype (M ∘ strings U t a) σ,
    Pi.reindex_inv_π, piComparison_comp_π]
  rfl

private lemma map_ev (G : Jᵒᵖ ⥤ ModuleCat.{0} R) {a b : Δ} (θ : a ⟶ b)
    (σ : Fin (b.len + 1) ⥤ Jᵒᵖ) :
    (Roos.cosimp G).map θ ≫ ev G b σ =
      ev G a (θ.toOrderHom.monotone.functor ⋙ σ) ≫
        G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))) := rfl

private lemma ext_ev (G : Jᵒᵖ ⥤ ModuleCat.{0} R) (a : Δ) {N : ModuleCat.{0} R}
    {f g : N ⟶ (Roos.cosimp G).obj a} (h : ∀ σ, f ≫ ev G a σ = g ≫ ev G a σ) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact funext fun σ => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h σ)) x

include t in
/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Taking modules of the algebra replacement
over a terminal base gives the Roos diagram, with the two vertex conventions
related by reversing the simplex category. -/
public theorem reversed_bar_iso_roos (hL : ∀ I : Type, PreservesLimitsOfShape (Discrete I) L) :
    Nonempty (SimplexCategory.rev ⋙ (bar U F).obj (op Y) ⋙ L ≅
      Roos.cosimp (F ⋙ L)) := by
  refine ⟨NatIso.ofComponents (degreeIso U t F L hL) ?_⟩
  intro a b θ
  apply ext_ev
  intro σ
  erw [Category.assoc, degreeIso_ev, Category.assoc, map_ev,
    ← Category.assoc, degreeIso_ev]
  exact (L.map_comp _ _).symm.trans
    ((congrArg L.map (strings_map U t F θ σ)).trans (L.map_comp _ _))

end Comparison
end Masullo.ADII.Higher.IAlgebra.ChainLimit
