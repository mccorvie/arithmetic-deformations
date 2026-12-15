module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections.Total
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Diagonal

/-! Complete, Part I, Chapter 3.

ADII v1, proof of Corollary 9.3.2, p. 27 (TeX 1894–1907).
Normalize the cosimplicial modules over the completed relative base by the joint
kernels of the codegeneracies, as in §7.1. The Dold–Kan projector from §7.3 gives
the comparison with alternating cochains. Compatible base operators restrict to
these kernels and act on the total complex for a cosimplicial family. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelNormalization

open CategoryTheory AlgebraicTopology
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

section Normalization

variable {B : Type} [CommRing B] (Y : CosimplicialObject (ModuleCat.{0} B))
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Normalized cochains of a cosimplicial module,
using the joint kernel of the codegeneracies, including the full term in degree zero. -/
@[expose] def term : (n : ℕ) → Submodule B (Y.obj ⦋n⦌)
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), LinearMap.ker (Y.σ i).hom

/-- In positive degree all codegeneracies must vanish. -/
theorem mem_term (n : ℕ) (x : Y.obj ⦋n + 1⦌) :
    x ∈ term Y (n + 1) ↔ ∀ i : Fin (n + 1), Y.σ i x = 0 := by
  simp only [term, Submodule.mem_iInf, LinearMap.mem_ker]

section Projector

private theorem exists_projection :
    ∃ P : (Alt).obj Y ⟶ (Alt).obj Y, QuasiIso P ∧
      (∀ n (x : Y.obj ⦋n⦌), P.f n x ∈ term Y n) ∧
      ∀ n (x : term Y n), P.f n x.val = x.val := by
  obtain ⟨P, hP, hσ, h₀, hfix⟩ := Descent.exists_normalization_projector Y
  refine ⟨P, hP, ?_, ?_⟩
  · rintro (_ | n) x
    · exact (fun y : Y.obj ⦋0⦌ => (show y ∈ term Y 0 from Submodule.mem_top)) _
    · exact (mem_term Y n _).mpr fun i => ConcreteCategory.congr_hom (hσ n i) x
  · intro n x
    have hi : ModuleCat.ofHom (term Y n).subtype ≫ P.f n = ModuleCat.ofHom (term Y n).subtype := by
      cases n with
      | zero => exact h₀ _
      | succ n =>
        refine hfix n _ fun i => ?_
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun y => (mem_term Y n _).mp y.property i
    exact ConcreteCategory.congr_hom hi x

private theorem d_mem (n : ℕ) (x : term Y n) :
    ((Alt).obj Y).d n (n + 1) x.val ∈ term Y (n + 1) := by
  obtain ⟨P, _, hmem, hfix⟩ := exists_projection Y
  have he : P.f (n + 1) (((Alt).obj Y).d n (n + 1) x.val) =
      ((Alt).obj Y).d n (n + 1) x.val :=
    (ConcreteCategory.congr_hom (P.comm n (n + 1)) x.val).symm.trans
      (congrArg (((Alt).obj Y).d n (n + 1)) (hfix n x))
  exact he ▸ hmem (n + 1) (((Alt).obj Y).d n (n + 1) x.val)

/-- The alternating coface map restricted to the joint kernels. -/
def step (n : ℕ) : term Y n →ₗ[B] term Y (n + 1) :=
  ((((Alt).obj Y).d n (n + 1)).hom.comp (term Y n).subtype).codRestrict _ (d_mem Y n)

/-- The square vanishes by inclusion in the alternating complex. -/
theorem step_sq (n : ℕ) : (step Y (n + 1)).comp (step Y n) = 0 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom (((Alt).obj Y).d_comp_d n (n + 1) (n + 2)) x.val)

end Projector

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The normalized complex with alternating differential. -/
@[expose] def complex : CochainComplex (ModuleCat.{0} B) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of B (term Y n)) (fun n => ModuleCat.ofHom (step Y n))
    (fun n => ModuleCat.hom_ext (step_sq Y n))

/-- Inclusion into the alternating cochain complex. -/
def inclusion : complex Y ⟶ (Alt).obj Y where
  f n := ModuleCat.ofHom (term Y n).subtype
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    have hd : (complex Y).d n (n + 1) = ModuleCat.ofHom (step Y n) :=
      CochainComplex.of_d (fun k => ModuleCat.of B (term Y k))
        (fun k => ModuleCat.ofHom (step Y k)) n
    rw [hd]
    rfl

/-- The normalized inclusion forgets the joint-kernel condition. -/
theorem inclusion_apply (n : ℕ) (x : term Y n) : (inclusion Y).f n x = x.val := by
  rfl

/-- The normalized inclusion is a quasi-isomorphism over the relative base. -/
theorem inclusion_quasiIso : QuasiIso (inclusion Y) := by
  obtain ⟨P, hP, hmem, hfix⟩ := exists_projection Y
  have hi (n : ℕ) : Mono ((inclusion Y).f n) :=
    (ModuleCat.mono_iff_injective _).mpr (term Y n).injective_subtype
  let g (n : ℕ) : ((Alt).obj Y).X n ⟶ (complex Y).X n :=
    ModuleCat.ofHom ((P.f n).hom.codRestrict _ (hmem n))
  have hg (n : ℕ) : g n ≫ (inclusion Y).f n = P.f n := rfl
  let r : (Alt).obj Y ⟶ complex Y :=
    { f := g
      comm' := fun n m _ => by
        rw [← cancel_mono ((inclusion Y).f m), Category.assoc, ← (inclusion Y).comm,
          ← Category.assoc, hg, Category.assoc, hg, P.comm] }
  have hr : r ≫ inclusion Y = P := HomologicalComplex.Hom.ext (funext hg)
  have hir : inclusion Y ≫ r = 𝟙 _ := by
    ext n : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Subtype.ext (hfix n x)
  have hP' : inclusion Y ≫ P = inclusion Y := by
    rw [← hr, ← Category.assoc, hir, Category.id_comp]
  apply quasiIso_of_retractArrow (f' := P)
  exact { i := Arrow.homMk (inclusion Y) (𝟙 _) (hP'.trans (Category.comp_id _).symm)
          r := Arrow.homMk r (𝟙 _) (hr.trans (Category.comp_id _).symm)
          retract := Arrow.hom_ext _ _ hir (Category.id_comp _) }

section Maps

variable {Y} {Z : CosimplicialObject (ModuleCat.{0} B)}

private theorem map_mem (u : Y ⟶ Z) (n : ℕ) (x : term Y n) :
    u.app ⦋n⦌ x.val ∈ term Z n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine (mem_term Z n _).mpr fun j => ?_
    exact (ConcreteCategory.congr_hom (u.naturality (SimplexCategory.σ j)) x.val).symm.trans
      ((congrArg (u.app ⦋n⦌) ((mem_term Y n x.val).mp x.property j)).trans
        (map_zero (u.app ⦋n⦌).hom))

/-- The normalized cochain map induced by a map of cosimplicial modules. -/
def map (u : Y ⟶ Z) : complex Y ⟶ complex Z := by
  let g (n : ℕ) : (complex Y).X n ⟶ (complex Z).X n :=
    ModuleCat.ofHom (((u.app ⦋n⦌).hom.comp (term Y n).subtype).codRestrict _ (map_mem u n))
  have hg (n : ℕ) : g n ≫ (inclusion Z).f n =
      (inclusion Y).f n ≫ ((Alt).map u).f n := rfl
  refine ⟨g, fun n m _ => ?_⟩
  have : Mono ((inclusion Z).f m) :=
    (ModuleCat.mono_iff_injective _).mpr (term Z m).injective_subtype
  rw [← cancel_mono ((inclusion Z).f m), Category.assoc, ← (inclusion Z).comm,
    ← Category.assoc, hg, Category.assoc, ((Alt).map u).comm, Category.assoc, hg,
    ← Category.assoc, (inclusion Y).comm, Category.assoc]

/-- Normalization over the chosen coefficient ring is functorial. -/
@[expose] def functor (B : Type) [CommRing B] :
    CosimplicialObject (ModuleCat.{0} B) ⥤ CochainComplex (ModuleCat.{0} B) ℕ where
  obj := complex
  map := map
  map_id _ := by ext n : 1; rfl
  map_comp _ _ := by ext n : 1; rfl

/-- The inclusion of joint kernels is natural. -/
theorem map_inclusion (u : Y ⟶ Z) : map u ≫ inclusion Z = inclusion Y ≫ (Alt).map u := by
  ext n : 1
  rfl

end Maps

end Normalization

section Operators

variable {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}
  {Y Z : CosimplicialObject (ModuleCat.{0} Ah(R))}
  (C : ∀ n : ℕ, QConnection F (Y.obj ⦋n⦌))

/-- The cosimplicial structure maps intertwine the connection operators. -/
@[expose] def Compatible : Prop :=
  ∀ {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) i x, Y.map g ((C m).D i x) = (C n).D i (Y.map g x)

section Restriction

private theorem stable (hC : Compatible C) (n : ℕ) (i : Fin d) (x : term Y n) :
    ∃ y, (term Y n).subtype y = (C n).D i ((term Y n).subtype x) := by
  refine ⟨⟨(C n).D i x.val, ?_⟩, rfl⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine (mem_term Y n _).mpr fun j => ?_
    exact (hC (SimplexCategory.σ j) i x.val).trans
      ((congrArg ((C n).D i) ((mem_term Y n x.val).mp x.property j)).trans (map_zero _))

private def restricted (hC : Compatible C) (n : ℕ) : QConnection F (term Y n) :=
  (C n).ofInjective (term Y n).subtype (term Y n).injective_subtype (stable C hC n)

private theorem restricted_D (hC : Compatible C) (n : ℕ) (i : Fin d) (x : term Y n) :
    ((restricted C hC n).D i x).val = (C n).D i x.val :=
  (C n).ofInjective_D (term Y n).subtype (term Y n).injective_subtype (stable C hC n) i x

private theorem step_val (n : ℕ) (x : term Y n) :
    (step Y n x).val =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • Y.map (SimplexCategory.δ j) x.val := by
  change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD Y) n (n + 1)).hom x.val = _
  rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

private theorem step_comm (hC : Compatible C) (n : ℕ) (i : Fin d) (x : term Y n) :
    step Y n ((restricted C hC n).D i x) =
      (restricted C hC (n + 1)).D i (step Y n x) := by
  apply Subtype.ext
  rw [restricted_D, step_val, step_val, restricted_D, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hC (SimplexCategory.δ j)]

end Restriction

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The operators restrict to normalized
cochains and commute with the alternating differential. -/
def connection (hC : Compatible C) : ComplexQConnection F (complex Y) where
  term := restricted C hC
  comm_d n m i x := by
    by_cases hnm : n + 1 = m
    · subst m
      have hd : (complex Y).d n (n + 1) = ModuleCat.ofHom (step Y n) :=
        CochainComplex.of_d (fun k => ModuleCat.of Ah(R) (term Y k))
          (fun k => ModuleCat.ofHom (step Y k)) n
      rw [hd]
      exact step_comm C hC n i x
    · rw [(complex Y).shape n m hnm]
      exact (map_zero ((restricted C hC m).D i)).symm

/-- Forgetting the normalization condition recovers the original operator. -/
theorem connection_D (hC : Compatible C) (n : ℕ) (i : Fin d) (x : term Y n) :
    (inclusion Y).f n (((connection C hC).term n).D i x) = (C n).D i x.val :=
  restricted_D C hC n i x

/-- Horizontal cosimplicial maps remain horizontal after normalization. -/
theorem map_D (hC : Compatible C) (C' : ∀ n : ℕ, QConnection F (Z.obj ⦋n⦌))
    (hC' : Compatible C') (u : Y ⟶ Z)
    (hu : ∀ (n : ℕ) i x, u.app ⦋n⦌ ((C n).D i x) = (C' n).D i (u.app ⦋n⦌ x))
    (n : ℕ) (i : Fin d) (x : (complex Y).X n) :
    (map u).f n (((connection C hC).term n).D i x) =
      ((connection C' hC').term n).D i ((map u).f n x) := by
  exact Subtype.ext ((congrArg (u.app ⦋n⦌) (restricted_D C hC n i x)).trans
    ((hu n i x.val).trans (restricted_D C' hC' n i ((map u).f n x)).symm))

end Operators

section Total

variable {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}
  {Y : SimplexCategory ⥤ CosimplicialObject (ModuleCat.{0} Ah(R))}
  (C : ∀ p q : ℕ, QConnection F ((Y.obj ⦋p⦌).obj ⦋q⦌))

/-- Compatibility with the outer cofaces before normalizing the inner variable. -/
@[expose] def CompatibleCofaces : Prop :=
  ∀ p (j : Fin (p + 2)) (q : ℕ) i x,
    (Y.map (SimplexCategory.δ j)).app ⦋q⦌ ((C p q).D i x) =
      (C (p + 1) q).D i ((Y.map (SimplexCategory.δ j)).app ⦋q⦌ x)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. From the operators on individual
cosimplicial terms, normalize in the presentation direction and totalize in
the hypercover direction. -/
def totalConnection (hC : ∀ p, Compatible (C p)) (hδ : CompatibleCofaces C) :
    ComplexQConnection F ((Descent.additiveTotal Ah(R)).obj (Y ⋙ functor Ah(R))) :=
  ComplexQConnection.ofCofaces (Y := Y ⋙ functor Ah(R))
    (fun p => connection (C p) (hC p))
    (fun p j => map_D (C p) (hC p) (C (p + 1)) (hC (p + 1))
      (Y.map (SimplexCategory.δ j)) (hδ p j))

attribute [local instance] ToricPresentation.affineTensorSigns

/-- On a normalized summand the total operator applies the original termwise
operator, including in bidegrees where the vertical differential has a minus sign. -/
theorem totalConnection_D (hC : ∀ p, Compatible (C p)) (hδ : CompatibleCofaces C)
    (p q n : ℕ) (h : p + q = n) (i : Fin d) (x : term (Y.obj ⦋p⦌) q) :
    let ι := (Descent.additiveBicomplex (Y ⋙ functor Ah(R))).ιTotal (.up ℕ) p q n h
    ∃ y : term (Y.obj ⦋p⦌) q,
      ((totalConnection C hC hδ).term n).D i (ι x) = ι y ∧ y.val = (C p q).D i x.val := by
  refine ⟨((connection (C p) (hC p)).term q).D i x, ?_, connection_D (C p) (hC p) q i x⟩
  exact ComplexQConnection.ofCofaces_D (Y := Y ⋙ functor Ah(R))
    (fun p => connection (C p) (hC p))
    (fun p j => map_D (C p) (hC p) (C (p + 1)) (hC (p + 1))
      (Y.map (SimplexCategory.δ j)) (hδ p j)) p q n h i x

end Total

end Masullo.ADII.Scholze.RelNormalization
