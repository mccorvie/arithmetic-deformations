module

public import Masullo.GeneralBases.Sec6_SlotHomotopy
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy

/-! Passage from compatible paths into finite thickenings to a homotopy
on ordinary limits of complexes of abelian groups. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open CategoryTheory.Limits Opposite
private theorem sub_apply {U V : AddCommGrpCat.{u}} (f g : U ⟶ V) (x : U) :
    (f-g) x = f x - g x := rfl

section
variable {K : CochainComplex AddCommGrpCat.{u} ℕ} (L : ℕᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ)

private theorem degree_lift (k : ℕ) (h : ∀ n, K.X (k+1) ⟶ (L.obj n).X k)
    (hw : ∀ {n m} (a : n ⟶ m), h n ≫ (L.map a).f k = h m) :
    ∃ u : K.X (k+1) ⟶ (limit L).X k, ∀ n, u ≫ (limit.π L n).f k = h n := by
  let E := HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) k
  let c : Cone (L ⋙ E) := { pt := K.X (k+1)
                            π := { app := h, naturality := fun _ _ a ↦
                              (Category.id_comp _).trans (hw a).symm } }
  let t := isLimitOfPreserves E (limit.isLimit L)
  exact ⟨t.lift c, fun n ↦ t.fac c n⟩

private theorem degree_ext (k : ℕ) {W : AddCommGrpCat.{u}} {u v : W ⟶ (limit L).X k}
    (h : ∀ n, u ≫ (limit.π L n).f k = v ≫ (limit.π L n).f k) : u = v :=
  (isLimitOfPreserves (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) k)
    (limit.isLimit L)).hom_ext h

private theorem lift_homotopy (f g : K ⟶ limit L)
    (h : ∀ n k, K.X (k+1) ⟶ (L.obj n).X k)
    (hw : ∀ {n m} (a : n ⟶ m) k, h n k ≫ (L.map a).f k = h m k)
    (hz : ∀ n, ((f-g) ≫ limit.π L n).f 0 = K.d 0 1 ≫ h n 0)
    (hs : ∀ n k, ((f-g) ≫ limit.π L n).f (k+1) =
      K.d (k+1) (k+1+1) ≫ h n (k+1) + h n k ≫ (L.obj n).d k (k+1)) :
    Nonempty (Homotopy f g) := by
  choose u hu using fun k ↦ degree_lift (K := K) L k (fun n ↦ h n k) (fun a ↦ hw a k)
  let v (i j : ℕ) (e : (ComplexShape.up ℕ).Rel j i) : K.X i ⟶ (limit L).X j :=
    (show j+1 = i from e) ▸ u j
  refine ⟨Homotopy.equivSubZero.symm ?_⟩
  suffices f-g = Homotopy.nullHomotopicMap' v by rw [this]; exact Homotopy.nullHomotopy' v
  apply HomologicalComplex.hom_ext
  intro k
  cases k with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl) (by simp)]
    apply degree_ext L 0
    intro n
    rw [← HomologicalComplex.comp_f, hz, Category.assoc]
    exact congrArg (_ ≫ ·) (hu 0 n).symm
  | succ k =>
    rw [Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.up ℕ).Rel k (k+1) from rfl)
      (show (ComplexShape.up ℕ).Rel (k+1) (k+1+1) from rfl)]
    apply degree_ext L (k+1)
    intro n
    dsimp only [v]
    rw [← HomologicalComplex.comp_f, hs, Preadditive.add_comp, Category.assoc, hu,
      Category.assoc, ← (limit.π L n).comm, ← Category.assoc (u k), hu]
end

variable {F : Crystal S} (M : Model F) {X Y : Cris S} {n r : ℕ}
namespace Path

variable (P : Path X n)
private def hom (k : ℕ) : (M.D.obj P.C.Y).X (k+1) ⟶ (M.D.obj X).X k :=
  AddCommGrpCat.ofHom ((M.read X k).toAddMonoidHom.comp
    ((P.H F k).comp (M.read P.C.Y (k+1)).symm.toAddMonoidHom))

private theorem hom_read (k : ℕ) x :
    P.hom M k (M.read P.C.Y (k+1) x) = M.read X k (P.H F k x) := by
  change M.read X k (P.H F k ((M.read _ _).symm (M.read _ _ x))) = _
  rw [AddEquiv.symm_apply_apply]

private theorem hom_natural (Q : Path Y r) (f : X ⟶ Y) (u : P.C.Y ⟶ Q.C.Y)
    (hi : P.C.incl ≫ u = f ≫ Q.C.incl) (ht : u.hom P.C.t = Q.C.t)
    (hs : f.hom P.s = Q.s) (k : ℕ) :
    P.hom M k ≫ (M.D.map f).f k = (M.D.map u).f (k+1) ≫ Q.hom M k := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨x,rfl⟩ := (M.read P.C.Y (k+1)).surjective x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hom_read, ← M.read_pull,
    ← M.read_pull, hom_read, natural M hi ht hs]

private theorem hom_zero :
    (M.D.map (P.ev true) - M.D.map (P.ev false)).f 0 =
      (M.D.obj P.C.Y).d 0 1 ≫ P.hom M 0 := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨x,rfl⟩ := (M.read P.C.Y 0).surjective x
  rw [HomologicalComplex.sub_f_apply, sub_apply, ConcreteCategory.comp_apply,
    M.d, hom_read, zero, map_sub, M.read_pull, M.read_pull]

private theorem hom_succ (k : ℕ) :
    (M.D.map (P.ev true) - M.D.map (P.ev false)).f (k+1) =
      (M.D.obj P.C.Y).d (k+1) (k+1+1) ≫ P.hom M (k+1) +
      P.hom M k ≫ (M.D.obj X).d k (k+1) := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨x,rfl⟩ := (M.read P.C.Y (k+1)).surjective x
  rw [HomologicalComplex.sub_f_apply, sub_apply, AddCommGrpCat.hom_add_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, M.d, hom_read, hom_read,
    M.d, ← map_add, succ, map_sub, M.read_pull, M.read_pull]

end Path

/-- Compatible paths need only be defined after projection from the source
complex. In particular one may use different precisions in source and target. -/
public theorem paths_limit {K : CochainComplex AddCommGrpCat.{u} ℕ} (T : ℕᵒᵖ ⥤ Cris S)
    (f g : K ⟶ limit (T ⋙ M.D))
    (P : ∀ n : ℕᵒᵖ, Path (T.obj n) n.unop)
    (u : ∀ n, K ⟶ M.D.obj (P n).C.Y)
    (hw : ∀ {n m} (a : n ⟶ m), ∃ v : (P n).C.Y ⟶ (P m).C.Y,
      (P n).C.incl ≫ v = T.map a ≫ (P m).C.incl ∧ v.hom (P n).C.t = (P m).C.t ∧
      (T.map a).hom (P n).s = (P m).s ∧ u n ≫ M.D.map v = u m)
    (hf : ∀ n, u n ≫ M.D.map ((P n).ev true) = f ≫ limit.π _ n)
    (hg : ∀ n, u n ≫ M.D.map ((P n).ev false) = g ≫ limit.π _ n) :
    Nonempty (Homotopy f g) := by
  have eq (n) : (f-g) ≫ limit.π _ n =
      u n ≫ (M.D.map ((P n).ev true) - M.D.map ((P n).ev false)) := by
    rw [Preadditive.sub_comp, ← hf, ← hg, Preadditive.comp_sub]
  refine lift_homotopy _ f g (fun n k ↦ (u n).f (k+1) ≫ (P n).hom M k) ?_ ?_ ?_
  · intro n m a k
    obtain ⟨v,hi,ht,hs,he⟩ := hw a
    rw [Category.assoc, Functor.comp_map, Path.hom_natural M _ _ _ v hi ht hs,
      ← Category.assoc, ← HomologicalComplex.comp_f, he]
  · intro n
    rw [eq, HomologicalComplex.comp_f, Path.hom_zero, ← Category.assoc, (u n).comm,
      Category.assoc]
  · intro n k
    rw [eq, HomologicalComplex.comp_f, Path.hom_succ, Preadditive.comp_add,
      ← Category.assoc, (u n).comm, Category.assoc, Category.assoc]
    rfl

end Masullo.Slot
