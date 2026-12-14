module

public import Masullo.GeneralBases.Sec6c
public import Masullo.GeneralBases.Sec6_Jet

/-! # The vertical part of crystalline differential forms -/

public section
noncomputable section
namespace Masullo.GlobalCris.FirstOrder

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open BasisComplex
open scoped AlgebraicGeometry
universe u
variable {H : Situation.{u}} [LocallyOfFiniteType H.f]
attribute [local instance] BasisComplex.finiteType

private def v (F : Crystal H) (k : ℕ) (X : Object H) :
    (value F (obj X)).X k →+ (value F X).X k :=
  (pullForm F (diagonal X) (vertical X).choose k).choose

private theorem v_form (F : Crystal H) (k : ℕ) (X : Object H) m z :
    v F k X (form F (obj X) k m z) =
      wedge F X k (((coefficients H).obj F).map (diagonal X).op m)
        (fun i ↦ (X.D.exists_principalParts_coordinates.choose (z i)).2) :=
  ((pullForm F (diagonal X) (vertical X).choose k).choose_spec m
    (fun i ↦ (obj X).D.d (z i))).trans
      (congrArg (wedge F X k _) (funext fun i ↦ (vertical X).choose_spec (z i)))

private theorem v_natural (F : Crystal H) (k : ℕ) {X Y : Object H} (f : X ⟶ Y)
    (m : (value F (obj Y)).X k) :
    v F k X ((restrict F ((jet H).map f)).f k m) =
      (restrict F f).f k (v F k Y m) := by
  let g : obj X ⟶ obj Y := (jet H).map f
  suffices h : (v F k X).comp ((restrict F g).f k).hom =
      ((restrict F f).f k).hom.comp (v F k Y) from DFunLike.congr_fun h m
  apply addHom_ext F (obj Y) k
  intro x z
  change v F k X ((restrict F g).f k (form F (obj Y) k x z)) =
    (restrict F f).f k (v F k Y (form F (obj Y) k x z))
  erw [restrict_form, v_form, v_form, restrict_wedge F f (deriv f) (deriv_d f)]
  refine congrArg₂ (wedge F X k) ?_ (funext fun i ↦ vertical_natural f (z i))
  let P := (coefficients H).obj F
  exact (P.map_comp_apply g.op (diagonal X).op x).symm.trans
    ((congrArg (fun p : X ⟶ obj Y ↦ P.map p.op x) (diagonal_natural f)).trans
      (P.map_comp_apply (diagonal Y).op f.op x))

private theorem diagonal_face (X : Object H) (s : WalkingPair) :
    diagonal X ≫ face X s = 𝟙 X := by
  apply Hom.ext
  ext x
  exact (diagonal_ring X _).trans (by
    cases s
    · exact congrArg Prod.fst (face_left X x)
    · exact congrArg Prod.fst (face_right X x))

private theorem v_face (F : Crystal H) (k : ℕ) (hk : 0 < k) (X : Object H)
    (s : WalkingPair) (m : (value F X).X k) :
    v F k X ((restrict F (face X s)).f k m) = s.casesOn m 0 := by
  let a : (value F X).X k →+ (value F X).X k := s.casesOn (AddMonoidHom.id _) 0
  suffices h : (v F k X).comp ((restrict F (face X s)).f k).hom = a by
    exact (DFunLike.congr_fun h m).trans (by cases s <;> rfl)
  apply addHom_ext F X k
  intro x z
  change v F k X ((restrict F (face X s)).f k (form F X k x z)) = a (form F X k x z)
  erw [restrict_form, v_form]
  have he : ((coefficients H).obj F).map (diagonal X).op
      (((coefficients H).obj F).map (face X s).op x) = x := by
    refine (((coefficients H).obj F).map_comp_apply (face X s).op (diagonal X).op x).symm.trans ?_
    rw [← op_comp, diagonal_face, op_id, ((coefficients H).obj F).map_id]
    rfl
  rw [he]
  cases s with
  | left => exact congrArg (wedge F X k x) (funext fun i ↦ congrArg Prod.snd (face_left X (z i)))
  | right =>
    exact (congrArg (wedge F X k x) (funext fun i ↦ congrArg Prod.snd (face_right X (z i)))).trans
      (wedge_zero F X k hk x)

private def vAb (F : Crystal H) (k : ℕ) :
    (jet H).op ⋙ (((BasisComplex.abelian H).obj F).X k).obj ⟶
      (((BasisComplex.abelian H).obj F).X k).obj where
  app T := AddCommGrpCat.uliftFunctor.map (AddCommGrpCat.ofHom (v F k T.unop))
  naturality T U f := by
    ext x
    exact congrArg ULift.up (v_natural F k f.unop x.down)

/-- The two first-order projections act on the vertical part of positive
abelian forms by the identity and zero respectively. -/
theorem abelian_faces (F : Crystal H) (k : ℕ) (hk : 0 < k) :
    let M := (((BasisComplex.abelian H).obj F).X k).obj
    ∃ r : (jet H).op ⋙ M ⟶ M,
      Functor.whiskerRight (NatTrans.op (projection H .left)) M ≫ r = 𝟙 M ∧
      Functor.whiskerRight (NatTrans.op (projection H .right)) M ≫ r = 0 := by
  intro M
  refine ⟨vAb F k, ?_, ?_⟩
  · ext T m
    exact congrArg ULift.up (v_face F k hk T.unop .left m.down)
  · ext T m
    exact congrArg ULift.up (v_face F k hk T.unop .right m.down)

private def vAdd (F : Crystal H) (k : ℕ) (X : Object H) :
    ((linear F).X k).obj.obj (op (obj X)) →+ ((linear F).X k).obj.obj (op X) :=
  (linearRead F X k).toAddMonoidHom.comp
    ((v F k X).comp (linearRead F (obj X) k).symm.toAddMonoidHom)

private theorem vAdd_read (F : Crystal H) (k : ℕ) (X : Object H) x :
    vAdd F k X (linearRead F (obj X) k x) = linearRead F X k (v F k X x) := by
  exact congrArg (fun y ↦ linearRead F X k (v F k X y))
    ((linearRead F (obj X) k).symm_apply_apply x)

private theorem vAdd_scalar (F : Crystal H) (k : ℕ) (X : Object H) (a : Γ(H.S.scheme, ⊤)) x :
    vAdd F k X (a • x) = a • vAdd F k X x := by
  let M := ((linear F).X k).obj
  let μ (T : Object H) := Module.toAddMonoidEnd Γ(H.S.scheme, ⊤) (M.obj (op T)) a
  let e := linearRead F (obj X) k
  let r := vAdd F k X
  obtain ⟨y, rfl⟩ := e.surjective x
  suffices h : (r.comp (μ (obj X))).comp e.toAddMonoidHom =
      ((μ X).comp r).comp e.toAddMonoidHom from DFunLike.congr_fun h y
  apply addHom_ext F (obj X) k
  intro m z
  change vAdd F k X (a • linearRead F (obj X) k (form F (obj X) k m z)) =
    a • vAdd F k X (linearRead F (obj X) k (form F (obj X) k m z))
  erw [← linearRead_scalar, vAdd_read, vAdd_read, v_form, v_form, ← linearRead_wedge_scalar]
  refine congrArg (linearRead F X k) (congrArg (fun m ↦ wedge F X k m _) ?_)
  let t : (rings H).obj (op (obj X)) := algebraMap X.chart.A X.D.firstOrder.B
    (H.S.scheme.presheaf.map (homOfLE le_top).op a)
  refine (((coefficients H).obj F).map_smul (diagonal X).op t m).trans ?_
  exact congrArg (fun b : (rings H).obj (op X) ↦ b •
    (show ((coefficients H).obj F).obj (op X) from ((coefficients H).obj F).map (diagonal X).op m))
    (X.D.firstOrder_sections.choose.hom.commutes _)

private def vLinear (F : Crystal H) (k : ℕ) :
    (jet H).op ⋙ ((linear F).X k).obj ⟶ ((linear F).X k).obj where
  app T := ModuleCat.ofHom { __ := vAdd F k T.unop, map_smul' := vAdd_scalar F k T.unop }
  naturality T U f := by
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨y, rfl⟩ := (linearRead F (obj T.unop) k).surjective x
    change vAdd F k U.unop (((linear F).X k).obj.map ((jet H).map f.unop).op
      (linearRead F (obj T.unop) k y)) =
        ((linear F).X k).obj.map f.unop.op (vAdd F k T.unop (linearRead F (obj T.unop) k y))
    erw [linearRead_map, vAdd_read, vAdd_read, linearRead_map, v_natural]

/-- The two vertical composites as morphisms of sheaves of modules over
the global base ring. -/
theorem linear_faces (F : Crystal H) (k : ℕ) (hk : 0 < k) :
    let M := ((linear F).X k).obj
    ∃ r : (jet H).op ⋙ M ⟶ M,
      Functor.whiskerRight (NatTrans.op (projection H .left)) M ≫ r = 𝟙 M ∧
      Functor.whiskerRight (NatTrans.op (projection H .right)) M ≫ r = 0 := by
  intro M
  refine ⟨vLinear F k, ?_, ?_⟩
  · ext T m
    obtain ⟨x, rfl⟩ := (linearRead F T.unop k).surjective m
    change vAdd F k T.unop (M.map (face T.unop .left).op (linearRead F T.unop k x)) =
      linearRead F T.unop k x
    dsimp only [M]
    erw [linearRead_map, vAdd_read, v_face F k hk T.unop .left]
  · ext T m
    obtain ⟨x, rfl⟩ := (linearRead F T.unop k).surjective m
    change vAdd F k T.unop (M.map (face T.unop .right).op (linearRead F T.unop k x)) = 0
    dsimp only [M]
    erw [linearRead_map, vAdd_read, v_face F k hk T.unop .right]
    exact map_zero _

end Masullo.GlobalCris.FirstOrder
