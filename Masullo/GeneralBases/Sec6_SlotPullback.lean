module

public import Masullo.GeneralBases.Sec6c
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Masullo.GeneralBases.Sec6_SlotFrame
import Masullo.GeneralBases.Sec6_SlotTower
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Whiskering

/-! The fixed-chart tensor nerve has the framed lifting property. Restricting
to that chart identifies its value with the affine de Rham complex. -/
noncomputable section
namespace Masullo.GlobalCris.SlotPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Crystalline
open scoped Simplicial TensorProduct AlgebraicGeometry
universe u
variable {H : Situation.{u}} {E : Embedding H}

private theorem fixed_full (c : Chart H) : c.fixed.rightOp.Full where
  map_surjective {X Y} f := by
    let a : X.B →ₐ[c.A] Y.B := {
      __ := f.unop.ring
      commutes' := fun r ↦ (f.unop.base_comm r).trans
        (congrArg (algebraMap c.A Y.B)
          (ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_id (op c.V.1)) r)) }
    have ha : Y.augmentation.comp a = X.augmentation := AlgHom.ext fun x ↦
      (f.unop.aug_comm x).trans
        (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) _)
    exact ⟨⟨a,f.unop.pd,ha⟩, Quiver.Hom.unop_inj (Hom.ext rfl)⟩

private theorem fixed_faithful (c : Chart H) : c.fixed.rightOp.Faithful where
  map_injective {_ _} _ _ h := Cris.Hom.ext (AlgHom.toRingHom_injective
    (congrArg (fun v ↦ v.unop.ring) h))

attribute [local instance] BasisComplex.finiteType

private theorem fixed_model [LocallyOfFiniteType H.f] (F : Crystal H)
    (c : Chart H) [Algebra.FiniteType c.A c.base.R] :
    ∃ M : Slot.Model (fixedCrystal F c),
      M.D = c.fixed.rightOp ⋙ (BasisComplex.diagram H).obj F := by
  let D := c.fixed.rightOp ⋙ (BasisComplex.diagram H).obj F
  let B := fixedCrystal F c
  let e (X : Cris c.base) (k : ℕ) : (B.value X ⊗[X.B] X.forms k) ≃+ (D.obj X).X k :=
    AddEquiv.refl _
  refine ⟨⟨D,e,?_,?_⟩,rfl⟩
  · intro X k x
    have hd : (B.deRhamComplex X).d k (k+1) = X.covariantDifferential (B.connection X) k :=
      CochainComplex.of_d _ _ k
    exact ConcreteCategory.congr_hom hd x
  · intro X Y f k m w
    exact BasisComplex.restrict_form F (c.fixed.map f.op) k m w

private def affineNerve (a : EmbeddedChart E) : SimplexCategory × ℕᵒᵖ ⥤ Cris a.base where
  obj i := AffineCris.level a.base a.P.π a.P.surjective i.1.len i.2.unop
  map f := fixedLevelSub a f
  map_id i := by
    dsimp only [fixedLevelSub]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    dsimp only [fixedLevelSub]
    erw [Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def tower (a : EmbeddedChart E) (q : SimplexCategory) : ℕᵒᵖ ⥤ Cris a.base :=
  Prod.sectR q ℕᵒᵖ ⋙ affineNerve a

private theorem framed (a : EmbeddedChart E) (q : SimplexCategory) (b : a.P.Frame) :
    Nonempty (Slot.Framing (tower a q) (Fin (q.len+1) × Fin b.dim)) := by
  refine ⟨⟨?_,fun n i ↦ AffineCris.factor a.base a.P.π a.P.surjective q.len n.unop i.1
    (b.coord i.2),?_,?_⟩⟩
  · intro n
    exact truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot a.A _
      (RingHom.ker (AffineCris.tensorAugmentation a.base a.P.π q.len).toRingHom)
      ⟨(n.unop+1).factorial,Nat.factorial_pos _⟩ ⟨n.unop+1,Nat.succ_pos _⟩
  · intro n m f i
    exact DFunLike.congr_fun ((AffineCris.exists_nerve a.base a.P.π a.P.surjective).choose_spec.choose_spec
      (Prod.mkHom (𝟙 q) f) i.1) (b.coord i.2)
  · intro n Z h v hv
    exact Slot.lift_coordinates b q.len n.unop Z h v hv

private theorem endomorphisms [LocallyOfFiniteType H.f] (F : Crystal H)
    (c : Chart H) [Algebra.FiniteType c.A c.base.R]
    (T : ℕᵒᵖ ⥤ Cris c.base) {ι : Type} [Fintype ι] (b : Slot.Framing T ι)
    (f g : T ⋙ c.fixed.rightOp ⟶ T ⋙ c.fixed.rightOp) :
    Nonempty (Homotopy (lim.map (Functor.whiskerRight f ((BasisComplex.diagram H).obj F)))
      (lim.map (Functor.whiskerRight g ((BasisComplex.diagram H).obj F)))) := by
  have := fixed_full c
  have := fixed_faithful c
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj c.fixed.rightOp
  obtain ⟨u,rfl⟩ := W.map_surjective (X := T) (Y := T) f
  obtain ⟨v,rfl⟩ := W.map_surjective (X := T) (Y := T) g
  obtain ⟨M,hM⟩ := fixed_model F c
  have h := b.homotopic M u v
  rw [hM] at h
  exact h

/-- Paper: GB §6.3, p. 40. The retraction of a first-slot inclusion is
a homotopy inverse on the ordinary limits, since both endomorphisms on the
tensor side act by homotopic substitutions. -/
public theorem quasiIso [LocallyOfFiniteType H.f] (F : Crystal H)
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) (q : SimplexCategory)
    {U : ℕᵒᵖ ⥤ (Object H)ᵒᵖ}
    (f : U ⟶ Prod.sectR q ℕᵒᵖ ⋙ fixedNerve a)
    (g : Prod.sectR q ℕᵒᵖ ⋙ fixedNerve a ⟶ U) (h : f ≫ g = 𝟙 U) :
    QuasiIso (lim.map (Functor.whiskerRight f ((BasisComplex.diagram H).obj F))) := by
  obtain ⟨b⟩ := ha
  obtain ⟨R⟩ := framed a q b
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((BasisComplex.diagram H).obj F) ⋙ lim
  have h₁ : L.map f ≫ L.map g = 𝟙 _ := by rw [← L.map_comp,h,L.map_id]
  have h₂ : Nonempty (Homotopy (L.map g ≫ L.map f) (𝟙 _)) := by
    rw [← L.map_comp, ← L.map_id]
    exact endomorphisms F a.toChart (tower a q) R (g ≫ f) (𝟙 _)
  exact (HomotopyEquiv.mk (L.map f) (L.map g) (Homotopy.ofEq h₁) h₂.some).quasiIso_hom

end Masullo.GlobalCris.SlotPullback
