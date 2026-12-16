module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCechBase
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpNatural

/-! Complete II.3.8.4.1, p. 211. Pushout squares for the closed and open
parts associated to a natural number. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCechBase
universe u

open CategoryTheory Limits

/-- Any commutative square whose horizontal arrows invert p universally is a pushout. -/
public theorem away (p : ℕ) {R S T U : CommRingCat.{u}} (i : R ⟶ T) (a : R ⟶ S)
    (b : T ⟶ U) (j : S ⟶ U) (w : i ≫ b = a ≫ j)
    (hi : @IsLocalization.Away R _ (p : R) T _ i.hom.toAlgebra)
    (hj : @IsLocalization.Away S _ (p : S) U _ j.hom.toAlgebra) : IsPushout i a b j := by
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  have : IsLocalization ((Submonoid.powers (p : R)).map a.hom) U := by
    rw [Submonoid.map_powers, map_natCast]
    exact hj
  exact (CommRingCat.isPushout_of_isLocalization a.hom b.hom
    (congrArg CommRingCat.Hom.hom w) (Submonoid.powers (p : R))).flip

private def reduction (p : ℕ) : 𝟭 _ ⟶ Sharp.modFunctor.{u} p where
  app R := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)}))
  naturality _ _ _ := rfl

private theorem reduction_ext (p : ℕ) {R W : CommRingCat.{u}}
    {f g : (Sharp.modFunctor p).obj R ⟶ W}
    (h : (reduction p).app R ≫ f = (reduction p).app R ≫ g) : f = g :=
  CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom h))

/-- The reduction of a ring map modulo p is its base change along the quotient map. -/
public theorem mod_pushout (p : ℕ) {R S : CommRingCat.{u}} (a : R ⟶ S) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)}))) a
      ((Sharp.modFunctor p).map a)
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : S)}))) := by
  let i := reduction.{u} p
  have w : i.app R ≫ (Sharp.modFunctor p).map a = a ≫ i.app S := rfl
  have lift (s : PushoutCocone (i.app R) a) :
      ∃ f : (Sharp.modFunctor p).obj S ⟶ s.pt, i.app S ≫ f = s.inr := by
    have hk : Ideal.span {(p : S)} ≤ RingHom.ker s.inr.hom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
        ← map_natCast (a ≫ s.inr).hom, ← s.condition]
      change s.inl.hom (Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact map_zero s.inl.hom
    exact ⟨CommRingCat.ofHom (Ideal.Quotient.lift _ s.inr.hom
      (fun _ hx => RingHom.mem_ker.mp (hk hx))), rfl⟩
  choose l hl using lift
  refine IsPushout.mk ⟨w⟩ ⟨PushoutCocone.IsColimit.mk w l ?_ hl ?_⟩
  · intro s
    apply reduction_ext p (R := R)
    change i.app R ≫ _ ≫ l s = i.app R ≫ s.inl
    rw [← Category.assoc, w, Category.assoc, hl, s.condition]
  · intro s f _ e
    exact reduction_ext p (R := S) (e.trans (hl s).symm)

/-- Ordinary arc descent survives reduction of the input rings modulo p. -/
public theorem ordinary_mod (p : ℕ)
    {F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (h : ArcOrdinary.Ordinary F) : ArcOrdinary.Ordinary (Sharp.modFunctor p ⋙ F) :=
  ordinary _ (reduction p) (fun a => mod_pushout p a) h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCechBase
