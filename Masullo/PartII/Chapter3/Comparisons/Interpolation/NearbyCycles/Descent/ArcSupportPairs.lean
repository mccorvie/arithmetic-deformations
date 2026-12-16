module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportProduct
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! Complete II.3.8.4.1. A product factor on which the restriction map is
invertible contributes nothing to its kernel. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Limits HomologicalComplex

variable {K F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- A complex separates the two factors of a product, degree by degree. -/
@[expose] public def Pairs (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (n : ℕ), Function.Bijective
    (fun x ↦ ((F.map (CommRingCat.ofHom (RingHom.fst A B))).f n x,
              (F.map (CommRingCat.ofHom (RingHom.snd A B))).f n x))

private theorem nat_apply (f : F ⟶ G) {A B : CommRingCat.{u}} (a : A ⟶ B)
    (n : ℕ) (x : (F.obj A).X n) :
    (f.app B).f n ((F.map a).f n x) = (G.map a).f n ((f.app A).f n x) :=
  DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom (t.f n)) (f.naturality a)) x

private theorem paired_kernel (k : K ⟶ F) (s : F ⟶ G) (w : k ≫ s = 0)
    (hs : (ShortComplex.mk k s w).ShortExact) (hf : Pairs F) (hg : Pairs G)
    (A B : Type u) [CommRing A] [CommRing B] (hb : IsIso (s.app (CommRingCat.of B))) (n : ℕ) :
    Function.Bijective ((K.map (CommRingCat.ofHom (RingHom.fst A B))).f n) := by
  let a := CommRingCat.ofHom (RingHom.fst A B)
  let b := CommRingCat.ofHom (RingHom.snd A B)
  have hshort (R : CommRingCat.{u}) := (hs.map_of_exact ((evaluation _ _).obj R)).map_of_exact
    (HomologicalComplex.eval _ (.up ℕ) n)
  have hi (R : CommRingCat.{u}) : Function.Injective ((k.app R).f n) :=
    (AddCommGrpCat.mono_iff_injective _).mp (hshort R).mono_f
  have hz (R : CommRingCat.{u}) (x : (K.obj R).X n) :
      (s.app R).f n ((k.app R).f n x) = 0 :=
    DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom ((t.app R).f n)) w) x
  have he (R : CommRingCat.{u}) (x : (F.obj R).X n) (hx : (s.app R).f n x = 0) :
      ∃ y, (k.app R).f n y = x :=
    (ShortComplex.ab_exact_iff _).mp (hshort R).exact _ hx
  constructor
  · intro x y h
    apply hi
    apply (hf A B n).injective
    apply Prod.ext
    · exact (nat_apply k a n x).symm.trans
        ((congrArg ((k.app _).f n) h).trans (nat_apply k a n y))
    · apply (AddCommGrpCat.mono_iff_injective ((s.app (CommRingCat.of B)).f n)).mp
        inferInstance
      change (s.app _).f n ((F.map b).f n _) = (s.app _).f n ((F.map b).f n _)
      rw [nat_apply, nat_apply, hz, hz]
  · intro x
    obtain ⟨u, hu⟩ := (hf A B n).surjective ((k.app _).f n x, 0)
    have ha : (F.map a).f n u = (k.app _).f n x := congrArg Prod.fst hu
    have hb' : (F.map b).f n u = 0 := congrArg Prod.snd hu
    have hu' : (s.app _).f n u = 0 := by
      apply (hg A B n).injective
      apply Prod.ext
      · change (G.map a).f n _ = (G.map a).f n 0
        rw [← nat_apply, ha, hz, map_zero]
      · change (G.map b).f n _ = (G.map b).f n 0
        rw [← nat_apply, hb', map_zero, map_zero]
    obtain ⟨y, hy⟩ := he _ u hu'
    exact ⟨y, hi _ ((nat_apply k a n y).trans (by rw [hy, ha]))⟩

variable (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

private theorem away_pairs (hf : Pairs F) : Pairs (away p ⋙ F) := by
  intro A B _ _ n
  let A' := Localization.Away (p : A)
  let B' := Localization.Away (p : B)
  let f := pair p A B
  have : IsIso f := pair_iso p A B
  have hi : Function.Bijective ((F.map f).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have fst := congrArg (fun t ↦ t.f n) (F.map_comp f (CommRingCat.ofHom (RingHom.fst A' B')))
  have snd := congrArg (fun t ↦ t.f n) (F.map_comp f (CommRingCat.ofHom (RingHom.snd A' B')))
  change Function.Bijective (fun x ↦
    ((F.map (f ≫ CommRingCat.ofHom (RingHom.fst A' B'))).f n x,
     (F.map (f ≫ CommRingCat.ofHom (RingHom.snd A' B'))).f n x))
  simp only [fst, snd]
  exact (hf A' B' n).comp hi

/-- A product factor on which p is invertible disappears from the
complex with support in the special fibre. -/
public theorem drop_unit (hf : Pairs F) (he : ∀ R, Epi ((restriction p F).app R))
    (A B : Type u) [CommRing A] [CommRing B] (hu : IsUnit (p : B)) :
    IsIso ((supported p F).map (CommRingCat.ofHom (RingHom.fst A B))) := by
  have hi : IsIso ((restriction p F).app (CommRingCat.of B)) := by
    have := iso_away p B hu
    change IsIso (F.map ((toAway p).app (CommRingCat.of B)))
    infer_instance
  have h (n : ℕ) : IsIso (((supported p F).map (CommRingCat.ofHom (RingHom.fst A B))).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (paired_kernel
      (kernel.ι (restriction p F)) (restriction p F) (kernel.condition _)
      (supported_exact p F he) hf (away_pairs p F hf) A B hi n)
  exact HomologicalComplex.Hom.isIso_of_components _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
