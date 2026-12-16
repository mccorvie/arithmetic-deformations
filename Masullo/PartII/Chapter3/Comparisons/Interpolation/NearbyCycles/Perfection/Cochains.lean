module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Cone

/-! Complete II.3.8.4.1. The comparison of alternating fibres is detected by
a three-term exact sequence at each simplex. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory CochainComplex PrimeComparison PrimeComparison.FiniteFixed
open PrimeComparison.ArtinSchreier
open scoped Simplicial
universe u

private theorem transport {A B A' B' : AddCommGrpCat.{u}} (a : A' ≅ A) (b : B' ≅ B)
    (φ : A ⟶ A) (ψ : B ⟶ B) (f : A ⟶ B)
    (h : Row (fun x => x - φ x) (fun y => y - ψ y) f) :
    Row (fun x => x - (a.hom ≫ φ ≫ a.inv) x) (fun y => y - (b.hom ≫ ψ ≫ b.inv) y)
      (a.hom ≫ f ≫ b.inv) := by
  have ha := (AddCommGrpCat.mono_iff_injective a.hom).mp inferInstance
  have hb := (AddCommGrpCat.mono_iff_injective b.hom).mp inferInstance
  constructor
  · intro y
    obtain ⟨x,z,hz⟩ := h.last (b.hom y)
    refine ⟨a.inv x,b.inv z,hb ?_⟩
    simpa only [AddCommGrpCat.comp_apply,map_add,map_sub,Iso.inv_hom_id_apply] using hz
  · intro x y he
    have ht := congrArg b.hom he
    simp only [AddCommGrpCat.comp_apply,map_sub,Iso.inv_hom_id_apply] at ht
    obtain ⟨z,hx,hy⟩ := h.middle _ _ ht
    refine ⟨a.inv z,ha ?_,hb ?_⟩
    · simpa only [AddCommGrpCat.comp_apply,map_sub,Iso.inv_hom_id_apply] using hx
    · simpa only [AddCommGrpCat.comp_apply,Iso.inv_hom_id_apply] using hy
  · intro x h₁ h₂
    apply ha
    rw [map_zero]
    apply h.first
    · simpa only [AddCommGrpCat.comp_apply,map_sub,Iso.inv_hom_id_apply,map_zero] using
        congrArg a.hom h₁
    · simpa only [AddCommGrpCat.comp_apply,Iso.inv_hom_id_apply,map_zero] using
        congrArg b.hom h₂

private theorem extend {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (φ : K ⟶ K) (ψ : L ⟶ L) (f : K ⟶ L)
    (h : ∀ i, Row (fun x => x - φ.f i x) (fun y => y - ψ.f i y) (f.f i)) (j : ℤ) :
    let e := ComplexShape.embeddingUpNat
    Row (fun x => x - (HomologicalComplex.extendMap φ e).f j x)
      (fun y => y - (HomologicalComplex.extendMap ψ e).f j y)
      ((HomologicalComplex.extendMap f e).f j) := by
  intro e
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [HomologicalComplex.extendMap_f _ e (i := i) rfl]
    exact transport _ _ _ _ _ (h i)
  · have hz (C : CochainComplex AddCommGrpCat.{u} ℕ) : Subsingleton ((C.extend e).X j) :=
      AddCommGrpCat.subsingleton_of_isZero
        (C.isZero_extend_X e j (fun i hi => hj ⟨i, hi⟩))
    have := hz K
    have := hz L
    exact ⟨fun _ => ⟨0,0,Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩,fun _ _ _ => Subsingleton.elim _ _⟩

local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat

variable {X Y : CosimplicialObject CommRingCat.{u}}

/-- Descent criterion before reducing modulo the prime, for arbitrary equivariant diagrams. -/
theorem quasiIso_cochains (φ : X ⟶ X) (ψ : Y ⟶ Y) (f : X ⟶ Y)
    (h : cochains.map φ ≫ cochains.map f = cochains.map f ≫ cochains.map ψ)
    (hr : ∀ a, Row (fun x => x - (φ.app a).hom x) (fun y => y - (ψ.app a).hom y)
      (f.app a).hom) :
    QuasiIso (fibreMap (cochains.map φ) (cochains.map ψ) (cochains.map f) h) :=
  quasiIso_fibreMap _ _ _ h
    (extend ((Alt).map (Functor.whiskerRight φ U)) ((Alt).map (Functor.whiskerRight ψ U))
      ((Alt).map (Functor.whiskerRight f U)) (fun i => hr ⦋i⦌))

/-- Apply the row criterion to the original strict mod-p Artin–Schreier comparison. -/
theorem quasiIso_alternatingFibre (p : Nat.Primes) (f : X ⟶ Y)
    (h : ∀ a, Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val)
      (((reduced p).map f).app a).hom) :
    QuasiIso ((alternatingFibre p).map f) :=
  quasiIso_cochains (power p X) (power p Y) ((reduced p).map f) (powerMap_naturality p f) h

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
