module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals
public import Masullo.PartII.Chapter3.Crystals.Examples.Prism
import Masullo.PartII.Chapter3.Crystals.Examples.Parameters
import Masullo.PartII.Chapter3.Crystals.Examples.Square
import Masullo.PartII.Chapter3.Crystals.Examples.Scalings

/-! Complete, Part II, Chapter 3.

ADIV v1, Example 4.1.3. Construction and obstruction for the two-dimensional torus. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open Module AddMonoidAlgebra
open scoped Pointwise
local notation "Λ" A:max => AddMonoidAlgebra A (ℤ × ℤ)

section
variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))}
  [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]
  {T : Cris S} {x y : T.Bˣ} {E : Crystal S} {u : Basis (Fin 2) T.B (E.value T)}

private theorem no_lift [IsAddTorsionFree T.B]
    (hc : B.prism.IsICrystalline) {t : B.ring} (hI : B.prism.I = Ideal.span {t^2})
    {ρ : S.R ≃+* Γ(B.scheme, C.U)}
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (B.ring ⧸ B.prism.I)) S.R) =
      openScalars B.toBase C.U)
    (hi : Function.Bijective T.augmentation)
    (h : Transport (Ideal.Quotient.mk B.prism.I t) x y E u)
    (ζ : T.B →+* Λ (B.ring ⧸ B.prism.I))
    (hζ : ∀ z, ζ (baseMap (B := B) T z) =
      algebraMap (B.ring ⧸ B.prism.I) _ (Ideal.Quotient.mk B.prism.I z))
    (hx : ζ x = single (1,0) 1) (hy : ζ y = single (0,1) 1)
    {K : Type} [CommRing K] [Algebra ℚ K] (β : B.ring →+* K) (a b : K)
    (ht : β t ^ 3 = 0) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (hne : β t ^ 2 * a * b ≠ 0) :
    ¬ ∃ F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory,
      Nonempty (AffineReduction (C := C) F ρ E) := by
  rintro ⟨F,⟨D⟩⟩
  choose v hv using fun j : C.V => (ρ.surjective.comp hi.2) j.val
  obtain ⟨m,n,l,he,hf⟩ := constraints hc hρ hi.1 h v hv F D
  let i := algebraMap K (Λ K)
  let φ := i.comp β
  obtain ⟨σ,τ,hs,hr,hs',hr',hcomm,hsx,hsy,hrx,hry,hcs,hcr⟩ := both a b ha hb
  obtain ⟨χ,hχ,hx',hy'⟩ := specialize B.prism.I t hI φ
  refine impossible hρ hi.1 hv he hf hI φ (i a) (i b) (single (1,0) 1) (single (0,1) 1)
    ?_ ?_ ?_ (χ.comp ζ) ?_ ?_ ?_ σ τ hs hr ?_ ?_ hcomm (hs' b)
    hsx hsy hrx hry (ct K) hcs hcr ?_
  · exact (map_pow i (β t) 3).symm.trans ((congrArg i ht).trans (map_zero _))
  · rw [← map_pow,ha,map_zero]
  · rw [← map_pow,hb,map_zero]
  · exact RingHom.ext fun z => (congrArg χ (hζ z)).trans (hχ z)
  · exact (congrArg χ hx).trans hx'
  · exact (congrArg χ hy).trans hy'
  · exact RingHom.ext fun z => hs' (β z)
  · exact RingHom.ext fun z => hr' (β z)
  · change ct K (i (β t) ^ 2 * i a * i b) ≠ 0
    rw [← map_pow, ← map_mul, ← map_mul]
    exact fun he => hne ((ct_base (β t ^ 2 * a * b)).symm.trans he)

end

section
variable (A : Type) [CommRing A]

private def torusBase : CrisBase (botDPRing A) where
  R := Λ A
  alg := inferInstanceAs (Algebra A (Λ A))
  extends_pd := by
    have he : (botDPRing A).ideal.map (algebraMap A (Λ A)) = ⊥ := Ideal.map_bot
    let δ : DividedPowers ((botDPRing A).ideal.map (algebraMap A (Λ A))) :=
      he.symm ▸ dividedPowersBot _
    exact ⟨δ,AffineCharts.isDPMorphism_bot (.of (Λ A) _ δ) _⟩

private def origin : Cris (torusBase A) where
  B := botDPRing (Λ A)
  alg := inferInstanceAs (Algebra A (Λ A))
  compatible := by
    let S := torusBase A
    obtain ⟨δ, hδ⟩ := S.extends_pd
    generalize hI : (botDPRing A).ideal.map (algebraMap (botDPRing A) S.R) = J at δ hδ
    have heq : (⊥ : Ideal S.R) + (botDPRing A).ideal.map (algebraMap (botDPRing A) S.R) = J := by
      rw [Ideal.add_eq_sup, bot_sup_eq, hI]
    clear hI
    subst J
    exact ⟨δ,hδ,AffineCharts.isDPMorphism_bot (.of S.R _ δ) (RingHom.id S.R)⟩
  augmentation := AlgHom.id A (Λ A)
  surjective := Function.surjective_id
  ker_eq := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  bounded := ⟨1,1,by
    rw [PNat.one_coe, DividedPowers.pdFiltration_one]
    exact Submodule.smul_bot' (M := Λ A) (R := Λ A) (((1 : ℕ) : Λ A))⟩

private theorem full_sections (G : GlobalPrism A) (U : (Spec (CommRingCat.of (Λ (A ⧸ G.I)))).Opens) (hU : U = ⊤) :
    let X := Spec (CommRingCat.of (Λ (A ⧸ G.I)))
    let f := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) (Λ (A ⧸ G.I))))
    ∃ ρ : Λ (A ⧸ G.I) ≃+* Γ(X, U), ρ.toRingHom.comp (algebraMap (A ⧸ G.I) (Λ (A ⧸ G.I))) = openScalars (G := G) f U ∧
      ρ.toRingHom = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (Λ (A ⧸ G.I)))).inv.hom := by
  subst U
  let X := Spec (CommRingCat.of (Λ (A ⧸ G.I)))
  have ht : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op ⊤) := rfl
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (Λ (A ⧸ G.I)))).commRingCatIsoToRingEquiv.symm, ?_, ?_⟩
  · dsimp only [openScalars]
    rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  · rw [ht, CategoryTheory.Functor.map_id]
    rfl

end


section
local notation "A" => PowerSeries (Localization.Away (2 : ℤ))
local notation "t₀" => (PowerSeries.X : A)

/-- Paper: Complete Example II.3.4.2.4, p. 185. Realize the logarithmic crystal and
exclude a lift by evaluating its putative cocycle on the two scalings. -/
public theorem realization (G : GlobalPrism A) (N : Normalization G)
    (hI : G.I = Ideal.span {t₀^2}) (hc : G.IsICrystalline) :
      let L := AddMonoidAlgebra (A ⧸ G.I) (ℤ × ℤ)
      let X := Spec (CommRingCat.of L)
      let f := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) L))
      ∃ hs : Smooth f, letI := hs
      ∃ (C : DiagonalChart f) (S : CrisBase (botDPRing (A ⧸ G.I)))
        (hS : Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R), letI := hS
      ∃ (ρ : S.R ≃+* Γ(X, C.U)) (ζ : S.R ≃+* L) (E : Crystal S) (T : Cris S),
        C.U = ⊤ ∧ ρ.toRingHom.comp (algebraMap (botDPRing (A ⧸ G.I)) S.R) = openScalars f C.U ∧
        ρ.toRingHom = (X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp ζ.toRingHom) ∧
        (∀ D : Cris S, Module.Finite D.B (E.value D) ∧ Module.Projective D.B (E.value D)) ∧
        Function.Bijective T.augmentation ∧
        (∃ (x y : T.Bˣ) (b : Module.Basis (Fin 2) T.B (E.value T)),
          ζ (T.augmentation x) = AddMonoidAlgebra.single (1,0) 1 ∧
          ζ (T.augmentation y) = AddMonoidAlgebra.single (0,1) 1 ∧
          let τ := algebraMap (botDPRing (A ⧸ G.I)) T.B (Ideal.Quotient.mk G.I t₀)
          let dlog := fun z : T.Bˣ => (↑z⁻¹ : T.B) • T.d (z : T.B)
          E.connection T (b 0) = τ • (b 1 ⊗ₜ[T.B] dlog y) ∧
          E.connection T (b 1) = τ • (b 0 ⊗ₜ[T.B] dlog x)) ∧
        ¬ ∃ F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory, Nonempty (AffineReduction F ρ E) := by
  intro L X f
  have : IsNoetherianRing A := N.noetherian
  have hs : Smooth f := smooth_torus (A ⧸ G.I)
  obtain ⟨C,hC⟩ := diagonalChart_exists (f := f) N ⊤ (isAffineOpen_top _)
  let S := torusBase (A ⧸ G.I)
  have hS : Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R :=
    inferInstanceAs (Algebra.FiniteType (A ⧸ G.I) L)
  obtain ⟨ρ,hρ,hres⟩ := full_sections A G C.U hC
  let T := origin (A ⧸ G.I)
  let x : T.Bˣ := mon (A ⧸ G.I) (1,0)
  let y : T.Bˣ := mon (A ⧸ G.I) (0,1)
  have hi : Function.Bijective T.augmentation := Function.bijective_id
  have ht : Ideal.Quotient.mk G.I t₀ ^ 2 = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨E,b,hf,h⟩ := crystal_exists (S := S) (T := T) (t := Ideal.Quotient.mk G.I t₀)
    ht x y hi.1
  refine ⟨hs,C,S,hS,ρ,RingEquiv.refl L,E,T,hC,hρ,hres,hf,hi,
    ⟨x,y,b,rfl,rfl,connection h hi.1⟩,?_⟩
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : IsAddTorsionFree T.B := laurent_torsionFree (A ⧸ G.I)
  obtain ⟨K,k,k',β,a,d,h₃,ha,hd,hne⟩ := parameters
  exact no_lift (B := N.space f) (C := C) (S := S) (T := T)
    (t := t₀) (ρ := ρ) hc hI hρ hi h (RingHom.id L) (fun _ => rfl)
    rfl rfl β a d h₃ ha hd hne

end
end Masullo.ADIV.Torus
