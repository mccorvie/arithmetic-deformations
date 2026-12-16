module

public import Masullo.AppendixA.Relative.Construction.IntegralJets

/-! Complete A.7.3.6, p. 578. The rational ordered map takes values
in the m!-localized lattice. No degree-dependent localization is used. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory Hab RelativeNerve
open RelativeTotal RelativeTotal.Precision
open scoped TensorProduct Simplicial
open RelFrame.Precision (gen)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
variable {B D : Type} [CommRing B] [CommRing D] {m : ℕ}
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n

/-- The actual map to rational forms lands in the image of the map of
coefficient modules from B whenever m! is invertible there and hᵐ=0. -/
theorem forms_integral (f : (A) →+* B) (b : B →+* D) (q : ℚ →+* D)
    (hs : IsUnit (m.factorial : B)) (hm : f hA ^ m = 0)
    (hf : IsNilpotent ((b.comp f) hA)) (n : ℕ) (z : ((expandedNerve F).obj E).obj ⦋n⦌) :
    ∃ y, lower (f.comp (constIncl R)) b ((b.comp f).comp (constIncl R)) rfl X[n] y =
      forms F E (b.comp f) q hf n z := by
  obtain ⟨T, _, _, _, _, u, l, hu, hsq, hl⟩ := jet_vertices E n
  let a := f.comp (constIncl R)
  let a' := (b.comp f).comp (constIncl R)
  let := a.toAlgebra
  let := a'.toAlgebra
  let j : T →ₐ[R] B ⊗[R] T := Algebra.TensorProduct.includeRight
  let j' : T →ₐ[R] D ⊗[R] T := Algebra.TensorProduct.includeRight
  let k := (algebraMap D (D ⊗[R] T)).comp (b.comp f)
  let L : B ⊗[R] T →ₗ[B] ↥((ModuleCat.extendScalars a).obj X[n]) :=
    ((ModuleCat.extendScalars a).map l).hom
  let L' : D ⊗[R] T →ₗ[D] ↥((ModuleCat.extendScalars a').obj X[n]) :=
    ((ModuleCat.extendScalars a').map l).hom
  let := ((algebraMap D (D ⊗[R] T)).comp q).toAlgebra
  obtain ⟨ψ,hψ,hj,hL⟩ := jet_change a b a' rfl X[n] l
  obtain ⟨w,hw,_,hwv⟩ := jet_points u f hu ⟨m,hm⟩
  obtain ⟨v,hv,h₀,hvv⟩ := jet_points u (b.comp f) hu hf
  obtain ⟨g,hg,hp⟩ := exists_evaluation F v
  have he (V : generators F E) : poly F v V = ψ.comp (poly F w V) := by
    refine poly_map F w v ψ (fun s => ?_) (fun i x => ?_) V
    · rw [hv, hw]
      exact (hψ _).symm
    · rw [hvv, hwv]
      exact (hj _).symm
  have hi : g z ∈ ψ.range := by
    refine nerve F w ?_ (m := m) ?_ ?_ g ψ hg ?_ z
    · intro i x
      rw [hwv, hwv, ← map_sub, ← map_pow, hsq, map_zero]
    · simpa only [map_natCast] using hs.map (algebraMap B (B ⊗[R] T))
    · rw [hw, RingHom.comp_apply, ← map_pow, hm, map_zero]
    · intro V x
      rw [hp, he, RingHom.comp_apply]
  obtain ⟨y,hy⟩ := hi
  refine ⟨L y, (hL y).trans ?_⟩
  change L' (ψ y) = _
  rw [hy]
  let : Module ℚ ((ModuleCat.extendScalars a').obj X[n]) := Module.compHom _ q
  refine word_ext F (L'.toAddMonoidHom.comp g.toAddMonoidHom)
    (forms F E (b.comp f) q hf n) (bounded_comp F hg L'.toAddMonoidHom)
    (forms_bounded F E _ q hf n) ?_ z
  intro r x
  change L' (g _) = _
  have hsc := evaluation_scalars F v k hv h₀ g hp
  rw [evaluation_word F v g hp, hsc, forms_word]
  have hvx : ∏ i, v.v i (x i).prod = j' (∏ i, u i (x i).prod) := by
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => hvv i _)
  rw [hvx]
  refine (congrArg L' (Algebra.smul_def ((b.comp f) r) _).symm).trans ?_
  have hb (t : T) : L' (j' t) = gen a' X[n] (l t) := rfl
  rw [map_smul, hb, hl]

end Masullo.ADI.Scholze.Construction.IntegralOrbit
