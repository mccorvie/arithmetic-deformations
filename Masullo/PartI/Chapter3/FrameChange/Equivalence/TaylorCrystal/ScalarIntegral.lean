module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FixedDescent

/-! Complete I.3.5.7. Approximation on the actual third chart at
arbitrary powers of p and h. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (E : MixedTriple F G H p)

local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S D(R) h}) D(R)
local notation "J(" R ")" => Ideal.span {(p : D(R)),algebraMap S D(R) h}
local notation "B(" R ")" => AdicCompletion (J(R)) D(R)

/-- Joint-adic density at the third endpoint, before applying the
arithmetic diagonal. The order in each of the two variables is arbitrary. -/
theorem fixed_approx (z : E.test.B) (hz : E.Fixed z) (n m : ℕ) :
    ∃ v : Ah(R), z - E.right v ∈ Ideal.span {(p : E.test.B)} ^ n ⊔
      Ideal.span {E.test.q - 1} ^ m := by
  obtain ⟨C⟩ := chart_exists (p := p) H
  obtain ⟨f,hf,w,hw⟩ := chart_descends E C z hz
  let g := f.comp C.ring.toRingHom
  let u := algebraMap D(R) B(R)
  have coeff (x : D(R)) : (g.comp u) x = E.right (algebraMap D(R) Ah(R) x) :=
    (congrArg f (C.coeff x).symm).trans (RingHom.congr_fun hf _)
  have hh : (g.comp u) (algebraMap S D(R) h) = E.test.q - 1 := by
    rw [coeff,← IsScalarTower.algebraMap_apply]
    change E.right (algebraMap S Ah(R) (Polynomial.X - 1)) = _
    rw [map_sub,map_one,map_sub,map_one,E.bc.second]
  have fg : (J(R)).FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg (n+m) (C.ring.symm w)
  have hu : g (C.ring.symm w) = z := (congrArg f (C.ring.apply_symm_apply w)).trans hw
  have hy := Ideal.mem_map_of_mem g hx
  change g (_ - u x) ∈ Ideal.map g (Ideal.map u ((J(R)) ^ (n+m))) at hy
  rw [map_sub,hu,← RingHom.comp_apply,coeff,Ideal.map_map,Ideal.map_pow,
    Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,hh,
    Ideal.span_insert] at hy
  exact ⟨_,Ideal.sup_pow_add_le_pow_sup_pow hy⟩

/-- Paper: Complete I.3.5.7, pp. 112–115. Integral scalar descent on the
mixed triple, at every prime and every finite precision. -/
theorem scalar_integral (m : ℕ) : E.Descends m :=
  E.descends_of_congr m fun z hz => fixed_approx E z hz _ _

end Masullo.ADII.Scholze.TaylorCrystal
