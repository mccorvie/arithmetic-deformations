module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalEta
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeBockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaProjection
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete I.3.1.3.1. A comparison at a cyclotomic point transfers to the
specialized décalage for either allowed parameter. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits HomologicalComplex PrimeBockstein
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))

/-- Paper: Complete, Theorem I.3.1.3.1, pp. 76–78. The normalized comparison
passes a quasi-isomorphism on the raw fibre through either décalage. -/
theorem eta_of_raw {m : ℕ} [NeZero m] (hm : 1 < m)
    {c : S} (hc : IsCyclOrQInt m c)
    {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    [K.IsStrictlySupported upN]
    (hK : ∀ i, IsSMulRegular (K.X i) t[c]) (hL : ∀ i, IsSMulRegular (L.X i) t[c])
    (hK' : ∀ i, IsSMulRegular (K.X i) t[cycl m]) (hL' : ∀ i, IsSMulRegular (L.X i) t[cycl m])
    (u : K ⟶ L) (hu : QuasiIso (G[m].map u)) :
    QuasiIso (G[m].map (NaturalEta.lift t[c] hK hL u)) := by
  obtain ⟨b, h, hb, -⟩ := eta_projection_factor hm hc
  obtain ⟨π, hπ, ep⟩ := cyclotomic_eta_projection hm h hb K hK hK'
  obtain ⟨ρ, hρ, er⟩ := cyclotomic_eta_projection hm h hb L hL hL'
  let v := NaturalEta.lift t[c] hK hL u
  let e := bocksteinIsoOfQuasiIso t[cycl m] hK' hL' (zetaHom m) (zetaHom_flat_factor hm) u hu
  have comm : G[m].map v ≫ ρ = π ≫ e.hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : ∃ n : ℕ, (n : ℤ) = i
    · obtain ⟨n, rfl⟩ := hi
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      obtain ⟨y, hy, ey⟩ := ep n x
      obtain ⟨z, hz, ez⟩ := er n ((v.f n).hom x)
      have hzy : z.val = u.f n y.val := by
        rw [hy]
        exact hz.trans (NaturalEta.lift_val t[c] hK hL u n x)
      have he := (congrArg (e.hom.f n).hom ey).trans
        (bocksteinIsoOfQuasiIso_hom_tmul t[cycl m] hK' hL' (zetaHom m)
          (zetaHom_flat_factor hm) u hu n (evalZeta m b ^ n) y z hzy)
      exact ez.trans he.symm
    · have := ModuleCat.subsingleton_of_isZero
        (K.isZero_X_of_isStrictlySupported upN i (fun n hn => hi ⟨n, hn⟩))
      have hz : IsZero ((decalage t[c] K hK).X i) := by
        rw [decalage_X]
        exact ModuleCat.isZero_iff_subsingleton.mpr
          (inferInstanceAs (Subsingleton (decalageCycles t[c] K i)))
      exact ((ModuleCat.extendScalars (zetaHom m)).map_isZero hz).eq_of_src _ _
  apply (quasiIso_iff_comp_right (G[m].map v) ρ).mp
  rw [comm]
  infer_instance

end Masullo.ADII.Hab.Original
