module

public import Masullo.PartIV.Chapter2.ModuliExamples
public import Masullo.PartIV.Chapter2.ModuliLocalConditions
import Masullo.PartIV.Chapter2.ModuliFunctor_Imports

/-! Complete IV.2.2 (pp. 413–416). The moduli functor and its non-vacuity witnesses. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped DualNumber TensorProduct

/-! ### Joint-hypothesis non-vacuity and non-degeneracy witness (0-sorry) -/

section NonVacuityWitness

section DescentWitnesses

variable (F R : Type*) [Field F] [NumberField F] [CommRing R] [Algebra (𝓞 F) R]

private theorem selfDescentProjections :
    descentP1 F R R = descentP2 F R R := by
  ext x
  change x ⊗ₜ[R] (1 : R) = (1 : R) ⊗ₜ[R] x
  calc
    x ⊗ₜ[R] (1 : R) = (x • (1 : R)) ⊗ₜ[R] (1 : R) := by rw [smul_eq_mul, mul_one]
    _ = (1 : R) ⊗ₜ[R] (x • (1 : R)) := (TensorProduct.tmul_smul _ _ _).symm
    _ = (1 : R) ⊗ₜ[R] x := by rw [smul_eq_mul, mul_one]

private theorem selfDescentCocycle {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {M : Type*} [AddCommGroup M] [Module A M]
    {p₁ p₂ : A →+* B} {p₁₂ p₁₃ p₂₃ : B →+* C}
    (h : p₁ = p₂) (h₁ : p₁₂.comp p₁ = p₁₃.comp p₁)
    (h₂ : p₁₂.comp p₂ = p₂₃.comp p₁) (h₃ : p₁₃.comp p₂ = p₂₃.comp p₂) :
    let e := PullbackModule.congr h M
    let E (f f' : A →+* B) (k k' : B →+* C) (hk : k.comp f = k'.comp f') :=
      ((PullbackModule.compEquiv f k M).trans (PullbackModule.congr hk M)).trans
        (PullbackModule.compEquiv f' k' M).symm
    ((PullbackModule.mapEquiv p₁₂ e).trans (E p₂ p₁ p₁₂ p₂₃ h₂)).trans
      (PullbackModule.mapEquiv p₂₃ e) =
    ((E p₁ p₁ p₁₂ p₁₃ h₁).trans (PullbackModule.mapEquiv p₁₃ e)).trans
      (E p₂ p₂ p₁₃ p₂₃ h₃) := by
  dsimp only
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  induction m using PullbackModule.inductionOn with
  | tmul b x =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      PullbackModule.congr_tmul, PullbackModule.compEquiv_tmul, PullbackModule.compEquiv_symm_tmul,
      one_mul, mul_one, map_one]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add] at hx hy ⊢
    rw [hx, hy]

section Transport
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {R S : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {f k : R →ₐ[𝓞 F] S}

private theorem shtukaEqToHom (X : Shtuka G R 1) (h : f = k) :
    (eqToHom (congrArg (fun b => (Shtuka.pullback G b 1).obj X) h)).toLinearEquiv =
      PullbackModule.congr (congrArg (GlobalDisc.baseChange F H) h) X.carrier := by
  subst k
  rw [eqToHom_refl]
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  exact (PullbackModule.congr_tmul rfl 1 m).symm

private theorem adicEqToHom (X : AdicShtuka G R 1) (h : f = k) :
    (eqToHom (congrArg (fun b => (AdicShtuka.pullback G b 1).obj X) h)).toLinearEquiv =
      PullbackModule.congr (congrArg (GlobalDisc.baseChange F H) h) X.carrier := by
  subst k
  rw [eqToHom_refl]
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  exact (PullbackModule.congr_tmul rfl 1 m).symm

private theorem fixedEqToHom (X : FixedShtuka G R 1) (h : f = k) :
    (eqToHom (congrArg (fun b => (FixedShtuka.pullback G b 1).obj X) h)).hom =
      PullbackModule.congr (congrArg (FixedGlobalDisc.baseChange F H) h) X.obj.carrier := by
  subst k
  rw [eqToHom_refl]
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  exact (PullbackModule.congr_tmul rfl 1 m).symm
end Transport

section Examples
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (G : IntegralModel c)

private theorem shtukaIdentityDescent :
    Nonempty (ShtukaDescentDatum.{0, 0, 0, 0, 0} G (𝓞 ℚ) (𝓞 ℚ) 1) := by
  let X := trivialShtuka G (𝓞 ℚ) 1
  have h := selfDescentProjections ℚ (𝓞 ℚ)
  refine ⟨⟨X, eqToHom (congrArg (fun b => (Shtuka.pullback G b 1).obj X) h), ?_⟩⟩
  rw [shtukaEqToHom G X h]
  exact selfDescentCocycle (congrArg (GlobalDisc.baseChange ℚ ℚ) h) _ _ _
private theorem adicIdentityDescent :
    Nonempty (AdicShtukaDescentDatum.{0, 0, 0, 0, 0} G (𝓞 ℚ) (𝓞 ℚ) 1) := by
  let X := trivialAdicShtuka G (𝓞 ℚ) 1
  have h := selfDescentProjections ℚ (𝓞 ℚ)
  refine ⟨⟨X, eqToHom (congrArg (fun b => (AdicShtuka.pullback G b 1).obj X) h), ?_⟩⟩
  rw [adicEqToHom G X h]
  exact selfDescentCocycle (congrArg (GlobalDisc.baseChange ℚ ℚ) h) _ _ _
private theorem fixedIdentityDescent :
    Nonempty (FixedShtukaDescentDatum.{0, 0, 0, 0, 0} G ℚ ℚ 1) := by
  let X := fixedTrivialLine G ℚ
  have h := selfDescentProjections ℚ ℚ
  refine ⟨⟨X, eqToHom (congrArg (fun b => (FixedShtuka.pullback G b 1).obj X) h), ?_⟩⟩
  rw [fixedEqToHom G X h]
  exact selfDescentCocycle (congrArg (FixedGlobalDisc.baseChange ℚ ℚ) h) _ _ _
end Examples


private theorem globalDiscIdentityEqualizer :
    IsEqualizerRingSeq (GlobalDisc.baseChange ℚ ℚ (descentMap ℚ (𝓞 ℚ) (𝓞 ℚ)))
      (GlobalDisc.baseChange ℚ ℚ (descentP1 ℚ (𝓞 ℚ) (𝓞 ℚ)))
      (GlobalDisc.baseChange ℚ ℚ (descentP2 ℚ (𝓞 ℚ) (𝓞 ℚ))) := by
  have h : descentMap ℚ (𝓞 ℚ) (𝓞 ℚ) = AlgHom.id _ _ := by
    ext
  rw [h, GlobalDisc.baseChange_id, selfDescentProjections]
  exact ⟨Function.injective_id, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩

private theorem localDiscIdentityEqualizer (w : HeightOneSpectrum (𝓞 ℚ)) :
    IsEqualizerRingSeq (LocalDisc.baseChange ℚ ℚ w (descentMap ℚ (𝓞 ℚ) (𝓞 ℚ)))
      (LocalDisc.baseChange ℚ ℚ w (descentP1 ℚ (𝓞 ℚ) (𝓞 ℚ)))
      (LocalDisc.baseChange ℚ ℚ w (descentP2 ℚ (𝓞 ℚ) (𝓞 ℚ))) := by
  have h : descentMap ℚ (𝓞 ℚ) (𝓞 ℚ) = AlgHom.id _ _ := by ext
  rw [h, LocalDisc.baseChange_id, selfDescentProjections]
  exact ⟨Function.injective_id, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩

private theorem fixedGlobalIdentityEqualizer :
    IsEqualizerRingSeq (FixedGlobalDisc.baseChange ℚ ℚ (descentMap ℚ ℚ ℚ))
      (FixedGlobalDisc.baseChange ℚ ℚ (descentP1 ℚ ℚ ℚ))
      (FixedGlobalDisc.baseChange ℚ ℚ (descentP2 ℚ ℚ ℚ)) := by
  have h : descentMap ℚ ℚ ℚ = AlgHom.id _ _ := by
    apply AlgHom.ext
    exact Algebra.algebraMap_self_apply
  have hid : FixedGlobalDisc.baseChange ℚ ℚ (AlgHom.id (𝓞 ℚ) ℚ) =
      RingHom.id (FixedGlobalDisc ℚ ℚ ℚ) := by
    apply RingHom.ext
    intro x
    change (Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) (PowerSeries (𝓞 ℚ)))
      (AlgHom.id (𝓞 ℚ) ℚ)) x = x
    exact DFunLike.congr_fun Algebra.TensorProduct.map_id x
  rw [h, hid, selfDescentProjections]
  exact ⟨Function.injective_id, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩

end DescentWitnesses

section
variable {A B : Type*} [CommRing A] [CommRing B] {M : Type*} [AddCommGroup M] [Module A M]

private theorem tensorGenerator (f : A →+* B) (e : M)
    (h : ∀ m, ∃ a : A, m = a • e) (z : PullbackModule f M) :
    ∃ b : B, z = b • PullbackModule.tmul f 1 e := by
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    obtain ⟨a, rfl⟩ := h m
    exact ⟨b * f a, by rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, mul_one]⟩
  | add m n hm hn =>
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, rfl⟩ := hn
    exact ⟨a + b, (add_smul ..).symm⟩

private theorem linearMap_eq_on_generator {N : Type*} [AddCommGroup N] [Module A N]
    (f g : M →ₗ[A] N) {e : M} (h : ∀ m, ∃ a : A, m = a • e)
    (he : f e = g e) : f = g := by
  ext m
  obtain ⟨a, rfl⟩ := h m
  rw [map_smul, map_smul, he]

private theorem freeLineGenerator (m : Fin 1 → A) : ∃ a : A, m = a • (1 : Fin 1 → A) := by
  refine ⟨m 0, ?_⟩
  ext i
  fin_cases i
  simp

private theorem piEquiv_one (f : A →+* B) :
    PullbackModule.piEquiv f 1 (PullbackModule.tmul f 1 (1 : Fin 1 → A)) = 1 := by
  ext i
  simp only [PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]

private theorem piEquiv_symm_one (f : A →+* B) :
    (PullbackModule.piEquiv f 1).symm 1 = PullbackModule.tmul f 1 (1 : Fin 1 → A) :=
  (PullbackModule.piEquiv f 1).symm_apply_eq.mpr (piEquiv_one f).symm

end

section
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {R S : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (f : R →ₐ[𝓞 F] S)

private def trivialAdicPullback :
    AdicShtukaEquiv ((AdicShtuka.pullback G f 1).obj (trivialAdicShtuka G R 1))
      (trivialAdicShtuka G S 1) where
  toLinearEquiv := PullbackModule.piEquiv (GlobalDisc.baseChange F H f) 1
  comm v w hw := by
    refine linearMap_eq_on_generator _ _ (tensorGenerator _ _
      (tensorGenerator (GlobalDisc.baseChange F H f) (1 : Fin 1 → GlobalDisc F H R)
        freeLineGenerator)) ?_
    let b := GlobalDisc.baseChange F H f
    let l (n : ℕ) := legMap G (canonicalLocalGround g hw) S
      (algebraMap (LocalDisc F H w S) (AdicLocalRing G v w S)) n
    let z := PullbackModule.tmul (l 1) 1 (PullbackModule.tmul b 1 (1 : Fin 1 → GlobalDisc F H R))
    let lR (n : ℕ) := legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) n
    change ((PullbackModule.piEquiv (l 1) 1).trans (PullbackModule.piEquiv (l 0) 1).symm)
      (PullbackModule.map (l 1) (PullbackModule.piEquiv b 1).toLinearMap z) =
      PullbackModule.map (l 0) (PullbackModule.piEquiv b 1).toLinearMap
        (AdicShtuka.pullbackComp G f hw
          ((PullbackModule.piEquiv (lR 1) 1).trans (PullbackModule.piEquiv (lR 0) 1).symm) z)
    simp only [z, l, lR, b, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
      AdicShtuka.pullbackComp, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul,
      map_one, mul_one, piEquiv_one, piEquiv_symm_one]


private def trivialPuncturedPullback :
    ShtukaEquiv ((Shtuka.pullback G f 1).obj (trivialShtuka G R 1))
      (trivialShtuka G S 1) where
  toLinearEquiv := PullbackModule.piEquiv (GlobalDisc.baseChange F H f) 1
  comm v w hw j := by
    refine linearMap_eq_on_generator _ _ (tensorGenerator _ _ (tensorGenerator _ _
      (tensorGenerator (GlobalDisc.baseChange F H f) (1 : Fin 1 → GlobalDisc F H R)
        freeLineGenerator))) ?_
    let b := GlobalDisc.baseChange F H f
    let d := globalToPuncturedDisc G v w S j
    let k := puncturedDiscFrob G S (canonicalLocalGround g hw) j
    let i := globalToPuncturedDisc G v w S (j + 1)
    let z := PullbackModule.tmul k 1 (PullbackModule.tmul d 1
      (PullbackModule.tmul b 1 (1 : Fin 1 → GlobalDisc F H R)))
    change trivialRankEdge G S (canonicalLocalGround g hw) 1 j
      (PullbackModule.map k (PullbackModule.map d (PullbackModule.piEquiv b 1).toLinearMap) z) =
      PullbackModule.map i (PullbackModule.piEquiv b 1).toLinearMap
        (Shtuka.pullbackEdge G f hw j (trivialRankEdge G R (canonicalLocalGround g hw) 1 j) z)
    simp only [z, d, k, i, b, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
      Shtuka.pullbackEdge, trivialRankEdge, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul,
      map_one, mul_one, piEquiv_one, piEquiv_symm_one]


end

section
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {R : Type*} [CommRing R] [Algebra (𝓞 F) R]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

private theorem fixedUnitIdentifies (x : PunctureIndex F H) :
    FixedShtuka.IdentifiesLattices (fixedTrivialLine G R) x := by
  let P := FixedDivisionDisc G x.v x.w R (x.level + 1)
  let Q := FixedPuncturedDisc G x.v x.w R (x.level + 1)
  let i := fixedGlobalToDivisionDisc G x.v x.w R (x.level + 1)
  let s := (fixedDivisionDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level).comp
    (fixedGlobalToDivisionDisc G x.v x.w R x.level)
  let ι := algebraMap P Q
  have hs : ι.comp s = (fixedShtukaDiagram G R).sMap x := by
    apply RingHom.ext
    intro a
    exact (fixedPuncturedDiscFrob_algebraMap G x.v x.w R (canonicalLocalGround g x.liesOver) x.level
      (fixedGlobalToDivisionDisc G x.v x.w R x.level a)).symm
  have hi : ι.comp i = (fixedShtukaDiagram G R).iMap x := rfl
  refine ⟨(PullbackModule.piEquiv s 1).trans (PullbackModule.piEquiv i 1).symm, hs, hi, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  refine linearMap_eq_on_generator _ _ (tensorGenerator ((fixedShtukaDiagram G R).sMap x)
    (1 : Fin 1 → FixedGlobalDisc F H R) freeLineGenerator) ?_
  let M := Fin 1 → FixedGlobalDisc F H R
  let z : PullbackModule ((fixedShtukaDiagram G R).sMap x) M :=
    PullbackModule.tmul ((fixedShtukaDiagram G R).sMap x) 1 1
  change ((PullbackModule.congr hs M).symm.trans
      ((PullbackModule.compEquiv s ι M).symm.trans
        ((PullbackModule.mapEquiv ι ((PullbackModule.piEquiv s 1).trans
          (PullbackModule.piEquiv i 1).symm)).trans
            ((PullbackModule.compEquiv i ι M).trans (PullbackModule.congr hi M))))) z =
    (fixedShtukaDiagram G R).matrixCompEquiv 1 (fun _ => 1) x z
  simp only [z, M, LinearEquiv.trans_apply, PullbackModule.congr_symm,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.compEquiv_tmul,
    PullbackModule.mapEquiv_tmul, piEquiv_one, piEquiv_symm_one, map_one, mul_one,
    ModuliDiagram.matrixCompEquiv]
  exact (piEquiv_symm_one ((fixedShtukaDiagram G R).iMap x)).symm
end

private theorem firstQuotNontrivial {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal)
    (hNorm : v.asIdeal.absNorm = 2) :
    Nontrivial (LocalDiscQuot G v v (𝓞 ℚ) 0 1) := by
  obtain ⟨P, u, _, hei, hdeg, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw 0
  have hp : P.coeff 0 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) :=
    hei.coeff_mem (by simp [hdeg, hNorm])
  have hconst : PowerSeries.constantCoeff (G.localDivisionFactor v v 1) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
    rw [hfactor, map_mul, Polynomial.constantCoeff_coe]
    exact Ideal.mul_mem_left _ _ hp
  let Q := LocalCoeffQuot ℚ v 1
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (by
    simp only [pow_one]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  let f : LocalDisc ℚ ℚ v (𝓞 ℚ) →+* Q :=
    (Algebra.TensorProduct.rid (𝓞 ℚ) (𝓞 ℚ) Q).toRingHom.comp
      ((LocalCoeffRing.π ℚ ℚ v (𝓞 ℚ) 1).comp PowerSeries.constantCoeff)
  have hf : f (familyDivisionFactor G v v (𝓞 ℚ) 1) = 0 := by
    change (Algebra.TensorProduct.rid (𝓞 ℚ) (𝓞 ℚ) Q)
      (LocalCoeffRing.π ℚ ℚ v (𝓞 ℚ) 1 (PowerSeries.constantCoeff
        (PowerSeries.map (LocalCoeffRing.fromInt ℚ ℚ v (𝓞 ℚ))
          (G.localDivisionFactor v v 1)))) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, LocalCoeffRing.π_fromInt, Algebra.TensorProduct.rid_tmul,
      one_smul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [pow_one] using hconst
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [pow_one]
  intro h
  have hu := Ideal.span_singleton_eq_top.mp h
  exact not_isUnit_zero ((congrArg IsUnit hf).mp (hu.map f))


private def pushforwardTrivialLineIso.{uB, uI, uT} {B₁ B₂ : Type uB} [CommRing B₁] [CommRing B₂]
    {ι : Type uI} {T₁ T₂ : ι → Type uT} [∀ x, CommRing (T₁ x)] [∀ x, CommRing (T₂ x)]
    {D₁ : ModuliDiagram B₁ ι T₁} {D₂ : ModuliDiagram B₂ ι T₂}
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀) :
    (ModuliDiagram.pushforward (D₁ := D₁) (D₂ := D₂) f₀ fₓ hi hs 1).obj
        ((D₁.actionToModuli 1).obj ⟨fun _ => 1⟩) ⟶
      (D₂.actionToModuli 1).obj ⟨fun _ => 1⟩ where
  hom := PullbackModule.piEquiv f₀ 1
  comm := by
    apply PiGroupoid.Hom.ext
    intro x
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro z
    induction z using PullbackModule.inductionOn with
    | tmul b v =>
      let v' : Fin 1 → B₁ := v
      have hv : v' = (v' 0) • (Pi.single (0 : Fin 1) (1 : B₁)) := by
        ext i; fin_cases i; simp
      have hbv : PullbackModule.tmul f₀ b v' =
          (b * f₀ (v' 0)) • PullbackModule.tmul f₀ 1 (Pi.single (0 : Fin 1) (1 : B₁)) := by
        conv_lhs => rw [hv]
        rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, mul_one]
      have htmul : PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ b v') =
          (D₂.sMap x (b * f₀ (v' 0))) •
            PullbackModule.tmul (D₂.sMap x) 1
              (PullbackModule.tmul f₀ 1 (Pi.single (0 : Fin 1) (1 : B₁))) := by
        rw [hbv, PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]
      change D₂.matrixCompEquiv 1 (fun _ => 1 : D₂.GLProd 1) x
          (PullbackModule.mapEquiv (D₂.sMap x) (PullbackModule.piEquiv f₀ 1)
            (PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ b v'))) =
        PullbackModule.mapEquiv (D₂.iMap x) (PullbackModule.piEquiv f₀ 1)
          (pushforwardComp f₀ (fₓ x) (hi x) (hs x)
            (D₁.matrixCompEquiv 1 (fun _ => 1 : D₁.GLProd 1) x)
            (PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ b v')))
      rw [htmul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [pushforwardComp, ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply,
        PullbackModule.mapEquiv_tmul, PullbackModule.compEquiv_tmul,
        PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, map_one, mul_one]
      have hpi1 : PullbackModule.piEquiv f₀ 1 (PullbackModule.tmul f₀ 1 (Pi.single (0 : Fin 1) (1 : B₁))) =
          Pi.single (0 : Fin 1) (1 : B₂) := by
        ext i; fin_cases i; simp [PullbackModule.piEquiv_tmul]
      have hpi2 : PullbackModule.piEquiv (D₁.sMap x) 1
          (PullbackModule.tmul (D₁.sMap x) 1 (Pi.single (0 : Fin 1) (1 : B₁))) =
          Pi.single (0 : Fin 1) (1 : T₁ x) := by
        ext i; fin_cases i; simp [PullbackModule.piEquiv_tmul]
      have hpi3 : PullbackModule.piEquiv (D₂.sMap x) 1
          (PullbackModule.tmul (D₂.sMap x) 1 (Pi.single (0 : Fin 1) (1 : B₂))) =
          Pi.single (0 : Fin 1) (1 : T₂ x) := by
        ext i; fin_cases i; simp [PullbackModule.piEquiv_tmul]
      rw [hpi1, hpi2, hpi3]
      change (PullbackModule.piEquiv (D₂.iMap x) 1).symm (Pi.single (0 : Fin 1) (1 : T₂ x)) =
        PullbackModule.mapEquiv (D₂.iMap x) (PullbackModule.piEquiv f₀ 1)
          ((PullbackModule.compEquiv f₀ (D₂.iMap x) (Fin 1 → B₁)).symm
            (PullbackModule.congr (hi x) (Fin 1 → B₁)
              (PullbackModule.compEquiv (D₁.iMap x) (fₓ x) (Fin 1 → B₁)
                (PullbackModule.tmul (fₓ x) 1
                  ((PullbackModule.piEquiv (D₁.iMap x) 1).symm (Pi.single (0 : Fin 1) (1 : T₁ x)))))))
      rw [PullbackModule.piEquiv_symm_single, PullbackModule.piEquiv_symm_single,
        PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
        PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
        map_one, mul_one, hpi1]
    | add a b ha hb =>
      let a' : PullbackModule f₀ (Fin 1 → B₁) := a
      let b' : PullbackModule f₀ (Fin 1 → B₁) := b
      change D₂.matrixCompEquiv 1 (fun _ => 1 : D₂.GLProd 1) x
          (PullbackModule.mapEquiv (D₂.sMap x) (PullbackModule.piEquiv f₀ 1)
            (PullbackModule.tmul (D₂.sMap x) 1 (a' + b'))) =
        PullbackModule.mapEquiv (D₂.iMap x) (PullbackModule.piEquiv f₀ 1)
          (pushforwardComp f₀ (fₓ x) (hi x) (hs x)
            (D₁.matrixCompEquiv 1 (fun _ => 1 : D₁.GLProd 1) x)
            (PullbackModule.tmul (D₂.sMap x) 1 (a' + b')))
      rw [PullbackModule.tmul_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb

/-- Proved-outright (depending only on the three standard Lean axioms) non-vacuity and
non-degeneracy witness for the groupoid, action, deformation, descent, and fixed-disc
foundations of §IV.2.2:
1. Nonempty arithmetic indices `PlaceIndex ℚ ℚ` and `PunctureIndex ℚ ℚ` from
   `multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two`.
2. `Vect` rank-1 free object over `GlobalDisc ℚ ℚ (𝓞 ℚ)` and zero-ring point property.
3. Non-degeneracy of the matrix action (`g₀ • C₀ ≠ C₀`) and deformation differential
   (`deformationDiff X₀ u₀ ≠ 0`) on a two-projection `ModuliDiagram`.
4. Genuine `FirstOrderLift` and `InfinitesimalAut` along `ModuliDiagram.pushforward`.
5. `adicShtukaEquivModuli` equivalence, `Module.FaithfullyFlat (𝓞 ℚ) (𝓞 ℚ)`, `IsEqualizerRingSeq`,
   `Nontrivial (FixedGlobalDisc ℚ ℚ ℚ)`, and `dualNumberProj ∘ dualNumberIncl = id`. -/
theorem moduliFunctor_outright_nonvacuity_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (xPl : PlaceIndex ℚ ℚ) (xPu : PunctureIndex ℚ ℚ),
      (adicShtukaDiagram G (𝓞 ℚ)).iMap xPl 1 = 1 ∧
      xPu.level = 0 ∧
      Nonempty (Vect.{0, 0} (GlobalDisc ℚ ℚ (𝓞 ℚ)) 1) ∧
      (∀ (X Y : Vect.{0, 0} PUnit 1), Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y)) ∧
      (∃ (D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ))
         (g₀ : GL (Fin 1) (ℚ × ℚ)) (C₀ : D.GLProd 1)
         (u₀ : Module.End (ℚ × ℚ) (((D.actionToModuli 1).obj ⟨fun _ => 1⟩).obj.carrier)),
         g₀ • C₀ ≠ C₀ ∧
         D.deformationDiff ((D.actionToModuli 1).obj ⟨fun _ => 1⟩) u₀ ≠ 0 ∧
         Nonempty (FirstOrderLift
           (ModuliDiagram.pushforward (D₁ := D) (D₂ := D)
             (RingHom.id _) (fun _ => RingHom.id _) (fun _ => rfl) (fun _ => rfl) 1)
           ((D.actionToModuli 1).obj ⟨fun _ => 1⟩)) ∧
         Nonempty (InfinitesimalAut
           (ModuliDiagram.pushforward (D₁ := D) (D₂ := D)
             (RingHom.id _) (fun _ => RingHom.id _) (fun _ => rfl) (fun _ => rfl) 1)
           (((D.actionToModuli 1).obj ⟨fun _ => 1⟩ :
             HomotopyEqualizer (D.sFunctor 1) (D.iFunctor 1))))) ∧
      Nonempty (AdicShtuka.{0, 0, 0, 0} G (𝓞 ℚ) 1 ≌
        (adicShtukaDiagram G (𝓞 ℚ)).toGroupoid.{0, 0, 0, 0} 1) ∧
      Module.FaithfullyFlat (𝓞 ℚ) (𝓞 ℚ) ∧
      IsEqualizerRingSeq (RingHom.id (𝓞 ℚ)) (RingHom.id (𝓞 ℚ)) (RingHom.id (𝓞 ℚ)) ∧
      Nontrivial (FixedGlobalDisc ℚ ℚ ℚ) ∧
      (dualNumberProj ℚ ℚ).comp (dualNumberIncl ℚ ℚ) = AlgHom.id (𝓞 ℚ) ℚ := by
  obtain ⟨g, c, v, s, G, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    Masullo.ADIII.multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  let xPl : PlaceIndex ℚ ℚ := ⟨v, v, s.liesOver⟩
  let xPu : PunctureIndex ℚ ℚ := ⟨v, v, s.liesOver, 0⟩
  refine ⟨g, c, G, xPl, xPu, map_one _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Vect.freeObj (GlobalDisc ℚ ℚ (𝓞 ℚ)) 1⟩
  · exact (vect_zero_ring_isPoint PUnit 1).2
  · let D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ) :=
      { iMap := fun _ => RingHom.fst ℚ ℚ
        sMap := fun _ => RingHom.snd ℚ ℚ }
    let u2 : (ℚ × ℚ)ˣ :=
      { val := (2, 1)
        inv := ((2 : ℚ)⁻¹, 1)
        val_inv := by ext <;> norm_num
        inv_val := by ext <;> norm_num }
    let g₀ : GL (Fin 1) (ℚ × ℚ) := Units.map (Matrix.scalar (Fin 1)).toMonoidHom u2
    let C₀ : D.GLProd 1 := fun _ => 1
    let u₀ : Module.End (ℚ × ℚ) (Fin 1 → ℚ × ℚ) := ((1, 0) : ℚ × ℚ) • LinearMap.id
    refine ⟨D, g₀, C₀, u₀, ?_, ?_, ?_, ⟨⟨𝟙 _, CategoryTheory.Functor.map_id _ _⟩⟩⟩
    · intro hEq
      have h0 := congrArg (fun M : D.GLProd 1 => ((M () : Matrix (Fin 1) (Fin 1) ℚ) 0 0)) hEq
      have hfst : Matrix.GeneralLinearGroup.map (RingHom.fst ℚ ℚ) g₀ =
          Units.map (Matrix.scalar (Fin 1)).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) := by
        ext i j; fin_cases i; fin_cases j; rfl
      have hsnd : Matrix.GeneralLinearGroup.map (RingHom.snd ℚ ℚ) g₀ = 1 := by
        ext i j; fin_cases i; fin_cases j; rfl
      change (((Matrix.GeneralLinearGroup.map (RingHom.fst ℚ ℚ) g₀ * (1 : GL (Fin 1) ℚ) *
          (Matrix.GeneralLinearGroup.map (RingHom.snd ℚ ℚ) g₀)⁻¹ : GL (Fin 1) ℚ) :
            Matrix (Fin 1) (Fin 1) ℚ) 0 0) = (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 at h0
      rw [hfst, hsnd, mul_one, inv_one, mul_one] at h0
      change (2 : ℚ) = 1 at h0
      norm_num at h0
    · intro hDiff
      have h0 := congrArg
        (fun f : ∀ x : Unit, Module.End ℚ (PullbackModule (D.iMap x) (Fin 1 → ℚ × ℚ)) =>
          PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1
            (f () (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1)))) 0) hDiff
      have hs : PullbackModule.map (RingHom.snd ℚ ℚ) u₀
          (PullbackModule.tmul (RingHom.snd ℚ ℚ) 1 (fun _ => (1, 1))) = 0 := by
        rw [PullbackModule.map_tmul]
        have hu : u₀ (fun _ => (1, 1)) = ((1, 0) : ℚ × ℚ) • (fun _ => (1, 1)) := rfl
        rw [hu, PullbackModule.tmul_smul]
        change PullbackModule.tmul (RingHom.snd ℚ ℚ) (1 * (0 : ℚ)) _ = 0
        rw [mul_zero]
        exact TensorProduct.zero_tmul _ _
      have hi : PullbackModule.map (RingHom.fst ℚ ℚ) u₀
          (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1))) =
          PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1)) := by
        rw [PullbackModule.map_tmul]
        have hu : u₀ (fun _ => (1, 1)) = ((1, 0) : ℚ × ℚ) • (fun _ => (1, 1)) := rfl
        rw [hu, PullbackModule.tmul_smul]
        change PullbackModule.tmul (RingHom.fst ℚ ℚ) (1 * (1 : ℚ)) _ = _
        rw [mul_one]
      have hsymm : (D.matrixCompEquiv 1 (fun _ => 1) ()).symm
          (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1))) =
          PullbackModule.tmul (RingHom.snd ℚ ℚ) 1 (fun _ => (1, 1)) := by
        apply (D.matrixCompEquiv 1 (fun _ => 1) ()).injective
        rw [LinearEquiv.apply_symm_apply]
        apply (PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1).injective
        simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply]
        ext i; fin_cases i
        change (PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1
          (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1)))) 0 =
          (PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1
            ((PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1).symm
              ((Matrix.GeneralLinearGroup.toLin (1 : GL (Fin 1) ℚ)).toLinearEquiv
                (PullbackModule.piEquiv (RingHom.snd ℚ ℚ) 1
                  (PullbackModule.tmul (RingHom.snd ℚ ℚ) 1 (fun _ => (1, 1))))))) 0
        rw [LinearEquiv.apply_symm_apply]
        simp [PullbackModule.piEquiv_tmul]
      have h0' : PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1
          (PullbackModule.map (RingHom.fst ℚ ℚ) u₀
              (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1))) -
            (D.matrixCompEquiv 1 C₀ ()).toLinearMap
              (PullbackModule.map (RingHom.snd ℚ ℚ) u₀
                ((D.matrixCompEquiv 1 C₀ ()).symm
                  (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1)))))) 0 = 0 := by
        have h1 : PullbackModule.piEquiv (RingHom.fst ℚ ℚ) 1
            ((0 : Module.End ℚ (PullbackModule (RingHom.fst ℚ ℚ) (Fin 1 → ℚ × ℚ)))
              (PullbackModule.tmul (RingHom.fst ℚ ℚ) 1 (fun _ => (1, 1)))) 0 = 0 := by
          simp
        exact h0.trans h1
      rw [hi, hsymm, hs, map_zero, sub_zero, PullbackModule.piEquiv_tmul] at h0'
      norm_num at h0'
    · exact ⟨⟨(D.actionToModuli 1).obj ⟨fun _ => 1⟩,
        pushforwardTrivialLineIso (D₁ := D) (D₂ := D)
          (RingHom.id _) (fun _ => RingHom.id _) (fun _ => rfl) (fun _ => rfl)⟩⟩
  · exact ⟨adicShtukaEquivModuli G (𝓞 ℚ) 1⟩
  · exact Module.FaithfullyFlat.self (𝓞 ℚ)
  · exact ⟨Function.injective_id, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  · let bilin : PowerSeries (𝓞 ℚ) →ₗ[𝓞 ℚ] ℚ →ₗ[𝓞 ℚ] ℚ :=
      LinearMap.mk₂ (𝓞 ℚ) (fun s q => algebraMap (𝓞 ℚ) ℚ (PowerSeries.constantCoeff s) * q)
        (fun s₁ s₂ q => by rw [map_add, map_add, add_mul])
        (fun a s q => by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul, smul_eq_mul,
            map_mul, PowerSeries.coeff_zero_eq_constantCoeff, Algebra.smul_def, mul_assoc])
        (fun s q₁ q₂ => mul_add _ _ _)
        (fun a s q => by
          rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm])
    let ev : FixedGlobalDisc ℚ ℚ ℚ →ₗ[𝓞 ℚ] ℚ := TensorProduct.lift bilin
    refine ⟨⟨(1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] (1 : ℚ), 0, fun h => ?_⟩⟩
    have h1 : ev ((1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] (1 : ℚ)) = ev 0 := congrArg ev h
    rw [map_zero] at h1
    have h2 : ev ((1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] (1 : ℚ)) = 1 := by
      change TensorProduct.lift bilin ((1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] (1 : ℚ)) = 1
      rw [TensorProduct.lift.tmul]
      simp [bilin]
    rw [h2] at h1
    exact one_ne_zero h1
  · exact dualNumberProj_comp_incl ℚ ℚ

/-- Paper: Complete IV.2.2.1–IV.2.2.4, pp. 413–416. At the prime over 2 the same
multiplicative model supplies the actual projection equalizers, the three identity-cover
cocycles, the ranked fibre, unrestricted local conditions, marked lifts of the unit line, and a
nonzero single-puncture class. -/
theorem moduliFunctor_nonvacuity_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (xPl : PlaceIndex ℚ ℚ) (xPu : PunctureIndex ℚ ℚ),
      xPu.v.asIdeal.absNorm = 2 ∧ xPu.level = 0 ∧
      (adicShtukaDiagram G (𝓞 ℚ)).iMap xPl 1 = 1 ∧
      Nonempty ((shtukaEquivModuli G (𝓞 ℚ) 1).functor.obj (divisionDivisorLine G (fun _ => 1)) ⟶
        (shtukaEquivModuli G (𝓞 ℚ) 1).functor.obj (divisionDivisorLine G (fun _ => 1))) ∧
      Nonempty ((adicShtukaEquivModuli G (𝓞 ℚ) 1).functor.obj
          (divisionDivisorAdicLine G (fun _ => 1)) ⟶
        (adicShtukaEquivModuli G (𝓞 ℚ) 1).functor.obj
          (divisionDivisorAdicLine G (fun _ => 1))) ∧
      Nonempty (FirstOrderLift (FixedShtuka.pullback G (dualNumberProj ℚ ℚ) 1)
        (fixedTrivialLine G ℚ)) ∧
      Nonempty (InfinitesimalAut (FixedShtuka.pullback G (dualNumberProj ℚ ℚ) 1)
        ((FixedShtuka.pullback G (dualNumberIncl ℚ ℚ) 1).obj (fixedTrivialLine G ℚ))) ∧
      singlePunctureDeformationMap G ℚ xPu 0 = 0 ∧
      Nonempty ((FixedShtuka.toShtuka G (𝓞 ℚ) 1).obj (fixedTrivialLine G (𝓞 ℚ)) ⟶
        (FixedShtuka.toShtuka G (𝓞 ℚ) 1).obj (fixedTrivialLine G (𝓞 ℚ))) ∧
      Module.FaithfullyFlat (𝓞 ℚ) (𝓞 ℚ) ∧ Module.FaithfullyFlat ℚ ℚ ∧
      Nonempty (ShtukaDescentDatum.{0, 0, 0, 0, 0} G (𝓞 ℚ) (𝓞 ℚ) 1) ∧
      Nonempty (AdicShtukaDescentDatum.{0, 0, 0, 0, 0} G (𝓞 ℚ) (𝓞 ℚ) 1) ∧
      Nonempty (FixedShtukaDescentDatum.{0, 0, 0, 0, 0} G ℚ ℚ 1) ∧
      Nonempty (ShtukaWithLocalConditions.{0} G 1 (𝓞 ℚ)
        (fun x => LocalCondition.unrestricted G x 1)) ∧
      Nontrivial (LocalDiscQuot G xPu.v xPu.w (𝓞 ℚ) 0 1) ∧
      IsDualNumberEquiv (GlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ (𝓞 ℚ)))
        (GlobalDisc.baseChange ℚ ℚ (dualNumberIncl ℚ (𝓞 ℚ)))
        (GlobalDisc.fromParam ℚ ℚ (DualNumber (𝓞 ℚ)) (TrivSqZeroExt.inr (1 : 𝓞 ℚ))) ∧
      Nonempty (FirstOrderLift
        (Shtuka.pullback.{0, 0, 0, 0, 0} G (dualNumberProj ℚ (𝓞 ℚ)) 1)
        (trivialShtuka G (𝓞 ℚ) 1)) ∧
      Nonempty (FirstOrderLift
        (AdicShtuka.pullback.{0, 0, 0, 0, 0} G (dualNumberProj ℚ (𝓞 ℚ)) 1)
        (trivialAdicShtuka G (𝓞 ℚ) 1)) ∧
      (∀ y, FixedShtuka.IdentifiesLattices (fixedTrivialLine G (DualNumber ℚ)) y) ∧
      singlePunctureDeformationMap G ℚ xPu 1 ≠ 0 ∧
      (∃ m₁ m₂ : PunctureIndex ℚ ℚ → ℤ, m₁ xPu = 1 ∧ m₂ xPu = -1 ∧ m₁ xPu ≠ m₂ xPu ∧
        Nonempty ((divisionDivisorLine G m₁) ⟶ (divisionDivisorLine G m₁)) ∧
        Nonempty ((divisionDivisorLine G m₂) ⟶ (divisionDivisorLine G m₂))) ∧
      (∃ (M : Vect.{0, 0} (GlobalDisc ℚ ℚ (𝓞 ℚ)) 1)
        (a : (shtukaDiagram G (𝓞 ℚ)).rankedFibre M),
        Nonempty ((shtukaDiagram G (𝓞 ℚ)).FibreAut a) ∧
        Nonempty (Aut ((shtukaDiagram G (𝓞 ℚ)).ofFibre M a))) ∧
      IsEqualizerRingSeq (GlobalDisc.baseChange ℚ ℚ (descentMap ℚ (𝓞 ℚ) (𝓞 ℚ)))
        (GlobalDisc.baseChange ℚ ℚ (descentP1 ℚ (𝓞 ℚ) (𝓞 ℚ)))
        (GlobalDisc.baseChange ℚ ℚ (descentP2 ℚ (𝓞 ℚ) (𝓞 ℚ))) ∧
      IsEqualizerRingSeq (LocalDisc.baseChange ℚ ℚ xPu.w (descentMap ℚ (𝓞 ℚ) (𝓞 ℚ)))
        (LocalDisc.baseChange ℚ ℚ xPu.w (descentP1 ℚ (𝓞 ℚ) (𝓞 ℚ)))
        (LocalDisc.baseChange ℚ ℚ xPu.w (descentP2 ℚ (𝓞 ℚ) (𝓞 ℚ))) ∧
      IsEqualizerRingSeq (FixedGlobalDisc.baseChange ℚ ℚ (descentMap ℚ ℚ ℚ))
        (FixedGlobalDisc.baseChange ℚ ℚ (descentP1 ℚ ℚ ℚ))
        (FixedGlobalDisc.baseChange ℚ ℚ (descentP2 ℚ ℚ ℚ)) := by
  obtain ⟨g, c, v, s, G, _, _, _, _, hNorm, _, _, _, _, _, _⟩ :=
    Masullo.ADIII.multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  let xPl : PlaceIndex ℚ ℚ := ⟨v, v, s.liesOver⟩
  let xPu : PunctureIndex ℚ ℚ := ⟨v, v, s.liesOver, 0⟩
  refine ⟨g, c, G, xPl, xPu, hNorm, rfl, map_one _, ⟨𝟙 _⟩, ⟨𝟙 _⟩, ?_, ⟨1⟩,
    map_zero (singlePunctureDeformationMap G ℚ xPu), ⟨𝟙 _⟩,
    Module.FaithfullyFlat.self _, Module.FaithfullyFlat.self _,
    shtukaIdentityDescent G, adicIdentityDescent G, fixedIdentityDescent G, ?_,
    firstQuotNontrivial G v s.liesOver hNorm, globalDiscDualNumberWitness,
    ⟨⟨trivialShtuka G (DualNumber (𝓞 ℚ)) 1, trivialPuncturedPullback G (dualNumberProj ℚ (𝓞 ℚ))⟩⟩,
    ⟨⟨trivialAdicShtuka G (DualNumber (𝓞 ℚ)) 1, trivialAdicPullback G (dualNumberProj ℚ (𝓞 ℚ))⟩⟩,
    fixedUnitIdentifies G, firstPuncture_nonzero G s.liesOver, ?_, ?_,
    globalDiscIdentityEqualizer, localDiscIdentityEqualizer v,
    fixedGlobalIdentityEqualizer⟩
  · exact ⟨⟨fixedTrivialLine G (DualNumber ℚ),
      pushforwardTrivialLineIso (D₁ := fixedShtukaDiagram G (DualNumber ℚ))
        (D₂ := fixedShtukaDiagram G ℚ)
        (FixedGlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ ℚ))
        (fun x => FixedPuncturedDisc.baseChange G x.v x.w (DualNumber ℚ) (x.level + 1)
          (dualNumberProj ℚ ℚ))
        (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj ℚ ℚ))
        (fixedPuncturedDisc_baseChange_comm_s G (dualNumberProj ℚ ℚ))⟩⟩
  · let X := trivialShtuka G (𝓞 ℚ) 1
    let L : PiGroupoid (fun x => LocalLattice G x 1 (𝓞 ℚ)) :=
      (shtukaToLocalLattice G (𝓞 ℚ) 1).obj X
    let Z : ∀ x, LocalLattice G x 1 (𝓞 ℚ) → Prop :=
      fun x => (LocalCondition.unrestricted G x 1).mem (𝓞 ℚ)
    let Y : PiGroupoid (fun x => FullSubgroupoid (Z x)) := ⟨fun x => ⟨L.eval x, trivial⟩⟩
    exact ⟨@TwoFiberProduct.mk _ _ _ (instGroupoidShtuka G (𝓞 ℚ) 1)
      (@instGroupoidPiGroupoid _ _ (fun x =>
        @instGroupoidFullSubgroupoid _ (instGroupoidLocalLattice G x 1 (𝓞 ℚ)) (Z x)))
      (@instGroupoidPiGroupoid _ _ (fun x => instGroupoidLocalLattice G x 1 (𝓞 ℚ)))
      (shtukaToLocalLattice G (𝓞 ℚ) 1)
      (@piFullSubgroupoidIncl _ _ (fun x => instGroupoidLocalLattice G x 1 (𝓞 ℚ)) Z) X Y (𝟙 L)⟩
  · exact ⟨fun _ => 1, fun _ => -1, rfl, rfl, show (1 : ℤ) ≠ -1 by decide, ⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
  · let D := shtukaDiagram G (𝓞 ℚ)
    let X := (D.actionToModuli 1).obj ⟨fun _ => 1⟩
    refine ⟨X.obj, X.iso.eval, ⟨⟨LinearEquiv.refl _ _, ?_⟩⟩, ⟨1⟩⟩
    intro x
    simp only [PullbackModule.mapEquiv_toLinearMap, LinearEquiv.refl_toLinearMap,
      PullbackModule.map_id, LinearMap.id_comp, LinearMap.comp_id]

end NonVacuityWitness

section DualNumberWitnesses

private def dualMapRingHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun z := (f z.fst, f z.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
    simp only [map_add, map_mul])
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415. The two distinct
projections of the rational product ring both commute with adjoining dual numbers. -/
theorem dualNumberLegs_outright_witness :
    ∃ (D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ))
      (Dε : ModuliDiagram (DualNumber (ℚ × ℚ)) Unit (fun _ => DualNumber ℚ))
      (e : DualNumberRingIso
        (TrivSqZeroExt.fstHom ℚ (ℚ × ℚ) (ℚ × ℚ)).toRingHom
        (TrivSqZeroExt.inlHom (R := ℚ × ℚ) (M := ℚ × ℚ))
        (TrivSqZeroExt.inr (1 : ℚ × ℚ)))
      (eL : ∀ _ : Unit, DualNumberRingIso
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
        (TrivSqZeroExt.inlHom (R := ℚ) (M := ℚ))
        (TrivSqZeroExt.inr (1 : ℚ))),
      D.iMap () ≠ D.sMap () ∧ DualNumberLegs D Dε e eL := by
  let D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ) :=
    { iMap := fun _ => RingHom.fst ℚ ℚ, sMap := fun _ => RingHom.snd ℚ ℚ }
  let Dε : ModuliDiagram (DualNumber (ℚ × ℚ)) Unit (fun _ => DualNumber ℚ) :=
    { iMap := fun _ => dualMapRingHom (RingHom.fst ℚ ℚ)
      sMap := fun _ => dualMapRingHom (RingHom.snd ℚ ℚ) }
  let e : DualNumberRingIso
      (TrivSqZeroExt.fstHom ℚ (ℚ × ℚ) (ℚ × ℚ)).toRingHom
      (TrivSqZeroExt.inlHom (R := ℚ × ℚ) (M := ℚ × ℚ))
      (TrivSqZeroExt.inr (1 : ℚ × ℚ)) :=
    ⟨RingEquiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  let eL : ∀ _ : Unit, DualNumberRingIso
      (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
      (TrivSqZeroExt.inlHom (R := ℚ) (M := ℚ))
      (TrivSqZeroExt.inr (1 : ℚ)) :=
    fun _ => ⟨RingEquiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  refine ⟨D, Dε, e, eL, ?_, ⟨fun _ z => ?_, fun _ z => ?_⟩⟩
  · intro h
    have h1 := RingHom.congr_fun h (1, 0)
    change (1 : ℚ) = 0 at h1
    exact one_ne_zero h1
  · apply TrivSqZeroExt.ext <;> (simp only [e, eL, D, Dε, RingEquiv.refl_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]; rfl)
  · apply TrivSqZeroExt.ext <;> (simp only [e, eL, D, Dε, RingEquiv.refl_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]; rfl)

end DualNumberWitnesses

section PerturbationWitnesses

universe uB uI uT

variable {B₁ B₂ : Type uB} {I : Type uI} [CommRing B₁] [CommRing B₂]
variable {T₁ T₂ : I → Type uT} [∀ x, CommRing (T₁ x)] [∀ x, CommRing (T₂ x)]
variable {D₁ : ModuliDiagram B₁ I T₁} {D₂ : ModuliDiagram B₂ I T₂}

private theorem matrixCompEquiv_line_generator (D : ModuliDiagram B₁ I T₁)
    (C : D.GLProd 1) (x : I) :
    D.matrixCompEquiv 1 C x (PullbackModule.tmul (D.sMap x) 1 (1 : Fin 1 → B₁)) =
      PullbackModule.tmul (D.iMap x) ((C x : Matrix (Fin 1) (Fin 1) _) 0 0) 1 := by
  apply (PullbackModule.piEquiv (D.iMap x) 1).injective
  simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]
  ext i
  fin_cases i
  change (Matrix.GeneralLinearGroup.toLin (C x) : (Fin 1 → T₁ x) → Fin 1 → T₁ x) 1 0 = _
  rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Pi.one_apply, mul_one]

private theorem pushforwardComp_line_generator
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀)
    (C : D₁.GLProd 1) (x : I) :
    pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 C x)
        (PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))) =
      PullbackModule.tmul (D₂.iMap x) (fₓ x ((C x : Matrix (Fin 1) (Fin 1) _) 0 0))
        (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁)) := by
  simp only [pushforwardComp, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, map_one, mul_one,
    PullbackModule.mapEquiv_tmul]
  rw [matrixCompEquiv_line_generator D₁ C x, PullbackModule.compEquiv_tmul, one_mul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem pushforwardEnd_smul_id
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (x : I) {M : Type*} [AddCommGroup M] [Module B₁ M]
    (b : T₁ x) :
    pushforwardEnd f₀ (fₓ x) (hi x)
      (b • (LinearMap.id : Module.End (T₁ x) (PullbackModule (D₁.iMap x) M))) =
      fₓ x b • LinearMap.id := by
  let he := ((PullbackModule.compEquiv f₀ (D₂.iMap x) M).trans
    (PullbackModule.congr (hi x).symm M)).trans (PullbackModule.compEquiv (D₁.iMap x) (fₓ x) M).symm
  have hm : PullbackModule.map (fₓ x)
      (b • (LinearMap.id : Module.End (T₁ x) (PullbackModule (D₁.iMap x) M))) =
      fₓ x b • LinearMap.id := by
    apply PullbackModule.semilinear_ext
    intro z
    simp only [PullbackModule.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]
  apply LinearMap.ext
  intro z
  change he.symm (PullbackModule.map (fₓ x) (b • LinearMap.id) (he z)) = fₓ x b • z
  rw [hm, LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.symm_apply_apply]

private theorem linePerturbation
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀)
    (eps : B₂) (C : D₂.GLProd 1) (a : ∀ x, T₁ x)
    (hC : ∀ x, (C x : Matrix (Fin 1) (Fin 1) _) 0 0 =
      1 + D₂.iMap x eps * fₓ x (a x)) :
    ModuliDiagram.IsPerturbation f₀ fₓ hi hs eps
      ((D₁.actionToModuli 1).obj ⟨fun _ => 1⟩) ((D₂.actionToModuli 1).obj ⟨C⟩)
      (PullbackModule.piEquiv f₀ 1).symm (fun x => a x • LinearMap.id) := by
  intro x
  refine linearMap_eq_on_generator _ _ (tensorGenerator (D₂.sMap x) (1 : Fin 1 → B₂)
    freeLineGenerator) ?_
  let u : Module.End (T₂ x) (PullbackModule (D₂.iMap x) (PullbackModule f₀ (Fin 1 → B₁))) :=
    LinearMap.id + D₂.iMap x eps • pushforwardEnd f₀ (fₓ x) (hi x) (a x • LinearMap.id)
  change PullbackModule.map (D₂.iMap x) (PullbackModule.piEquiv f₀ 1).symm.toLinearMap
      (D₂.matrixCompEquiv 1 C x (PullbackModule.tmul (D₂.sMap x) 1 (1 : Fin 1 → B₂))) =
    u
      (pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 (fun _ => 1) x)
        (PullbackModule.map (D₂.sMap x) (PullbackModule.piEquiv f₀ 1).symm.toLinearMap
          (PullbackModule.tmul (D₂.sMap x) 1 (1 : Fin 1 → B₂))))
  rw [matrixCompEquiv_line_generator D₂ C x]
  simp only [PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap, piEquiv_symm_one]
  rw [pushforwardComp_line_generator f₀ fₓ hi hs (fun _ => 1) x]
  simp only [u, Units.val_one, Matrix.one_apply_eq, map_one, pushforwardEnd_smul_id,
    smul_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hC]
  let z := PullbackModule.tmul (D₂.iMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))
  calc
    _ = (1 + D₂.iMap x eps * fₓ x (a x)) • z := by
      rw [PullbackModule.smul_tmul, mul_one]
    _ = _ := by rw [add_smul, one_smul]

private def reduceScalarLine
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀) (C : D₁.GLProd 1)
    (hC : ∀ x, fₓ x ((C x : Matrix (Fin 1) (Fin 1) _) 0 0) = 1) :
    (ModuliDiagram.pushforward f₀ fₓ hi hs 1).obj ((D₁.actionToModuli 1).obj ⟨C⟩) ⟶
      (D₂.actionToModuli 1).obj ⟨fun _ => 1⟩ where
  hom := PullbackModule.piEquiv f₀ 1
  comm := by
    apply PiGroupoid.Hom.ext
    intro x
    apply LinearEquiv.toLinearMap_injective
    refine linearMap_eq_on_generator _ _ (tensorGenerator (D₂.sMap x) _
      (tensorGenerator f₀ (1 : Fin 1 → B₁) freeLineGenerator)) ?_
    let z := PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))
    change D₂.matrixCompEquiv 1 (fun _ => 1) x
        (PullbackModule.mapEquiv (D₂.sMap x) (PullbackModule.piEquiv f₀ 1) z) =
      PullbackModule.mapEquiv (D₂.iMap x) (PullbackModule.piEquiv f₀ 1)
        (pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 C x) z)
    simp only [z, PullbackModule.mapEquiv_tmul, piEquiv_one, pushforwardComp_line_generator, hC]
    rw [matrixCompEquiv_line_generator D₂ (fun _ => 1) x, Units.val_one, Matrix.one_apply_eq]

private def oneAddSquareZero {A : Type*} [CommRing A] (e : A) (he : e * e = 0) : Aˣ where
  val := 1 + e
  inv := 1 - e
  val_inv := by simp only [mul_sub, add_mul, one_mul, mul_one, he, add_zero, add_sub_cancel_right]
  inv_val := by rw [mul_comm]; simp only [mul_sub, add_mul, one_mul, mul_one, he, add_zero,
    add_sub_cancel_right]

private theorem oneAddSquareZero_matrix_entry {A : Type*} [CommRing A] (e : A) (he : e * e = 0) :
    ((Units.map (Matrix.scalar (Fin 1)).toMonoidHom (oneAddSquareZero e he) :
      GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) 0 0 = 1 + e := by
  change Matrix.scalar (Fin 1) (1 + e) 0 0 = 1 + e
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]

private theorem lineIdentity_ne_zero {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Nontrivial C] (f : A →+* B) (k : B →+* C) :
    (LinearMap.id : Module.End C (PullbackModule k (PullbackModule f (Fin 1 → A)))) ≠ 0 := by
  intro h
  let e := PullbackModule.tmul k 1 (PullbackModule.tmul f 1 (1 : Fin 1 → A))
  have he := congrArg (fun F : Module.End C
    (PullbackModule k (PullbackModule f (Fin 1 → A))) =>
      PullbackModule.piEquiv k 1 (PullbackModule.mapEquiv k (PullbackModule.piEquiv f 1) (F e)) 0) h
  have h10 : (1 : C) = 0 := by
    simpa only [e, LinearMap.id_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply,
      PullbackModule.mapEquiv_tmul, piEquiv_one, Pi.one_apply] using he
  exact one_ne_zero h10

end PerturbationWitnesses

/-- Paper: Complete IV.2.2.3, Proposition IV.2.2.3.1, p. 415. With the two rational
product projections as legs, the rank-one perturbation by the identity has a nonzero
extended endomorphism and a nonidentity comparison, and reduces to the unit comparison. -/
theorem moduliDiagram_perturbation_outright_witness :
    let f₀ := TrivSqZeroExt.inlHom (R := ℚ × ℚ) (M := ℚ × ℚ)
    let fₓ := fun _ : Unit => TrivSqZeroExt.inlHom (R := ℚ) (M := ℚ)
    let p₀ := (TrivSqZeroExt.fstHom ℚ (ℚ × ℚ) (ℚ × ℚ)).toRingHom
    let pₓ := fun _ : Unit => (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
    ∃ (D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ))
      (Dε : ModuliDiagram (DualNumber (ℚ × ℚ)) Unit (fun _ => DualNumber ℚ))
      (hi : ∀ x, (fₓ x).comp (D.iMap x) = (Dε.iMap x).comp f₀)
      (hs : ∀ x, (fₓ x).comp (D.sMap x) = (Dε.sMap x).comp f₀)
      (hpi : ∀ x, (pₓ x).comp (Dε.iMap x) = (D.iMap x).comp p₀)
      (hps : ∀ x, (pₓ x).comp (Dε.sMap x) = (D.sMap x).comp p₀)
      (C : Dε.GLProd 1),
      let X := (D.actionToModuli 1).obj ⟨fun _ => 1⟩
      let L := (Dε.actionToModuli 1).obj ⟨C⟩
      let b (x : Unit) : Module.End ℚ (PullbackModule (D.iMap x) X.obj.carrier) := LinearMap.id
      ModuliDiagram.IsPerturbation f₀ fₓ hi hs (TrivSqZeroExt.inr 1) X L
        (PullbackModule.piEquiv f₀ 1).symm b ∧
      pushforwardEnd f₀ (fₓ ()) (hi ()) (b ()) ≠ 0 ∧ C () ≠ 1 ∧
      ∃ ρ : (ModuliDiagram.pushforward p₀ pₓ hpi hps 1).obj L ⟶ X,
        ρ.hom = PullbackModule.piEquiv p₀ 1 := by
  dsimp only
  let D : ModuliDiagram (ℚ × ℚ) Unit (fun _ => ℚ) :=
    { iMap := fun _ => RingHom.fst ℚ ℚ, sMap := fun _ => RingHom.snd ℚ ℚ }
  let Dε : ModuliDiagram (DualNumber (ℚ × ℚ)) Unit (fun _ => DualNumber ℚ) :=
    { iMap := fun _ => dualMapRingHom (RingHom.fst ℚ ℚ)
      sMap := fun _ => dualMapRingHom (RingHom.snd ℚ ℚ) }
  let e : DualNumber ℚ := TrivSqZeroExt.inr 1
  have he : e * e = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  let C : Dε.GLProd 1 := fun _ =>
    Units.map (Matrix.scalar (Fin 1)).toMonoidHom (oneAddSquareZero e he)
  have hC (x : Unit) : (C x : Matrix (Fin 1) (Fin 1) _) 0 0 = 1 + e :=
    oneAddSquareZero_matrix_entry e he
  refine ⟨D, Dε, fun _ => RingHom.ext (fun _ => rfl), fun _ => RingHom.ext (fun _ => rfl),
    fun _ => RingHom.ext (fun _ => rfl), fun _ => RingHom.ext (fun _ => rfl), C, ?_, ?_, ?_, ?_⟩
  · have h := linePerturbation (D₁ := D) (D₂ := Dε)
      (TrivSqZeroExt.inlHom (R := ℚ × ℚ) (M := ℚ × ℚ))
      (fun _ => TrivSqZeroExt.inlHom (R := ℚ) (M := ℚ)) (fun _ => RingHom.ext (fun _ => rfl))
      (fun _ => RingHom.ext (fun _ => rfl)) (TrivSqZeroExt.inr 1) C (fun _ => 1) (by
        intro x
        rw [map_one, mul_one]
        exact hC x)
    simpa only [one_smul] using h
  · have hId := pushforwardEnd_smul_id (D₁ := D) (D₂ := Dε)
      (TrivSqZeroExt.inlHom (R := ℚ × ℚ) (M := ℚ × ℚ))
      (fun _ => TrivSqZeroExt.inlHom (R := ℚ) (M := ℚ)) (fun _ => RingHom.ext (fun _ => rfl))
      () (M := Fin 1 → ℚ × ℚ) 1
    simp only [one_smul, map_one] at hId
    exact fun h => lineIdentity_ne_zero _ (Dε.iMap ()) (hId.symm.trans h)
  · intro h
    have hz := congrArg (fun u : GL (Fin 1) (DualNumber ℚ) => u.val 0 0) h
    rw [hC (), Units.val_one, Matrix.one_apply_eq] at hz
    exact one_ne_zero (congrArg TrivSqZeroExt.snd (add_left_cancel (hz.trans (add_zero _).symm)))
  · refine ⟨reduceScalarLine _ _ _ _ C (fun x => ?_), rfl⟩
    rw [hC x, map_add, map_one]
    exact add_zero (1 : ℚ)

private theorem rationalPlace_norm {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : residueChar v = 2) : v.asIdeal.absNorm = 2 := by
  let K := 𝓞 ℚ ⧸ v.asIdeal
  let : CharP K 2 := hv ▸ ringChar.charP K
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(Rat.ringOfIntegersEquiv a : ℤ), ?_⟩
    rw [map_intCast, ← map_intCast (Ideal.Quotient.mk v.asIdeal)]
    congr 1
    exact (eq_intCast Rat.ringOfIntegersEquiv.symm _).symm.trans
      (Rat.ringOfIntegersEquiv.symm_apply_apply a)
  rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr
    (Equiv.ofBijective f ⟨ZMod.castHom_injective K, hsurj⟩), Nat.card_eq_fintype_card, ZMod.card]

private theorem orderZeroLine_lattice_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal),
      v.asIdeal.absNorm = 2 ∧
      IdentifiesLattices (trivialAdicShtuka G (𝓞 ℚ) 1).toShtuka v v hw 0 ∧
      ¬ IdentifiesLattices (firstFactorTwistAdicLine G (𝓞 ℚ) v v hw).toShtuka v v hw 0 := by
  obtain ⟨g, c, v, s, G, Y, _, hv, h⟩ :=
    shtukas_nonvacuity_witness.{0} 2 Nat.prime_two 1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e⟩, hY, _, _, htwist, _⟩ := h
  obtain ⟨e_unit⟩ := trivialAdicShtuka_toShtuka_equiv G (𝓞 ℚ) 1
  exact ⟨g, c, G, v, s.liesOver, rationalPlace_norm hv,
    IdentifiesLattices.of_equiv (e.trans e_unit.symm) s.liesOver 0 (hY v v s.liesOver 0), htwist⟩

/-- Paper: Complete IV.2.2.1, p. 414, and Example IV.2.2.2.1, p. 414. At the first
division divisor over 2, the unit line satisfies the local order-zero condition and
the line twisted by the first division factor fails it. -/
theorem localCondition_zeroOrder_nonconstant_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal),
      v.asIdeal.absNorm = 2 ∧
      let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
      let Z := LocalCondition.zeroOrder G x 1
      let restrict := shtukaLocalLattice G x 1 (𝓞 ℚ)
      Z.mem (𝓞 ℚ) (restrict.obj (trivialAdicShtuka G (𝓞 ℚ) 1).toShtuka) ∧
        ¬ Z.mem (𝓞 ℚ)
          (restrict.obj (firstFactorTwistAdicLine G (𝓞 ℚ) v v hw).toShtuka) := by
  obtain ⟨g, c, G, v, hw, hv, hunit, htwist⟩ := orderZeroLine_lattice_witness
  let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
  exact ⟨g, c, G, v, hw, hv, (LocalCondition.zeroOrder_shtuka_iff G x 1 _ _).mpr hunit,
    fun h => htwist ((LocalCondition.zeroOrder_shtuka_iff G x 1 _ _).mp h)⟩

/-- Paper: Complete IV.2.2.1, p. 414, and Example IV.2.2.2.1, p. 414. For the explicit
local lattice objects at the first division divisor over 2, the unit line has order zero
and the twist by the first division factor fails the order-zero test. -/
theorem localLattice_isZeroOrder_outright_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal),
      v.asIdeal.absNorm = 2 ∧
      let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
      let restrict (X : Shtuka G (𝓞 ℚ) 1) : LocalLattice G x 1 (𝓞 ℚ) :=
        ⟨shtukaSrcLat G (𝓞 ℚ) 1 X x, shtukaTgtLat G (𝓞 ℚ) 1 X x,
          ((frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 ℚ) 0 X.carrier).trans
            (X.edge v v hw 0)).trans (divisionToPuncturedEquiv G v v (𝓞 ℚ) 1 X.carrier).symm⟩
      LocalLattice.IsZeroOrder G x 1 (𝓞 ℚ) (restrict (trivialAdicShtuka G (𝓞 ℚ) 1).toShtuka) ∧
        ¬ LocalLattice.IsZeroOrder G x 1 (𝓞 ℚ)
          (restrict (firstFactorTwistAdicLine G (𝓞 ℚ) v v hw).toShtuka) := by
  obtain ⟨g, c, G, v, hw, hv, hunit, htwist⟩ := orderZeroLine_lattice_witness
  let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
  exact ⟨g, c, G, v, hw, hv, (LocalLattice.isZeroOrder_shtuka_iff G x 1 _ _).mpr hunit,
    fun h => htwist ((LocalLattice.isZeroOrder_shtuka_iff G x 1 _ _).mp h)⟩

/-- Paper: Complete IV.2.2.4, pp. 415–416. At the first division divisor over 2, the marked
perturbation of the fixed-disc unit line with coefficient `1` has a nonzero pushed-forward
endomorphism and a nonzero cohomology class. -/
theorem singlePuncturePerturbation_nonzero_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (x : PunctureIndex ℚ ℚ),
      x.v.asIdeal.absNorm = 2 ∧ x.level = 0 ∧
      let D := fixedShtukaDiagram G (DualNumber ℚ)
      let X := fixedTrivialLine G ℚ
      let red := FixedShtuka.pullback.{0, 0, 0, 0, 0} G (dualNumberProj ℚ ℚ) 1
      let f₀ := FixedGlobalDisc.baseChange ℚ ℚ (dualNumberIncl ℚ ℚ)
      let fₓ (y : PunctureIndex ℚ ℚ) :=
        FixedPuncturedDisc.baseChange G y.v y.w ℚ (y.level + 1) (dualNumberIncl ℚ ℚ)
      let hi := fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl ℚ ℚ)
      let hs := fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl ℚ ℚ)
      let eps : FixedGlobalDisc ℚ ℚ (DualNumber ℚ) :=
        Algebra.TensorProduct.includeRight (R := 𝓞 ℚ) (A := PowerSeries (𝓞 ℚ))
          (TrivSqZeroExt.inr (1 : ℚ))
      let b := singlePunctureEnd G ℚ x 1
      ∃ (C : D.GLProd 1) (ρ : red.obj ((D.actionToModuli 1).obj ⟨C⟩) ⟶ X),
        let L := (D.actionToModuli 1).obj ⟨C⟩
        let θ := (PullbackModule.piEquiv f₀ 1).symm
        ModuliDiagram.IsPerturbation (D₁ := fixedShtukaDiagram G ℚ) (D₂ := D)
          f₀ fₓ hi hs eps X L θ b ∧
        ρ.hom = PullbackModule.piEquiv (FixedGlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ ℚ)) 1 ∧
        C x ≠ 1 ∧
        pushforwardEnd f₀ (fₓ x) (hi x) (b x) ≠ 0 ∧
        singlePunctureDeformationMap G ℚ x 1 ≠ 0 := by
  classical
  obtain ⟨g, c, v, s, G, _, _, _, _, hNorm, _⟩ :=
    multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  let x : PunctureIndex ℚ ℚ := ⟨v, v, s.liesOver, 0⟩
  refine ⟨g, c, G, x, hNorm, rfl, ?_⟩
  let instDualNumberBaseModuliWitness : Algebra (𝓞 ℚ) (DualNumber ℚ) :=
    TrivSqZeroExt.algebra' (𝓞 ℚ) ℚ ℚ
  let D₀ := fixedShtukaDiagram G ℚ
  let D := fixedShtukaDiagram G (DualNumber ℚ)
  let f₀ := FixedGlobalDisc.baseChange ℚ ℚ (dualNumberIncl ℚ ℚ)
  let fₓ (y : PunctureIndex ℚ ℚ) :=
    FixedPuncturedDisc.baseChange G y.v y.w ℚ (y.level + 1) (dualNumberIncl ℚ ℚ)
  let p₀ := FixedGlobalDisc.baseChange ℚ ℚ (dualNumberProj ℚ ℚ)
  let pₓ (y : PunctureIndex ℚ ℚ) :=
    FixedPuncturedDisc.baseChange G y.v y.w (DualNumber ℚ) (y.level + 1) (dualNumberProj ℚ ℚ)
  let param : DualNumber ℚ := TrivSqZeroExt.inr 1
  let incl : DualNumber ℚ →+* FixedGlobalDisc ℚ ℚ (DualNumber ℚ) :=
    Algebra.TensorProduct.includeRight.toRingHom
  let eps := incl param
  let a (y : PunctureIndex ℚ ℚ) : FixedPuncturedDisc G y.v y.w ℚ (y.level + 1) :=
    if y = x then 1 else 0
  have ha : ∀ y, singlePunctureEnd G ℚ x 1 y = a y • LinearMap.id := by
    intro y
    by_cases hy : y = x
    · subst y
      simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, a, dite_true,
        ite_eq_left rfl, map_one]
    · simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, a, dite_eq_right hy,
        ite_eq_right hy, zero_smul]
  have hclass : singlePunctureDeformationMap G ℚ x 1 ≠ 0 := firstPuncture_nonzero G s.liesOver
  have hbase : (1 : FixedPuncturedDisc G v v ℚ 1) ≠ 0 := by
    intro h
    apply hclass
    have hzero : singlePunctureEnd G ℚ x 1 = 0 := by
      funext y
      rw [ha]
      by_cases hy : y = x
      · subst y
        simp only [a, ite_eq_left rfl, show (1 : FixedPuncturedDisc G x.v x.w ℚ (x.level + 1)) = 0
          from h, zero_smul, Pi.zero_apply]
      · simp only [a, ite_eq_right hy, zero_smul, Pi.zero_apply]
    change (QuotientAddGroup.mk' (D₀.deformationDiff (fixedTrivialLine G ℚ)).range)
      (singlePunctureEnd G ℚ x 1) = 0
    rw [hzero, map_zero]
  let : Nontrivial (FixedPuncturedDisc G v v ℚ 1) := ⟨⟨1, 0, hbase⟩⟩
  let : Nontrivial (FixedPuncturedDisc G v v (DualNumber ℚ) 1) := (pₓ x).domain_nontrivial
  have heps : D.iMap x eps = fixedPuncturedParamMap G (DualNumber ℚ) x param := by
    change algebraMap (FixedDivisionDisc G v v (DualNumber ℚ) 1) _
      (fixedGlobalToDivisionDisc G v v (DualNumber ℚ) 1
        ((1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] param)) =
      algebraMap (FixedDivisionDisc G v v (DualNumber ℚ) 1) _
        (FixedDivisionDisc.fromParam G v v (DualNumber ℚ) 1 param)
    apply congrArg (algebraMap (FixedDivisionDisc G v v (DualNumber ℚ) 1)
      (FixedPuncturedDisc G v v (DualNumber ℚ) 1))
    apply (FixedDivisionDisc.isRingTowerLimit G v v (DualNumber ℚ) 1).ext
    intro m
    rw [π_fixedGlobalToDivisionDisc_tmul, FixedDivisionDisc.π_fromParam, map_one,
      map_one, map_one]
  have hε : D.iMap x eps ≠ 0 := by
    obtain ⟨eL⟩ := (fixedRings_dualNumber_equiv G v v 1 ℚ).2.2
    intro hz
    have he := eL.epsilon_apply
    change eL.equiv (TrivSqZeroExt.inr 1) = fixedPuncturedParamMap G (DualNumber ℚ) x param at he
    have hz' : eL.equiv (TrivSqZeroExt.inr 1) = eL.equiv 0 :=
      he.trans (heps.symm.trans (hz.trans (map_zero eL.equiv).symm))
    exact hbase (congrArg TrivSqZeroExt.snd (eL.equiv.injective hz'))
  have hsq : param * param = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  let t (y : PunctureIndex ℚ ℚ) : FixedPuncturedDisc G y.v y.w (DualNumber ℚ) (y.level + 1) :=
    (show FixedPuncturedDisc G y.v y.w (DualNumber ℚ) (y.level + 1) from D.iMap y eps) *
      (show FixedPuncturedDisc G y.v y.w (DualNumber ℚ) (y.level + 1) from fₓ y (a y))
  have ht (y : PunctureIndex ℚ ℚ) : t y * t y = 0 := by
    have h : D.iMap y eps * D.iMap y eps = 0 := by
      rw [← map_mul, ← map_mul, hsq, map_zero, map_zero]
    dsimp only [t]
    rw [mul_mul_mul_comm, h, zero_mul]
  let C : D.GLProd 1 := fun y =>
    Units.map (Matrix.scalar (Fin 1)).toMonoidHom (oneAddSquareZero (t y) (ht y))
  have hC (y : PunctureIndex ℚ ℚ) : (C y : Matrix (Fin 1) (Fin 1) _) 0 0 = 1 + t y :=
    oneAddSquareZero_matrix_entry (t y) (ht y)
  have hp₀ : p₀ eps = 0 := by
    change (1 : PowerSeries (𝓞 ℚ)) ⊗ₜ[𝓞 ℚ] (0 : ℚ) = 0
    exact TensorProduct.tmul_zero _ _
  have hred (y : PunctureIndex ℚ ℚ) : pₓ y ((C y : Matrix (Fin 1) (Fin 1) _) 0 0) = 1 := by
    have h := RingHom.congr_fun (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj ℚ ℚ) y) eps
    change pₓ y (D.iMap y eps) = D₀.iMap y (p₀ eps) at h
    rw [hC y, map_add, map_one]
    dsimp only [t]
    rw [map_mul, h, hp₀, map_zero, zero_mul, add_zero]
  let ρ := reduceScalarLine (D₁ := D) (D₂ := D₀) p₀ pₓ
    (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj ℚ ℚ))
    (fixedPuncturedDisc_baseChange_comm_s G (dualNumberProj ℚ ℚ)) C hred
  refine ⟨C, ρ, ?_, rfl, ?_, ?_, hclass⟩
  · rw [show singlePunctureEnd G ℚ x 1 = fun y => a y • LinearMap.id from funext ha]
    exact linePerturbation (D₁ := D₀) (D₂ := D) f₀ fₓ
      (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl ℚ ℚ))
      (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl ℚ ℚ)) eps C a hC
  · intro h
    have hm := congrArg
      (fun u : GL (Fin 1) (FixedPuncturedDisc G v v (DualNumber ℚ) 1) => u.val 0 0) h
    rw [hC x, Units.val_one, Matrix.one_apply_eq] at hm
    dsimp only [t, a] at hm
    rw [ite_eq_left rfl, map_one, mul_one] at hm
    exact hε (add_left_cancel (hm.trans (add_zero _).symm))
  · have hId := pushforwardEnd_smul_id (D₁ := D₀) (D₂ := D) f₀ fₓ
      (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl ℚ ℚ))
      x (M := Fin 1 → FixedGlobalDisc ℚ ℚ ℚ) (a x)
    simp only [a, ite_eq_left rfl, map_one, one_smul] at hId
    have hb := ha x
    simp only [a, ite_eq_left rfl, one_smul] at hb
    exact fun h => lineIdentity_ne_zero f₀ (D.iMap x)
      (hId.symm.trans ((congrArg (pushforwardEnd f₀ (fₓ x)
        (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl ℚ ℚ) x)) hb).symm.trans h))

end Masullo.PartIV.Shtukas
