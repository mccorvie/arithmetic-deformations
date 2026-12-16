module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTArtin
import Masullo.PartIV.Chapter1.ScalarGlobalCFTLocal_Imports

/-! Complete §IV.1.9.3, the component projections and the kernel sequence. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain
open ProfiniteGrp.ProfiniteCompletion
open scoped nonZeroDivisors

variable (F : Type) [Field F] [NumberField F]

local notation "Ifin" => (FiniteAdeleRing (𝓞 F) F)ˣ
local notation "Uf" => FiniteAdeleRing.integralUnits (𝓞 F) F
local notation "Dhat" => completion (GrpCat.of Fˣ)
local notation "IF" => IdeleGroup (𝓞 F) F
local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "jfin" => FiniteAdeleRing.unitEmbedding (𝓞 F) F

/-- Paper: Complete (IV.1.9.3.1), p. 403. The completed scalar map at v is
induced by the field embedding with the usual topology at the target. -/
def lambdaV (v : Places) : Dhat →ₜ* Hat (v.adicCompletion F)ˣ :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ _).symm
    ((eta _).comp (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom))

/-- Paper: Complete (IV.1.9.3.1), p. 403. The local map on a global scalar. -/
theorem lambdaV_apply (v : Places) (a : Fˣ) :
    lambdaV F v (etaFn (GrpCat.of Fˣ) a) =
      eta _ (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn Fˣ _ _ a

/-- Paper: Complete (IV.1.9.3.1), p. 403. Extend the finite component
projections simultaneously to the completion of the full idèle group. -/
def rho : Hat IF →ₜ* (∀ v : Places, Hat (v.adicCompletion F)ˣ) :=
  lift (M := IF) (P := (∀ v : Places, Hat (v.adicCompletion F)ˣ))
    ⟨MonoidHom.pi fun v : Places ↦ (eta (v.adicCompletion F)ˣ).comp v.ideleFiniteCoord,
      continuous_pi fun v ↦ (continuous_eta _).comp v.continuous_ideleFiniteCoord⟩

/-- Paper: Complete (IV.1.9.3.1), p. 403. The v-component at an idèle. -/
theorem rho_apply (x : IF) (v : Places) :
    rho F (eta _ x) v = eta _ (v.ideleFiniteCoord x) :=
  congrFun (lift_eta _ x) v

/-- Paper: Complete (IV.1.9.3.1), p. 403. Restrict the component projections
to the completed principal idèles. -/
@[expose] def lambdaAll : Dhat →ₜ* (∀ v : Places, Hat (v.adicCompletion F)ˣ) := (rho F).comp (jHat F)

section

private theorem jHat_eta_scalar (a : Fˣ) :
    jHat F (etaFn (GrpCat.of Fˣ) a) = eta IF (IdeleGroup.unitEmbedding (𝓞 F) F a) := by
  let x := IdeleGroup.unitEmbedding (𝓞 F) F a
  apply (signSplit F).injective
  rw [jHat_apply]
  apply Prod.ext
  · simpa only [x, j, MonoidHom.prod_apply, IdeleGroup.toFiniteIdele_unitEmbedding]
      using (signSplit_apply F x).1.symm
  · funext w
    have h : ((signSplit F (eta IF x)).2 w = 1) ↔ (j F a).2 w = 1 := by
      simp only [(signSplit_apply F x).2 w, j, MonoidHom.prod_apply,
        TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff, x,
        IdeleGroup.val_unitEmbedding_apply, AdeleRing.algebraMap_fst_apply,
        ← InfinitePlace.Completion.algebraMap_apply_eq_coe,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap]
    rcases Int.units_eq_one_or ((signSplit F (eta IF x)).2 w) with hs | hs
    · exact (h.mp hs).trans hs.symm
    · rcases Int.units_eq_one_or ((j F a).2 w) with ht | ht
      · exact (by decide : (-1 : ℤˣ) ≠ 1) (hs.symm.trans (h.mpr ht)) |>.elim
      · exact ht.trans hs.symm

end

/-- Paper: Complete (IV.1.9.3.1), p. 403. The restriction is the product of
the maps induced by the individual field embeddings. -/
theorem lambdaAll_apply (d : Dhat) (v : Places) :
    lambdaAll F d v = lambdaV F v d := by
  have h : (fun x ↦ lambdaAll F x v) = (lambdaV F v : Dhat → _) :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).equalizer
      ((continuous_apply v).comp (lambdaAll F).continuous) (lambdaV F v).continuous
      (funext fun a ↦ by
        simp only [Function.comp_apply, lambdaAll, ContinuousMonoidHom.coe_comp, jHat_eta_scalar,
          rho_apply, v.ideleFiniteCoord_unitEmbedding, lambdaV_apply])
  exact congrFun h d

/-- Paper: Complete IV.1.9.3, p. 403. Weak approximation on finite sets of
places and compactness give simultaneous surjectivity. -/
theorem lambdaAll_surjective : Function.Surjective (lambdaAll F) := by
  classical
  have hdense : DenseRange (lambdaAll F) := by
    rw [DenseRange, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨y, hy⟩ := hUne
    obtain ⟨S, V, hV, hsub⟩ := isOpen_pi_iff.mp hU y hy
    by_cases hS : S.Nonempty
    · let W (v : ↥S) : Set (v.val.adicCompletion F) :=
        Units.val '' ((eta (v.val.adicCompletion F)ˣ) ⁻¹' V v)
      have hW (v : ↥S) : IsOpen (W v) :=
        IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _
          ((hV v v.property).1.preimage (continuous_eta _))
      have hne (v : ↥S) : (W v).Nonempty := by
        obtain ⟨u, hu⟩ := (denseRange_eta (v.val.adicCompletion F)ˣ).exists_mem_open
          (hV v v.property).1 ⟨y v, (hV v v.property).2⟩
        exact ⟨u.val, u, hu, rfl⟩
      let box := Set.univ.pi W
      have hb : IsOpen box := isOpen_set_pi Set.finite_univ (fun v _ ↦ hW v)
      have hbn : box.Nonempty := ⟨fun v ↦ (hne v).choose, fun v _ ↦ (hne v).choose_spec⟩
      have hap : DenseRange (fun a : F ↦ fun v : ↥S ↦ algebraMap F (v.val.adicCompletion F) a) :=
        (show Function.Surjective Prod.fst from fun z ↦ ⟨(z, 0), rfl⟩).denseRange.comp
          (TauCeti.GlobalNumberFields.weakApproximation_denseRange S (∅ : Finset (InfinitePlace F)))
          continuous_fst
      obtain ⟨a, ha⟩ := hap.exists_mem_open hb hbn
      obtain ⟨v, hv⟩ := hS
      obtain ⟨u, -, hu⟩ := ha ⟨v, hv⟩ (Set.mem_univ _)
      have ha0 : a ≠ 0 := fun h ↦ u.ne_zero (hu.trans (h ▸ map_zero _))
      let d := etaFn (GrpCat.of Fˣ) (Units.mk0 a ha0)
      refine ⟨lambdaAll F d, hsub ?_, ⟨d, rfl⟩⟩
      intro v hv
      obtain ⟨u, huV, hu⟩ := ha ⟨v, hv⟩ (Set.mem_univ _)
      have hunit : u = Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
          (Units.mk0 a ha0) := Units.ext hu
      dsimp only [d]
      rw [lambdaAll_apply, lambdaV_apply, ← hunit]
      exact huV
    · refine ⟨lambdaAll F 1, hsub ?_, ⟨1, rfl⟩⟩
      exact fun v hv ↦ (hS ⟨v, hv⟩).elim
  have hclosed : IsClosed (Set.range (lambdaAll F)) :=
    isCompact_range (lambdaAll F).continuous |>.isClosed
  exact Set.range_eq_univ.mp (hclosed.closure_eq.symm.trans hdense.closure_eq)

/-- Paper: Complete (IV.1.9.3.2), p. 403. A principal finite idèle belongs to
the local unit product exactly when the scalar is a global unit. -/
theorem principal_inter_units :
    (Uf).comap jfin = (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range :=
  FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 F) F

open scoped Pointwise in
/-- Paper: Complete (IV.1.9.3.2), p. 403. In the restricted product the
closure of the diagonal is its product with the closure of the global units
taken inside the local units. -/
theorem principal_closure :
    closure (Set.range jfin) =
      Set.range jfin * ((Uf).subtype '' closure (Set.range (diagonalUnits F))) := by
  have hpre : (Uf).subtype ⁻¹' Set.range jfin = Set.range (diagonalUnits F) := by
    ext u
    constructor
    · rintro ⟨a, ha⟩
      have hau : a ∈ (Uf).comap jfin := by
        show jfin a ∈ Uf
        rw [ha]
        exact u.property
      rw [principal_inter_units] at hau
      obtain ⟨b, rfl⟩ := hau
      exact ⟨b, Subtype.ext ha⟩
    · rintro ⟨b, rfl⟩
      exact ⟨Units.map (algebraMap (𝓞 F) F).toMonoidHom b, rfl⟩
  have hOpenMap := (TauCeti.isOpen_integralUnits (𝓞 F) F).isOpenMap_subtypeVal
  have hcl : (Uf).subtype ⁻¹' closure (Set.range jfin) =
      closure (Set.range (diagonalUnits F)) :=
    (hOpenMap.preimage_closure_eq_closure_preimage continuous_subtypeVal _).trans
      (congrArg closure hpre)
  let K := (jfin).range.topologicalClosure
  ext x
  constructor
  · intro hx
    let V := (fun y : Ifin ↦ x⁻¹ * y) ⁻¹' (Uf : Set Ifin)
    have hV : IsOpen V := (TauCeti.isOpen_integralUnits (𝓞 F) F).preimage
      (continuous_const.mul continuous_id)
    have hxV : x ∈ V := by
      show x⁻¹ * x ∈ Uf
      rw [inv_mul_cancel]
      exact (Uf).one_mem
    obtain ⟨_, hy, a, rfl⟩ := mem_closure_iff.mp hx V hV hxV
    have hz : (jfin a)⁻¹ * x ∈ Uf := by
      have h : x⁻¹ * jfin a ∈ Uf := hy
      simpa only [mul_inv_rev, inv_inv] using (Uf).inv_mem h
    let z : Uf := ⟨(jfin a)⁻¹ * x, hz⟩
    have hzK : z.val ∈ K := K.mul_mem (K.inv_mem (subset_closure ⟨a, rfl⟩)) hx
    have hzcl : z ∈ closure (Set.range (diagonalUnits F)) := hcl ▸ hzK
    exact ⟨jfin a, ⟨a, rfl⟩, z.val, ⟨z, hzcl, rfl⟩, mul_inv_cancel_left _ _⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have huK : u ∈ (Uf).subtype ⁻¹' closure (Set.range jfin) := hcl.symm ▸ hu
    exact K.mul_mem (subset_closure ⟨a, rfl⟩) huK

/-- Paper: Complete Proposition IV.1.9.3.1, (IV.1.9.3.3), p. 404. The first
arrow in the sequence of kernels is the restriction of the completed diagonal. -/
theorem jHat_mem_ker_rho (d : (lambdaAll F).toMonoidHom.ker) :
    jHat F d.val ∈ (rho F).toMonoidHom.ker :=
  d.property

/-- Paper: Complete Proposition IV.1.9.3.1, (IV.1.9.3.3), p. 404. The kernel
of the component projections surjects by Artin onto the full abelianized
Galois group. The first map is injective with image exactly the kernel. -/
theorem local_artin_exact :
    let i := ((jHat F).toMonoidHom.domRestrict (lambdaAll F).toMonoidHom.ker).codRestrict
      (rho F).toMonoidHom.ker (jHat_mem_ker_rho F)
    let p := (artin F).toMonoidHom.domRestrict (rho F).toMonoidHom.ker
    Function.Injective i ∧ i.range = p.ker ∧ Function.Surjective p := by
  obtain ⟨hi, hk, hp⟩ := signed_artin_exact F
  have hj : Function.Injective (jHat F) := fun _ _ h ↦ hi (congrArg (signSplit F) h)
  have hker (x : Hat IF) : (∃ d, jHat F d = x) ↔ artin F x = 1 := by
    have h := SetLike.ext_iff.mp hk (signSplit F x)
    change (∃ d, signSplit F (jHat F d) = signSplit F x) ↔
      artin F ((signSplit F).symm (signSplit F x)) = 1 at h
    rw [ContinuousMulEquiv.symm_apply_apply] at h
    exact (exists_congr fun _ ↦ (signSplit F).injective.eq_iff.symm).trans h
  refine ⟨fun x y h ↦ Subtype.ext (hj (congrArg Subtype.val h)), ?_, ?_⟩
  · ext x
    change (∃ d : (lambdaAll F).toMonoidHom.ker, _ = x) ↔ artin F x.val = 1
    constructor
    · rintro ⟨d, rfl⟩
      exact (hker (jHat F d.val)).mp ⟨d.val, rfl⟩
    · intro hx
      obtain ⟨d, hd⟩ := (hker x.val).mpr hx
      have hdker : d ∈ (lambdaAll F).toMonoidHom.ker := by
        show rho F (jHat F d) = 1
        rw [hd]
        exact x.property
      exact ⟨⟨d, hdker⟩, Subtype.ext hd⟩
  · intro g
    obtain ⟨y, hy⟩ := hp g
    let x := (signSplit F).symm y
    obtain ⟨d, hd⟩ := lambdaAll_surjective F (rho F x)
    have h : x * (jHat F d)⁻¹ ∈ (rho F).toMonoidHom.ker := by
      show rho F (x * (jHat F d)⁻¹) = 1
      rw [map_mul, map_inv, ← hd]
      exact mul_inv_cancel _
    refine ⟨⟨x * (jHat F d)⁻¹, h⟩, ?_⟩
    show artin F (x * (jHat F d)⁻¹) = g
    rw [map_mul, map_inv, (hker (jHat F d)).mp ⟨d, rfl⟩, inv_one, mul_one]
    exact hy

local notation "Good" => {p : Nat.Primes // ¬ (p.val : ℤ) ∣ discr F}

/-- Paper: Complete proof of Proposition IV.1.9.3.1, p. 404. Infinitely many
rational primes are unramified in F, and a place can be chosen above each. -/
theorem unramified_places :
    Infinite Good ∧ ∃ w : Good → Places, ∀ p, (p.val.val : 𝓞 F) ∈ (w p).asIdeal := by
  classical
  have hbad : {p : Nat.Primes | (p.val : ℤ) ∣ discr F}.Finite := by
    refine (Set.Finite.preimage Subtype.val_injective.injOn
      (Set.finite_Iic (discr F).natAbs)).subset ?_
    intro p hp
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F))
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hp)
  refine ⟨hbad.infinite_compl.to_subtype, ?_⟩
  have hex (p : Good) : ∃ v : Places, (p.val.val : 𝓞 F) ∈ v.asIdeal := by
    let P : Ideal ℤ := Ideal.span {(p.val.val : ℤ)}
    have hp := Nat.prime_iff_prime_int.mp p.val.property
    let _ : P.IsMaximal := hp.isMaximal_span_singleton
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) P
    let _ := hQP
    have hmem : (p.val.val : 𝓞 F) ∈ Q := by
      simpa only [map_natCast] using
        (Ideal.mem_of_liesOver Q P (p.val.val : ℤ)).mp (Ideal.mem_span_singleton_self _)
    exact ⟨⟨Q, hQ.isPrime, fun h ↦ (Nat.cast_ne_zero.mpr p.val.property.ne_zero)
      (by simpa only [h, Ideal.mem_bot] using hmem)⟩, hmem⟩
  exact ⟨fun p ↦ (hex p).choose, fun p ↦ (hex p).choose_spec⟩

section

private theorem place_liesOver_rationalPrime (v : Places) (p : Nat.Primes)
    (hp : (p.val : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  have hmax := (Nat.prime_iff_prime_int.mp p.property).isMaximal_span_singleton
  refine ⟨hmax.eq_of_le (v.isPrime.comap (algebraMap ℤ (𝓞 F))).ne_top ?_⟩
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  exact (Ideal.mem_under ℤ v.asIdeal).mpr (by simpa only [map_natCast] using hp)

private theorem rationalPrime_eq_of_mem_place (v : Places) (p q : Nat.Primes)
    (hp : (p.val : 𝓞 F) ∈ v.asIdeal) (hq : (q.val : 𝓞 F) ∈ v.asIdeal) : p = q := by
  let _ := place_liesOver_rationalPrime F v p hp
  have hqmem := (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p.val : ℤ)}) (q.val : ℤ)).mpr
    (by simpa only [map_natCast] using hq)
  have hdvd : p.val ∣ q.val := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hqmem)
  exact Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp hdvd).symm

end

/-- Paper: Complete (IV.1.9.3.4), p. 404. Finite support for each idèle
justifies the finite sum even for an infinite set of primes. -/
theorem ord_support_finite (w : Good → Places)
    (hw : ∀ p, (p.val.val : 𝓞 F) ∈ (w p).asIdeal) (S : Set Good) (x : Ifin) :
    (Function.support fun p : S ↦ FiniteAdeleRing.adicOrd x (w p.val)).Finite := by
  have hinj : Function.Injective w := by
    intro p q h
    exact Subtype.ext (rationalPrime_eq_of_mem_place F (w p) p.val q.val (hw p) (h ▸ hw q))
  exact Set.Finite.preimage (hinj.comp Subtype.val_injective).injOn
    (Filter.eventually_cofinite.mp (FiniteAdeleRing.eventually_adicOrd_eq_zero x))

section

open Classical in
private theorem adicOrd_rationalPrime (v : Places) (p q : Good)
    (hq : (q.val.val : 𝓞 F) ∈ v.asIdeal) :
    FiniteAdeleRing.adicOrd (jfin (Units.mk0 (p.val.val : F)
      (Nat.cast_ne_zero.mpr p.val.property.ne_zero))) v = if p = q then 1 else 0 := by
  rw [FiniteAdeleRing.adicOrd_def, FiniteAdeleRing.unitEmbedding_apply,
    FiniteAdeleRing.algebraMap_apply, v.valuedAdicCompletion_eq_valuation', Units.val_mk0,
    ← map_natCast (algebraMap (𝓞 F) F) p.val.val]
  by_cases h : p = q
  · subst p
    let P : Ideal ℤ := Ideal.span {(q.val.val : ℤ)}
    let _ : v.asIdeal.LiesOver P := place_liesOver_rationalPrime F v q.val hq
    have hp := Nat.prime_iff_prime_int.mp q.val.property
    let _ : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hp).mp q.property v.asIdeal v.isPrime
        (by simpa only [Int.cast_natCast] using hq)
    have hq0 : (q.val.val : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr q.val.property.ne_zero
    have hmap : P.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(q.val.val : 𝓞 F)} := by
      simp only [P, Ideal.map_span, Set.image_singleton, map_natCast]
    have hmap0 : P.map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
      rw [hmap]
      exact fun h ↦ hq0 (by simpa only [h, Ideal.mem_bot] using
        (Ideal.mem_span_singleton_self (q.val.val : 𝓞 F)))
    have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P v.asIdeal hmap0
    rw [hmap, Ideal.ramificationIdx_eq_one v.asIdeal ℤ] at hm
    simp only [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hq0,
      ← hm, WithZero.log_exp, neg_neg, Nat.cast_one, ite_true]
  · have hnot : (p.val.val : 𝓞 F) ∉ v.asIdeal := fun hp ↦
      h (Subtype.ext (rationalPrime_eq_of_mem_place F v p.val q.val hp hq))
    rw [v.valuation_eq_one_iff_notMem.mpr hnot, WithZero.log_one, neg_zero, ite_eq_right h]

end

open Classical in
/-- Paper: Complete (IV.1.9.3.4), p. 404. Every subset of the unramified primes
yields a continuous parity character trivial on finite units. Testing at the
rational primes recovers the subset from the restriction to principal idèles. -/
theorem quadratic_characters (w : Good → Places)
    (hw : ∀ p, (p.val.val : 𝓞 F) ∈ (w p).asIdeal) :
    ∃ χ : Set Good → (Ifin →ₜ* ℤˣ),
      (∀ S x, χ S x =
        (-1 : ℤˣ) ^ (∑ᶠ p : S, FiniteAdeleRing.adicOrd x (w p.val))) ∧
      (∀ S (u : Uf), χ S u.val = 1) ∧
      (∀ S (p : Good), χ S (jfin (Units.mk0 (p.val.val : F)
        (Nat.cast_ne_zero.mpr p.val.property.ne_zero))) = if p ∈ S then -1 else 1) ∧
      Function.Injective (fun S ↦ (χ S).toMonoidHom.comp jfin) := by
  classical
  let order (S : Set Good) (x : Ifin) (p : S) := FiniteAdeleRing.adicOrd x (w p.val)
  let f (S : Set Good) : Ifin →* ℤˣ :=
    { toFun := fun x ↦ (-1 : ℤˣ) ^ (∑ᶠ p : S, order S x p)
      map_one' := by simp only [order, FiniteAdeleRing.adicOrd_one, finsum_zero, zpow_zero]
      map_mul' := fun x y ↦ by
        dsimp only [order]
        simp only [FiniteAdeleRing.adicOrd_mul, finsum_add_distrib
          (ord_support_finite F w hw S x) (ord_support_finite F w hw S y), zpow_add] }
  have hf (S : Set Good) (x : Uf) : f S x.val = 1 := by
    have hz (p : S) : order S x.val p = 0 :=
      FiniteAdeleRing.adicOrd_eq_zero_iff.mpr
        (FiniteAdeleRing.mem_integralUnits_iff.mp x.property (w p.val))
    show (-1 : ℤˣ) ^ (∑ᶠ p : S, order S x.val p) = 1
    simp only [hz, finsum_zero, zpow_zero]
  let χ (S : Set Good) : Ifin →ₜ* ℤˣ :=
    ⟨f S, (f S).continuous_of_isOpen_ker <| (f S).ker.isOpen_of_mem_nhds (g := 1)
      (Filter.mem_of_superset ((TauCeti.isOpen_integralUnits (𝓞 F) F).mem_nhds (Uf).one_mem)
        (fun x hx ↦ hf S ⟨x, hx⟩))⟩
  have htest (S : Set Good) (p : Good) :
      χ S (jfin (Units.mk0 (p.val.val : F) (Nat.cast_ne_zero.mpr p.val.property.ne_zero))) =
        if p ∈ S then -1 else 1 := by
    let a := Units.mk0 (p.val.val : F) (Nat.cast_ne_zero.mpr p.val.property.ne_zero)
    show (-1 : ℤˣ) ^ (∑ᶠ q : S, order S (jfin a) q) = _
    have heval (q : S) : order S (jfin a) q = if p = q.val then 1 else 0 :=
      adicOrd_rationalPrime F (w q.val) p q.val (hw q.val)
    rw [finsum_congr heval]
    by_cases hp : p ∈ S
    · let i : S := ⟨p, hp⟩
      have hs : (∑ᶠ q : S, if p = q.val then (1 : ℤ) else 0) = 1 := by
        rw [finsum_eq_single _ i (fun q hq ↦ ite_eq_right (fun h ↦ hq (Subtype.ext h.symm)))]
        exact ite_eq_left rfl
      rw [hs, zpow_one, ite_eq_left hp]
    · have hq (q : S) : (if p = q.val then (1 : ℤ) else 0) = 0 :=
        ite_eq_right (fun (h : p = q.val) ↦ hp (h.symm ▸ q.property))
      simp only [hq, finsum_zero, zpow_zero, ite_eq_right hp]
  refine ⟨χ, fun _ _ ↦ rfl, hf, htest, ?_⟩
  intro S T h
  ext p
  let a := Units.mk0 (p.val.val : F) (Nat.cast_ne_zero.mpr p.val.property.ne_zero)
  have hval : χ S (jfin a) = χ T (jfin a) := DFunLike.congr_fun h a
  rw [htest S p, htest T p] at hval
  constructor
  · intro hp
    by_contra ht
    exact (by decide : (-1 : ℤˣ) ≠ 1) (by simpa only [ite_eq_left hp, ite_eq_right ht] using hval)
  · intro ht
    by_contra hp
    exact (by decide : (-1 : ℤˣ) ≠ 1)
      (by simpa only [ite_eq_right hp, ite_eq_left ht] using hval.symm)

section

local notation "Zhat" => completion (GrpCat.of (Multiplicative ℤ))

private theorem complete_uniformizer_product {M U : Type} [Group M] [Group U]
    [TopologicalSpace M] [TopologicalSpace U] [IsTopologicalGroup M] [IsTopologicalGroup U]
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U]
    (e : M ≃ₜ* Multiplicative ℤ × U) : Nonempty (Hat M ≃ₜ* U × Zhat) := by
  let z : Multiplicative ℤ →* Zhat :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (Multiplicative ℤ))).hom
  let f : M →ₜ* U × Zhat :=
    ⟨((MonoidHom.snd _ _).prod (z.comp (MonoidHom.fst _ _))).comp e.toMonoidHom,
      (continuous_snd.comp e.continuous).prodMk
        ((continuous_of_discreteTopology (f := z)).comp (continuous_fst.comp e.continuous))⟩
  let l := lift f
  let gZ : Multiplicative ℤ →* Hat M :=
    ((eta M).comp e.symm.toMonoidHom).comp (MonoidHom.inl _ _)
  let gZlift := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv _ _).symm gZ
  let g (p : U × Zhat) : Hat M := eta M (e.symm (1, p.1)) * gZlift p.2
  have hg : Continuous g :=
    ((continuous_eta M).comp (e.symm.continuous.comp (continuous_const.prodMk continuous_fst))).mul
      (gZlift.continuous.comp continuous_snd)
  have hinv : g ∘ l = id := (denseRange_eta M).equalizer (hg.comp l.continuous) continuous_id
    (funext fun x ↦ by
      show g (l (eta M x)) = eta M x
      rw [lift_eta]
      show eta M (e.symm (1, (e x).2)) * gZlift (etaFn _ (e x).1) = eta M x
      rw [show gZlift (etaFn _ (e x).1) = eta M (e.symm ((e x).1, 1)) from
        TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ gZ (e x).1,
        ← map_mul, ← map_mul]
      simp only [Prod.mk_mul_mk, one_mul, mul_one, Prod.eta, ContinuousMulEquiv.symm_apply_apply])
  have hd : DenseRange (Prod.map (id : U → U) (etaFn (GrpCat.of (Multiplicative ℤ)))) :=
    Function.surjective_id.denseRange.prodMap
      (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of (Multiplicative ℤ)))
  have hsub : Set.range (Prod.map (id : U → U) (etaFn (GrpCat.of (Multiplicative ℤ)))) ⊆
      Set.range l := by
    intro p hp
    obtain ⟨⟨u, n⟩, rfl⟩ := hp
    refine ⟨eta M (e.symm (n, u)), ?_⟩
    rw [lift_eta]
    show ((e (e.symm (n, u))).2, z (e (e.symm (n, u))).1) = (u, etaFn _ n)
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hl : DenseRange l := Dense.mono hsub hd
  have hclosed : IsClosed (Set.range l) := (isCompact_range l.continuous).isClosed
  let equiv := MulEquiv.ofBijective l.toMonoidHom
    ⟨fun x y h ↦ (congrFun hinv x).symm.trans ((congrArg g h).trans (congrFun hinv y)),
      Set.range_eq_univ.mp (hclosed.closure_eq.symm.trans hl.closure_eq)⟩
  exact ⟨{ equiv with
    continuous_toFun := l.continuous
    continuous_invFun := l.continuous.continuous_symm_of_equiv_compact_to_t2 (f := equiv.toEquiv) }⟩

end

/-- Paper: Complete proof of Proposition IV.1.9.3.1, p. 404. Choosing a
uniformizer splits the completed local multiplicative group. -/
theorem local_completion_split (v : Places) :
    Nonempty (Hat (v.adicCompletion F)ˣ ≃ₜ*
      (v.adicCompletionIntegers F).unitGroup × completion (GrpCat.of (Multiplicative ℤ))) :=
  by
    let K := v.adicCompletion F
    let U := (v.adicCompletionIntegers F).unitGroup
    have hU : TauCeti.unitFiltration K 0 = U := by
      ext u
      exact (v.mem_unitFiltration_zero_adicCompletion_iff (K := F)).trans
        (Valuation.mem_unitGroup_iff _ Valued.v _).symm
    obtain ⟨π, hπ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
    have hex : Nonempty (Kˣ ≃ₜ* Multiplicative ℤ × TauCeti.unitFiltration K 0) :=
      ⟨TauCeti.unitsEquivIntProd K π hπ⟩
    rw [hU] at hex
    obtain ⟨e⟩ := hex
    let _ : CompactSpace U := isCompact_iff_compactSpace.mp
      (hU ▸ TauCeti.isCompact_unitFiltration (K := K) 0)
    let _ : TotallyDisconnectedSpace Kˣ :=
      Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)
    exact complete_uniformizer_product e

section

open TopologicalSpace

private theorem secondCountable_integer_completion :
    SecondCountableTopology (completion (GrpCat.of (Multiplicative ℤ))) := by
  let G := GrpCat.of (Multiplicative ℤ)
  have hz : Function.Surjective (Subgroup.zpowers : Multiplicative ℤ → Subgroup (Multiplicative ℤ)) :=
    fun H ↦ H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  let _ : Countable (Subgroup (Multiplicative ℤ)) := hz.countable
  let _ : Countable (FiniteIndexNormalSubgroup G) :=
    (FiniteIndexNormalSubgroup.toSubgroup_injective (G := G)).countable
  let _ : ∀ H : FiniteIndexNormalSubgroup G, SecondCountableTopology ((diagram G).obj H) :=
    fun H ↦ inferInstanceAs (SecondCountableTopology (G ⧸ H.toSubgroup))
  let _ : SecondCountableTopology (∀ H : FiniteIndexNormalSubgroup G, (diagram G).obj H) :=
    inferInstance
  exact (Topology.IsEmbedding.subtypeVal
    (p := fun x : (∀ H : FiniteIndexNormalSubgroup G, (diagram G).obj H) ↦
      x ∈ ProfiniteGrp.limitConePtAux (diagram G))).secondCountableTopology

private theorem local_openSubgroups_countable :
    Countable (OpenSubgroup (∀ v : Places, Hat (v.adicCompletion F)ˣ)) := by
  let _ : SecondCountableTopology (completion (GrpCat.of (Multiplicative ℤ))) :=
    secondCountable_integer_completion
  let _ : ∀ v : Places, SecondCountableTopology (Hat (v.adicCompletion F)ˣ) := fun v ↦ by
    obtain ⟨e⟩ := local_completion_split F v
    let _ : SecondCountableTopology (v.adicCompletion F)ˣ :=
      Units.isEmbedding_val₀.secondCountableTopology
    let _ : SecondCountableTopology (v.adicCompletionIntegers F).unitGroup :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    exact e.toHomeomorph.secondCountableTopology
  let _ : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let _ : Countable (𝓞 F) := (IsFractionRing.injective (𝓞 F) F).countable
  let _ : Countable Places := inferInstance
  let _ : SecondCountableTopology (∀ v : Places, Hat (v.adicCompletion F)ˣ) := inferInstance
  let P := ∀ v : Places, Hat (v.adicCompletion F)ˣ
  let _ : Countable (Clopens P) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let incl (V : OpenSubgroup P) : Clopens P := ⟨V, ⟨V.isClosed, V.isOpen⟩⟩
  exact Function.Injective.countable (f := incl) fun _ _ h ↦
    SetLike.coe_injective (congrArg (fun s : Clopens P ↦ (s : Set P)) h)

end

/-- Paper: Complete proof of Proposition IV.1.9.3.1, p. 404. The product admits
a countable basis of open subgroups at the identity. -/
theorem local_product_basis :
    ∃ B : ℕ → OpenSubgroup (∀ v : Places, Hat (v.adicCompletion F)ˣ), ∀ U : Set (∀ v : Places, Hat (v.adicCompletion F)ˣ),
      IsOpen U → 1 ∈ U → ∃ n, (B n : Set (∀ v : Places, Hat (v.adicCompletion F)ˣ)) ⊆ U := by
  let _ := local_openSubgroups_countable F
  obtain ⟨B, hB⟩ := exists_surjective_nat (OpenSubgroup (∀ v : Places, Hat (v.adicCompletion F)ˣ))
  refine ⟨B, fun U hU h1 ↦ ?_⟩
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  obtain ⟨n, hn⟩ := hB V.toOpenSubgroup
  exact ⟨n, hn.symm ▸ hV⟩

/-- Paper: Complete proof of Proposition IV.1.9.3.1, p. 404. The product of
the local completions admits only countably many continuous quadratic characters. -/
theorem local_quadratic_countable : Countable ((∀ v : Places, Hat (v.adicCompletion F)ˣ) →ₜ* ℤˣ) := by
  let P := ∀ v : Places, Hat (v.adicCompletion F)ˣ
  let _ := local_openSubgroups_countable F
  let ker (χ : P →ₜ* ℤˣ) : OpenSubgroup P :=
    ⟨χ.toMonoidHom.ker, (χ.toMonoidHom.continuous_iff_isOpen_ker).mp χ.continuous⟩
  refine Function.Injective.countable (f := ker) fun χ ψ h ↦ DFunLike.ext _ _ fun x ↦ ?_
  have h1 : χ x = 1 ↔ ψ x = 1 :=
    SetLike.ext_iff.mp (congrArg OpenSubgroup.toSubgroup h) x
  rcases Int.units_eq_one_or (χ x) with hc | hc
  · exact hc.trans (h1.mp hc).symm
  · rcases Int.units_eq_one_or (ψ x) with hp | hp
    · exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) (hc.symm.trans (h1.mpr hp)))
    · exact hc.trans hp.symm

/-- Paper: Complete Proposition IV.1.9.3.1, p. 404. Some nonidentity element
of the completed discrete scalars is invisible at every finite place. -/
theorem lambdaAll_kernel_nontrivial : Nontrivial (lambdaAll F).toMonoidHom.ker := by
  classical
  by_contra h
  let _ := not_nontrivial_iff_subsingleton.mp h
  have hinj : Function.Injective (lambdaAll F) :=
    (injective_iff_map_eq_one (lambdaAll F)).mpr fun d hd ↦
      congrArg Subtype.val (Subsingleton.elim (⟨d, hd⟩ : (lambdaAll F).toMonoidHom.ker) 1)
  let P := ∀ v : Places, Hat (v.adicCompletion F)ˣ
  let e₀ := MulEquiv.ofBijective (lambdaAll F).toMonoidHom ⟨hinj, lambdaAll_surjective F⟩
  let e : Dhat ≃ₜ* P :=
    { e₀ with
      continuous_toFun := (lambdaAll F).continuous
      continuous_invFun := (lambdaAll F).continuous.continuous_symm_of_equiv_compact_to_t2
        (f := e₀.toEquiv) }
  obtain ⟨hG, w, hw⟩ := unramified_places F
  obtain ⟨χ, -, -, -, hχ⟩ := quadratic_characters F w hw
  let extend (S : Set Good) : Dhat →ₜ* ℤˣ :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Fˣ ℤˣ).symm
      ((χ S).toMonoidHom.comp jfin)
  let c (S : Set Good) : P →ₜ* ℤˣ := (extend S).comp e.symm.toContinuousMonoidHom
  have hc : Function.Injective c := by
    intro S T hST
    apply hχ
    refine DFunLike.ext _ _ fun a ↦ ?_
    have hv : extend S (e.symm (e (etaFn (GrpCat.of Fˣ) a))) =
        extend T (e.symm (e (etaFn (GrpCat.of Fˣ) a))) := DFunLike.congr_fun hST _
    simpa only [ContinuousMulEquiv.symm_apply_apply, extend,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn] using hv
  let _ := local_quadratic_countable F
  let _ := hc.countable
  let _ := hG
  obtain ⟨f, hf⟩ := exists_injective_nat (Set Good)
  exact Function.cantor_injective ((Infinite.natEmbedding Good) ∘ f)
    ((Infinite.natEmbedding Good).injective.comp hf)

/-- The completed principal diagonal is nonconstant both before and after
projection. Its restriction to the kernel remains nontrivial as well. -/
theorem local_nonvacuous :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ))
      (d : completion (GrpCat.of ℚˣ)),
      lambdaV ℚ v d ≠ 1 ∧ lambdaAll ℚ d ≠ 1 ∧ rho ℚ (jHat ℚ d) ≠ 1 ∧
      ∃ x : (lambdaAll ℚ).toMonoidHom.ker, jHat ℚ x.val ≠ 1 := by
  classical
  obtain ⟨hInf, w, -⟩ := unramified_places ℚ
  let _ := hInf
  let v := w (Infinite.natEmbedding _ 0)
  let K := v.adicCompletion ℚ
  obtain ⟨π, hπ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  let parity : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun n ↦ (-1 : ℤˣ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n ↦ by simp only [toAdd_mul, zpow_add] }
  let χ : Kˣ →ₜ* ℤˣ := ⟨parity.comp (TauCeti.normalizedValuation K),
    (continuous_of_discreteTopology (f := parity)).comp (TauCeti.continuous_normalizedValuation K)⟩
  have hχ : χ π = -1 := by
    show (-1 : ℤˣ) ^ (TauCeti.normalizedValuation K π).toAdd = -1
    rw [hπ, toAdd_ofAdd, zpow_one]
  have hη : eta Kˣ π ≠ 1 := by
    intro h
    have he := lift_eta χ π
    rw [h, map_one, hχ] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he.symm
  obtain ⟨d, hd⟩ := lambdaAll_surjective ℚ (Function.update 1 v (eta Kˣ π))
  have hdv : lambdaAll ℚ d v = eta Kˣ π :=
    (congrFun hd v).trans (Function.update_self _ _ _)
  have hAll : lambdaAll ℚ d ≠ 1 := fun h ↦ hη (hdv.symm.trans (congrFun h v))
  have hV : lambdaV ℚ v d ≠ 1 := fun h ↦ hη (hdv.symm.trans ((lambdaAll_apply ℚ d v).trans h))
  let _ := lambdaAll_kernel_nontrivial ℚ
  obtain ⟨x, hx⟩ := exists_ne (1 : (lambdaAll ℚ).toMonoidHom.ker)
  have hj : Function.Injective (jHat ℚ) := fun _ _ h ↦
    (signed_artin_exact ℚ).1 (congrArg (signSplit ℚ) h)
  refine ⟨v, d, hV, hAll, hAll, x, fun h ↦ hx (Subtype.ext ?_)⟩
  exact hj (h.trans (map_one (jHat ℚ)).symm)

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
