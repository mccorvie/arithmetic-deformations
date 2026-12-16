module

public import Masullo.PartIV.Chapter2.BoundedFormalStack
public import Mathlib.Topology.Constructible
public import Mathlib.Data.ZMod.Basic
import Masullo.PartIV.Chapter2.ClosedFibreSlopes_Imports

/-! Complete IV.2.4.5, pp. 421–423. The cycle calculation uses the unweighted
average and fixes k under Frobenius. The rational subspaces are over k((h)). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

open scoped Polynomial
local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R
local notation "Sub" k:max r:max => Submodule (LaurentSeries k) (Fin r → LaurentSeries k)

section
variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]

private theorem split_etale [Nontrivial A] [Algebra k A] [Module.Finite k A] [Algebra.Etale k A]
    (f : A ≃ₐ[k] A) :
    ∃ (d : ℕ) (σ : Equiv.Perm (Fin (d+1))) (e : A ≃+* (Fin (d+1) → k)),
      (∀ i x, e (algebraMap k A x) i = x) ∧ ∀ i a, e (f a) i = e a (σ i) := by
  classical
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := PrimeSpectrum A)).ne'
  let p := (Fintype.equivFinOfCardEq hd).symm
  let τ := (PrimeSpectrum.comapEquiv f.symm.toRingEquiv).toEquiv
  let σ := (p.trans τ).trans p.symm
  let E := Algebra.FormallyEtale.equivPiOfIsSepClosed k A
  let e := E.toRingEquiv.trans (RingEquiv.piCongrLeft (fun _ => k) p).symm
  have he (x : A) (i : Fin (d+1)) : e x i = E x (p i) := rfl
  refine ⟨d, σ, e, fun i x => ?_, fun i a => ?_⟩
  · rw [he, E.commutes]; rfl
  · have h : p (σ i) = τ (p i) := p.apply_symm_apply _
    rw [he, he, h]
    exact (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap f.toAlgHom a (p i)).symm

private theorem split_tensor {R V : Type*} [CommRing R] [IsLocalRing R] [CommRing V]
    [Nontrivial V] [Algebra R V] [Module.Finite R V] [Algebra.Etale R V] [Algebra R k]
    (f : V ≃ₐ[R] V) (e : V ⊗[R] k ≃+* A) (i : V →+* A) (j : k →+* A)
    (φ : A →+* A) (he : ∀ x y, e (x ⊗ₜ[R] y) = i x * j y)
    (hf : ∀ z, e (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id R k) z) = φ (e z))
    {π : R} (hπ : algebraMap R k π = 0) :
    i (algebraMap R V π) = 0 ∧
    ∃ (d : ℕ) (σ : Equiv.Perm (Fin (d+1))) (E : A ≃+* (Fin (d+1) → k)),
      (∀ l x, E (j x) l = x) ∧ ∀ l a, E (φ a) l = E a (σ l) := by
  have hi : (algebraMap R V π) ⊗ₜ[R] (1 : k) = 0 := by
    rw [← mul_one (algebraMap R V π), ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, hπ, zero_mul,
      TensorProduct.tmul_zero]
  have h₀ := he (algebraMap R V π) 1
  rw [hi, map_zero, map_one, mul_one] at h₀
  refine ⟨h₀.symm, ?_⟩
  let := Module.free_of_flat_of_isLocalRing (R := R) (P := V)
  let g := Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) f
  obtain ⟨d, σ, E, hE, hσ⟩ := split_etale g
  let c := Algebra.TensorProduct.comm R V k
  let F := (e.symm.trans c.toRingEquiv).trans E
  refine ⟨d, σ, F, fun l x => ?_, fun l a => ?_⟩
  · have hx := he 1 x
    rw [map_one, one_mul] at hx
    rw [← hx]
    change E (c (e.symm (e _))) l = x
    rw [e.symm_apply_apply, Algebra.TensorProduct.comm_tmul]
    exact hE l x
  · obtain ⟨z, rfl⟩ := e.surjective a
    rw [← hf]
    change E (c (e.symm (e _))) l = E (c (e.symm (e _))) (σ l)
    have hc : c (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id R k) z) = g (c z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl
    rw [e.symm_apply_apply, e.symm_apply_apply, hc, hσ]
end

section
variable {k A : Type*} [Field k] [CommRing A] {ι : Type*}
open PowerSeries

private theorem split_series (E : A ≃+* (ι → k)) :
    ∃ e : PowerSeries A ≃+* (ι → PowerSeries k),
      (∀ i x, e (C x) i = C (E x i)) ∧ ∀ i, e X i = X := by
  let F (i : ι) := (Pi.evalRingHom (fun _ => k) i).comp E.toRingHom
  let f := RingHom.pi fun i => PowerSeries.map (F i)
  have hf (x : PowerSeries A) (n : ℕ) (i : ι) : coeff n (f x i) = E (coeff n x) i :=
    coeff_map (F i) n x
  have hi : Function.Injective f := by
    intro x y h
    exact PowerSeries.ext fun n => E.injective (funext fun i => by rw [← hf, ← hf, h])
  have hs : Function.Surjective f := by
    intro x
    refine ⟨PowerSeries.mk (fun n => E.symm fun i => coeff n (x i)), ?_⟩
    funext i
    apply PowerSeries.ext fun n => ?_
    rw [hf, coeff_mk, E.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective f ⟨hi,hs⟩, fun i x => map_C (F i) x, fun i => map_X (F i)⟩

private theorem split_frob (E : A ≃+* (ι → k)) (σ : Equiv.Perm ι)
    (e : PowerSeries A ≃+* (ι → PowerSeries k)) (he : ∀ i x, e (C x) i = C (E x i))
    (hx : ∀ i, e X i = X) (φ : A →+* A) (f : PowerSeries A →+* PowerSeries A)
    (hf : ∀ x, f (C x) = C (φ x)) (hφ : ∀ i a, E (φ a) i = E a (σ i))
    (q : ℕ) (hq : 1 < q) (hX : f X = X^q) (i : ι) (x : PowerSeries A) :
    e (f x) i = subst ((X : PowerSeries k)^q) (e x (σ i)) := by
  let a : PowerSeries k := X^q
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero' (by
    dsimp only [a]
    rw [map_pow, constantCoeff_X, zero_pow (by omega : q ≠ 0)])
  let p (l : ι) := (Pi.evalRingHom (fun _ => PowerSeries k) l).comp e.toRingHom
  let s : PowerSeries k →+* PowerSeries k := (substAlgHom ha).toRingHom
  have hs (y : PowerSeries k) : s y = subst a y := congrFun (coe_substAlgHom ha) y
  have hc : (p i).comp f = s.comp (p (σ i)) := by
    apply ringHom_ext_of_mem (I := Ideal.span {(X : PowerSeries k)})
    · apply RingHom.ext fun z => ?_
      change e (f (C z)) i = s (e (C z) (σ i))
      rw [hs, hf, he, hφ, he, subst_C]
      rfl
    · change e (f X) i = s (e X (σ i))
      rw [hs, hX, map_pow, Pi.pow_apply, hx, hx, subst_X ha]
    · change e (f X) i ∈ _
      rw [hX, map_pow, Pi.pow_apply, hx, Ideal.mem_span_singleton]
      exact dvd_pow_self _ (by omega)
  exact (RingHom.congr_fun hc x).trans (hs _)

private theorem split_factor {V : Type*} [CommRing V] (π : V) (i : V →+* A)
    (hi : i π = 0) (t : PowerSeries V) (n : ℕ)
    (h : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) t = X^n) :
    PowerSeries.map i t = X^n := by
  let I := Ideal.span {π}
  have hI : I ≤ RingHom.ker i := (Ideal.span_singleton_le_iff_mem _).mpr hi
  let g := Ideal.Quotient.lift I i (fun _ hx => hI hx)
  have h' := congrArg (PowerSeries.map g) h
  rw [map_pow, map_X] at h'
  refine Eq.trans ?_ h'
  apply PowerSeries.ext fun m => ?_
  rw [coeff_map, coeff_map, coeff_map]
  rfl

end

section
open IsLocalRing
variable {V D : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing D] [IsDomain D] [Algebra V D] {r : ℕ}

-- The adjugate embeds the cokernel into a sum of copies of the Weierstrass quotient.
private theorem degree_free (e : D ≃ₐ[V] PowerSeries V) [IsAdicComplete (maximalIdeal V) V]
    (A : Mat D r) (h : PowerSeries.map (residue V) (e A.det) ≠ 0) :
    let Q := (Fin r → D) ⧸ A.mulVecLin.range.restrictScalars V
    Module.Finite V Q ∧ Module.Free V Q := by
  let I := Ideal.span {e A.det}
  let S := PowerSeries V ⧸ I
  let b := (AdjoinRoot.powerBasisAux'
    (PowerSeries.isDistinguishedAt_weierstrassDistinguished h).monic).map
      (PowerSeries.algEquivQuotientWeierstrassDistinguished h).toLinearEquiv
  let : Module.Finite V S := Module.Finite.of_basis b
  let : Module.Free V S := Module.Free.of_basis b
  let f := (Ideal.Quotient.mkₐ V I).comp e.toAlgHom
  let g : (Fin r → D) →ₗ[V] (Fin r → S) :=
    LinearMap.pi fun i => f.toLinearMap.comp (LinearMap.proj i)
  let l := g.comp (A.adjugate.mulVecLin.restrictScalars V)
  have hz (x : Fin r → D) : l x = 0 ↔ ∀ i, A.det ∣ A.adjugate.mulVec x i := by
    rw [funext_iff]
    exact forall_congr' fun i => (Ideal.Quotient.eq_zero_iff_mem (I := I)
      (a := e (A.adjugate.mulVec x i))).trans (Ideal.mem_span_singleton.trans (map_dvd_iff e))
  have hk : l.ker = A.mulVecLin.range.restrictScalars V := by
    apply Submodule.ext fun x => ?_
    rw [LinearMap.mem_ker, hz]
    constructor
    · intro hx
      choose y hy using hx
      have he : A.adjugate.mulVec x = A.det • y := funext hy
      have hd : A.det ≠ 0 := fun he => h (by rw [he, map_zero, map_zero])
      refine ⟨y, smul_right_injective (Fin r → D) hd ?_⟩
      dsimp only
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    · rintro ⟨y, rfl⟩ i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      exact dvd_mul_right _ _
  dsimp only
  rw [← hk]
  exact ⟨Module.Finite.equiv l.quotKerEquivRange.symm, Module.Free.of_equiv l.quotKerEquivRange.symm⟩

private theorem degree_mod_length (π : V) (hp : Irreducible π) (M : Type*)
    [AddCommGroup M] [Module V M] [Module.Finite V M] [Module.Free V M] :
    Module.length V (M ⧸ (LinearMap.lsmul V M π).range) = Module.finrank V M := by
  let n := Module.finrank V M
  let A := π • (1 : Mat V n)
  have he : LinearMap.lsmul V (Fin n → V) π = A.mulVecLin := by
    apply LinearMap.ext fun x => ?_
    simp only [A, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      LinearMap.lsmul_apply]
  rw [TauCeti.length_quotient_lsmul_congr (Module.finBasis V M).equivFun, he,
    Matrix.range_mulVecLin, ← Matrix.row_transpose, Matrix.length_quotient_span_range_eq_addVal_det,
    Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hp.addVal_pow]

-- Compare the two cokernels by pulling their defining submodules back to the same free module.
private theorem degree_reduce {S : Type*} [CommRing S] [Algebra V S] (f : D →ₐ[V] S)
    (hf : Function.Surjective f) (π : V) (hp : Irreducible π)
    (hk : ∀ x, f x = 0 ↔ ∃ y, π • y = x) (A : Mat D r)
    (h : let Q := (Fin r → D) ⧸ A.mulVecLin.range.restrictScalars V
         Module.Finite V Q ∧ Module.Free V Q) :
    Module.length V ((Fin r → S) ⧸ (A.map f).mulVecLin.range.restrictScalars V) =
      Module.finrank V ((Fin r → D) ⧸ A.mulVecLin.range.restrictScalars V) := by
  let P := A.mulVecLin.range.restrictScalars V
  let U := (A.map f).mulVecLin.range.restrictScalars V
  let Q := (Fin r → D) ⧸ P
  let g : (Fin r → D) →ₗ[V] (Fin r → S) :=
    LinearMap.pi fun i => f.toLinearMap.comp (LinearMap.proj i)
  have hg : Function.Surjective g := fun x => by
    choose y hy using fun i => hf (x i)
    exact ⟨y, funext hy⟩
  have hm (y) : g (A.mulVecLin y) = (A.map f).mulVecLin (g y) :=
    funext (RingHom.map_mulVec f.toRingHom A y)
  have he : U.comap g = (LinearMap.lsmul V Q π).range.comap P.mkQ := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := hg z
      have hy : g (x - A.mulVecLin y) = 0 := by rw [map_sub, hm, hz, sub_self]
      choose w hw using fun i => (hk ((x - A.mulVecLin y) i)).mp (congrFun hy i)
      have hw' : π • w = x - A.mulVecLin y := funext hw
      refine ⟨P.mkQ w, ?_⟩
      rw [LinearMap.lsmul_apply, ← map_smul, hw', map_sub,
        show P.mkQ (A.mulVecLin y) = 0 from (Submodule.Quotient.mk_eq_zero P).mpr ⟨y, rfl⟩, sub_zero]
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := P.mkQ_surjective z
      have hy : x - π • w ∈ P := by
        apply (Submodule.Quotient.mk_eq_zero P).mp
        rw [← Submodule.mkQ_apply, map_sub, map_smul]
        exact sub_eq_zero.mpr hz.symm
      obtain ⟨y, hy⟩ := hy
      have hw : g (π • w) = 0 := funext fun i => (hk _).mpr ⟨w i, rfl⟩
      exact ⟨g y, by rw [← hm, hy, map_sub, hw, sub_zero]⟩
  let : Module.Finite V Q := h.1
  let : Module.Free V Q := h.2
  rw [← LinearMap.length_quotient_comap_of_surjective g hg, he,
    LinearMap.length_quotient_comap_of_surjective _ P.mkQ_surjective, degree_mod_length π hp]

private theorem degree_length_series (k : Type*) [Field k] [Algebra V k]
    (hs : Function.Surjective (algebraMap V k)) (A : Mat (PowerSeries k) r) :
    Module.length V ((Fin r → PowerSeries k) ⧸ A.mulVecLin.range.restrictScalars V) =
      IsDiscreteValuationRing.addVal (PowerSeries k) A.det := by
  let S := PowerSeries k
  have hc : Function.Surjective (algebraMap k (ResidueField S)) := by
    intro a
    obtain ⟨x, rfl⟩ := residue_surjective a
    refine ⟨PowerSeries.constantCoeff x, ?_⟩
    apply Ideal.Quotient.eq.mpr
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      map_sub, PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C, sub_self]
  rw [(Submodule.Quotient.restrictScalarsEquiv V _).length_eq,
    Module.length_eq_of_surjective hs, IsLocalRing.length_restrictScalars k (PowerSeries k),
    ← Module.length_eq_of_surjective (R := ResidueField k)
      (M := ResidueField S) residue_surjective, Module.length_eq_of_surjective hc,
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one, mul_one, Matrix.range_mulVecLin,
    ← Matrix.row_transpose, Matrix.length_quotient_span_range_eq_addVal_det, Matrix.det_transpose]

-- If the determinant generates (t^m) and t reduces to X^a, the special fibre has length am.
private theorem degree_rank [IsAdicComplete (maximalIdeal V) V] (e : D ≃ₐ[V] PowerSeries V)
    (π : V) (hp : Irreducible π) (t : D) (m a : ℕ)
    (ht : PowerSeries.map (residue V) (e t) = PowerSeries.X ^ a)
    (A : Mat D r) (ha : Associated A.det (t^m)) :
    let Q := (Fin r → D) ⧸ A.mulVecLin.range.restrictScalars V
    Module.Finite V Q ∧ Module.Free V Q ∧ Module.finrank V Q = a*m := by
  let k := ResidueField V
  let f : D →ₐ[V] PowerSeries k :=
    { (PowerSeries.map (residue V)).comp e.toRingHom with
      commutes' := fun x => by
        exact (congrArg (PowerSeries.map (residue V)) (e.commutes x)).trans
          ((PowerSeries.map_C (residue V) x).trans
            (by rw [PowerSeries.algebraMap_apply, ResidueField.algebraMap_eq])) }
  have hf : Function.Surjective f :=
    (PowerSeries.map_surjective _ residue_surjective).comp e.surjective
  have hk (x : D) : f x = 0 ↔ ∃ y, π • y = x := by
    constructor
    · intro hx
      have hc (n : ℕ) : π ∣ PowerSeries.coeff n (e x) := by
        rw [← Ideal.mem_span_singleton, ← hp.maximalIdeal_eq, ← residue_eq_zero_iff]
        exact (PowerSeries.coeff_map (residue V) n (e x)).symm.trans
          ((congrArg (PowerSeries.coeff n) hx).trans (map_zero _))
      choose c hc using hc
      refine ⟨e.symm (PowerSeries.mk c), e.injective ?_⟩
      rw [map_smul, e.apply_symm_apply]
      exact PowerSeries.ext fun n => by
        rw [map_smul, PowerSeries.coeff_mk, smul_eq_mul, ← hc]
    · rintro ⟨y, rfl⟩
      have hz : residue V π = 0 := (residue_eq_zero_iff π).mpr (by
        rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self π)
      rw [map_smul, Algebra.smul_def, PowerSeries.algebraMap_apply,
        ResidueField.algebraMap_eq, hz, map_zero, zero_mul]
  have hdet : Associated (f A.det) (PowerSeries.X ^ (a*m)) := by
    rw [pow_mul, ← ht]
    have he := ha.map f
    rw [map_pow] at he
    exact he
  have hn : f A.det ≠ 0 := hdet.ne_zero_iff.mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hfree := degree_free e A hn
  refine ⟨hfree.1, hfree.2, ?_⟩
  have hl := degree_reduce f hf π hp hk A hfree
  have hd : (A.map f).det = f A.det := (f.map_det A).symm
  rw [degree_length_series k residue_surjective, hd,
    (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hdet,
    PowerSeries.irreducible_X.addVal_pow] at hl
  exact_mod_cast hl.symm
end

section
variable {D U O K : Type*} [CommRing D] [IsDomain D] [CommRing U] [Algebra D U]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

private theorem degree_det {t : D} (ht : Prime t) [IsLocalization.Away t U]
    {N r : ℕ} (C : GL (Fin r) U) (A B : Mat D r)
    (hA : A.map (algebraMap D U) = algebraMap D U t ^ N • (C⁻¹).val)
    (hB : B.map (algebraMap D U) = algebraMap D U t ^ N • C.val) :
    (∃ m : ℕ, Associated A.det (t^m)) ∧
      algebraMap D U A.det * C.val.det = algebraMap D U t ^ (N*r) := by
  let i := algebraMap D U
  have hi : Function.Injective i :=
    IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors ht.ne_zero)
  have hd : i A.det * C.val.det = i t ^ (N*r) := by
    have he : i A.det = (A.map i).det := i.map_det A
    rw [he, hA, Matrix.det_smul, Fintype.card_fin, mul_assoc, ← Matrix.det_mul,
      Units.inv_mul, Matrix.det_one, mul_one, pow_mul]
  refine ⟨?_, hd⟩
  have he : A.det ∣ t ^ ((N*r)+(N*r)) := by
    refine ⟨B.det, hi ?_⟩
    have hb : i B.det = (B.map i).det := i.map_det B
    rw [map_mul, hb, hB, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_left_comm,
      hd, map_pow, pow_add]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow ht _).mp he
  exact ⟨m, hm⟩

private theorem degree_order (i : D →+* U) (j : U →+* K) (l : D →+* O)
    (hc : j.comp i = (algebraMap O K).comp l) {t x : D} {y : U} {n m : ℕ}
    (ht : Irreducible (l t)) (hx : Associated x (t^m)) (he : i x * y = i t ^ n) :
    (m : ℤ) = n - WithZero.log (Ring.ordFrac O (j y)) := by
  have hp (a : D) : j (i a) = algebraMap O K (l a) := RingHom.congr_fun hc _
  have hv : Ring.ordFrac O (j (i t)) = WithZero.exp 1 := by
    rw [hp, Ring.ordFrac_irreducible ht]
  have hx' : Ring.ordFrac O (j (i x)) = WithZero.exp 1 ^ m := by
    obtain ⟨u, hu⟩ := hx.symm
    rw [← hu, map_mul, map_mul, map_mul, hp (u : D), Ring.ordFrac_of_isUnit (u.isUnit.map l),
      mul_one, map_pow, map_pow, map_pow, hv]
  have hh := congrArg (fun z => Ring.ordFrac O (j z)) he
  simp only [map_mul, map_pow, hx', hv] at hh
  have hn : (WithZero.exp (1 : ℤ)) ^ n ≠ 0 := pow_ne_zero _ WithZero.exp_ne_zero
  have hy := right_ne_zero_of_mul (hh.trans_ne hn)
  have hlog := congrArg WithZero.log hh
  rw [WithZero.log_mul (pow_ne_zero _ WithZero.exp_ne_zero) hy,
    WithZero.log_pow, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_one] at hlog
  exact eq_sub_of_add_eq hlog
end

section Reduction
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

/-- Paper: Complete IV.2.4.5, p. 421. Splitting at a geometric point into
a finite product of formal discs. Frobenius fixes the test field, permutes
the factors and raises the variable alone to the residue cardinality. -/
theorem closed_disc_split {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (k : Type u) [Field k] [IsAlgClosed k]
    [Algebra (v.adicCompletionIntegers F) k] [Algebra (𝓞 F) k]
    [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) k]
    (hk : algebraMap _ k (canonicalLocalUniformizer v) = 0) :
    let q := v.asIdeal.absNorm
    1 < q ∧ ∃ (d : ℕ) (σ : Equiv.Perm (Fin (d+1)))
      (e : LocalDisc F H w k ≃+* (Fin (d+1) → PowerSeries k)),
      (∀ i a, e (PowerSeries.C (LocalCoeffRing.fromParam F H w k a)) i = PowerSeries.C a) ∧
      (∀ i, e PowerSeries.X i = PowerSeries.X ∧
        e (familyDivisionFactor G v w k 1) i = PowerSeries.X^(q-1)) ∧
      ∀ i f, e (familyLocalFrobenius G s k f) i =
        PowerSeries.subst ((PowerSeries.X : PowerSeries k)^q) (e f (σ i)) := by
  intro q
  have hq : 1 < q := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff, ne_eq,
      Ideal.absNorm_eq_one_iff]
    exact ⟨v.ne_bot, v.isPrime.ne_top⟩
  let := s.intMap.toAlgebra
  obtain ⟨hfin, het, τ, _, _, _, _, _, _, _, _, _, _, hsplit⟩ :=
    bounded_finite_place G s 0 1 1 (by decide)
  obtain ⟨c, hc, hφ⟩ := hsplit k (⟨1, (pow_one _).trans hk⟩)
  let A := LocalCoeffRing F H w k
  let i := LocalCoeffRing.fromInt F H w k
  let j := LocalCoeffRing.fromParam F H w k
  obtain ⟨hi, d, σ, E, hj, hE⟩ :=
    split_tensor τ c i j (LocalCoeffRing.frob s k) hc hφ hk
  obtain ⟨e, he, hx⟩ := split_series E
  have ht : familyDivisionFactor G v w k 1 = (PowerSeries.X : PowerSeries A)^(q-1) := by
    have h := G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v) 0
    rw [pow_zero, one_mul] at h
    exact split_factor _ i hi _ _ h
  have hz : familyDivisionFactor G v w k 0 = (PowerSeries.X : PowerSeries A) := by
    have h : G.localDivisionFactor v w 0 = PowerSeries.X := by
      rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap,
        PowerSeries.map_X]
    rw [familyDivisionFactor, h]
    exact PowerSeries.map_X i
  have hX : familyLocalFrobenius G s k PowerSeries.X = (PowerSeries.X : PowerSeries A)^q := by
    have h := familyLocalFrobenius_divisionFactor_zero G s k
    rw [hz, ht] at h
    refine h.trans ?_
    exact (pow_succ' (PowerSeries.X : PowerSeries A) (q-1)).symm.trans
      (congrArg (fun n => (PowerSeries.X : PowerSeries A)^n) (Nat.sub_add_cancel hq.le))
  refine ⟨hq, d, σ, e, fun l x => ?_, fun l => ⟨hx l, ?_⟩, ?_⟩
  · exact (he l (j x)).trans (congrArg PowerSeries.C (hj l x))
  · rw [ht]
    have h : e (PowerSeries.X ^ (q-1)) l = PowerSeries.X ^ (q-1) := by
      rw [map_pow, Pi.pow_apply, hx]
    exact h
  · exact split_frob E σ e he hx (LocalCoeffRing.frob s k) (familyLocalFrobenius G s k)
      (familyLocalFrobenius_C G s k) hE q hq hX

section
private theorem degree_prime {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) : Prime (G.localDivisionFactor v w 1) := by
  let V := w.adicCompletionIntegers H
  obtain ⟨P, u, hm, he, hd, hf⟩ := G.localDivisionFactor_exists_eisenstein hw 0
  have hq : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  have hp : 0 < P.natDegree := by
    rw [hd, pow_zero, one_mul]
    exact Nat.sub_pos_of_lt hq
  have hP : Irreducible P := he.irreducible inferInstance hm.isPrimitive hp
  have hW : (G.localDivisionFactor v w 1).IsWeierstrassFactorization P (u : PowerSeries V) :=
    ⟨⟨he.isWeaklyEisensteinAt, hm⟩, u.isUnit, hf.trans (mul_comm _ _)⟩
  let e : AdjoinRoot P ≃ₐ[V] (PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w 1}) :=
    hW.algEquivQuotient
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp hP)
  have hn : G.localDivisionFactor v w 1 ≠ 0 := by
    rw [hf]
    exact mul_ne_zero u.ne_zero (fun h =>
      hm.ne_zero (Polynomial.coe_injective _ (h.trans Polynomial.coe_zero.symm)))
  exact (Ideal.span_singleton_prime hn).mp ((Ideal.Quotient.isDomain_iff_prime _).mp
    (e.symm.injective.isDomain e.symm))
end

/-- Paper: Complete IV.2.4.5, p. 422. Over V_w the finite free quotient
has rank (Q_v−1)(Nr−ord_t det C). The order is taken on the first division
disc. The rank equality avoids division and holds for each admissible N. -/
theorem closed_integral_degree {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (N r : ℕ)
    (C : GL (Fin r) (AdicLocalRing G v w (𝓞 F)))
    (hc : adicBound (familyDivisionFactor G v w (𝓞 F) 1) N C) :
    letI := divisionDisc_isDomain G hw 1
    letI := divisionDisc_isDiscreteValuationRing G hw 1
    letI := puncturedDivisionDiscField G hw 1
    letI := puncturedDivisionDisc_isFractionRing G hw 1
    let V := w.adicCompletionIntegers H
    let D := LocalDisc F H w (𝓞 F)
    letI := ((LocalDisc.fromBase F H w (𝓞 F)).comp PowerSeries.C).toAlgebra
    let i := algebraMap D (AdicLocalRing G v w (𝓞 F))
    let t := familyDivisionFactor G v w (𝓞 F) 1
    let d := WithZero.log (Ring.ordFrac (DivisionDisc G v w (𝓞 F) 1)
      (adicToPuncturedDisc G (𝓞 F) hw 0 C.val.det))
    ∃ A : Mat D r, A.map i = i t ^ N • (C⁻¹).val ∧
      let Q := (Fin r → D) ⧸ (LinearMap.range A.mulVecLin).restrictScalars V
      Module.Finite V Q ∧ Module.Free V Q ∧
        (Module.finrank V Q : ℤ) = (v.asIdeal.absNorm - 1 : ℤ) * ((N : ℤ)*r - d) := by
  intro V D i t d
  let := divisionDisc_isDomain G hw 1
  let := divisionDisc_isDiscreteValuationRing G hw 1
  let := puncturedDivisionDiscField G hw 1
  let := puncturedDivisionDisc_isFractionRing G hw 1
  let := ((LocalDisc.fromBase F H w (𝓞 F)).comp PowerSeries.C).toAlgebra
  let e : PowerSeries V ≃ₐ[V] D := AlgEquiv.ofCommutes
    (RingEquiv.ofBijective (LocalDisc.fromBase F H w (𝓞 F))
      ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
        PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩)
    (fun _ => rfl)
  let : IsDomain D := e.symm.injective.isDomain e.symm
  have ht : Prime t := (MulEquiv.prime_iff e (p := G.localDivisionFactor v w 1)).mpr
    (degree_prime G hw)
  obtain ⟨B, A, hB, hA⟩ := hc
  obtain ⟨⟨m, hm⟩, he⟩ := degree_det ht C A B hA hB
  have ho : (m : ℤ) = ↑(N*r) - d :=
    degree_order (t := t) (x := A.det) (y := C.val.det) (n := N*r) (m := m)
      i (adicToPuncturedDisc G (𝓞 F) hw 0) (toDivisionDisc G v w (𝓞 F) 1)
      (adicToPuncturedDisc_comp_algebraMap G (𝓞 F) hw 0)
      (divisionFactorDisc_irreducible G hw 1) hm he
  let s := canonicalLocalGround g hw
  let π := s.intMap (canonicalLocalUniformizer v)
  have hp : Irreducible π := localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v)
  have hr : PowerSeries.map (IsLocalRing.residue V) (e.symm t) =
      PowerSeries.X ^ (v.asIdeal.absNorm - 1) := by
    have h := G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v) 0
    rw [pow_zero, one_mul, localUniformizer_span_eq_maximalIdeal s _
      (canonicalLocalUniformizer_irreducible v)] at h
    have ht' : e.symm t = G.localDivisionFactor v w 1 :=
      e.symm_apply_apply (G.localDivisionFactor v w 1)
    rw [ht']
    exact h
  obtain ⟨hf, hfree, hrank⟩ := degree_rank e.symm π hp t m _ hr A hm
  refine ⟨A, hA, hf, hfree, ?_⟩
  have hq : 1 ≤ v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
  rw [hrank, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, ho, Nat.cast_mul]
end Reduction

local notation "h[" k "," n "]" => (HahnSeries.single (n : ℤ) 1 : LaurentSeries k)

section
variable {k : Type*} [Field k] {r : ℕ}

private def integralVectors (r : ℕ) :
    (Fin r → PowerSeries k) →ₗ[PowerSeries k] (Fin r → LaurentSeries k) :=
  LinearMap.pi fun i => (Algebra.linearMap _ _).comp (LinearMap.proj i)

private theorem integralVectors_apply (v : Fin r → PowerSeries k) (i : Fin r) :
    integralVectors r v i = (v i : LaurentSeries k) := rfl

private theorem integralVectors_injective : Function.Injective (integralVectors (k := k) r) :=
  fun _ _ h => funext fun i => HahnSeries.ofPowerSeries_injective (congrFun h i)

private theorem seriesLattice_eq_map (C : Mat (LaurentSeries k) r) :
    seriesLattice C =
      (seriesLattice (1 : Mat (LaurentSeries k) r)).map
        (C.mulVecLin.restrictScalars (PowerSeries k)) := by
  simp only [seriesLattice, Submodule.map_span, ← Set.range_comp]
  congr 1
  congr 1
  funext j
  have hcol : (fun i => (1 : Mat (LaurentSeries k) r) i j) = Pi.single j 1 := by
    ext i
    simp only [Matrix.one_apply, Pi.single_apply]
  rw [Function.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
    hcol, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col]
  rfl

private theorem standardLattice_eq_range :
    seriesLattice (1 : Mat (LaurentSeries k) r) = LinearMap.range (integralVectors r) := by
  rw [← Submodule.map_top, ← (Pi.basisFun (PowerSeries k) (Fin r)).span_eq,
    Submodule.map_span, ← Set.range_comp, seriesLattice]
  congr 1
  congr 1
  funext j i
  simp only [Function.comp_apply, Pi.basisFun_apply, integralVectors_apply,
    Pi.single_apply, Matrix.one_apply]
  split_ifs <;> simp_all only [map_one, map_zero]

private theorem seriesLattice_isFullLattice :
    (seriesLattice (1 : Mat (LaurentSeries k) r)).IsFullLattice (LaurentSeries k) := by
  have he : (fun j i => (1 : Mat (LaurentSeries k) r) i j) =
      Pi.basisFun (LaurentSeries k) (Fin r) := by
    funext j i
    simp only [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  rw [seriesLattice, he]
  infer_instance

private theorem shiftLattice_mem (n : ℤ) (L : Lat k r) (x : Fin r → LaurentSeries k) :
    x ∈ shiftLattice n L ↔ ∃ y ∈ L, h[k,n] • y = x := by
  let f := (LinearMap.lsmul (LaurentSeries k) (Fin r → LaurentSeries k) h[k,n]).restrictScalars
    (PowerSeries k)
  have he : shiftLattice n L = Submodule.span _ (f '' (L : Set _)) := rfl
  rw [he, ← Submodule.map_span f, Submodule.span_eq, Submodule.mem_map]
  rfl

private theorem shiftLattice_shift (a b : ℤ) (L : Lat k r) :
    shiftLattice a (shiftLattice b L) = shiftLattice (a+b) L := by
  ext x
  simp only [shiftLattice_mem]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [smul_smul, HahnSeries.single_mul_single, one_mul]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rw [smul_smul, HahnSeries.single_mul_single, one_mul]⟩

private theorem shiftLattice_nonneg_le (n : ℕ) (L : Lat k r) :
    shiftLattice n L ≤ L := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (shiftLattice_mem _ _ _).mp hx
  rw [← HahnSeries.ofPowerSeries_X_pow, ← LaurentSeries.coe_algebraMap, algebraMap_smul]
  exact L.smul_mem _ hy

private theorem shiftLattice_eq_map (a : ℤ) (L : Lat k r) :
    shiftLattice a L =
      L.map ((LinearMap.lsmul (LaurentSeries k) (Fin r → LaurentSeries k) h[k,a]).restrictScalars
        (PowerSeries k)) := by
  ext x
  rw [shiftLattice_mem, Submodule.mem_map]
  rfl
end

section
variable {k : Type*} [Field k]

private theorem powerSeries_length_eq (M : Type*) [AddCommGroup M]
    [Module (PowerSeries k) M] [Module k M] [IsScalarTower k (PowerSeries k) M] :
    Module.length k M = Module.length (PowerSeries k) M := by
  let f := (PowerSeries.constantCoeffAlgHom k : PowerSeries k →ₐ[k] k)
  have hs : Function.Surjective f := fun a =>
    ⟨PowerSeries.C a, (PowerSeries.constantCoeffAlgHom_apply _).trans
      (PowerSeries.constantCoeff_C a)⟩
  have hker : IsLocalRing.maximalIdeal (PowerSeries k) = RingHom.ker f.toRingHom := by
    ext x
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      RingHom.mem_ker]
    change PowerSeries.constantCoeff x = 0 ↔ PowerSeries.constantCoeffAlgHom k x = 0
    rw [PowerSeries.constantCoeffAlgHom_apply]
  let e : IsLocalRing.ResidueField (PowerSeries k) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hs)
  rw [IsLocalRing.length_restrictScalars k (PowerSeries k) M,
    ← Module.length_eq_of_surjective (R := IsLocalRing.ResidueField k)
      (M := IsLocalRing.ResidueField (PowerSeries k)) IsLocalRing.residue_surjective,
    e.toLinearEquiv.length_eq, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
    mul_one]

private theorem latticeImage_length {r : ℕ} (U V : Lat k r) :
    Module.length k (latticeImage U V) = HN.colength U V := by
  let : IsScalarTower k (PowerSeries k) (LaurentSeries k) :=
    ⟨fun a b c => by
      change ((a • b : PowerSeries k) : LaurentSeries k) * c = a • ((b : LaurentSeries k) * c)
      rw [PowerSeries.coe_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]⟩
  have hs (L : Lat k r) : Submodule.span k (L : Set (Fin r → LaurentSeries k)) =
      L.restrictScalars k := Submodule.span_eq (L.restrictScalars k)
  rw [latticeImage, hs, hs, HN.colength_eq, ← TauCeti.length_map_mkQ,
    ← powerSeries_length_eq (k := k) (U.map V.mkQ)]
  let e := Submodule.Quotient.restrictScalarsEquiv k V
  have hm : ((U.restrictScalars k).map (V.restrictScalars k).mkQ).map e.toLinearMap =
      (U.map V.mkQ).restrictScalars k := by
    rw [← Submodule.map_comp, Submodule.restrictScalars_map]
    rfl
  exact (Submodule.equivMapOfInjective _ e.injective _).length_eq.trans
    (LinearEquiv.ofEq _ _ hm).length_eq

private theorem latticeImage_finite {r : ℕ} {U V : Lat k r} (h : HN.colength U V ≠ ⊤) :
    Module.Finite k (latticeImage U V) := by
  have hl : Module.length k (latticeImage U V) ≠ ⊤ := by rwa [latticeImage_length]
  let : IsNoetherian k (latticeImage U V) :=
    ((isFiniteLength_iff_isNoetherian_isArtinian).mp (Module.length_ne_top_iff.mp hl)).1
  infer_instance

private theorem latticeImage_finrank {r : ℕ} {U V : Lat k r} (h : HN.colength U V ≠ ⊤) :
    Module.finrank k (latticeImage U V) = (HN.colength U V).toNat := by
  let := latticeImage_finite h
  rw [← latticeImage_length, Module.length_eq_finrank, ENat.toNat_natCast]

private theorem colength_map_injective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [Module (PowerSeries k) M] [Module (PowerSeries k) M'] {f : M →ₗ[PowerSeries k] M'}
    (hf : Function.Injective f) (U V : Submodule (PowerSeries k) M) :
    HN.colength (U.map f) (V.map f) = HN.colength U V := by
  simp only [HN.colength_eq]
  exact TauCeti.length_quotient_comap_subtype_map hf U V

private theorem colength_chain {r : ℕ} {A B C : Lat k r} (hCB : C ≤ B) (hBA : B ≤ A) :
    HN.colength A C = HN.colength B C + HN.colength A B := by
  simp only [HN.colength_eq, ← TauCeti.length_map_mkQ]
  rw [TauCeti.length_map_mkQ_eq_add_length_quotient C hBA, inf_eq_right.mpr (hCB.trans hBA),
    sup_eq_left.mpr hCB, TauCeti.length_map_mkQ B C, TauCeti.length_map_mkQ A B]

private theorem ofPowerSeries_order_nonneg (x : PowerSeries k) :
    0 ≤ (x : LaurentSeries k).order := by
  by_cases hx : (x : LaurentSeries k) = 0
  · rw [hx, HahnSeries.order_zero]
  by_contra! h
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hx) (by rw [PowerSeries.coeff_coe, ite_eq_left h])

private theorem addVal_eq_laurent_order {x : PowerSeries k} (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal (PowerSeries k) x = (x : LaurentSeries k).order.toNat := by
  obtain ⟨n, e, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    (PowerSeries.irreducible_X (R := k))
  have he : ((e : PowerSeries k) : LaurentSeries k).order = 0 := by
    have hm : ((e : PowerSeries k) : LaurentSeries k) *
        (((e⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) : LaurentSeries k) = 1 := by
      rw [← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one]
    have hne : ((e : PowerSeries k) : LaurentSeries k) ≠ 0 :=
      (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).2
        e.ne_zero
    have hnei : (((e⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) : LaurentSeries k) ≠ 0 :=
      (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).2
        (e⁻¹).ne_zero
    have hor := congrArg HahnSeries.order hm
    rw [HahnSeries.order_mul hne hnei, HahnSeries.order_one] at hor
    have hp := ofPowerSeries_order_nonneg ((e⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
    have hq := ofPowerSeries_order_nonneg (e : PowerSeries k)
    omega
  rw [AddValuation.map_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add,
    PowerSeries.irreducible_X.addVal_pow, PowerSeries.coe_mul, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.order_mul _ (HahnSeries.single_ne_zero one_ne_zero), he, zero_add,
    HahnSeries.order_single one_ne_zero, Int.toNat_natCast]
  exact (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).2 e.ne_zero


private theorem seriesLattice_mul {r : ℕ} (A B : Mat (LaurentSeries k) r) :
    seriesLattice (A * B) = (seriesLattice B).map (A.mulVecLin.restrictScalars (PowerSeries k)) := by
  rw [seriesLattice_eq_map (A * B), seriesLattice_eq_map B, ← Submodule.map_comp,
    Matrix.mulVecLin_mul, LinearMap.restrictScalars_comp]

private theorem seriesLattice_integral {r : ℕ} (A : Mat (PowerSeries k) r) :
    seriesLattice (A.map (algebraMap _ (LaurentSeries k))) =
      A.mulVecLin.range.map (integralVectors r) := by
  rw [seriesLattice_eq_map, standardLattice_eq_range, ← LinearMap.range_comp,
    ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext fun v => funext fun i => ?_
  exact (RingHom.map_mulVec (algebraMap (PowerSeries k) (LaurentSeries k)) A v i).symm

private theorem seriesLattice_integral_le {r : ℕ} (A : Mat (PowerSeries k) r) :
    seriesLattice (A.map (algebraMap _ (LaurentSeries k))) ≤ seriesLattice 1 := by
  rw [seriesLattice_integral, standardLattice_eq_range, ← Submodule.map_top (integralVectors r)]
  exact Submodule.map_mono (f := integralVectors (k := k) r) le_top

private theorem shiftLattice_seriesLattice {r : ℕ} (m : ℤ) (C : Mat (LaurentSeries k) r) :
    shiftLattice m (seriesLattice C) = seriesLattice (h[k,m] • C) := by
  rw [shiftLattice_eq_map, seriesLattice_eq_map (h[k,m] • C), seriesLattice_eq_map C,
    ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext fun v => ?_
  exact (Matrix.smul_mulVec h[k,m] C v).symm

private theorem shiftLattice_integral {r : ℕ} (m : ℕ) (C : Mat (PowerSeries k) r) :
    shiftLattice m (seriesLattice (C.map (algebraMap _ (LaurentSeries k)))) =
      seriesLattice (((PowerSeries.X (R := k)) ^ m • C).map (algebraMap _ (LaurentSeries k))) := by
  rw [shiftLattice_seriesLattice]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_X_pow]

private theorem matrix_colength {r : ℕ} (A : Mat (PowerSeries k) r) :
    HN.colength (seriesLattice 1) (seriesLattice (A.map (algebraMap _ (LaurentSeries k)))) =
      IsDiscreteValuationRing.addVal (PowerSeries k) A.det := by
  rw [seriesLattice_integral, standardLattice_eq_range, ← Submodule.map_top,
    colength_map_injective integralVectors_injective, HN.colength_eq,
    TauCeti.length_quotient_comap_subtype_top, Matrix.range_mulVecLin, ← Matrix.row_transpose,
    Matrix.length_quotient_span_range_eq_addVal_det, Matrix.det_transpose]


private theorem standard_colength_shift {r : ℕ} (m : ℕ) :
    HN.colength (seriesLattice (1 : Mat (LaurentSeries k) r)) (shiftLattice m (seriesLattice 1)) =
      (m * r : ℕ) := by
  let j := algebraMap (PowerSeries k) (LaurentSeries k)
  have hj : (1 : Mat (PowerSeries k) r).map j = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  rw [← hj, shiftLattice_integral, Matrix.map_one _ (map_zero _) (map_one _),
    matrix_colength, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
    PowerSeries.irreducible_X.addVal_pow]

private theorem seriesLattice_shift_le_of_mul {r : ℕ} (m : ℕ) {A B : Mat (PowerSeries k) r}
    (hm : A * B = (PowerSeries.X (R := k)) ^ m • (1 : Mat (PowerSeries k) r)) :
    shiftLattice m (seriesLattice 1) ≤ seriesLattice (A.map (algebraMap _ (LaurentSeries k))) := by
  let j := algebraMap (PowerSeries k) (LaurentSeries k)
  have hj : (1 : Mat (PowerSeries k) r).map j = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have h := Submodule.map_mono (f := (A.map j).mulVecLin.restrictScalars (PowerSeries k))
    (seriesLattice_integral_le B)
  rw [← seriesLattice_mul, ← Matrix.map_mul, hm, ← shiftLattice_integral, hj,
    ← seriesLattice_eq_map] at h
  exact h

private theorem shiftLattice_mono {r : ℕ} (m : ℤ) {L L' : Lat k r} (h : L ≤ L') :
    shiftLattice m L ≤ shiftLattice m L' := by
  rw [shiftLattice_eq_map, shiftLattice_eq_map]
  exact Submodule.map_mono h

private theorem shiftLattice_zero {r : ℕ} (L : Lat k r) : shiftLattice 0 L = L := by
  ext x
  simp only [shiftLattice_mem, ← HahnSeries.C_apply, HahnSeries.C_one, one_smul]
  exact ⟨fun ⟨_, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem colength_shift {r : ℕ} (m : ℤ) (U V : Lat k r) :
    HN.colength (shiftLattice m U) (shiftLattice m V) = HN.colength U V := by
  rw [shiftLattice_eq_map, shiftLattice_eq_map]
  apply colength_map_injective
  exact (LinearEquiv.smulOfNeZero (LaurentSeries k) (Fin r → LaurentSeries k) h[k,m]
    (HahnSeries.single_ne_zero one_ne_zero)).injective

private theorem latticeBound_of_integral {r : ℕ} (m : ℕ) {A B : Mat (PowerSeries k) r}
    (hm : A * B = PowerSeries.X (R := k) ^ m • (1 : Mat (PowerSeries k) r)) :
    latticeBound m (seriesLattice 1) (seriesLattice (A.map (algebraMap _ (LaurentSeries k)))) := by
  let L : Lat k r := seriesLattice 1
  let U := seriesLattice (A.map (algebraMap _ (LaurentSeries k)))
  have hUL : U ≤ L := seriesLattice_integral_le A
  have hlow : shiftLattice m L ≤ U := seriesLattice_shift_le_of_mul m hm
  have hup : L ≤ shiftLattice (-(m : ℤ)) L := by
    have h := shiftLattice_mono (-(m : ℤ)) (shiftLattice_nonneg_le m L)
    rwa [shiftLattice_shift, neg_add_cancel, shiftLattice_zero] at h
  have hb : HN.colength (shiftLattice (-(m : ℤ)) L) (shiftLattice m L) ≠ ⊤ := by
    have h := colength_shift (-(m : ℤ)) L (shiftLattice (2*m : ℕ) L)
    rw [shiftLattice_shift, show -(m : ℤ) + ((2*m : ℕ) : ℤ) = m by omega,
      standard_colength_shift] at h
    exact h.trans_ne (ENat.natCast_ne_top _)
  have htop := hUL.trans hup
  have hp := colength_chain hlow htop
  have h₁ := latticeImage_finite (ne_top_of_le_ne_top hb (hp ▸ le_self_add))
  have h₂ := latticeImage_finite (ne_top_of_le_ne_top hb (hp ▸ le_add_self))
  exact ⟨hlow, htop, h₁, inferInstance, h₂, inferInstance⟩

end

section
variable {k : Type*} [Field k] {r : ℕ}

private def diagonalSeries (e : Fin r → ℤ) : Mat (LaurentSeries k) r :=
  Matrix.diagonal fun i => h[k,e i]

private theorem diagonalSeries_mem (e : Fin r → ℤ) (v : Fin r → LaurentSeries k) :
    v ∈ seriesLattice (diagonalSeries e) ↔
      ∃ w : Fin r → PowerSeries k, ∀ i, h[k,e i] * (w i : LaurentSeries k) = v i := by
  rw [seriesLattice_eq_map, standardLattice_eq_range, ← LinearMap.range_comp,
    LinearMap.mem_range]
  simp only [funext_iff, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
    diagonalSeries, Matrix.mulVec_diagonal, integralVectors_apply]

private theorem diagonalSeries_nonneg_eq (e : Fin r → ℕ) :
    diagonalSeries (fun i => (e i : ℤ)) =
      (Matrix.diagonal fun i => PowerSeries.X (R := k)^e i).map
        (algebraMap _ (LaurentSeries k)) := by
  rw [diagonalSeries, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext i
  rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]

private theorem diagonalSeries_clipped (e : Fin r → ℤ) :
    HN.colength (seriesLattice 1) (seriesLattice (diagonalSeries (k := k) e)) =
      (∑ i, (e i).toNat : ℕ) := by
  let L : Lat k r := seriesLattice 1
  -- Inside the integral lattice, a negative diagonal exponent imposes no condition.
  have h (v : L) : (v : Fin r → LaurentSeries k) ∈ seriesLattice (diagonalSeries e) ↔
      (v : Fin r → LaurentSeries k) ∈ seriesLattice (diagonalSeries fun i => ((e i).toNat : ℤ)) := by
    have hL : (seriesLattice 1 : Lat k r) = LinearMap.range (integralVectors r) :=
      standardLattice_eq_range
    have hv : (v : Fin r → LaurentSeries k) ∈ LinearMap.range (integralVectors r) :=
      Eq.mp (congrArg (fun P : Lat k r => (v : Fin r → LaurentSeries k) ∈ P) hL) v.property
    obtain ⟨z, hz⟩ := hv
    simp only [diagonalSeries_mem]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i => if 0 ≤ e i then w i else z i, fun i => ?_⟩
      by_cases hei : 0 ≤ e i
      · simp only [ite_eq_left hei, Int.toNat_of_nonneg hei, hw]
      · simp only [ite_eq_right hei]
        rw [show (e i).toNat = 0 by omega, Nat.cast_zero, ← HahnSeries.C_apply, HahnSeries.C_one,
          one_mul, ← integralVectors_apply z i, hz]
    · rintro ⟨w, hw⟩
      refine ⟨fun i => PowerSeries.X^((-(e i)).toNat) * w i, fun i => ?_⟩
      rw [PowerSeries.coe_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc,
        HahnSeries.single_mul_single, one_mul,
        show e i + (((-(e i)).toNat : ℕ) : ℤ) = ((e i).toNat : ℤ) by omega, hw]
  have hh : (seriesLattice (diagonalSeries e)).comap L.subtype =
      (seriesLattice (diagonalSeries fun i => ((e i).toNat : ℤ))).comap L.subtype :=
    Submodule.ext h
  rw [HN.colength_eq, hh, ← HN.colength_eq, diagonalSeries_nonneg_eq, matrix_colength,
    Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, PowerSeries.irreducible_X.addVal_pow]

private theorem diagonalSeries_add (e f : Fin r → ℤ) :
    diagonalSeries (k := k) e * diagonalSeries f = diagonalSeries (e + f) := by
  rw [diagonalSeries, diagonalSeries, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [HahnSeries.single_mul_single, one_mul]
  rfl

private theorem diagonalSeries_shift (a : ℤ) (e : Fin r → ℤ) :
    h[k,a] • diagonalSeries (k := k) e = diagonalSeries (fun i => a + e i) := by
  rw [diagonalSeries, Matrix.smul_eq_diagonal_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [HahnSeries.single_mul_single, one_mul]

private theorem diagonalSeries_zero : diagonalSeries (0 : Fin r → ℤ) = (1 : Mat (LaurentSeries k) r) := by
  simp only [diagonalSeries, Pi.zero_apply, ← HahnSeries.C_apply, HahnSeries.C_one, Matrix.diagonal_one]

private theorem diagonalSeries_det (e : Fin r → ℤ) :
    (diagonalSeries e).det = h[k,∑ i, e i] := by
  rw [diagonalSeries, Matrix.det_diagonal]
  classical
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, ← HahnSeries.C_apply, HahnSeries.C_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, HahnSeries.single_mul_single, one_mul]

private theorem seriesLattice_GL_eq {r : ℕ} (A : GL (Fin r) (PowerSeries k)) :
    seriesLattice (A.val.map (algebraMap _ (LaurentSeries k))) = seriesLattice 1 := by
  refine le_antisymm (seriesLattice_integral_le A.val) ?_
  have h := Submodule.map_mono
    (f := (A.val.map (algebraMap _ (LaurentSeries k))).mulVecLin.restrictScalars (PowerSeries k))
    (seriesLattice_integral_le (A⁻¹).val)
  rw [← seriesLattice_mul, ← Matrix.map_mul, A.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
    ← seriesLattice_eq_map] at h
  exact h

private theorem seriesLattice_GL_mul_injective {r : ℕ} (A : GL (Fin r) (PowerSeries k)) :
    Function.Injective ((A.val.map (algebraMap _ (LaurentSeries k))).mulVecLin.restrictScalars
      (PowerSeries k)) := by
  let j := algebraMap (PowerSeries k) (LaurentSeries k)
  refine Function.LeftInverse.injective
    (g := ((A⁻¹).val.map j).mulVec) fun v => ?_
  rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, A.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private theorem integralUnit_order {x : PowerSeries k} (hx : IsUnit x) :
    (x : LaurentSeries k).order = 0 := by
  have h := addVal_eq_laurent_order hx.ne_zero
  obtain ⟨u, rfl⟩ := hx
  rw [IsDiscreteValuationRing.addVal_eq_zero_of_unit] at h
  have hh := congrArg ENat.toNat h
  rw [ENat.toNat_zero, ENat.toNat_natCast] at hh
  have hp := ofPowerSeries_order_nonneg (u : PowerSeries k)
  omega

end

section Cycle
variable {k : Type u} [Field k] {r : ℕ} {ι : Type} [Fintype ι]

/-- Paper: Complete IV.2.4.5, p. 421. The quotient by L' has cyclic lengths
b−ℓ_i. Its power ranks and dimension compute the Hodge type and normalized degree. -/
theorem closed_hodge (q N : ℕ) (hq : 1 < q) (C : GL (Fin r) (LaurentSeries k))
    (ℓ : Fin r → ℤ) (hℓ : Antitone ℓ) (hC : smithCoset ℓ C.val)
    (hb : ∀ i, (ℓ i).natAbs ≤ N*(q-1)) :
    let b := N*(q-1)
    let L : Lat k r := seriesLattice 1
    let U := shiftLattice b (seriesLattice (C⁻¹).val)
    U ≤ L ∧ Module.Finite k (latticeImage L U) ∧
    (∀ a, Module.finrank k (latticeImage (shiftLattice (a : ℕ) L) U) = smithRank ℓ b a) ∧
    -(C.val.det.order : ℚ) / (q-1 : ℚ) =
      (Module.finrank k (latticeImage L U) : ℚ) / (q-1 : ℚ) - N*r := by
  -- The dimensions depend on the multiset of diagonal exponents.
  intro b L U
  obtain ⟨A, B, hC⟩ := hC
  let j := algebraMap (PowerSeries k) (LaurentSeries k)
  let A' := (A⁻¹).val.map j
  let B' := (B⁻¹).val.map j
  let e : Fin r → ℤ := fun i => (b : ℤ) - ℓ i
  have he (i : Fin r) : 0 ≤ e i := by have := hb i; dsimp only [e, b]; omega
  have hC' : C.val = A.val.map j * diagonalSeries ℓ * B.val.map j := hC
  have hmul : C.val * (B' * diagonalSeries (-ℓ) * A') = 1 := by
    rw [hC', mul_assoc, ← mul_assoc (B.val.map j), ← mul_assoc (B.val.map j),
      ← Matrix.map_mul, B.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), one_mul,
      mul_assoc (A.val.map j), ← mul_assoc (diagonalSeries ℓ) (diagonalSeries (-ℓ)) A',
      diagonalSeries_add, add_neg_cancel, diagonalSeries_zero, one_mul,
      ← Matrix.map_mul, A.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv : (C⁻¹).val = B' * diagonalSeries (-ℓ) * A' := by
    calc
      _ = (C⁻¹).val * (C.val * (B' * diagonalSeries (-ℓ) * A')) := by rw [hmul, mul_one]
      _ = _ := by rw [← mul_assoc, C.inv_mul, one_mul]
  have hU : U = (seriesLattice (diagonalSeries e)).map
      (B'.mulVecLin.restrictScalars (PowerSeries k)) := by
    dsimp only [U]
    rw [hinv, shiftLattice_seriesLattice, ← smul_mul_assoc, ← mul_smul_comm,
      diagonalSeries_shift, seriesLattice_mul, seriesLattice_GL_eq, ← seriesLattice_eq_map,
      seriesLattice_mul]
    rfl
  have hL : L = L.map (B'.mulVecLin.restrictScalars (PowerSeries k)) :=
    ((seriesLattice_eq_map B').symm.trans (seriesLattice_GL_eq B⁻¹)).symm
  have hLe (a : ℤ) :
      shiftLattice a L = (shiftLattice a L).map (B'.mulVecLin.restrictScalars (PowerSeries k)) := by
    nth_rw 1 [hL]
    simp only [shiftLattice_eq_map, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_smul B' h[k,a] v).symm
  have hcol (a : ℕ) : HN.colength (shiftLattice a L) U = (smithRank ℓ b a : ℕ) := by
    rw [hU, hLe, colength_map_injective (seriesLattice_GL_mul_injective B⁻¹),
      ← colength_shift (-(a : ℤ)), shiftLattice_shift, neg_add_cancel, shiftLattice_zero,
      shiftLattice_seriesLattice, diagonalSeries_shift, diagonalSeries_clipped]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    dsimp only [e]
    omega
  have hcol0 : HN.colength L U = (smithRank ℓ b 0 : ℕ) := by
    have hh := hcol 0
    rw [Int.natCast_zero, shiftLattice_zero] at hh
    exact hh
  have hfin := latticeImage_finite (hcol0.trans_ne (ENat.natCast_ne_top _))
  have hrank (a : ℕ) : Module.finrank k (latticeImage (shiftLattice a L) U) = smithRank ℓ b a := by
    rw [latticeImage_finrank ((hcol a).trans_ne (ENat.natCast_ne_top _)), hcol, ENat.toNat_natCast]
  have hdet : C.val.det.order = ∑ i, ℓ i := by
    have hUnit (D : GL (Fin r) (PowerSeries k)) :
        IsUnit ((D.val.map j).det) := by
      have hh : j D.val.det = (D.val.map j).det := RingHom.map_det j _
      rw [← hh]
      exact (Matrix.GeneralLinearGroup.det D).isUnit.map j
    have horder (D : GL (Fin r) (PowerSeries k)) : (D.val.map j).det.order = 0 := by
      rw [← (show j D.val.det = (D.val.map j).det from RingHom.map_det j _)]
      exact integralUnit_order (Matrix.GeneralLinearGroup.det D).isUnit
    have hd := HahnSeries.single_ne_zero (a := ∑ i, ℓ i) (R := k) one_ne_zero
    rw [hC', Matrix.det_mul, Matrix.det_mul, diagonalSeries_det,
      HahnSeries.order_mul (mul_ne_zero (hUnit A).ne_zero hd) (hUnit B).ne_zero,
      HahnSeries.order_mul (hUnit A).ne_zero hd, horder, horder, zero_add, add_zero,
      HahnSeries.order_single one_ne_zero]
  have hdim : (smithRank ℓ b 0 : ℤ) = (b : ℤ)*r - ∑ i, ℓ i := by
    have hc (i : Fin r) : (((b : ℤ) - ℓ i).toNat : ℤ) = (b : ℤ) - ℓ i :=
      Int.toNat_of_nonneg (he i)
    simp only [smithRank, Nat.cast_zero, sub_zero, Nat.cast_sum,
      hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine ⟨?_, hfin, hrank, ?_⟩
  · rw [hU, hL]
    have ee : diagonalSeries (k := k) e = diagonalSeries (fun i => ((e i).toNat : ℤ)) := by
      congr 1
      funext i
      exact (Int.toNat_of_nonneg (he i)).symm
    rw [ee, diagonalSeries_nonneg_eq]
    exact Submodule.map_mono (seriesLattice_integral_le _)
  · have hr₀ : Module.finrank k (latticeImage L U) = smithRank ℓ b 0 := by
      have hh := hrank 0
      rw [Int.natCast_zero, shiftLattice_zero] at hh
      exact hh
    have hq' : (q : ℚ) - 1 ≠ 0 := by exact_mod_cast (show (q : ℤ) - 1 ≠ 0 by omega)
    have hdim' := congrArg (fun z : ℤ => (z : ℚ)) hdim
    push_cast at hdim'
    rw [hr₀, hdet, hdim']
    have hb' : (b : ℚ) = N * ((q : ℚ) - 1) := by
      dsimp only [b]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hb']
    push_cast
    field_simp
    ring


/-- Paper: Complete IV.2.4.5, p. 421. Substitution h ↦ h^q fixes the
coefficient field. It is an embedding, without any surjectivity assumption. -/
@[expose] def closedFrob (k : Type u) [Field k] (q : ℕ) (hq : 1 < q) :
    LaurentSeries k →+* LaurentSeries k :=
  let f := AddMonoidHom.mulLeft (q : ℤ)
  have mono : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left h (by omega)
  HahnSeries.embDomainRingHom f mono.injective (fun _ _ => mono.le_iff_le)

/-- Paper: Complete IV.2.4.5, p. 422. One nonempty cycle, with input to
component i taken from prev i. The order bound applies to C and its inverse. -/
structure SlopeCycle (k : Type u) [Field k] (ι : Type) (r : ℕ) where
  start : ι
  prev : Equiv.Perm ι
  cyclic (i : ι) : ∃ m : ℕ, (prev ^ m) start = i
  q : ℕ
  hq : 1 < q
  N : ℕ
  C : ι → Mat (LaurentSeries k) r
  regular (i : ι) : (C i).det ≠ 0
  bound (i : ι) : latticeBound (N*(q-1)) (seriesLattice 1) (seriesLattice (C i))

/-- Paper: Complete IV.2.4.5, p. 422. Intersection with the standard lattice. -/
@[expose] def integralPart (W : Sub k r) : Lat k r :=
  HN.saturated (seriesLattice 1) W

variable (D : SlopeCycle k ι r)

/-- Paper: Complete IV.2.4.5, p. 422. Stability means equality after
linearizing the pullback on every factor. -/
@[expose] def SlopeCycle.stable (W : ι → Sub k r) : Prop :=
  ∀ i, W i = Submodule.span _ ((fun v => (D.C i).mulVec
    (closedFrob k D.q D.hq ∘ v)) '' (W (D.prev i) : Set (Fin r → LaurentSeries k)))

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The integral image
Z = h^b C φ(U), taking the power series span. -/
@[expose] def SlopeCycle.Z (U : ι → Lat k r) (i : ι) : Lat k r :=
  shiftLattice (D.N*(D.q-1) : ℕ) (Submodule.span _
    ((fun v => (D.C i).mulVec (closedFrob k D.q D.hq ∘ v)) ''
      (U (D.prev i) : Set (Fin r → LaurentSeries k))))

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Saturation of the
Frobenius image in L. The shift by b disappears in the rational span. -/
@[expose] def SlopeCycle.saturate (U : ι → Lat k r) (i : ι) : Lat k r :=
  integralPart (Submodule.span (LaurentSeries k) (D.Z U i : Set (Fin r → LaurentSeries k)))

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Tuples of saturated
summands of common rank a. -/
@[expose] def saturatedTuple (a : ℕ) (U : ι → Lat k r) : Prop :=
  ∀ i, ∃ W : Sub k r, Module.finrank (LaurentSeries k) W = a ∧ integralPart W = U i

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Equality of lattice jets. -/
@[expose] def sameLatticeJet (m : ℕ) (U V : ι → Lat k r) : Prop :=
  ∀ i, U i ⊔ shiftLattice m (seriesLattice 1) = V i ⊔ shiftLattice m (seriesLattice 1)

section
variable {k : Type*} [Field k]

private theorem closedFrob_order (q : ℕ) (hq : 1 < q) {z : LaurentSeries k} (hz : z ≠ 0) :
    (closedFrob k q hq z).order = (q : ℤ) * z.order := by
  let e : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (fun n => (q : ℤ) * n)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by omega))
  have he : closedFrob k q hq z = HahnSeries.embDomain e z := rfl
  have hf : closedFrob k q hq z ≠ 0 := (map_ne_zero_iff _ (closedFrob k q hq).injective).2 hz
  apply WithTop.coe_injective
  rw [HahnSeries.order_eq_orderTop_of_ne_zero hf, he, HahnSeries.orderTop_embDomain,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hz, WithTop.map_coe]
  rfl


private theorem closedFrob_integral (q : ℕ) (hq : 1 < q) (x : PowerSeries k) :
    ∃ y : PowerSeries k, (y : LaurentSeries k) = closedFrob k q hq (x : LaurentSeries k) := by
  let z := closedFrob k q hq (x : LaurentSeries k)
  by_cases hx : (x : LaurentSeries k) = 0
  · exact ⟨0, by rw [hx, (closedFrob k q hq).map_zero]; exact PowerSeries.coe_zero⟩
  have hz : 0 ≤ z.order := by
    dsimp only [z]
    rw [closedFrob_order q hq hx]
    exact mul_nonneg (Int.natCast_nonneg _) (ofPowerSeries_order_nonneg x)
  refine ⟨PowerSeries.X ^ z.order.toNat * z.powerSeriesPart, ?_⟩
  exact LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg hz)

private theorem closedFrob_span_standard {r : ℕ} (q : ℕ) (hq : 1 < q) :
    Submodule.span (PowerSeries k) ((fun v : Fin r → LaurentSeries k => closedFrob k q hq ∘ v) ''
      (seriesLattice (1 : Mat (LaurentSeries k) r) : Set _)) = seriesLattice 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    simp only [standardLattice_eq_range, SetLike.mem_coe, LinearMap.mem_range] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    choose y hy using fun i => closedFrob_integral q hq (w i)
    exact ⟨y, funext fun i => hy i⟩
  · nth_rw 1 [seriesLattice]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun j => (1 : Mat (LaurentSeries k) r) j i, ?_, ?_⟩
    · exact Submodule.subset_span (Set.mem_range_self i)
    · funext j
      simp only [Function.comp_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_zero, map_one]

end

section
variable {k : Type*} [Field k] {r : ℕ}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "V" => Fin r → K

private theorem mem_integralPart_iff {W : Sub k r} {x : V} :
    x ∈ integralPart W ↔ x ∈ seriesLattice 1 ∧ x ∈ W := by
  rw [integralPart, HN.saturated_eq, Submodule.mem_inf, Submodule.restrictScalars_mem]

private theorem mem_saturate_iff {ι : Type} (D : SlopeCycle k ι r) (U : ι → Lat k r) (i : ι)
    {x : V} : x ∈ D.saturate U i ↔ x ∈ seriesLattice 1 ∧
      x ∈ Submodule.span K (D.Z U i : Set V) := by
  rw [SlopeCycle.saturate, mem_integralPart_iff]

private theorem span_seriesLattice (A : Mat K r) :
    Submodule.span K (seriesLattice A : Set V) = A.mulVecLin.range := by
  rw [seriesLattice, Submodule.span_span_of_tower]
  exact (Matrix.range_mulVecLin A).symm

private theorem integralPart_projector (W : Sub k r) :
    ∃ P : Mat O r, P * P = P ∧
      seriesLattice (P.map (algebraMap O K)) = integralPart W := by
  let L : Lat k r := seriesLattice 1
  let e : (Fin r → O) ≃ₗ[O] L :=
    (LinearEquiv.ofInjective (integralVectors r) integralVectors_injective).trans
      (LinearEquiv.ofEq _ _ standardLattice_eq_range.symm)
  let : L.IsFullLattice K := seriesLattice_isFullLattice
  let Q := (integralPart W).comap L.subtype
  let : Module.Free O (L ⧸ Q) := (HN.quotient_free_rank L W).1
  obtain ⟨s, hs⟩ := Q.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr Q.mkQ_surjective)
  let f : L →ₗ[O] L := LinearMap.id - s ∘ₗ Q.mkQ
  have hf (x : L) : f x ∈ Q := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change Q.mkQ (x - s (Q.mkQ x)) = 0
    have hh := LinearMap.congr_fun hs (Q.mkQ x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hh
    rw [map_sub, hh, sub_self]
  have hid (x : L) (hx : x ∈ Q) : f x = x := by
    change x - s (Q.mkQ x) = x
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hx, map_zero, sub_zero]
  let g := e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap
  let P := g.toMatrix'
  have hP : P.mulVecLin = g := LinearMap.mulVecLin_toMatrix' _
  have hg (v : Fin r → O) : integralVectors r (g v) = f (e v) := by
    have h : e (g v) = f (e v) := by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val h
  refine ⟨P, ?_, ?_⟩
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, hP]
    apply LinearMap.ext fun v => ?_
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hid _ (hf _)]
  · rw [seriesLattice_integral, hP, ← LinearMap.range_comp]
    ext v
    change (∃ x, integralVectors r (g x) = v) ↔ v ∈ integralPart W
    constructor
    · rintro ⟨x, rfl⟩
      rw [hg]
      exact hf _
    · intro hv
      let x : L := ⟨v, (mem_integralPart_iff.mp hv).1⟩
      have hx : x ∈ Q := hv
      exact ⟨e.symm x, by rw [hg, e.apply_symm_apply, hid x hx]⟩

private theorem integralPart_of_projector (P : Mat O r) (hP : P*P = P) :
    integralPart ((P.map (algebraMap O K)).mulVecLin.range) =
      seriesLattice (P.map (algebraMap O K)) := by
  let A := P.map (algebraMap O K)
  have ha : A * A = A := by dsimp only [A]; rw [← Matrix.map_mul, hP]
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_integralPart_iff] at hx
    obtain ⟨v, hv⟩ := hx.2
    rw [seriesLattice_eq_map]
    exact ⟨x, hx.1, by
      change A.mulVec x = x
      rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ha]⟩
  · intro x hx
    rw [mem_integralPart_iff]
    refine ⟨seriesLattice_integral_le P hx, ?_⟩
    rw [← span_seriesLattice]
    exact Submodule.subset_span hx

private theorem frobenius_seriesLattice (q : ℕ) (hq : 1 < q) (A : Mat K r) :
    Submodule.span O ((fun v : V => closedFrob k q hq ∘ v) '' (seriesLattice A : Set V)) =
      seriesLattice (A.map (closedFrob k q hq)) := by
  let φ := closedFrob k q hq
  let B := A.map φ
  let f := B.mulVecLin.restrictScalars O
  have hs : (fun v : V => φ ∘ v) '' (seriesLattice A : Set V) =
      f '' ((fun v : V => φ ∘ v) '' (seriesLattice (1 : Mat K r) : Set V)) := by
    rw [seriesLattice_eq_map, Submodule.map_coe, Set.image_image, Set.image_image]
    congr 1
    funext v
    exact funext (RingHom.map_mulVec φ A v)
  rw [hs, ← Submodule.map_span, closedFrob_span_standard, ← seriesLattice_eq_map]

private theorem cycle_Z_presentation {ι : Type} (D : SlopeCycle k ι r)
    (a : ℕ) (U : ι → Lat k r) (hu : saturatedTuple a U) (i : ι) :
    ∃ P : Mat O r, P*P = P ∧
      D.Z U i = shiftLattice (D.N*(D.q-1) : ℕ)
        ((seriesLattice (P.map (algebraMap O K))).map ((D.C i).mulVecLin.restrictScalars O)) := by
  obtain ⟨W, _, hW⟩ := hu (D.prev i)
  obtain ⟨A, hA, hAW⟩ := integralPart_projector W
  let φ := closedFrob k D.q D.hq
  let j := algebraMap O K
  choose P hP using fun k l => closedFrob_integral D.q D.hq (A k l)
  have he : (A.map j).map φ = (Matrix.of P).map j := by
    exact Matrix.ext fun k l => (hP k l).symm
  refine ⟨Matrix.of P, ?_, ?_⟩
  · apply Matrix.map_injective (f := j) HahnSeries.ofPowerSeries_injective
    change (Matrix.of P * Matrix.of P).map j = (Matrix.of P).map j
    rw [Matrix.map_mul, ← he, ← Matrix.map_mul, ← Matrix.map_mul, hA]
  · rw [SlopeCycle.Z, ← hW, ← hAW]
    have hh :
        Submodule.span O ((fun v : V => (D.C i).mulVec (φ ∘ v)) '' (seriesLattice (A.map j) : Set V)) =
          (seriesLattice ((A.map j).map φ)).map ((D.C i).mulVecLin.restrictScalars O) := by
      rw [← frobenius_seriesLattice, Submodule.map_span, Set.image_image]
      rfl
    rw [hh, he]

private theorem cycle_saturation_bounds {ι : Type} (D : SlopeCycle k ι r)
    (a : ℕ) (U : ι → Lat k r) (hu : saturatedTuple a U) (i : ι) :
    let b := D.N*(D.q-1)
    shiftLattice (2*b : ℕ) (D.saturate U i) ≤ D.Z U i ∧ D.Z U i ≤ D.saturate U i := by
  intro b
  let L : Lat k r := seriesLattice 1
  obtain ⟨P, hP, hZ⟩ := cycle_Z_presentation D a U hu i
  let T := seriesLattice (P.map (algebraMap O K))
  let c := (D.C i).mulVecLin
  let f := (LinearMap.lsmul K V h[k,b]).comp c
  have hf : D.Z U i = T.map (f.restrictScalars O) := by
    rw [hZ, shiftLattice_eq_map, ← Submodule.map_comp, LinearMap.restrictScalars_comp]
  have hT : T ≤ L := seriesLattice_integral_le P
  have hZL : D.Z U i ≤ L := by
    rw [hZ]
    apply (shiftLattice_mono _ (Submodule.map_mono hT)).trans
    rw [← seriesLattice_eq_map]
    have h := shiftLattice_mono (b : ℤ) (D.bound i).2.1
    rwa [shiftLattice_shift, add_neg_cancel, shiftLattice_zero] at h
  refine ⟨?_, fun x hx => (mem_saturate_iff D U i).mpr ⟨hZL hx, Submodule.subset_span hx⟩⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (shiftLattice_mem _ _ _).mp hx
  rw [mem_saturate_iff] at hy
  have hl : h[k,b] • y ∈ seriesLattice (D.C i) :=
    (D.bound i).1 ((shiftLattice_mem _ _ _).mpr ⟨y, hy.1, rfl⟩)
  rw [seriesLattice_eq_map, Submodule.mem_map] at hl
  obtain ⟨v, hv, hcv⟩ := hl
  have hcv' : c v = h[k,b] • y := hcv
  have hr : y ∈ (Submodule.span K (T : Set V)).map f := by
    have hh := hy.2
    rw [hf, Submodule.map_coe] at hh
    change y ∈ Submodule.span K (f '' (T : Set V)) at hh
    rw [← Submodule.map_span f] at hh
    exact hh
  obtain ⟨w, hw, hfw⟩ := Submodule.mem_map.mp hr
  have he : v = h[k,(2*b : ℕ)] • w := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (D.C i)).mpr (D.regular i).isUnit))
    calc
      (D.C i).mulVec v = h[k,b] • y := hcv'
      _ = h[k,b] • (h[k,b] • (D.C i).mulVec w) := by rw [← hfw]; rfl
      _ = (D.C i).mulVec (h[k,(2*b : ℕ)] • w) := by
        rw [Matrix.mulVec_smul, smul_smul, HahnSeries.single_mul_single, one_mul]
        simp only [two_mul, Int.natCast_add]
  have hvT : v ∈ T := by
    change v ∈ seriesLattice (P.map (algebraMap O K))
    rw [← integralPart_of_projector P hP, mem_integralPart_iff, ← span_seriesLattice]
    exact ⟨hv, he.symm ▸ (Submodule.span K (T : Set V)).smul_mem _ hw⟩
  rw [hf]
  refine Submodule.mem_map.mpr ⟨v, hvT, ?_⟩
  change h[k,b] • c v = h[k,(2*b : ℕ)] • y
  rw [hcv', smul_smul, HahnSeries.single_mul_single, one_mul]
  simp only [two_mul, Int.natCast_add]

private theorem cycle_incidence_aux {ι : Type} (D : SlopeCycle k ι r) (a m : ℕ) (U : ι → Lat k r)
    (hu : saturatedTuple a U) (i : ι) :
    let b := D.N*(D.q-1)
    let L : Lat k r := seriesLattice 1
    shiftLattice (2*b : ℕ) (D.saturate U i) ≤ D.Z U i ∧ D.Z U i ≤ D.saturate U i ∧
    ∀ y ∈ L, y ∈ D.saturate U i ⊔ shiftLattice m L ↔
      (HahnSeries.single (2*(b : ℤ)) 1 : K) • y ∈
        D.Z U i ⊔ shiftLattice (m+2*b : ℕ) L := by
  intro b L
  obtain ⟨h₁, h₂⟩ := cycle_saturation_bounds D a U hu i
  refine ⟨h₁, h₂, fun y hy => ?_⟩
  let h2b : K := HahnSeries.single (2*(b : ℤ)) 1
  have he (v : V) (hv : v ∈ shiftLattice m L) :
      h2b • v ∈ shiftLattice (m+2*b : ℕ) L := by
    have hh := (shiftLattice_mem (↑(2*b : ℕ)) _ _).mpr ⟨v, hv,
      show h[k,(2*b : ℕ)] • v = h2b • v by push_cast; rfl⟩
    rw [shiftLattice_shift, ← Nat.cast_add, add_comm (2*b) m] at hh
    exact hh
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    rw [smul_add]
    refine Submodule.add_mem_sup ?_ (he z hz)
    apply h₁
    exact (shiftLattice_mem _ _ _).mpr ⟨x, hx, by push_cast; rfl⟩
  · intro h
    obtain ⟨x, hx, z, hz, heq⟩ := Submodule.mem_sup.mp h
    rw [add_comm m, Nat.cast_add, ← shiftLattice_shift] at hz
    obtain ⟨v, hv, rfl⟩ := (shiftLattice_mem _ _ _).mp hz
    have heq' : x + h2b • v = h2b • y := by
      simpa only [h2b, Nat.cast_mul, Nat.cast_ofNat] using heq
    have hx' : h2b • (y - v) = x := by rw [smul_sub, ← heq', add_sub_cancel_right]
    have hy' : y - v ∈ D.saturate U i := (mem_saturate_iff D U i).mpr
      ⟨L.sub_mem hy (shiftLattice_nonneg_le m L hv),
      (Submodule.smul_mem_iff (Submodule.span K (D.Z U i : Set V))
        (HahnSeries.single_ne_zero (a := 2*(b : ℤ)) (one_ne_zero : (1 : k) ≠ 0))).mp
        (hx'.symm ▸ Submodule.subset_span hx)⟩
    exact Submodule.mem_sup.mpr ⟨y-v, hy', v, hv, sub_add_cancel _ _⟩
end



section
variable {k : Type*} [Field k] {r : ℕ}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "V" => Fin r → K

private theorem closedFrob_single (q : ℕ) (hq : 1 < q) (m : ℕ) :
    closedFrob k q hq h[k,m] = h[k,(q*m : ℕ)] := by
  let e : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (fun n => (q : ℤ) * n)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by omega))
  change HahnSeries.embDomain e h[k,m] = h[k,(q*m : ℕ)]
  rw [HahnSeries.embDomain_single]
  rfl

private theorem cycle_Z_jet_le {ι : Type} (D : SlopeCycle k ι r)
    (m : ℕ) (U U' : ι → Lat k r) (he : sameLatticeJet m U U') (i : ι) :
    D.Z U i ≤ D.Z U' i ⊔ shiftLattice (D.q*m : ℕ) (seriesLattice 1) := by
  let b := D.N*(D.q-1)
  let L : Lat k r := seriesLattice 1
  let φ := closedFrob k D.q D.hq
  let F := fun v : V => h[k,b] • (D.C i).mulVec (φ ∘ v)
  have hZ (T : ι → Lat k r) : D.Z T i = Submodule.span O (F '' (T (D.prev i) : Set V)) := by
    rw [SlopeCycle.Z, shiftLattice_eq_map, Submodule.map_span, Set.image_image]
    rfl
  have hFL (v : V) (hv : v ∈ L) : F v ∈ L := by
    have hφ : φ ∘ v ∈ L := by
      change φ ∘ v ∈ seriesLattice 1
      rw [← closedFrob_span_standard D.q D.hq]
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    have h : F v ∈ shiftLattice b (seriesLattice (D.C i)) := by
      apply (shiftLattice_mem _ _ _).mpr
      refine ⟨(D.C i).mulVec (φ ∘ v), ?_, rfl⟩
      rw [seriesLattice_eq_map]
      exact ⟨φ ∘ v, hφ, rfl⟩
    have hle := shiftLattice_mono (b : ℤ) (D.bound i).2.1
    rw [shiftLattice_shift, add_neg_cancel, shiftLattice_zero] at hle
    exact hle h
  rw [hZ, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  have hu' : u ∈ U' (D.prev i) ⊔ shiftLattice m L :=
    he (D.prev i) ▸ Submodule.mem_sup_left hu
  obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hu'
  obtain ⟨w, hw, rfl⟩ := (shiftLattice_mem _ _ _).mp hz
  have hφ : φ ∘ (v + h[k,m] • w) = (φ ∘ v) + h[k,(D.q*m : ℕ)] • (φ ∘ w) := by
    funext j
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      φ, closedFrob_single]
  have hF : F (v + h[k,m] • w) = F v + h[k,(D.q*m : ℕ)] • F w := by
    dsimp only [F]
    rw [hφ, Matrix.mulVec_add, smul_add, Matrix.mulVec_smul, smul_comm h[k,b]]
  rw [hF]
  refine Submodule.add_mem_sup ?_ ((shiftLattice_mem _ _ _).mpr ⟨F w, hFL w hw, rfl⟩)
  rw [hZ]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Contraction after
conjugation by the bounded comparison. -/
theorem cycle_contraction (a m : ℕ) (U V : ι → Lat k r) (hu : saturatedTuple a U)
    (hv : saturatedTuple a V) (he : sameLatticeJet m U V) :
    sameLatticeJet (D.q*m - 2*(D.N*(D.q-1))) (D.saturate U) (D.saturate V) := by
  intro i
  let b := D.N*(D.q-1)
  let L : Lat k r := seriesLattice 1
  let n := D.q*m - 2*b
  have hle (T : ι → Lat k r) : D.saturate T i ≤ L :=
    fun _ hx => ((mem_saturate_iff D T i).mp hx).1
  by_cases hn : 2*b ≤ D.q*m
  · have hq : n+2*b = D.q*m := Nat.sub_add_cancel hn
    have hjet : D.Z U i ⊔ shiftLattice (D.q*m : ℕ) L =
        D.Z V i ⊔ shiftLattice (D.q*m : ℕ) L :=
      le_antisymm (sup_le (cycle_Z_jet_le D m U V he i) le_sup_right)
        (sup_le (cycle_Z_jet_le D m V U (fun j => (he j).symm) i) le_sup_right)
    have hi := (cycle_incidence_aux D a n U hu i).2.2
    have hi' := (cycle_incidence_aux D a n V hv i).2.2
    ext y
    by_cases hy : y ∈ L
    · rw [hi y hy, hi' y hy, hq, hjet]
    · constructor <;> intro h <;>
        exact (hy (sup_le (hle _) (shiftLattice_nonneg_le n L) h)).elim
  · have hz : n = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hn)
    change D.saturate U i ⊔ shiftLattice n L = D.saturate V i ⊔ shiftLattice n L
    rw [hz, Int.natCast_zero, shiftLattice_zero, sup_eq_right.mpr (hle U), sup_eq_right.mpr (hle V)]

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

private theorem span_image_span_aux {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M → M) (hz : f 0 = 0) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ c : R, ∃ d : R, ∀ x, f (c • x) = d • f x) (s : Set M) :
    span R (f '' (span R s : Set M)) = span R (f '' s) := by
  refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨v, hv, rfl⟩
  change f v ∈ span R (f '' s)
  induction hv using Submodule.span_induction with
  | mem x h => exact subset_span ⟨x, h, rfl⟩
  | zero => rw [hz]; exact zero_mem _
  | add x y _ _ h g => rw [ha]; exact add_mem h g
  | smul c x _ h =>
    obtain ⟨d, hd⟩ := hs c
    rw [hd]
    exact smul_mem _ _ h

private theorem basis_span_coe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U : Submodule R M} (e : Basis (Fin a) R U) :
    span R (Set.range (fun j => (e j).val)) = U := by
  change span R (Set.range (U.subtype ∘ e)) = U
  rw [Set.range_comp,
    ← map_span, e.span_eq, map_subtype_top]

variable (D : SlopeCycle k ι r) (i : ι)

private def cycleEdge : (Vec) →ₛₗ[closedFrob k D.q D.hq] (Vec) where
  toFun v := (D.C i).mulVec (closedFrob k D.q D.hq ∘ v)
  map_add' v w := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext j
    exact map_add (closedFrob k D.q D.hq) (v j) (w j)
  map_smul' c v := by
    rw [← Matrix.mulVec_smul]
    congr 1
    funext j
    exact map_mul (closedFrob k D.q D.hq) c (v j)

private def edgeSpace (W : Sub k r) : Sub k r := span K (cycleEdge D i '' (W : Set (Vec)))

private theorem edge_span (s : Set (Vec)) :
    edgeSpace D i (span K s) = span K (cycleEdge D i '' s) :=
  span_image_span_aux _ (map_zero _) (map_add _) (fun c => ⟨_, fun x => map_smulₛₗ _ c x⟩) s

private theorem edge_sup (U W : Sub k r) :
    edgeSpace D i (U ⊔ W) = edgeSpace D i U ⊔ edgeSpace D i W := by
  have h := edge_span D i ((U : Set (Vec)) ∪ W)
  rw [span_union, span_eq, span_eq, Set.image_union, span_union] at h
  exact h

private theorem edge_top : edgeSpace D i ⊤ = ⊤ := by
  let φ := closedFrob k D.q D.hq
  have h : span K ((fun v : Vec => φ ∘ v) '' (L₀ : Set (Vec))) = ⊤ := by
    rw [← span_span_of_tower O K, closedFrob_span_standard]
    let := seriesLattice_isFullLattice (k := k) (r := r)
    exact IsFullLattice.span_eq_top (A := K)
  have he : (⊤ : Sub k r) = span K (L₀ : Set (Vec)) := by
    let := seriesLattice_isFullLattice (k := k) (r := r)
    exact (IsFullLattice.span_eq_top (A := K)).symm
  rw [he, edge_span, ← he]
  have he' : ⇑(cycleEdge D i) = (D.C i).mulVecLin ∘ (fun v => φ ∘ v) := rfl
  rw [he', Set.image_comp, ← map_span, h, Submodule.map_top, LinearMap.range_eq_top]
  exact Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (D.regular i).isUnit)

private theorem edge_rank_le (W : Sub k r) :
    finrank K (edgeSpace D i W) ≤ finrank K W := by
  let e := finBasis K W
  rw [← basis_span_coe e, edge_span, basis_span_coe e, ← Set.range_comp]
  exact (finrank_range_le_card _).trans (Fintype.card_fin _).le

private theorem edge_rank (W : Sub k r) :
    finrank K (edgeSpace D i W) = finrank K W := by
  obtain ⟨U, h⟩ := W.exists_isCompl
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (edgeSpace D i W) (edgeSpace D i U)
  rw [← edge_sup, h.sup_eq_top, edge_top, finrank_top] at h₁
  have h₂ := Submodule.finrank_add_eq_of_isCompl h
  have h₃ := edge_rank_le D i W
  have h₄ := edge_rank_le D i U
  omega

private theorem cycle_rank {W : ι → Sub k r} (hw : D.stable W) :
    finrank K (W i) = finrank K (W D.start) := by
  obtain ⟨m, rfl⟩ := D.cyclic i
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ((congrArg (fun U : Sub k r => finrank K U) (hw _)).trans
      (edge_rank D _ _)).symm.trans ih

private theorem integral_span (W : Sub k r) : span K (integralPart W : Set (Vec)) = W := by
  let := seriesLattice_isFullLattice (k := k) (r := r)
  exact HN.saturated_span L₀ W

private theorem shift_span (m : ℤ) (A : Lat k r) :
    span K (shiftLattice m A : Set (Vec)) = span K (A : Set (Vec)) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (shiftLattice_mem _ _ _).mp hx
    exact smul_mem _ _ (subset_span hv)
  · intro x hx
    apply (smul_mem_iff _ (show h[k,m] ≠ 0 from HahnSeries.single_ne_zero one_ne_zero)).mp
    exact subset_span ((shiftLattice_mem _ _ _).mpr ⟨x, hx, rfl⟩)

private theorem Z_span (W : ι → Sub k r) :
    span K (D.Z (integralPart ∘ W) i : Set (Vec)) = edgeSpace D i (W (D.prev i)) := by
  rw [SlopeCycle.Z, shift_span, span_span_of_tower, ← integral_span (W (D.prev i)), edge_span]
  rfl

private theorem stable_saturate {W : ι → Sub k r} (hw : D.stable W) :
    D.saturate (integralPart ∘ W) = integralPart ∘ W := by
  funext j
  rw [SlopeCycle.saturate, Z_span]
  exact congrArg integralPart (hw j).symm

end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

private theorem lat_basis {A : Lat k r} (ha : A.FG)
    (hr : finrank K (span K (A : Set (Vec))) = a) :
    Nonempty (Basis (Fin a) O A) := by
  let := IsLattice.of_fg K ha
  let := IsLattice.finite K A
  let := IsLattice.free K A
  rw [IsLattice.finrank_span_eq_finrank K] at hr
  exact ⟨finBasisOfFinrankEq O A hr⟩

private theorem integral_fg (W : Sub k r) : (integralPart W).FG := by
  let := seriesLattice_isFullLattice (k := k) (r := r)
  exact HN.saturated_fg L₀ W

private theorem integral_basis (W : Sub k r) (hr : finrank K W = a) :
    Nonempty (Basis (Fin a) O (integralPart W)) :=
  lat_basis (integral_fg W) (by rw [integral_span, hr])

private theorem basis_colength {A : Lat k r} (e : Basis (Fin a) O A) (v : Fin a → A) :
    HN.colength A (span O (Set.range fun j => (v j).val)) =
      IsDiscreteValuationRing.addVal O (e.toMatrix v).det := by
  have he : (span O (Set.range v)).map A.subtype = span O (Set.range fun j => (v j).val) := by
    rw [map_span, ← Set.range_comp]
    rfl
  have h : (span O (Set.range v)).map e.equivFun.toLinearMap =
      span O (Set.range (e.toMatrix v).transpose.row) := by
    rw [map_span, ← Set.range_comp, Matrix.row_transpose]
    rfl
  rw [HN.colength_eq, ← he, comap_map_eq_of_injective A.subtype_injective,
    (Submodule.Quotient.equiv _ _ e.equivFun h).length_eq,
    Matrix.length_quotient_span_range_eq_addVal_det, Matrix.det_transpose]

private theorem integral_shift_length (W : Sub k r) (m : ℕ) :
    HN.colength (integralPart W) (shiftLattice m (integralPart W)) =
      (m * finrank K W : ℕ) := by
  obtain ⟨e⟩ := integral_basis W rfl
  let v := fun j => (PowerSeries.X (R := k))^m • e j
  have hv : shiftLattice m (integralPart W) = span O (Set.range fun j => (v j).val) := by
    conv_lhs => rw [shiftLattice_eq_map, ← basis_span_coe e, map_span, ← Set.range_comp]
    congr 2
    funext j
    change h[k,m] • (e j).val = (PowerSeries.X (R := k))^m • (e j).val
    rw [← HahnSeries.ofPowerSeries_X_pow, ← LaurentSeries.coe_algebraMap, algebraMap_smul]
  have he : e.toMatrix v = (PowerSeries.X (R := k))^m • (1 : Mat O (finrank K W)) := by
    rw [← e.toMatrix_self]
    ext i j
    simp only [v, Basis.toMatrix_apply, map_smul, Finsupp.smul_apply, Matrix.smul_apply]
  rw [hv, basis_colength e v, he, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    ← pow_mul, PowerSeries.irreducible_X.addVal_pow]

private theorem shift_inter_integral (W : Sub k r) (m : ℕ) :
    integralPart W ⊓ shiftLattice m L₀ = shiftLattice m (integralPart W) := by
  refine le_antisymm ?_ (le_inf (shiftLattice_nonneg_le _ _)
    (shiftLattice_mono _ (fun _ hx => (mem_integralPart_iff.mp hx).1)))
  rintro x ⟨hx, hx'⟩
  obtain ⟨v, hv, rfl⟩ := (shiftLattice_mem _ _ _).mp hx'
  exact (shiftLattice_mem _ _ _).mpr ⟨v, mem_integralPart_iff.mpr ⟨hv,
    (smul_mem_iff W (show h[k,m] ≠ 0 from HahnSeries.single_ne_zero one_ne_zero)).mp
      (mem_integralPart_iff.mp hx).2⟩, rfl⟩

private theorem colength_inf_right {A B C : Lat k r} (hab : A ≤ B) :
    HN.colength A C = HN.colength A (B ⊓ C) := by
  have h : B.comap A.subtype = ⊤ := eq_top_iff.mpr fun x _ => hab x.property
  rw [HN.colength_eq, HN.colength_eq, comap_inf, h, top_inf_eq]

end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)
local notation "J" => fun n : ℕ => shiftLattice (n : ℤ) L₀
local notation "I₀" => Ideal.span {PowerSeries.X (R := k)}

private theorem jet_anti {m n : ℕ} (h : m ≤ n) : (J) n ≤ (J) m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp only
  rw [Nat.cast_add, ← shiftLattice_shift]
  exact shiftLattice_mono _ (shiftLattice_nonneg_le d _)

private theorem jet_weaken {m n : ℕ} {A B : Lat k r} (h : m ≤ n)
    (he : A ⊔ (J) n = B ⊔ (J) n) : A ⊔ (J) m = B ⊔ (J) m := by
  have ht := congrArg (· ⊔ (J) m) he
  rwa [sup_assoc, sup_assoc, sup_eq_right.mpr (jet_anti h)] at ht

private theorem jet_mem (n : ℕ) (x : Vec) :
    x ∈ (J) n ↔ ∃ v ∈ L₀, (PowerSeries.X (R := k))^n • v = x := by
  rw [shiftLattice_mem, ← HahnSeries.ofPowerSeries_X_pow, ← LaurentSeries.coe_algebraMap]
  simp only [algebraMap_smul]

private theorem adic_jet (n : ℕ) (x y : L₀) :
    x ≡ y [SMOD (I₀ ^ n • ⊤ : Submodule O L₀)] ↔ x.val - y.val ∈ (J) n := by
  rw [SModEq.sub_mem, mem_smul_top_iff, Ideal.span_singleton_pow, ideal_span_singleton_smul,
    mem_smul_pointwise_iff_exists, jet_mem]
  rfl

private theorem jet_separated (A : Lat k r) {x : Vec} (hx : x ∈ L₀)
    (he : ∀ n : ℕ, x ∈ A ⊔ (J) n) : x ∈ A := by
  let := seriesLattice_isFullLattice (k := k) (r := r)
  let := IsLattice.finite K L₀
  let Q := A.comap (L₀).subtype
  let y : L₀ := ⟨x,hx⟩
  suffices Q.mkQ y = 0 from (Quotient.mk_eq_zero Q).mp this
  apply (IsAdicComplete.of_finite I₀ (L₀ ⧸ Q)).toIsHausdorff.haus
  intro n
  obtain ⟨u, hu, v, hv, heq⟩ := mem_sup.mp (he n)
  obtain ⟨w, hw, rfl⟩ := (jet_mem _ _).mp hv
  let z : L₀ := ⟨w,hw⟩
  have h : y - (PowerSeries.X (R := k))^n • z ∈ Q := by
    change x - (PowerSeries.X (R := k))^n • w ∈ A
    rwa [← heq, add_sub_cancel_right]
  have h' : Q.mkQ (y - (PowerSeries.X (R := k))^n • z) = 0 := (Quotient.mk_eq_zero Q).mpr h
  rw [map_sub, map_smul, sub_eq_zero] at h'
  rw [SModEq.zero, h', Ideal.span_singleton_pow]
  exact smul_mem_smul (Ideal.subset_span (Set.mem_singleton _))  (Submodule.mem_top)

private theorem jet_sequence (B : ℕ → Lat k r) (h : ∀ n, B (n+1) ⊔ (J) n = B n)
    (n : ℕ) {x : Vec} (hx : x ∈ B n) :
    ∃ f : ℕ → (Vec), f 0 = x ∧ (∀ j, f j ∈ B (n+j)) ∧
      ∀ j, f j - f (j+1) ∈ (J) (n+j) := by
  have hs (m : ℕ) (v : B m) : ∃ w : B (m+1), v.val - w.val ∈ (J) m := by
    have hv := (h m).ge v.property
    obtain ⟨u, hu, w, hw, he⟩ := mem_sup.mp hv
    exact ⟨⟨u, hu⟩, by simp only [← he, add_sub_cancel_left, hw]⟩
  choose g hg using hs
  let f : (j : ℕ) → B (n+j) := Nat.rec (motive := fun j => B (n+j))
    ⟨x, hx⟩ (fun j v => g (n+j) v)
  exact ⟨fun j => (f j).val, rfl, fun j => (f j).property, fun j => hg _ (f j)⟩

private theorem jet_limit (B : ℕ → Lat k r) (hb : ∀ n, B n ≤ L₀)
    (h : ∀ n, B (n+1) ⊔ (J) n = B n) (n : ℕ) :
    (⨅ m, B m) ⊔ (J) n = B n := by
  have hj (m : ℕ) : (J) m ≤ B m := le_sup_right.trans_eq (h m)
  have ha : Antitone B := antitone_nat_of_succ_le fun m => le_sup_left.trans_eq (h m)
  refine le_antisymm (sup_le (iInf_le _ _) (hj _)) fun x hx => ?_
  obtain ⟨f, h0, hf, hd⟩ := jet_sequence B h n hx
  let g : ℕ → L₀ := fun j => ⟨f j, hb _ (hf j)⟩
  have hc {m l : ℕ} (hml : m ≤ l) : f m - f l ∈ (J) (n+m) := by
    induction l, hml using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ l hml ih =>
      rw [← sub_add_sub_cancel (f m) (f l)]
      exact add_mem ih (jet_anti (Nat.add_le_add_left hml n) (hd l))
  let := seriesLattice_isFullLattice (k := k) (r := r)
  let := IsLattice.finite K L₀
  obtain ⟨y, hy⟩ := (IsAdicComplete.of_finite I₀ L₀).toIsPrecomplete.prec (f := g)
    fun {m l} hml => (adic_jet _ _ _).mpr (jet_anti (Nat.le_add_left m n) (hc hml))
  have hy' (m : ℕ) : f m - y.val ∈ (J) m := (adic_jet m _ _).mp (hy m)
  refine mem_sup.mpr ⟨y.val, (mem_iInf B).mpr ?_, x-y.val, ?_, add_sub_cancel _ _⟩
  · intro m
    have hfm := ha (Nat.le_add_left m n) (hf m)
    exact sub_sub_cancel (f m) y.val ▸ (B m).sub_mem hfm (hj m (hy' m))
  · rw [← h0, ← sub_add_sub_cancel (f 0) (f n)]
    exact ((J) n).add_mem (hc (m := 0) (l := n) (Nat.zero_le n)) (hy' n)
end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)
local notation "J" => fun n : ℕ => shiftLattice (n : ℤ) L₀
local notation "I₀" => Ideal.span {PowerSeries.X (R := k)}

private theorem jet_divide (W : Sub k r) (n d : ℕ) {x : Vec} (hx : x ∈ L₀)
    (h : h[k,d] • x ∈ integralPart W ⊔ (J) (n+d)) : x ∈ integralPart W ⊔ (J) n := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_sup.mp h
  dsimp only at hv
  rw [add_comm n, Nat.cast_add, ← shiftLattice_shift, shiftLattice_mem] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine mem_sup.mpr ⟨x-w, mem_integralPart_iff.mpr ⟨(L₀).sub_mem hx
    (shiftLattice_nonneg_le n _ hw), ?_⟩, w, hw, sub_add_cancel _ _⟩
  apply (smul_mem_iff W (show h[k,d] ≠ 0 from HahnSeries.single_ne_zero one_ne_zero)).mp
  rw [smul_sub, ← he, add_sub_cancel_right]
  exact (mem_integralPart_iff.mp hu).2

private theorem jet_clear {A : Lat k r} {x : Vec} (hx : x ∈ span K (A : Set (Vec))) :
    ∃ d : ℕ, h[k,d] • x ∈ A := by
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) K
    (A : Set (Vec)) x hx
  rw [span_eq] at ht
  obtain ⟨d, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero t.property) (PowerSeries.irreducible_X (R := k))
  change t.val • x ∈ A at ht
  rw [h, mul_smul] at ht
  refine ⟨d, ?_⟩
  rw [← HahnSeries.ofPowerSeries_X_pow, ← LaurentSeries.coe_algebraMap, algebraMap_smul]
  simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] using A.smul_mem (u⁻¹ : Oˣ).val ht

private theorem jet_saturated (A : Lat k r) (ha : A ≤ L₀)
    (hs : ∀ n : ℕ, ∃ W : Sub k r, A ⊔ (J) n = integralPart W ⊔ (J) n) :
    integralPart (span K (A : Set (Vec))) = A := by
  refine le_antisymm ?_ (fun x hx => mem_integralPart_iff.mpr ⟨ha hx, subset_span hx⟩)
  intro x hx
  obtain ⟨hL, hW⟩ := mem_integralPart_iff.mp hx
  obtain ⟨d, hd⟩ := jet_clear hW
  apply jet_separated A hL
  intro n
  obtain ⟨W, hw⟩ := hs (n+d)
  rw [jet_weaken (Nat.le_add_right n d) hw]
  apply jet_divide W n d hL
  rw [← hw]
  exact Submodule.mem_sup_left hd

private theorem jet_rank (W : Sub k r) :
    HN.colength (integralPart W ⊔ (J) 1) ((J) 1) = (finrank K W : ℕ∞) := by
  have hb : ((J) 1).map ((J) 1).mkQ = ⊥ := by
    rw [eq_bot_iff, map_le_iff_le_comap, comap_bot, ker_mkQ]
  rw [HN.colength_eq, ← TauCeti.length_map_mkQ, Submodule.map_sup, hb, sup_bot_eq,
    TauCeti.length_map_mkQ, ← HN.colength_eq, colength_inf_right (le_refl (integralPart W))]
  dsimp only
  rw [shift_inter_integral, integral_shift_length, one_mul]

-- Intersect the compatible jet preimages. Saturation follows by clearing denominators,
-- and the first jet recovers the rank.
private theorem jets_complete (U : ℕ → Lat k r)
    (hs : ∀ n, ∃ W : Sub k r, finrank K W = a ∧ integralPart W = U n)
    (he : ∀ n, U n ⊔ (J) n = U (n+1) ⊔ (J) n) :
    ∃ A : Lat k r, (∃ W : Sub k r, finrank K W = a ∧ integralPart W = A) ∧
      ∀ n, A ⊔ (J) n = U n ⊔ (J) n := by
  let B (n : ℕ) := U n ⊔ (J) n
  have hb (n : ℕ) : B n ≤ L₀ := by
    obtain ⟨W, _, hw⟩ := hs n
    dsimp only [B]
    rw [← hw]
    exact sup_le (fun _ hx => (mem_integralPart_iff.mp hx).1) (shiftLattice_nonneg_le _ _)
  have hh (n : ℕ) : B (n+1) ⊔ (J) n = B n := by
    dsimp only [B]
    rw [sup_assoc, sup_eq_right.mpr (jet_anti (Nat.le_succ n)), he n]
  let A := ⨅ n, B n
  have hj := jet_limit B hb hh
  have ht := jet_saturated A ((iInf_le B 0).trans (hb 0)) (by
    intro n
    obtain ⟨W, _, hw⟩ := hs n
    exact ⟨W, by rw [hw]; exact hj n⟩)
  refine ⟨A, ⟨_, ?_, ht⟩, hj⟩
  obtain ⟨W, hr, hw⟩ := hs 1
  apply Nat.cast_injective (R := ℕ∞)
  rw [← jet_rank, ht, ← hr, ← jet_rank W, hw]
  exact congrArg (fun M => HN.colength M ((J) 1)) (hj 1)
end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

private theorem jets_ext {U V : ι → Lat k r} (hu : saturatedTuple a U)
    (hv : saturatedTuple a V) (m : ℕ) (he : ∀ n, sameLatticeJet (m+n) U V) : U = V := by
  funext i
  obtain ⟨W, _, hw⟩ := hu i
  obtain ⟨T, _, ht⟩ := hv i
  have h (n : ℕ) := jet_weaken (Nat.le_add_left n m) (he n i)
  refine le_antisymm (fun x hx => jet_separated _ ?_ ?_) (fun x hx => jet_separated _ ?_ ?_)
  · rw [← hw] at hx
    exact (mem_integralPart_iff.mp hx).1
  · intro n
    rw [← h n]
    exact Submodule.mem_sup_left hx
  · rw [← ht] at hx
    exact (mem_integralPart_iff.mp hx).1
  · intro n
    rw [h n]
    exact Submodule.mem_sup_left hx

variable (D : SlopeCycle k ι r)

private theorem saturation_rank {U : ι → Lat k r} (hu : saturatedTuple a U) :
    saturatedTuple a (D.saturate U) := by
  choose W hr hw using hu
  have he : integralPart ∘ W = U := funext hw
  rw [← he]
  intro i
  exact ⟨_, by rw [Z_span, edge_rank, hr], rfl⟩

private theorem jet_improve [Fintype ι] {m n : ℕ} (hm : m + 2*(D.N*(D.q-1)) < D.q*m)
    {U V : ι → Lat k r} (hu : saturatedTuple a U) (hv : saturatedTuple a V)
    (he : sameLatticeJet (m+n) U V) :
    sameLatticeJet (m+(n+1)) (D.saturate U) (D.saturate V) := by
  have hq := D.hq
  have h : m+(n+1) ≤ D.q*(m+n)-2*(D.N*(D.q-1)) := by
    rw [Nat.mul_add]
    have := Nat.le_mul_of_pos_left n (by omega : 0 < D.q)
    omega
  intro i
  exact jet_weaken h (cycle_contraction D a (m+n) U V hu hv he i)

private theorem jets_fixed [Fintype ι] {m : ℕ} (hm : m + 2*(D.N*(D.q-1)) < D.q*m)
    (U : ℕ → ι → Lat k r) (hu : ∀ n, saturatedTuple a (U n))
    (hs : ∀ n, U (n+1) = D.saturate (U n)) {V : ι → Lat k r} (hv : saturatedTuple a V)
    (he : ∀ n, sameLatticeJet n V (U n)) : D.saturate V = V := by
  apply jets_ext (saturation_rank D hv) hv m
  intro n i
  have ht := jet_improve D (n := n) hm hv (hu (m+n)) (he (m+n)) i
  rw [← hs] at ht
  have h := (jet_weaken (Nat.le_succ (m+n)) (he (m+n+1) i)).symm
  exact (jet_weaken (Nat.le_succ (m+n)) ht).trans h
end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. A fixed jet of
sufficient order lifts uniquely to a fixed saturated tuple. -/
theorem cycle_lift (a m : ℕ) (hm : m + 2*(D.N*(D.q-1)) < D.q*m)
    (U : ι → Lat k r) (hu : saturatedTuple a U) (he : sameLatticeJet m U (D.saturate U)) :
    ∃! V, saturatedTuple a V ∧ sameLatticeJet m U V ∧ D.saturate V = V := by
  let F (n : ℕ) := D.saturate^[n] U
  have hs (n : ℕ) : F (n+1) = D.saturate (F n) := Function.iterate_succ_apply' _ _ _
  have hf (n : ℕ) : saturatedTuple a (F n) := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [hs]; exact saturation_rank D ih
  have hj (n : ℕ) : sameLatticeJet (m+n) (F n) (F (n+1)) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [hs n, hs (n+1)]
      exact jet_improve D hm (hf n) (hf (n+1)) ih
  choose V hv hV using fun i => jets_complete (a := a) (fun n => F n i)
    (fun n => hf n i) (fun n => jet_weaken (Nat.le_add_left n m) (hj n i))
  have ht : sameLatticeJet m U V := by
    have h (n : ℕ) : sameLatticeJet m U (F n) := by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun i =>
          (ih i).trans (jet_weaken (Nat.le_add_right m n) (hj n i))
    exact fun i => (h m i).trans (hV i m).symm
  have hx := jets_fixed D hm F hf hs (V := V) hv (fun n i => hV i n)
  refine ⟨V, ⟨hv, ht, hx⟩, ?_⟩
  rintro W ⟨hw, hw', hw''⟩
  apply jets_ext hw hv m
  intro n
  induction n with
  | zero => exact fun i => (hw' i).symm.trans (ht i)
  | succ n ih =>
    have h := jet_improve D hm hw hv ih
    rwa [hw'', hx] at h

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The two-sided bound
and the finite incidence equations for saturation. -/
theorem cycle_incidence (a m : ℕ) (U : ι → Lat k r) (hu : saturatedTuple a U) (i : ι) :
    let b := D.N*(D.q-1)
    let L : Lat k r := seriesLattice 1
    shiftLattice (2*b : ℕ) (D.saturate U i) ≤ D.Z U i ∧ D.Z U i ≤ D.saturate U i ∧
    ∀ y ∈ L, y ∈ D.saturate U i ⊔ shiftLattice m L ↔
      (HahnSeries.single (2*(b : ℤ)) 1 : LaurentSeries k) • y ∈
        D.Z U i ⊔ shiftLattice (m+2*b : ℕ) L :=
  cycle_incidence_aux D a m U hu i

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The restricted order
computed by a finite matrix, with signed subtraction. -/
@[expose] def SlopeCycle.restrictedOrder (W : ι → Sub k r) (i : ι) : ℤ :=
  let b := D.N*(D.q-1)
  (Module.finrank (LaurentSeries k) (W i) : ℤ)*b -
    Module.finrank k (latticeImage (D.Z (integralPart ∘ W) i)
      (shiftLattice (2*b : ℕ) (seriesLattice 1)))

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)
variable (D : SlopeCycle k ι r) (i : ι)

private theorem stable_bounds {W : ι → Sub k r} (hw : D.stable W) :
    shiftLattice (2*(D.N*(D.q-1)) : ℕ) (integralPart (W i)) ≤ D.Z (integralPart ∘ W) i ∧
      D.Z (integralPart ∘ W) i ≤ integralPart (W i) := by
  have h := cycle_saturation_bounds D (finrank K (W D.start)) (integralPart ∘ W)
    (fun j => ⟨W j, cycle_rank D j hw, rfl⟩) i
  rw [stable_saturate D hw] at h
  exact h

private theorem restricted_length {W : ι → Sub k r} (hw : D.stable W) :
    D.restrictedOrder W i =
      ((HN.colength (integralPart (W i)) (D.Z (integralPart ∘ W) i)).toNat : ℤ) -
        (finrank K (W i) : ℤ) * (D.N*(D.q-1) : ℕ) := by
  let b := D.N*(D.q-1)
  let Z := D.Z (integralPart ∘ W) i
  let J := shiftLattice (2*b : ℕ) L₀
  let A := integralPart (W i)
  obtain ⟨h₁, h₂⟩ := stable_bounds D i hw
  have ht : HN.colength A (shiftLattice (2*b : ℕ) A) = (2*b*finrank K (W i) : ℕ) :=
    integral_shift_length _ _
  have hchain := colength_chain h₁ h₂
  have hz : HN.colength Z J = HN.colength Z (shiftLattice (2*b : ℕ) A) := by
    rw [colength_inf_right h₂, shift_inter_integral]
  have hf : HN.colength Z (shiftLattice (2*b : ℕ) A) ≠ ⊤ :=
    ne_top_of_le_ne_top (ht.trans_ne (ENat.natCast_ne_top _)) (hchain ▸ le_self_add)
  have hg : HN.colength A Z ≠ ⊤ :=
    ne_top_of_le_ne_top (ht.trans_ne (ENat.natCast_ne_top _)) (hchain ▸ le_add_self)
  rw [ht] at hchain
  have hn := congrArg ENat.toNat hchain
  rw [ENat.toNat_natCast, ENat.toNat_add hf hg, ← hz, mul_assoc, mul_comm b] at hn
  dsimp only [SlopeCycle.restrictedOrder]
  rw [latticeImage_finrank (hz.trans_ne hf)]
  have hi := congrArg (fun n : ℕ => (n : ℤ)) hn
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add] at hi
  dsimp only [A, Z, b, J] at hi ⊢
  omega

end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

private theorem basis_coords {A : Lat k r} (e : Basis (Fin a) O A) (v : Fin a → A) (j : Fin a) :
    (v j).val = ∑ l, (e.toMatrix v).map (algebraMap O K) l j • (e l).val := by
  have h := congrArg A.subtype (e.sum_repr (v j))
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h
  simp only [Matrix.map_apply, Basis.toMatrix_apply, algebraMap_smul, h]

private theorem basis_order {A : Lat k r} (e : Basis (Fin a) O A) (v : Fin a → A)
    {B : Lat k r} (hb : B = span O (Set.range fun j => (v j).val))
    (hf : HN.colength A B ≠ ⊤) :
    let M := (e.toMatrix v).map (algebraMap O K)
    M.det ≠ 0 ∧ M.det.order = ((HN.colength A B).toNat : ℤ) := by
  intro M
  rw [hb, basis_colength e v] at hf ⊢
  have hn := mt IsDiscreteValuationRing.addVal_eq_top_iff.mpr hf
  have hdet : M.det = algebraMap O K (e.toMatrix v).det := (RingHom.map_det _ _).symm
  rw [hdet, addVal_eq_laurent_order hn, ENat.toNat_natCast]
  exact ⟨(map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hn,
    (Int.toNat_of_nonneg (ofPowerSeries_order_nonneg _)).symm⟩

variable (D : SlopeCycle k ι r) (i : ι)

private theorem edge_integral_smul (c : O) :
    ∃ d : O, ∀ v : Vec, cycleEdge D i (c • v) = d • cycleEdge D i v := by
  obtain ⟨d, hd⟩ := closedFrob_integral D.q D.hq c
  refine ⟨d, fun v => ?_⟩
  rw [← algebraMap_smul K c, ← algebraMap_smul K d, map_smulₛₗ]
  exact congrArg (· • cycleEdge D i v) hd.symm

private theorem Z_basis {U : ι → Lat k r} (e : Basis (Fin a) O (U (D.prev i))) :
    D.Z U i = span O (Set.range fun j =>
      h[k,(D.N*(D.q-1) : ℕ)] • cycleEdge D i (e j).val) := by
  let b := D.N*(D.q-1)
  have he : span O (cycleEdge D i '' (span O (Set.range fun j => (e j).val) : Set (Vec))) =
      span O (cycleEdge D i '' Set.range fun j => (e j).val) := by
    refine span_image_span_aux (R := O) (M := Fin r → K) (cycleEdge D i)
      (map_zero (cycleEdge D i)) (map_add (cycleEdge D i)) ?_ _
    intro c
    exact edge_integral_smul D i c
  rw [basis_span_coe e, ← Set.range_comp] at he
  change shiftLattice b (span O (cycleEdge D i '' (U (D.prev i) : Set (Vec)))) = _
  rw [he, shiftLattice_eq_map, map_span, ← Set.range_comp]
  rfl

private theorem edge_matrix {W : ι → Sub k r} (hw : D.stable W)
    (e : ∀ j, Basis (Fin a) O (integralPart (W j))) :
    let b := D.N*(D.q-1)
    ∃ B : Mat K a, B.det ≠ 0 ∧
      (∀ j, h[k,b] • cycleEdge D i (e (D.prev i) j).val = ∑ l, B l j • (e i l).val) ∧
      B.det.order = ((HN.colength (integralPart (W i)) (D.Z (integralPart ∘ W) i)).toNat : ℤ) := by
  intro b
  have hZ := Z_basis D i (U := integralPart ∘ W) (e (D.prev i))
  have hb := (stable_bounds D i hw).2
  rw [hZ] at hb
  let v : Fin a → integralPart (W i) := fun j =>
    ⟨_, hb (subset_span (Set.mem_range_self j))⟩
  have hf : HN.colength (integralPart (W i)) (D.Z (integralPart ∘ W) i) ≠ ⊤ := by
    apply HN.colength_finite K (integral_fg _)
    rw [integral_span, Z_span]
    exact (hw i).le
  have h := basis_order (e i) v hZ hf
  exact ⟨_, h.1, basis_coords (e i) v, h.2⟩

end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The finite matrix
formula agrees with the actual determinant in integral bases. -/
theorem cycle_restricted_det (W : ι → Sub k r) (hw : D.stable W) (i : ι) :
    let a := Module.finrank (LaurentSeries k) (W D.start)
    Module.finrank (LaurentSeries k) (W i) = a ∧
    ∃ (e : ∀ j, Module.Basis (Fin a) (PowerSeries k) (integralPart (W j)))
      (M : GL (Fin a) (LaurentSeries k)),
      (∀ j, (D.C i).mulVec (closedFrob k D.q D.hq ∘ (e (D.prev i) j).val) =
        ∑ l, M.val l j • (e i l).val) ∧ M.val.det.order = D.restrictedOrder W i := by
  let b := D.N*(D.q-1)
  let e := fun j => (integral_basis (W j) (cycle_rank D j hw)).some
  obtain ⟨B, hn, hc, ho⟩ := edge_matrix D i hw e
  let t := h[k,-(b : ℤ)]
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hd : (t • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) hn
  refine ⟨cycle_rank D i hw, e, Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ?_, ?_⟩
  · intro j
    have h := congrArg (t • ·) (hc j)
    rw [smul_smul, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
      one_smul, Finset.smul_sum] at h
    change cycleEdge D i (e (D.prev i) j).val = ∑ l, (t • B) l j • (e i l).val
    simp only [smul_smul] at h
    exact h
  · change (t • B).det.order = _
    rw [Matrix.det_smul, Fintype.card_fin, HahnSeries.order_mul (pow_ne_zero _ ht) hn, ho,
      restricted_length D i hw, cycle_rank D i hw]
    dsimp only [t, b]
    rw [HahnSeries.single_pow, one_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul]
    ring

/-- Paper: Complete IV.2.4.5, p. 422. Average of the normalized negative
determinant orders over a nonempty cycle. -/
@[expose] def SlopeCycle.degree (W : ι → Sub k r) : ℚ :=
  (∑ i, -(D.restrictedOrder W i : ℚ) / (D.q-1 : ℚ)) / Fintype.card ι

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

variable (D : SlopeCycle k ι r) (i : ι)

private theorem stable_sup {U V : ι → Sub k r} (hu : D.stable U) (hv : D.stable V) :
    D.stable (U ⊔ V) := by
  intro j
  change U j ⊔ V j = edgeSpace D j (U (D.prev j) ⊔ V (D.prev j))
  rw [edge_sup]
  exact congrArg₂ (· ⊔ ·) (hu j) (hv j)

private theorem stable_inf {U V : ι → Sub k r} (hu : D.stable U) (hv : D.stable V) :
    D.stable (U ⊓ V) := by
  intro j
  change U j ⊓ V j = edgeSpace D j (U (D.prev j) ⊓ V (D.prev j))
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [hu j, hv j]
    exact le_inf (span_mono (Set.image_mono inf_le_left)) (span_mono (Set.image_mono inf_le_right))
  rw [edge_rank]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (U j) (V j)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (U (D.prev j)) (V (D.prev j))
  have hr (T : ι → Sub k r) (ht : D.stable T) : finrank K (T j) = finrank K (T (D.prev j)) :=
    (cycle_rank D j ht).trans (cycle_rank D _ ht).symm
  have hs := hr _ (stable_sup D hu hv)
  simp only [Pi.sup_apply] at hs
  rw [hr _ hu, hr _ hv, hs] at h₁
  omega

private def edgeLinear : (Vec) →ₗ[K] (Vec) :=
  (LinearMap.lsmul K (Fin r → K) h[k,(D.N*(D.q-1) : ℕ)]).comp (D.C i).mulVecLin

private theorem edge_bijective : Function.Bijective (edgeLinear D i) := by
  have hi : Function.Injective (edgeLinear D i) :=
    (smul_right_injective (Fin r → K)
      (show h[k,(D.N*(D.q-1) : ℕ)] ≠ 0 from HahnSeries.single_ne_zero one_ne_zero)).comp
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (D.regular i).isUnit))
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private def edgeLat : Lat k r := (L₀).map ((edgeLinear D i).restrictScalars O)

private theorem edge_full : (edgeLat D i).IsFullLattice K := by
  let := seriesLattice_isFullLattice (k := k) (r := r)
  exact isFullLattice_map L₀ (edgeLinear D i) (edge_bijective D i).2

private theorem Z_saturated {W : ι → Sub k r} (hw : D.stable W) :
    HN.saturated (edgeLat D i) (W i) = D.Z (integralPart ∘ W) i := by
  obtain ⟨P, hP, hZ⟩ := cycle_Z_presentation D (finrank K (W D.start)) (integralPart ∘ W)
    (fun j => ⟨W j, cycle_rank D j hw, rfl⟩) i
  let T := seriesLattice (P.map (algebraMap O K))
  let f := edgeLinear D i
  have he : D.Z (integralPart ∘ W) i = T.map (f.restrictScalars O) := by
    rw [hZ, shiftLattice_eq_map, ← map_comp]
    rfl
  have ht : HN.saturated L₀ (span K (T : Set (Vec))) = T := by
    dsimp only [T]
    rw [span_seriesLattice]
    exact integralPart_of_projector _ hP
  have hw' : (span K (T : Set (Vec))).map f = W i := by
    have h : span K (D.Z (integralPart ∘ W) i : Set (Vec)) = W i :=
      (Z_span D i W).trans (hw i).symm
    rw [he, map_coe] at h
    rw [map_span]
    exact h
  rw [he, ← hw', HN.saturated_eq, restrictScalars_map, edgeLat,
    ← Submodule.map_inf _ (show Function.Injective (f.restrictScalars O) from (edge_bijective D i).1)]
  rw [HN.saturated_eq] at ht
  exact congrArg (Submodule.map (f.restrictScalars O)) ht

private theorem Z_sup (U V : ι → Lat k r) :
    D.Z (U ⊔ V) i = D.Z U i ⊔ D.Z V i := by
  let S := (U (D.prev i) : Set (Vec)) ∪ (V (D.prev i) : Set (Vec))
  have he : span O (cycleEdge D i '' (span O S : Set (Vec))) =
      span O (cycleEdge D i '' S) := by
    refine span_image_span_aux (R := O) (M := Fin r → K) (cycleEdge D i)
      (map_zero (cycleEdge D i)) (map_add (cycleEdge D i)) ?_ _
    intro c
    exact edge_integral_smul D i c
  dsimp only [S] at he
  rw [span_union, span_eq, span_eq, Set.image_union, span_union] at he
  simp only [SlopeCycle.Z, shiftLattice_eq_map, Pi.sup_apply]
  rw [← Submodule.map_sup]
  exact congrArg (Submodule.map _) he

private theorem lat_image_basis {A : Lat k r} (ha : A.FG) (x : Fin a → (Vec))
    (hx : A = span O (Set.range x)) (hr : finrank K (span K (A : Set (Vec))) = a) :
    ∃ e : Basis (Fin a) O A, ∀ j, (e j).val = x j := by
  let := IsLattice.of_fg K ha
  let := IsLattice.finite K A
  let := IsLattice.free K A
  let v : Fin a → A := fun j => ⟨x j, hx.symm ▸ subset_span (Set.mem_range_self j)⟩
  have he : ⊤ ≤ span O (Set.range v) := by
    apply (map_le_map_iff_of_injective A.subtype_injective _ _).mp
    rw [map_subtype_top, map_span, ← Set.range_comp]
    exact hx.le
  rw [IsLattice.finrank_span_eq_finrank K] at hr
  have hn := (Fintype.card_fin a).trans hr.symm
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v he hn, fun j => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

variable (D : SlopeCycle k ι r) (i : ι)
local notation "t₀" => h[k,(D.N*(D.q-1) : ℕ)]

private theorem edge_coords {A B : Lat k r} (e : Basis (Fin a) O A) (f : Basis (Fin a) O B)
    (hf : ∀ j, (f j).val = t₀ • cycleEdge D i (e j).val)
    (v : Fin a → A) (w : Fin a → B) (hw : ∀ j, (w j).val = t₀ • cycleEdge D i (v j).val) :
    (f.toMatrix w).map (algebraMap O K) =
      ((e.toMatrix v).map (algebraMap O K)).map (closedFrob k D.q D.hq) := by
  apply Matrix.ext fun l j => ?_
  choose d hd using fun m => closedFrob_integral D.q D.hq (e.repr (v j) m)
  have hx : f.equivFun.symm d = w j := by
    apply Subtype.ext
    rw [Basis.equivFun_symm_apply, hw, basis_coords e v, map_sum, Finset.smul_sum]
    simp only [Submodule.coe_sum, coe_smul_of_tower, hf]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smulₛₗ, smul_comm, ← algebraMap_smul K (d m)]
    exact congrArg (fun z : K => t₀ • z • cycleEdge D i (e m).val) (hd m)
  have hc := congrArg (fun y => f.equivFun y l) hx
  simp only [LinearEquiv.apply_symm_apply, Basis.equivFun_apply] at hc
  simp only [Matrix.map_apply, Basis.toMatrix_apply, ← hc]
  exact hd l

private theorem Z_scale {A B : ι → Lat k r} (e : Basis (Fin a) O (A (D.prev i)))
    (g : Basis (Fin a) O (B (D.prev i))) (hle : B (D.prev i) ≤ A (D.prev i))
    (hf : (D.Z A i).FG) (hr : finrank K (span K (D.Z A i : Set (Vec))) = a)
    (hs : HN.colength (A (D.prev i)) (B (D.prev i)) ≠ ⊤)
    (ht : HN.colength (D.Z A i) (D.Z B i) ≠ ⊤) :
    ((HN.colength (D.Z A i) (D.Z B i)).toNat : ℤ) =
      (D.q : ℤ) * (HN.colength (A (D.prev i)) (B (D.prev i))).toNat := by
  obtain ⟨f, hfe⟩ := lat_image_basis hf _ (Z_basis D i (U := A) e) hr
  let v := fun j => inclusion hle (g j)
  have hv : B (D.prev i) = span O (Set.range fun j => (v j).val) := (basis_span_coe g).symm
  have hle' : D.Z B i ≤ D.Z A i := shiftLattice_mono _ (span_mono (Set.image_mono hle))
  have hg := Z_basis D i (U := B) g
  let w : Fin a → D.Z A i := fun j => ⟨t₀ • cycleEdge D i (v j).val,
    hle' (by rw [hg]; exact subset_span (Set.mem_range_self j))⟩
  have h₁ := basis_order e v hv hs
  have h₂ := basis_order f w hg ht
  have he := edge_coords D i e f hfe v w (fun _ => rfl)
  have hm : ((f.toMatrix w).map (algebraMap O K)).det =
      closedFrob k D.q D.hq ((e.toMatrix v).map (algebraMap O K)).det :=
    (congrArg Matrix.det he).trans (RingHom.map_det _ _).symm
  rw [← h₂.2, hm, closedFrob_order D.q D.hq h₁.1, h₁.2]

end

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

variable (D : SlopeCycle k ι r) (i : ι)

-- In edge coordinates the change of basis matrix is obtained by Frobenius,
-- so the order of its determinant scales by q.
private theorem cycle_correction {U V : ι → Sub k r} (hu : D.stable U) (hv : D.stable V) :
    (HN.correction (edgeLat D i) (U i) (V i) : ℤ) =
      (D.q : ℤ) * HN.correction L₀ (U (D.prev i)) (V (D.prev i)) := by
  let := edge_full D i
  let := seriesLattice_isFullLattice (k := k) (r := r)
  let j := D.prev i
  let A := integralPart ∘ (U ⊔ V)
  let B := (integralPart ∘ U) ⊔ (integralPart ∘ V)
  have h := stable_sup D hu hv
  have hz : HN.saturated (edgeLat D i) (U i ⊔ V i) = D.Z A i := Z_saturated D i h
  have hb : HN.saturated (edgeLat D i) (U i) ⊔ HN.saturated (edgeLat D i) (V i) = D.Z B i := by
    rw [Z_saturated D i hu, Z_saturated D i hv]
    exact (Z_sup D i _ _).symm
  have ht := HN.correction_finite (edgeLat D i) (U i) (V i)
  rw [hz, hb] at ht
  have he := integral_basis (U j ⊔ V j) rfl
  have hf : (B j).FG := (integral_fg (U j)).sup (integral_fg (V j))
  have hs : span K (B j : Set (Vec)) = U j ⊔ V j := by
    dsimp only [B, Pi.sup_apply, Function.comp_apply]
    conv_rhs => rw [← integral_span (U j), ← integral_span (V j)]
    rw [← span_union, ← span_span_of_tower O K ((integralPart (U j) : Set (Vec)) ∪ integralPart (V j)),
      span_union, span_eq, span_eq]
  obtain ⟨g⟩ := lat_basis hf (congrArg (fun W : Sub k r => finrank K W) hs)
  have ha : (D.Z A i).FG := hz ▸ HN.saturated_fg (edgeLat D i) (U i ⊔ V i)
  have hr : finrank K (span K (D.Z A i : Set (Vec))) = finrank K (U j ⊔ V j : Sub k r) := by
    dsimp only [A]
    rw [Z_span, edge_rank]
    rfl
  have hle : B j ≤ A j := sup_le (HN.saturated_mono _ le_sup_left) (HN.saturated_mono _ le_sup_right)
  simp only [HN.correction_eq, ← HN.colength_eq, hz, hb]
  exact Z_scale D i (A := A) (B := B) he.some g hle ha hr (HN.correction_finite L₀ (U j) (V j)) ht

private theorem cycle_relative {W : ι → Sub k r} (hw : D.stable W) :
    HN.relativeDegree (HN.saturated (edgeLat D i) (W i)) (HN.saturated L₀ (W i)) =
      -D.restrictedOrder W i - (finrank K (W i) : ℤ) * (D.N*(D.q-1) : ℕ) := by
  have hz : HN.colength (D.Z (integralPart ∘ W) i) (integralPart (W i)) = 0 := by
    rw [HN.colength_eq, comap_subtype_eq_top.mpr (stable_bounds D i hw).2]
    exact Module.length_eq_zero
  rw [HN.relativeDegree_eq, Z_saturated D i hw, ← integralPart, hz, ENat.toNat_zero,
    Nat.cast_zero, restricted_length D i hw]
  ring

private theorem cycle_edge_cancellation {U V : ι → Sub k r} (hu : D.stable U) (hv : D.stable V) :
    D.restrictedOrder U i + D.restrictedOrder V i -
      D.restrictedOrder (U ⊔ V) i - D.restrictedOrder (U ⊓ V) i =
      (D.q : ℤ)*HN.correction L₀ (U (D.prev i)) (V (D.prev i)) - HN.correction L₀ (U i) (V i) := by
  let := edge_full D i
  let := seriesLattice_isFullLattice (k := k) (r := r)
  have h := HN.relativeDegree_cancellation (edgeLat D i) L₀ (U i) (V i)
  dsimp only at h
  have hs := cycle_relative D i (stable_sup D hu hv)
  have ht := cycle_relative D i (stable_inf D hu hv)
  simp only [Pi.sup_apply, Pi.inf_apply] at hs ht
  rw [hs, ht, cycle_relative D i hu, cycle_relative D i hv, cycle_correction D i hu hv] at h
  have hr := congrArg (fun n : ℕ => (n : ℤ) * (D.N*(D.q-1) : ℕ))
    (Submodule.finrank_sup_add_finrank_inf_eq (U i) (V i))
  simp only [Nat.cast_add, add_mul] at hr
  omega

private theorem correction_dim (U V : Sub k r) :
    finrank k (latticeImage (integralPart (U ⊔ V)) (integralPart U ⊔ integralPart V)) =
      HN.correction L₀ U V := by
  let := seriesLattice_isFullLattice (k := k) (r := r)
  rw [integralPart, integralPart, integralPart, latticeImage_finrank (HN.correction_finite L₀ U V),
    HN.correction_eq, HN.colength_eq]

end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Telescoping correction.
The correction is the colength of the sum in its saturation. -/
theorem cycle_telescope (U V : ι → Sub k r) (hu : D.stable U) (hv : D.stable V) :
    let c := fun i => Module.finrank k (latticeImage (integralPart (U i ⊔ V i))
      (integralPart (U i) ⊔ integralPart (V i)))
    (∀ i, D.restrictedOrder U i + D.restrictedOrder V i -
      D.restrictedOrder (U ⊔ V) i - D.restrictedOrder (U ⊓ V) i =
      (D.q : ℤ)*c (D.prev i) - c i) ∧
    (∑ i, ((D.q : ℤ)*c (D.prev i) - c i)) = (D.q-1 : ℤ) * ∑ i, (c i : ℤ) ∧
    0 ≤ (D.q-1 : ℤ) * ∑ i, (c i : ℤ) ∧
    D.degree U + D.degree V ≤ D.degree (U ⊔ V) + D.degree (U ⊓ V) := by
  intro c
  have he (i : ι) : D.restrictedOrder U i + D.restrictedOrder V i -
      D.restrictedOrder (U ⊔ V) i - D.restrictedOrder (U ⊓ V) i =
      (D.q : ℤ)*c (D.prev i) - c i := by
    dsimp only [c]
    rw [correction_dim, correction_dim]
    exact cycle_edge_cancellation D i hu hv
  have hs : (∑ i, ((D.q : ℤ)*c (D.prev i) - c i)) = (D.q-1 : ℤ) * ∑ i, (c i : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      Equiv.sum_comp D.prev (fun i => (c i : ℤ)), sub_mul, one_mul]
  have hq : (1 : ℤ) < D.q := by exact_mod_cast D.hq
  have hn : 0 ≤ (D.q-1 : ℤ) * ∑ i, (c i : ℤ) :=
    mul_nonneg (by omega) (Finset.sum_nonneg (fun i _ => Int.natCast_nonneg _))
  refine ⟨he, hs, hn, ?_⟩
  rw [← hs] at hn
  simp only [← he, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hn
  have hl : (∑ i, D.restrictedOrder (U ⊔ V) i) + (∑ i, D.restrictedOrder (U ⊓ V) i) ≤
      (∑ i, D.restrictedOrder U i) + (∑ i, D.restrictedOrder V i) := by omega
  have hq' : (1 : ℚ) < D.q := by exact_mod_cast D.hq
  simp only [SlopeCycle.degree, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
    ← add_mul, ← neg_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sub_nonneg.mpr hq'.le))
  apply neg_le_neg
  exact_mod_cast hl

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Slope of a strict
stable interval, using differences of degrees and ranks. -/
@[expose] def SlopeCycle.slope (U V : ι → Sub k r) : ℚ :=
  (D.degree V - D.degree U) /
    ((Module.finrank (LaurentSeries k) (V D.start) : ℚ) - Module.finrank (LaurentSeries k) (U D.start))

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Stable flag with
semistable successive quotients of strictly decreasing slopes. -/
@[expose] def SlopeCycle.isFiltration (p : LTSeries (ι → Sub k r)) : Prop :=
  p.head = ⊥ ∧ p.last = ⊤ ∧ (∀ i, D.stable (p i)) ∧
    (∀ i : Fin p.length, ∀ W, D.stable W → p i.castSucc < W → W ≤ p i.succ →
      D.slope (p i.castSucc) W ≤ D.slope (p i.castSucc) (p i.succ)) ∧
    StrictAnti (fun i : Fin p.length => D.slope (p i.castSucc) (p i.succ))

section
open Module Submodule
variable {k : Type*} [Field k] {r a : ℕ} {ι : Type}
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "Vec" => Fin r → K
local notation "L₀" => seriesLattice (1 : Mat K r)

variable (D : SlopeCycle k ι r)

private theorem cycle_bot : D.stable ⊥ := by
  intro i
  change ⊥ = edgeSpace D i ⊥
  exact (Submodule.finrank_eq_zero.mp ((edge_rank D i ⊥).trans
    (Submodule.finrank_eq_zero.mpr rfl))).symm

private theorem cycle_top : D.stable ⊤ := fun i => (edge_top D i).symm

private def cycleLattice : Sublattice (ι → Sub k r) where
  carrier := {W | D.stable W}
  supClosed' := fun _ hu _ hv => stable_sup D hu hv
  infClosed' := fun _ hu _ hv => stable_inf D hu hv

private theorem cycle_strict_rank : StrictMono
    (fun W : cycleLattice D => finrank K (W.val D.start)) := by
  intro U V huv
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (huv.le D.start) fun he => huv.ne (Subtype.ext (funext fun j => ?_))
  exact Submodule.eq_of_le_of_finrank_eq (huv.le j) (by
    rw [cycle_rank D j U.property, cycle_rank D j V.property, he])

variable [Fintype ι]

private def cycleRD : TauCeti.RankDegree (cycleLattice D) ℚ where
  rank W := finrank K (W.val D.start)
  degree W := D.degree W.val
  rank_strictMono := cycle_strict_rank D
  rank_sup_add_rank_inf U V := Submodule.finrank_sup_add_finrank_inf_eq (U.val D.start) (V.val D.start)
  isSubmodular_neg_degree := (TauCeti.isSubmodular_def _).2 fun U V => by
    rw [← neg_add, ← neg_add, neg_le_neg_iff]
    exact (cycle_telescope D U.val V.val U.property V.property).2.2.2

-- Each edge contributes a colength between zero and twice the bound times the rank.
private theorem cycle_pairs_finite :
    (Set.range fun W : cycleLattice D => ((cycleRD D).rank W, (cycleRD D).degree W)).Finite := by
  let b := D.N*(D.q-1)
  let F : Fin (r+1) × (ι → Fin (2*b*r+1)) → ℕ × ℚ := fun p =>
    (p.1.val, (∑ i, -(((p.2 i).val : ℤ) - (p.1.val : ℤ)*b : ℤ) / (D.q-1 : ℚ)) / Fintype.card ι)
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨W, rfl⟩
  let a := finrank K (W.val D.start)
  have hr : a ≤ r := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using (W.val D.start).finrank_le
  let c (i : ι) := (HN.colength (integralPart (W.val i)) (D.Z (integralPart ∘ W.val) i)).toNat
  have hc (i : ι) : c i ≤ 2*b*r := by
    obtain ⟨h₁, h₂⟩ := stable_bounds D i W.property
    have h := colength_chain h₁ h₂
    rw [integral_shift_length, cycle_rank D i W.property] at h
    exact (ENat.toNat_le_of_le_natCast (le_add_self.trans h.ge)).trans
        (Nat.mul_le_mul_left (2*b) hr)
  refine ⟨(⟨a, Nat.lt_succ_of_le hr⟩, fun i => ⟨c i, Nat.lt_succ_of_le (hc i)⟩), ?_⟩
  refine Prod.ext rfl ?_
  change _ = D.degree W.val
  simp only [F, SlopeCycle.degree, restricted_length D _ W.property, cycle_rank D _ W.property, c, a, b]

private theorem cycle_max : (cycleRD D).DegreeMaxAttained := by
  rw [TauCeti.RankDegree.degreeMaxAttained_iff]
  intro A B E ha hb
  let R := cycleRD D
  let S := {W : cycleLattice D | A < W ∧ W ≤ B ∧ R.rank W = R.rank E}
  have hf : (R.degree '' S).Finite := ((cycle_pairs_finite D).image Prod.snd).subset (by
    rintro _ ⟨W, _, rfl⟩
    exact ⟨_, ⟨W, rfl⟩, rfl⟩)
  obtain ⟨_, ⟨C, hC, rfl⟩, hm⟩ := Set.exists_max_image (R.degree '' S) id hf
    ⟨_, E, ⟨ha, hb, rfl⟩, rfl⟩
  exact ⟨C, hC.1, hC.2.1, hC.2.2, fun W hW hW' h => hm _ ⟨W, ⟨hW, hW', h⟩, rfl⟩⟩

private def stableSeries (p : LTSeries (ι → Sub k r)) (hp : D.isFiltration p) :
    LTSeries (cycleLattice D) :=
  LTSeries.mk p.length (fun i => ⟨p i, hp.2.2.1 i⟩) (fun _ _ h => p.strictMono h)

private def forgetSeries (p : LTSeries (cycleLattice D)) : LTSeries (ι → Sub k r) :=
  p.map Subtype.val (fun _ _ h => h)

private theorem cycle_slope_eq (U V : cycleLattice D) :
    (cycleRD D).slope U V = D.slope U.val V.val := by
  rw [TauCeti.RankDegree.slope_def]
  rfl

private theorem stableSeries_hn (p : LTSeries (ι → Sub k r)) (hp : D.isFiltration p) :
    (cycleRD D).IsHNSeries (stableSeries D p hp) := by
  constructor
  · intro i
    rw [TauCeti.RankDegree.semistable_iff]
    intro W
    rw [cycle_slope_eq, cycle_slope_eq]
    exact hp.2.2.2.1 i W.val W.property
  · simp only [cycle_slope_eq]
    exact hp.2.2.2.2

private theorem forgetSeries_hn (p : LTSeries (cycleLattice D))
    (hb : p.head.val = ⊥) (ht : p.last.val = ⊤) (hp : (cycleRD D).IsHNSeries p) :
    D.isFiltration (forgetSeries D p) := by
  have hs := hp.strictAnti_slope
  simp only [cycle_slope_eq] at hs
  refine ⟨hb, ht, fun i => (p i).property, ?_, hs⟩
  intro i W hw
  have h := ((cycleRD D).semistable_iff).mp (hp.semistable i) ⟨W, hw⟩
  rw [cycle_slope_eq, cycle_slope_eq] at h
  exact h

end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Existence and uniqueness
of the cycle slope filtration. -/
theorem cycle_filtration [IsAlgClosed k] : ∃! p, D.isFiltration p := by
  let A : cycleLattice D := ⟨⊥, cycle_bot D⟩
  let B : cycleLattice D := ⟨⊤, cycle_top D⟩
  obtain ⟨p, ⟨hb, ht, hp⟩, huniq⟩ := (cycle_max D).existsUnique_isHNSeries
    (show A ≤ B from (bot_le : (⊥ : ι → Sub k r) ≤ ⊤))
  refine ⟨forgetSeries D p, forgetSeries_hn D p (congrArg Subtype.val hb)
    (congrArg Subtype.val ht) hp, ?_⟩
  intro q hq
  have he := huniq (stableSeries D q hq)
    ⟨Subtype.ext hq.1, Subtype.ext hq.2.1, stableSeries_hn D q hq⟩
  exact congrArg (forgetSeries D) he

section
variable {L : Type*} [Lattice L]

private theorem cycle_affine_step (R : TauCeti.RankDegree L ℚ) {A B T : L} (hm : R.IsMaxDestabilizing A T B)
    (hl : ∀ W, W ≤ A → R.degree W ≤ R.degree A + R.slope A B * ((R.rank W : ℚ) - R.rank A))
    (V : L) (hv : V ≤ T) :
    R.degree V ≤ R.degree A + R.slope A B * ((R.rank V : ℚ) - R.rank A) := by
  by_cases h : V ≤ A
  · exact hl V h
  have hlt := right_lt_sup.mpr h
  have hs := (R.slope_le_iff hlt).mp
    (hm.slope_le _ hlt (sup_le hv (hm.left_lt.le.trans hm.le_right)))
  have hr := R.cast_rank_sup_add_cast_rank_inf V A
  have he : R.slope A B * ((R.rank (V ⊔ A) : ℚ) - R.rank A) +
      R.slope A B * ((R.rank (V ⊓ A) : ℚ) - R.rank A) =
      R.slope A B * ((R.rank V : ℚ) - R.rank A) := by
    rw [← mul_add]
    congr 1
    linarith
  linarith [R.degree_add_degree_le V A, hl (V ⊓ A) inf_le_right]

private theorem cycle_affine (R : TauCeti.RankDegree L ℚ) {p : LTSeries L} (hp : R.IsHNSeries p)
    (hb : ∀ W, p.head ≤ W) (ht : ∀ W, W ≤ p.last) (i : Fin p.length) (V : L) :
    R.degree V ≤ R.degree (p i.castSucc) +
      R.slope (p i.castSucc) (p i.succ) * ((R.rank V : ℚ) - R.rank (p i.castSucc)) := by
  obtain ⟨n, hn⟩ := i
  induction n generalizing V with
  | zero =>
    refine cycle_affine_step R (hp.isMaxDestabilizing ⟨0, hn⟩) ?_ V (ht V)
    intro W hW
    have he : W = p (Fin.castSucc ⟨0, hn⟩) := le_antisymm hW (hb W)
    rw [he, sub_self, mul_zero, add_zero]
  | succ n ih =>
    let i : Fin p.length := ⟨n, by omega⟩
    let j : Fin p.length := ⟨n+1, hn⟩
    refine cycle_affine_step R (hp.isMaxDestabilizing j) ?_ V (ht V)
    intro W hW
    have hs : R.slope (p j.castSucc) (p j.succ) ≤ R.slope (p i.castSucc) (p i.succ) :=
      (hp.strictAnti_slope (show i < j from Nat.lt_succ_self _)).le
    have hr := R.cast_rank_sub_cast_rank_nonneg hW
    have hm := R.degree_sub_degree_eq_slope_mul (hp.isMaxDestabilizing i).left_lt.le
    have hi : R.degree W ≤ R.degree (p i.castSucc) +
        R.slope (p i.castSucc) (p i.succ) * ((R.rank W : ℚ) - R.rank (p i.castSucc)) :=
      ih W i.isLt
    have he : p i.succ = p j.castSucc := rfl
    rw [he] at hm hi hs
    linarith [mul_le_mul_of_nonneg_right hs hr]
end

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The polygon is determined
by the upper concave envelope of finitely many rank and degree pairs. -/
theorem cycle_polygon (p : LTSeries (ι → Sub k r)) (hp : D.isFiltration p) :
    let rd := fun W : ι → Sub k r =>
      (Module.finrank (LaurentSeries k) (W D.start), D.degree W)
    (rd '' {W | D.stable W}).Finite ∧
      ∀ W, D.stable W → ∀ i : Fin p.length, (rd (p i.castSucc)).1 ≤ (rd W).1 →
        (rd W).1 ≤ (rd (p i.succ)).1 →
        D.degree W ≤ D.degree (p i.castSucc) + D.slope (p i.castSucc) (p i.succ) *
          ((rd W).1 - ((rd (p i.castSucc)).1 : ℚ)) := by
  intro rd
  constructor
  · apply (cycle_pairs_finite D).subset
    rintro _ ⟨W, hw, rfl⟩
    exact ⟨⟨W, hw⟩, rfl⟩
  · intro W hw i _ _
    have hb (X : cycleLattice D) : (stableSeries D p hp).head ≤ X := by
      change p.head ≤ X.val
      rw [hp.1]
      exact bot_le
    have ht (X : cycleLattice D) : X ≤ (stableSeries D p hp).last := by
      change X.val ≤ p.last
      rw [hp.2.1]
      exact le_top
    have h := cycle_affine (cycleRD D) (stableSeries_hn D p hp) hb ht i ⟨W, hw⟩
    rw [cycle_slope_eq] at h
    exact h
end Cycle

section Loci
variable {k E : Type u} [Field k] [Field E] {ι : Type} [Fintype ι] {r : ℕ}

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. The finite type atlas on
one split cycle. The equations prescribe coefficient extension on every factor. -/
structure ClosedAtlas (E : Type u) [Field E] (ι : Type) (q N n r : ℕ) extends
    FiniteModel E (fun R _ _ => ι → BoundedFrame ((Polynomial.X : R[X])^(q-1)) N n r) where
  natural {R S : Type u} [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
      (f : R →ₐ[E] S) x y :
    let p := Polynomial.map f.toRingHom
    (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
      ∀ i, (y i).U = Submodule.span _ ((fun z => p ∘ z) '' ((x i).U : Set (Fin r → R[X]))) ∧
        ∀ M ∈ (x i).β, M.map p ∈ (y i).β

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. A lift of an atlas point.
The integral matrix presenting each frame is h^b C⁻¹. -/
@[expose] def cycleLift {q N n : ℕ} (σ : Equiv.Perm ι)
    (x : ι → BoundedFrame ((Polynomial.X : k[X])^(q-1)) N n r) (D : SlopeCycle k ι r) : Prop :=
  D.prev = σ ∧ D.q = q ∧ D.N = N ∧ ∀ i,
    ∃ A : Mat (PowerSeries k) r, presentsFrame A (x i) ∧
      D.C i * A.map (algebraMap _ (LaurentSeries k)) =
        (HahnSeries.single ((N*(q-1) : ℕ) : ℤ) 1 : LaurentSeries k) • (1 : Mat (LaurentSeries k) r)

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Constructible images of
the rank and degree incidence conditions on the finite type atlas. -/
theorem cycle_chevalley [IsAlgClosed E] (σ : Equiv.Perm ι) (s : ι)
    (hσ : ∀ i, ∃ m : ℕ, (σ ^ m) s = i) (q N n r : ℕ) (hq : 1 < q) (hn : 2*N < n)
    (Y : ClosedAtlas E ι q N n r) (a : ℕ) (d : ℚ) :
    ∃ S : Set Y.X, Topology.IsConstructible S ∧
      ∀ (k : Type u) [Field k] [Algebra E k] [IsAlgClosed k] x
        (p : Spec (CommRingCat.of k)) (D : SlopeCycle k ι r), cycleLift σ x D →
        ((Y.pt k x).val p ∈ S ↔ ∃ W, D.stable W ∧
          Module.finrank (LaurentSeries k) (W D.start) = a ∧ D.degree W = d) := by sorry

/-- Paper: Complete Proposition IV.2.4.5.1, p. 422. Constructible polygon
types with a finite locally closed refinement. Type is constant on every piece
and independent of the lift. Each locally closed piece has finite type over E. -/
theorem cycle_stratification (E : Type u) [Field E] [IsAlgClosed E] (σ : Equiv.Perm ι) (s : ι)
    (hσ : ∀ i, ∃ m : ℕ, (σ ^ m) s = i) (q N n r : ℕ) (hq : 1 < q) (hn : 2*N < n) :
    ∃ (Y : ClosedAtlas E ι q N n r) (t : Y.X → Set (ℕ × ℚ)) (m : ℕ) (c : Y.X → Fin m),
      (∀ T, Topology.IsConstructible {y | t y = T}) ∧
      (∀ j, IsLocallyClosed {y | c y = j}) ∧
      (∀ y z, c y = c z → t y = t z) ∧
      ∀ (k : Type u) [Field k] [Algebra E k] [IsAlgClosed k] x
        (p : Spec (CommRingCat.of k)),
        (∃ D : SlopeCycle k ι r, cycleLift σ x D) ∧
        (∀ y (D D' : SlopeCycle k ι r) (g : ι → GL (Fin r) (PowerSeries k)),
          cycleLift σ x D → cycleLift σ y D' →
          (∀ i, let j := algebraMap (PowerSeries k) (LaurentSeries k)
                (g i).val.map j * D.C i =
                  D'.C i * ((g (σ i)).val.map j).map (closedFrob k q hq)) →
          c ((Y.pt k x).val p) = c ((Y.pt k y).val p)) ∧
        ∀ (D : SlopeCycle k ι r) (f : LTSeries (ι → Sub k r)),
          cycleLift σ x D → D.isFiltration f → t ((Y.pt k x).val p) =
            Set.range (fun i => (Module.finrank (LaurentSeries k) (f i D.start),
              D.degree (f i))) := by sorry
end Loci

section
variable {k : Type*} [Field k]

private theorem cycle_Z_top {ι : Type} {r : ℕ} (D : SlopeCycle k ι r) (i : ι) :
    D.Z (integralPart ∘ (⊤ : ι → Sub k r)) i =
      shiftLattice (D.N*(D.q-1) : ℕ) (seriesLattice (D.C i)) := by
  have htop : integralPart (⊤ : Sub k r) = seriesLattice 1 := by
    rw [integralPart, HN.saturated_eq, Submodule.restrictScalars_top, inf_top_eq]
  simp only [SlopeCycle.Z, Function.comp_apply, Pi.top_apply, htop]
  let f := (D.C i).mulVecLin.restrictScalars (PowerSeries k)
  have he : shiftLattice (D.N*(D.q-1) : ℕ) (Submodule.span (PowerSeries k)
      (f '' ((fun v : Fin r → LaurentSeries k => closedFrob k D.q D.hq ∘ v) ''
        (seriesLattice (1 : Mat (LaurentSeries k) r) : Set _)))) =
      shiftLattice (D.N*(D.q-1) : ℕ) (seriesLattice (D.C i)) := by
    rw [← Submodule.map_span, closedFrob_span_standard, ← seriesLattice_eq_map]
  simpa only [Set.image_image, f, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply] using he

private theorem cycle_order_bot {ι : Type} (D : SlopeCycle k ι 2) (i : ι) :
    D.restrictedOrder (⊥ : ι → Sub k 2) i = 0 := by
  have hbot : integralPart (⊥ : Sub k 2) = ⊥ := by
    rw [integralPart, HN.saturated_eq, Submodule.restrictScalars_bot, inf_bot_eq]
  have hz : D.Z (integralPart ∘ (⊥ : ι → Sub k 2)) i = ⊥ := by
    have hf : (D.C i).mulVec (closedFrob k D.q D.hq ∘ (0 : Fin 2 → LaurentSeries k)) = 0 := by
      have hz : closedFrob k D.q D.hq ∘ (0 : Fin 2 → LaurentSeries k) = 0 :=
        funext fun _ => map_zero _
      rw [hz, Matrix.mulVec_zero]
    simp only [SlopeCycle.Z, Function.comp_apply, Pi.bot_apply, hbot, Submodule.bot_coe,
      Set.image_singleton, hf, Submodule.span_zero_singleton, shiftLattice, smul_zero]
  let J : Lat k 2 := shiftLattice (2*(D.N*(D.q-1)) : ℕ) (seriesLattice 1)
  have hb : HN.colength (⊥ : Lat k 2) J = 0 := by
    rw [HN.colength_eq, ← TauCeti.length_map_mkQ, Submodule.map_bot, Module.length_bot]
  have hh := latticeImage_finrank (hb.trans_ne (ENat.natCast_ne_top 0))
  rw [hb, ENat.toNat_zero] at hh
  rw [SlopeCycle.restrictedOrder, hz]
  change (Module.finrank (LaurentSeries k) (⊥ : Sub k 2) : ℤ)*_ -
    (Module.finrank k (latticeImage (⊥ : Lat k 2) J) : ℤ) = 0
  rw [hh, finrank_bot]
  simp only [Nat.cast_zero, zero_mul, sub_zero]

private theorem restricted_order_top_of_integral {ι : Type} {r : ℕ}
    (D : SlopeCycle k ι r) (i : ι) (A : Mat (PowerSeries k) r)
    (hA : D.C i = A.map (algebraMap _ (LaurentSeries k))) :
    D.restrictedOrder (⊤ : ι → Sub k r) i = (D.C i).det.order := by
  let b := D.N * (D.q - 1)
  let L : Lat k r := seriesLattice 1
  let J := shiftLattice (2*b : ℕ) L
  let Z := shiftLattice b (seriesLattice (D.C i))
  let A' := PowerSeries.X (R := k) ^ b • A
  have hZ : Z = seriesLattice (A'.map (algebraMap _ (LaurentSeries k))) := by
    dsimp only [Z, A']
    rw [hA, shiftLattice_integral]
  have hZL : Z ≤ L := by rw [hZ]; exact seriesLattice_integral_le A'
  have hJZ : J ≤ Z := by
    have h := shiftLattice_mono (b : ℤ) (D.bound i).1
    rwa [shiftLattice_shift, ← Nat.cast_add, ← two_mul] at h
  have hLJ : HN.colength L J = (2*b*r : ℕ) := standard_colength_shift (2*b)
  have hchain := colength_chain hJZ hZL
  have hfin : HN.colength Z J ≠ ⊤ :=
    ne_top_of_le_ne_top (hLJ.trans_ne (ENat.natCast_ne_top _)) (hchain ▸ le_self_add)
  have hDdet : (D.C i).det ≠ 0 := D.regular i
  have hA' : (A'.map (algebraMap _ (LaurentSeries k))).det =
      h[k,b] ^ r * (D.C i).det := by
    dsimp only [A']
    have he : (PowerSeries.X (R := k)^b • A).map (algebraMap _ (LaurentSeries k)) =
        h[k,b] • D.C i := by
      ext j l
      rw [hA]
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]
    rw [he, Matrix.det_smul, Fintype.card_fin]
  let j := algebraMap (PowerSeries k) (LaurentSeries k)
  have hmap : j A'.det = h[k,b] ^ r * (D.C i).det :=
    (RingHom.map_det j A').trans hA'
  have hAn : A'.det ≠ 0 := by
    intro he
    rw [he, map_zero] at hmap
    exact (mul_ne_zero (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)) hDdet) hmap.symm
  have ho : ((A'.det : PowerSeries k) : LaurentSeries k).order = (b : ℤ)*r + (D.C i).det.order := by
    change (j A'.det).order = _
    rw [hmap,
      HahnSeries.order_mul (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)) hDdet,
      HahnSeries.single_pow, one_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul,
      mul_comm (r : ℤ)]
  have hnonneg := ofPowerSeries_order_nonneg A'.det
  have he : (HN.colength L Z).toNat = ((b : ℤ)*r + (D.C i).det.order).toNat := by
    rw [hZ, matrix_colength, addVal_eq_laurent_order hAn, ho, ENat.toNat_natCast]
  have hfin' : HN.colength L Z ≠ ⊤ :=
    ne_top_of_le_ne_top (hLJ.trans_ne (ENat.natCast_ne_top _)) (hchain ▸ le_add_self)
  rw [hLJ] at hchain
  have hnat := congrArg ENat.toNat hchain
  rw [ENat.toNat_natCast, ENat.toNat_add hfin hfin', he] at hnat
  have hint := congrArg (fun n : ℕ => (n : ℤ)) hnat
  push_cast at hint
  rw [Int.toNat_of_nonneg (ho ▸ hnonneg)] at hint
  have hr : Module.finrank (LaurentSeries k) (⊤ : Sub k r) = r := by
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hz : D.Z (integralPart ∘ (⊤ : ι → Sub k r)) i = Z := cycle_Z_top D i
  rw [SlopeCycle.restrictedOrder, hz]
  simp only [Pi.top_apply, hr]
  change (r : ℤ)*b - Module.finrank k (latticeImage Z J) = (D.C i).det.order
  rw [latticeImage_finrank hfin, mul_comm (r : ℤ) (b : ℤ)]
  rw [mul_assoc] at hint
  omega


end

section Jump

/-- Paper: Complete Example IV.2.4.5.2, p. 422. The polynomial matrix,
evaluated in any coefficient ring. -/
@[expose] def jumpMatrix {R : Type u} [CommRing R] (x y h : R) : Mat R 2 :=
  !![y*h^2, h+x*y; h^3, x*h]

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Cancellation in characteristic two. -/
theorem jump_det {R : Type u} [CommRing R] [CharP R 2] (x y h : R) :
    (jumpMatrix x y h).det = h^4 := by
  rw [Matrix.det_fin_two]
  change y*h^2*(x*h) - (h+x*y)*h^3 = h^4
  rw [CharTwo.sub_eq_add]
  calc
    _ = (x*y*h^3 + x*y*h^3) + h^4 := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

variable {k : Type u} [Field k] [CharP k 2]

/-- Paper: Complete Example IV.2.4.5.2, p. 422. The one-factor cycle
over a geometric point at 2, with the stated bound. -/
@[expose] def isJump (x y : k) (D : SlopeCycle k Unit 2) : Prop :=
  CharP k 2 ∧ D.q = 2 ∧ D.N = 4 ∧
    D.C () = jumpMatrix (HahnSeries.C x) (HahnSeries.C y) (HahnSeries.single 1 1)

section
private theorem jumpMatrix_map (x y : k) :
    (jumpMatrix (PowerSeries.C x) (PowerSeries.C y) PowerSeries.X).map
      (algebraMap (PowerSeries k) (LaurentSeries k)) =
      jumpMatrix (HahnSeries.C x) (HahnSeries.C y) h[k,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jumpMatrix, Matrix.map_apply, LaurentSeries.coe_algebraMap,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]

private theorem jump_determinant (x y : k) :
    (jumpMatrix (HahnSeries.C x) (HahnSeries.C y) h[k,1]).det = h[k,4] := by
  let : CharP (LaurentSeries k) 2 :=
    charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ)) 2
  rw [jump_det, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rfl

private theorem jump_full_slope {x y : k} (D : SlopeCycle k Unit 2) (hD : isJump x y D) :
    D.slope ⊥ ⊤ = -2 := by
  obtain ⟨_, hq, _, hC⟩ := hD
  have ho := restricted_order_top_of_integral D ()
    (jumpMatrix (PowerSeries.C x) (PowerSeries.C y) PowerSeries.X) (hC.trans (jumpMatrix_map x y).symm)
  rw [hC, jump_determinant, HahnSeries.order_single one_ne_zero] at ho
  simp only [SlopeCycle.slope, SlopeCycle.degree, Fintype.sum_unique, Fintype.card_unit,
    Nat.cast_one, div_one, cycle_order_bot, hq, ho, Pi.top_apply, Pi.bot_apply, finrank_bot,
    finrank_top, Module.finrank_pi, Fintype.card_fin]
  norm_num

end

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Every specialization is
bounded and has slope −2. -/
theorem jump_bounded (x y : k) :
    ∃ D : SlopeCycle k Unit 2, isJump x y D ∧ D.slope ⊥ ⊤ = -2 ∧
      (D.C ()).det = (HahnSeries.single 4 1 : LaurentSeries k) := by
  let A := jumpMatrix (PowerSeries.C x) (PowerSeries.C y) PowerSeries.X
  let C := A.map (algebraMap (PowerSeries k) (LaurentSeries k))
  have hd : C.det = h[k,4] := (congrArg Matrix.det (jumpMatrix_map x y)).trans (jump_determinant x y)
  let D : SlopeCycle k Unit 2 :=
    { start := ()
      prev := 1
      cyclic := fun ⟨⟩ => ⟨0, rfl⟩
      q := 2
      hq := by decide
      N := 4
      C := fun _ => C
      regular := fun _ => hd ▸ HahnSeries.single_ne_zero one_ne_zero
      bound := fun _ => latticeBound_of_integral 4 (A := A) (B := A.adjugate)
        (by rw [Matrix.mul_adjugate, show A.det = PowerSeries.X^4 from jump_det _ _ _]) }
  have hj : isJump x y D := ⟨inferInstance, rfl, rfl, jumpMatrix_map x y⟩
  exact ⟨D, hj, jump_full_slope D hj, hd⟩

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Semistability means that
every nonzero stable subspace has slope at most the whole object's slope. -/
@[expose] def cycleSemistable {ι : Type} [Fintype ι] {r : ℕ} (D : SlopeCycle k ι r) : Prop :=
  ∀ W, D.stable W → W ≠ ⊥ → D.slope ⊥ W ≤ D.slope ⊥ ⊤

/-- Paper: Complete Example IV.2.4.5.2, p. 423. On the dense open the
reduction is a nonzero square-zero matrix with kernel the first axis. -/
theorem jump_reduction (x y : k) (hxy : x*y ≠ 0) :
    let M := jumpMatrix x y 0
    M ≠ 0 ∧ M*M = 0 ∧ ∀ v, M.mulVec v = 0 ↔ v 1 = 0 := by
  intro M
  have entries : M = !![0, x*y; 0, 0] := by simp [M, jumpMatrix]
  rw [entries]
  refine ⟨?_, ?_, ?_⟩
  · exact fun h => hxy (congrArg (fun A : Mat k 2 => A 0 1) h)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    simp [funext_iff, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two, hxy]

section
variable {k : Type*} [Field k]
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "V" => Fin 2 → K

private theorem exists_powerSeries_of_order_nonneg {z : K} (h : 0 ≤ z.order) :
    ∃ a : O, (a : K) = z :=
  ⟨PowerSeries.X ^ z.order.toNat * z.powerSeriesPart,
    LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)⟩

private theorem integralPart_line (v : Fin 2 → O) (hv : v 0 = 1) :
    let w : V := integralVectors 2 v
    integralPart (Submodule.span K {w}) = Submodule.span O {w} := by
  intro w
  have hw₀ : w 0 = 1 := by rw [show w 0 = (v 0 : K) from integralVectors_apply v 0, hv, PowerSeries.coe_one]
  have hw : w ∈ seriesLattice 1 := by
    rw [standardLattice_eq_range]
    exact ⟨v, rfl⟩
  rw [integralPart, HN.saturated_eq]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨hw, Submodule.mem_span_singleton_self w⟩))
  intro y hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy.2
  have hmem := hy.1
  rw [standardLattice_eq_range] at hmem
  obtain ⟨b, hb⟩ := hmem
  have e : (b 0 : K) = a := by
    have e₀ := congrFun (hb.trans ha.symm) 0
    rw [integralVectors_apply, Pi.smul_apply, smul_eq_mul, hw₀, mul_one] at e₀
    exact e₀
  exact Submodule.mem_span_singleton.mpr ⟨b 0, by rw [← algebraMap_smul K]; exact e ▸ ha⟩

private theorem cycle_line_Z (D : SlopeCycle k Unit 2) (v : Fin 2 → O)
    (hv : v 0 = 1) (μ : K)
    (hm : (D.C ()).mulVec (closedFrob k D.q D.hq ∘ integralVectors 2 v) =
      μ • integralVectors 2 v) :
    let w := integralVectors 2 v
    let W := fun _ : Unit => Submodule.span K {w}
    D.Z (integralPart ∘ W) () =
      Submodule.span O {((h[k,(D.N*(D.q-1) : ℕ)] * μ) • w)} := by
  intro w W
  have he : integralPart (W (D.prev ())) = Submodule.span O {w} := integralPart_line v hv
  let Φ := fun z : V => (D.C ()).mulVec (closedFrob k D.q D.hq ∘ z)
  have hΦ (a : O) : Φ (a • w) = closedFrob k D.q D.hq (a : K) • Φ w := by
    have he' : closedFrob k D.q D.hq ∘ (a • w) =
        closedFrob k D.q D.hq (a : K) • (closedFrob k D.q D.hq ∘ w) := by
      funext i
      exact map_mul _ _ _
    exact (congrArg (D.C ()).mulVec he').trans (Matrix.mulVec_smul _ _ _)
  have hspan : Submodule.span O (Φ '' (Submodule.span O {w} : Set V)) =
      Submodule.span O {μ • w} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨c, hc⟩ := closedFrob_integral D.q D.hq a
      rw [hΦ, ← hc, ← algebraMap_smul K]
      have hh : Φ w = μ • w := hm
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rintro _ rfl
      exact Submodule.subset_span ⟨w, Submodule.mem_span_singleton_self _, hm⟩
  have hh : D.Z (integralPart ∘ W) () =
      shiftLattice (D.N*(D.q-1) : ℕ) (Submodule.span O (Φ '' (integralPart (W (D.prev ())) : Set V))) :=
    rfl
  rw [hh, he, hspan, shiftLattice_eq_map, Submodule.map_span, Set.image_singleton]
  congr 1
  congr 1
  exact (smul_smul h[k,(D.N*(D.q-1) : ℕ)] μ w)

private theorem line_mem_shift (v : Fin 2 → O) (hv : v 0 = 1) (a : ℕ) {t : K} (ht : t ≠ 0) :
    t • integralVectors 2 v ∈ shiftLattice a (seriesLattice 1) ↔ (a : ℤ) ≤ t.order := by
  have hv₀ : integralVectors 2 v 0 = 1 := by
    rw [integralVectors_apply, hv, PowerSeries.coe_one]
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := (shiftLattice_mem _ _ _).mp h
    rw [standardLattice_eq_range] at hy
    obtain ⟨u, rfl⟩ := hy
    have hh := congrFun he 0
    simp only [Pi.smul_apply, smul_eq_mul, hv₀, mul_one, integralVectors_apply] at hh
    have hu : (u 0 : K) ≠ 0 := fun e => ht (by rw [← hh, e, mul_zero])
    rw [← hh, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hu,
      HahnSeries.order_single one_ne_zero]
    exact le_add_of_nonneg_right (ofPowerSeries_order_nonneg (u 0))
  · intro h
    have ha : 0 ≤ (h[k,-(a : ℤ)] * t).order := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) ht,
        HahnSeries.order_single one_ne_zero]
      omega
    obtain ⟨z, hz⟩ := exists_powerSeries_of_order_nonneg ha
    refine (shiftLattice_mem _ _ _).mpr ⟨integralVectors 2 (z • v), ?_, ?_⟩
    · rw [standardLattice_eq_range]
      exact ⟨_, rfl⟩
    · rw [map_smul]
      have he : z • integralVectors 2 v = ((z : K)) • integralVectors 2 v :=
        (algebraMap_smul K z _).symm
      rw [he, hz, smul_smul, ← mul_assoc,
        HahnSeries.single_mul_single, add_neg_cancel, one_mul, ← HahnSeries.C_apply,
        HahnSeries.C_one, one_mul]

private theorem cycle_line_order (D : SlopeCycle k Unit 2) (v : Fin 2 → O)
    (hv : v 0 = 1) (μ : K) (hμ : μ ≠ 0)
    (hm : (D.C ()).mulVec (closedFrob k D.q D.hq ∘ integralVectors 2 v) =
      μ • integralVectors 2 v) :
    let W := fun _ : Unit => Submodule.span K {integralVectors 2 v}
    D.restrictedOrder W () = min (((D.N*(D.q-1) : ℕ) : ℤ)) μ.order := by
  intro W
  let b := D.N*(D.q-1)
  let L : Lat k 2 := seriesLattice 1
  let J := shiftLattice (2*b : ℕ) L
  let w := integralVectors 2 v
  let t := h[k,b] * μ
  let f : O →ₗ[O] V := LinearMap.toSpanSingleton O V (t • w)
  have hw₀ : w 0 = 1 := by rw [show w 0 = (v 0 : K) from integralVectors_apply v 0, hv, PowerSeries.coe_one]
  have hw : w ≠ 0 := fun h => one_ne_zero (hw₀.symm.trans (congrFun h 0))
  have ht : t ≠ 0 := mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hμ
  have hZ : D.Z (integralPart ∘ W) () = f.range := by
    rw [cycle_line_Z D v hv μ hm, LinearMap.span_singleton_eq_range]
  let g := J.mkQ.comp f
  let d := ((b : ℤ) - μ.order).toNat
  have hg : g.ker = Ideal.span {(PowerSeries.X : O)^d} := by
    ext a
    have ha : f a = ((a : K) * t) • w := by
      rw [LinearMap.toSpanSingleton_apply, ← algebraMap_smul K, smul_smul, LaurentSeries.coe_algebraMap]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ha, Ideal.mem_span_singleton]
    by_cases hzero : a = 0
    · subst a
      rw [PowerSeries.coe_zero, zero_mul, zero_smul]
      exact iff_of_true (Submodule.zero_mem _) (dvd_zero _)
    have hane := (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ k)
      HahnSeries.ofPowerSeries_injective).2 hzero
    rw [line_mem_shift v hv (2*b) (mul_ne_zero hane ht), HahnSeries.order_mul hane ht,
      HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hμ,
      HahnSeries.order_single one_ne_zero, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
      PowerSeries.irreducible_X.addVal_pow, addVal_eq_laurent_order hzero, ENat.natCast_le_natCast]
    have hn := ofPowerSeries_order_nonneg a
    dsimp only [d]
    omega
  have hlen : HN.colength f.range J = (d : ℕ∞) := by
    rw [HN.colength_eq, ← TauCeti.length_map_mkQ, ← LinearMap.range_comp,
      ← g.quotKerEquivRange.length_eq, hg,
      IsDiscreteValuationRing.length_quotient_span_singleton_eq_addVal,
      PowerSeries.irreducible_X.addVal_pow]
  have hd := latticeImage_finrank (hlen.trans_ne (ENat.natCast_ne_top _))
  rw [hlen, ENat.toNat_natCast] at hd
  rw [SlopeCycle.restrictedOrder, hZ, finrank_span_singleton hw]
  change (1 : ℤ)*b - (Module.finrank k (latticeImage f.range J) : ℤ) = _
  rw [hd, one_mul]
  dsimp only [d, b]
  omega

end

section
private theorem unitTuple_eq {r : ℕ} (W V : Unit → Sub k r) (h : W () = V ()) :
    W = V := funext fun ⟨⟩ => h

private theorem cycle_image_mem {D : SlopeCycle k Unit 2} {W : Unit → Sub k 2}
    (hw : D.stable W) {v : Fin 2 → LaurentSeries k} (hv : v ∈ W ()) :
    (D.C ()).mulVec (closedFrob k D.q D.hq ∘ v) ∈ W () := by
  rw [hw ()]
  exact Submodule.subset_span ⟨v, (Subsingleton.elim (D.prev ()) ()).symm ▸ hv, rfl⟩
end

section
variable {k : Type*} [Field k] [CharP k 2]
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "V" => Fin 2 → K

private theorem ratio_integral (a b : K) (hb : b ≠ 0) (h : a = 0 ∨ b.order ≤ a.order) :
    ∃ z : O, (z : K) = a / b := by
  obtain rfl | h := h
  · exact ⟨0, by rw [zero_div, PowerSeries.coe_zero]⟩
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, zero_div, PowerSeries.coe_zero]⟩
  have hm := congrArg HahnSeries.order (div_mul_cancel₀ a hb)
  rw [HahnSeries.order_mul (div_ne_zero ha hb) hb] at hm
  exact exists_powerSeries_of_order_nonneg (by omega)

private theorem line_has_integral_generator {W : Sub k 2} (hr : Module.finrank K W = 1) :
    (∃ z : O, ![1, (z : K)] ∈ W) ∨ (∃ z : O, ![(z : K), 1] ∈ W) := by
  have hW : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hr
    omega
  obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  by_cases h₀ : v 0 ≠ 0 ∧ (v 1 = 0 ∨ (v 0).order ≤ (v 1).order)
  · obtain ⟨z, hz⟩ := ratio_integral (v 1) (v 0) h₀.1 h₀.2
    refine Or.inl ⟨z, ?_⟩
    have he : ![1, (z : K)] = (v 0)⁻¹ • v := by
      funext i
      fin_cases i
      · simp [Pi.smul_apply, h₀.1]
      · simp [Pi.smul_apply, hz, div_eq_mul_inv, mul_comm]
    exact he ▸ W.smul_mem _ hv
  · have h₁ : v 1 ≠ 0 := by
      intro h
      have h' : v 0 = 0 := by
        by_contra hh
        exact h₀ ⟨hh, Or.inl h⟩
      exact hvn (funext fun i => by fin_cases i <;> assumption)
    have hle : v 0 = 0 ∨ (v 1).order ≤ (v 0).order := by
      by_contra! h
      exact h₀ ⟨h.1, Or.inr h.2.le⟩
    obtain ⟨z, hz⟩ := ratio_integral (v 0) (v 1) h₁ hle
    refine Or.inr ⟨z, ?_⟩
    have he : ![(z : K), 1] = (v 1)⁻¹ • v := by
      funext i
      fin_cases i
      · simp [Pi.smul_apply, hz, div_eq_mul_inv, mul_comm]
      · simp [Pi.smul_apply, h₁]
    exact he ▸ W.smul_mem _ hv

private theorem closedFrob_two_integral (q : ℕ) (hq : 1 < q) (he : q = 2) (z : O) :
    ∃ z' : O, (z' : K) = closedFrob k q hq (z : K) ∧
      PowerSeries.constantCoeff z' = PowerSeries.constantCoeff z ∧ PowerSeries.coeff 1 z' = 0 := by
  subst q
  obtain ⟨z', hz⟩ := closedFrob_integral 2 hq z
  let e : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (fun n => (2 : ℤ) * n)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by decide))
  have hφ : closedFrob k 2 hq (z : K) = HahnSeries.embDomain e (z : K) := rfl
  refine ⟨z', hz, ?_, ?_⟩
  · have hh := HahnSeries.embDomain_coeff (f := e) (x := (z : K)) (a := 0)
    change (HahnSeries.embDomain e (z : K)).coeff (↑(0 : ℕ)) = (z : K).coeff (↑(0 : ℕ)) at hh
    rw [← hφ, ← hz, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hh
    exact hh
  · have hh : (1 : ℤ) ∉ Set.range e := by
      rintro ⟨n, hn⟩
      change 2 * n = 1 at hn
      omega
    have hc := HahnSeries.embDomain_of_notMem_range (x := (z : K)) hh
    change (HahnSeries.embDomain e (z : K)).coeff (↑(1 : ℕ)) = 0 at hc
    rw [← hφ, ← hz, LaurentSeries.coeff_coe_powerSeries] at hc
    exact hc

private theorem jump_line_multiplier {D : SlopeCycle k Unit 2} {W : Unit → Sub k 2}
    (hw : D.stable W) (hr : Module.finrank K (W ()) = 1) {v : V} (hv : v ∈ W ()) (hv0 : v ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (D.C ()).mulVec (closedFrob k D.q D.hq ∘ v) = μ • v := by
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one hr hv hv0
  have him := cycle_image_mem hw hv
  rw [hs] at him
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp him
  refine ⟨μ, ?_, hμ.symm⟩
  intro h
  rw [h, zero_smul] at hμ
  have hzero : closedFrob k D.q D.hq ∘ v = 0 := by
    apply (D.C ()).mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (D.C ())).mpr (D.regular ()).isUnit)
    rw [← hμ, Matrix.mulVec_zero]
  apply hv0
  funext i
  apply (closedFrob k D.q D.hq).injective
  simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hzero i

private theorem jump_integral_comparison {D : SlopeCycle k Unit 2} {x y : k} (hD : isJump x y D)
    (v v' : Fin 2 → O)
    (hφ : ∀ i, ((v' i : O) : K) = closedFrob k D.q D.hq (v i : K)) :
    let A := jumpMatrix (PowerSeries.C x) (PowerSeries.C y) PowerSeries.X
    (D.C ()).mulVec (closedFrob k D.q D.hq ∘ integralVectors 2 v) =
      integralVectors 2 (A.mulVec v') := by
  intro A
  rw [hD.2.2.2, ← jumpMatrix_map]
  have hh : closedFrob k D.q D.hq ∘ integralVectors 2 v =
      (algebraMap O K) ∘ v' := funext fun i => (hφ i).symm
  rw [hh]
  funext i
  exact (RingHom.map_mulVec (algebraMap O K) A v' i).symm

private theorem jump_rank_one_open (x y : k) (hxy : x*y ≠ 0) (D : SlopeCycle k Unit 2)
    (hD : isJump x y D) (W : Unit → Sub k 2) (hw : D.stable W)
    (hr : Module.finrank K (W ()) = 1) :
    ∃ z : O, PowerSeries.X ∣ z ∧ ![1, (z : K)] ∈ W () ∧ 2 ≤ D.restrictedOrder W () := by
  let A : Mat O 2 := jumpMatrix (PowerSeries.C x) (PowerSeries.C y) PowerSeries.X
  let F := closedFrob k D.q D.hq
  have hq := hD.2.1
  have hN := hD.2.2.1
  obtain ⟨z, hz⟩ | ⟨z, hz⟩ := line_has_integral_generator hr
  · obtain ⟨z', hz', hc, h₁⟩ := closedFrob_two_integral D.q D.hq hq z
    let v : Fin 2 → O := ![1, z]
    let v' : Fin 2 → O := ![1, z']
    let w := integralVectors 2 v
    have hwv : w = ![1, (z : K)] := by
      funext i
      fin_cases i <;> simp [w, v, integralVectors_apply]
    have hw0 : w ≠ 0 := by rw [hwv]; exact fun h => one_ne_zero (congrFun h 0)
    obtain ⟨μ, hn, hμ⟩ := jump_line_multiplier hw hr (hwv.symm ▸ hz) hw0
    have hh : (D.C ()).mulVec (F ∘ w) = integralVectors 2 (A.mulVec v') :=
      jump_integral_comparison hD v v' (by
        intro i
        fin_cases i
        · simp [v, v']
        · exact hz')
    have e₀ : ((A.mulVec v' 0 : O) : K) = μ := by
      simpa [integralVectors_apply, hwv, Pi.smul_apply] using congrFun (hh.symm.trans hμ) 0
    have e₁ : A.mulVec v' 1 = A.mulVec v' 0 * z := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [PowerSeries.coe_mul, e₀]
      simpa [integralVectors_apply, hwv, Pi.smul_apply] using congrFun (hh.symm.trans hμ) 1
    have e₀' : A.mulVec v' 0 = PowerSeries.C y * PowerSeries.X^2 +
        (PowerSeries.X + PowerSeries.C x * PowerSeries.C y) * z' := by
      simp [A, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e₁' : A.mulVec v' 1 = PowerSeries.X^3 + PowerSeries.C x * PowerSeries.X * z' := by
      simp [A, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hz₀ := congrArg PowerSeries.constantCoeff e₁
    simp only [e₀', e₁', map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add, hc, mul_assoc] at hz₀
    have hz0 : PowerSeries.constantCoeff z = 0 := by
      by_contra h
      exact (mul_ne_zero hxy (mul_ne_zero h h)) (by rw [mul_assoc]; exact hz₀.symm)
    have hdiv : PowerSeries.X^2 ∣ z' := PowerSeries.X_pow_dvd_iff.mpr fun n hn => by
      interval_cases n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hc, hz0]
      · exact h₁
    have hd : PowerSeries.X^2 ∣ A.mulVec v' 0 := by
      rw [e₀']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdiv _)
    have hA0 : A.mulVec v' 0 ≠ 0 := fun h => hn (by rw [← e₀, h, PowerSeries.coe_zero])
    have ho := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    rw [PowerSeries.irreducible_X.addVal_pow, addVal_eq_laurent_order hA0, e₀,
      ENat.natCast_le_natCast] at ho
    have hW : W = fun _ : Unit => Submodule.span K {w} :=
      unitTuple_eq _ _ (eq_span_singleton_of_mem_of_finrank_eq_one hr (hwv.symm ▸ hz) hw0)
    refine ⟨z, PowerSeries.X_dvd_iff.mpr hz0, hz, ?_⟩
    rw [hW, cycle_line_order D v rfl μ hn hμ, hq, hN]
    omega
  · obtain ⟨z', hz', _, _⟩ := closedFrob_two_integral D.q D.hq hq z
    let v : Fin 2 → O := ![z, 1]
    let v' : Fin 2 → O := ![z', 1]
    let w := integralVectors 2 v
    have hwv : w = ![(z : K), 1] := by
      funext i
      fin_cases i <;> simp [w, v, integralVectors_apply]
    have hw0 : w ≠ 0 := by rw [hwv]; exact fun h => one_ne_zero (congrFun h 1)
    obtain ⟨μ, _, hμ⟩ := jump_line_multiplier hw hr (hwv.symm ▸ hz) hw0
    have hh : (D.C ()).mulVec (F ∘ w) = integralVectors 2 (A.mulVec v') :=
      jump_integral_comparison hD v v' (by
        intro i
        fin_cases i
        · exact hz'
        · simp [v, v'])
    have e₁ : ((A.mulVec v' 1 : O) : K) = μ := by
      simpa [integralVectors_apply, hwv, Pi.smul_apply] using congrFun (hh.symm.trans hμ) 1
    have e₀ : A.mulVec v' 0 = A.mulVec v' 1 * z := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [PowerSeries.coe_mul, e₁]
      simpa [integralVectors_apply, hwv, Pi.smul_apply] using congrFun (hh.symm.trans hμ) 0
    have e₀' : A.mulVec v' 0 = PowerSeries.C y * PowerSeries.X^2 * z' +
        (PowerSeries.X + PowerSeries.C x * PowerSeries.C y) := by
      simp [A, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e₁' : A.mulVec v' 1 = PowerSeries.X^3 * z' + PowerSeries.C x * PowerSeries.X := by
      simp [A, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hz₀ := congrArg PowerSeries.constantCoeff e₀
    simp only [e₀', e₁', map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add] at hz₀
    exact (hxy hz₀).elim

end

/-- Paper: Complete Example IV.2.4.5.2, p. 423. On xy ≠ 0 a primitive
stable line has a generator (1,r) with h dividing r. Its multiplier has order ≥ 2. -/
theorem jump_open (x y : k) (hxy : x*y ≠ 0) (D : SlopeCycle k Unit 2)
    (hD : isJump x y D) :
    cycleSemistable D ∧ ∀ W, D.stable W → Module.finrank (LaurentSeries k) (W ()) = 1 →
      ∃ z : PowerSeries k, PowerSeries.X ∣ z ∧
        ![1, (z : LaurentSeries k)] ∈ W () ∧ 2 ≤ D.restrictedOrder W () := by
  have hs := jump_rank_one_open x y hxy D hD
  refine ⟨?_, hs⟩
  intro W hw hb
  by_cases htop : W () = ⊤
  · rw [unitTuple_eq W ⊤ htop]
  have hb' : W () ≠ ⊥ := fun h => hb (unitTuple_eq W ⊥ h)
  have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb')
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  simp only [finrank_bot] at hpos
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt
  have hr : Module.finrank (LaurentSeries k) (W ()) = 1 := by omega
  obtain ⟨_, _, _, horder⟩ := hs W hw hr
  rw [jump_full_slope D hD]
  simp only [SlopeCycle.slope, SlopeCycle.degree, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one,
    div_one, Pi.bot_apply, finrank_bot, hr, Nat.cast_zero, sub_zero, cycle_order_bot, Int.cast_zero,
    hD.2.1]
  norm_num
  exact_mod_cast horder

section
variable {k : Type*} [Field k] [CharP k 2]
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "V" => Fin 2 → K
local notation "X" => PowerSeries.X (R := k)

private theorem closedFrob_subst (q : ℕ) (hq : 1 < q) (z : O) :
    ((PowerSeries.subst (X^q) z : O) : K) = closedFrob k q hq (z : K) := by
  let e : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (fun n => (q : ℤ) * n)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by omega))
  have he : closedFrob k q hq (z : K) = HahnSeries.embDomain e (z : K) := rfl
  rw [he]
  ext n
  by_cases hi : n ∈ Set.range e
  · obtain ⟨m, rfl⟩ := hi
    rw [HahnSeries.embDomain_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    change (if (q : ℤ) * m < 0 then 0 else
      PowerSeries.coeff ((q : ℤ) * m).natAbs (PowerSeries.subst (X^q) z)) =
        if m < 0 then 0 else PowerSeries.coeff m.natAbs z
    have hq' : (0 : ℤ) < q := by omega
    have hm : (q : ℤ) * m < 0 ↔ m < 0 :=
      ⟨fun h => lt_of_not_ge fun hm => h.not_ge (mul_nonneg hq'.le hm), mul_neg_of_pos_of_neg hq'⟩
    by_cases h : m < 0
    · simp only [h, hm, ite_true]
    · simp only [h, hm, ite_false, Int.natAbs_mul, Int.natAbs_natCast,
        PowerSeries.coeff_subst_X_pow (by omega : q ≠ 0), dvd_mul_right,
        ite_true, Nat.mul_div_cancel_left _ (by omega : 0 < q), Algebra.algebraMap_self_apply]
  · rw [HahnSeries.embDomain_of_notMem_range hi, PowerSeries.coeff_coe]
    by_cases h : n < 0
    · simp only [h, ite_true]
    · have hdiv : ¬q ∣ n.natAbs := by
        rintro ⟨m, hm⟩
        apply hi
        exact ⟨m, (congrArg (fun a : ℕ => (a : ℤ)) hm).symm.trans
          (Int.eq_natAbs_of_nonneg (by omega : 0 ≤ n)).symm⟩
      simp only [h, ite_false, PowerSeries.coeff_subst_X_pow (by omega : q ≠ 0), hdiv]

-- The constant coefficient is prescribed. The other coefficients only use earlier ones.
private def axisCoeff (x : k) (n : ℕ) : k :=
  if h : n = 0 then x
  else (if 2 ∣ n then axisCoeff x (n / 2) else 0) +
    if 2 ≤ n then
      if 4 ∣ n-2 then x⁻¹^2 * axisCoeff x ((n-2) / 4) else 0
    else 0
termination_by n
decreasing_by all_goals omega

private theorem axisCoeff_zero (x : k) : axisCoeff x 0 = x := by
  rw [axisCoeff]
  exact dite_eq_left rfl

private theorem axisSeries_eq (x : k) :
    let z := PowerSeries.mk (axisCoeff x)
    z = PowerSeries.subst (X^2) z + X^2 * (PowerSeries.C (x⁻¹^2) * PowerSeries.subst (X^4) z) := by
  intro z
  ext n
  simp only [z, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
    PowerSeries.coeff_subst_X_pow (by decide : (4 : ℕ) ≠ 0), Algebra.algebraMap_self_apply, mul_ite,
    mul_zero]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [axisCoeff.eq_def x n, dite_eq_right hn]

private theorem stable_span_of_eigenvector (D : SlopeCycle k Unit 2) (v : V) {μ : K}
    (hμ : μ ≠ 0) (hm : (D.C ()).mulVec (closedFrob k D.q D.hq ∘ v) = μ • v) :
    D.stable (fun _ : Unit => Submodule.span K {v}) := by
  intro i
  cases i
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    have hv : μ • v ∈ Submodule.span K
        ((fun w => (D.C ()).mulVec (closedFrob k D.q D.hq ∘ w)) ''
          (Submodule.span K {v} : Set V)) :=
      Submodule.subset_span ⟨v, Submodule.mem_span_singleton_self v, hm⟩
    exact (Submodule.smul_mem _ μ⁻¹ hv) |> fun h => by
      rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have he : closedFrob k D.q D.hq ∘ (a • v) =
        closedFrob k D.q D.hq a • (closedFrob k D.q D.hq ∘ v) :=
      funext fun i => map_mul _ _ _
    change (D.C ()).mulVec (closedFrob k D.q D.hq ∘ (a • v)) ∈ Submodule.span K {v}
    rw [he, Matrix.mulVec_smul, hm, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private theorem axisEigenvector (x : k) (hx : x ≠ 0) (D : SlopeCycle k Unit 2)
    (hD : isJump x 0 D) :
    ∃ v : Fin 2 → O, PowerSeries.constantCoeff (v 0) = 1 ∧
      PowerSeries.constantCoeff (v 1) = x ∧
      let w := integralVectors 2 v
      (D.C ()).mulVec (closedFrob k D.q D.hq ∘ w) = (h[k,1] * HahnSeries.C x) • w := by
  let ψ : O →ₐ[k] O := PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (by decide : (2 : ℕ) ≠ 0))
  let z := PowerSeries.mk (axisCoeff x)
  let a := PowerSeries.C x
  let a' := PowerSeries.C x⁻¹
  let v : Fin 2 → O := ![a' * ψ z, z]
  let v' := ψ ∘ v
  have haa : a * a' = 1 := by
    dsimp only [a, a']
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have hcomm (u : O) : ((ψ u : O) : K) = closedFrob k D.q D.hq (u : K) := by
    rw [show ψ u = PowerSeries.subst (X^2) u from congrFun (PowerSeries.coe_substAlgHom _) u]
    have hh (q : ℕ) (hq : 1 < q) :
        ((PowerSeries.subst (X^q) u : O) : K) = closedFrob k q hq (u : K) :=
      closedFrob_subst q hq u
    rw [← hh, hD.2.1]
  have hco : PowerSeries.constantCoeff z = x := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (PowerSeries.mk (axisCoeff x)) = x
    rw [PowerSeries.coeff_mk, axisCoeff_zero]
  have hψ : ψ (ψ z) = PowerSeries.subst (X^4) z := by
    simp only [ψ, PowerSeries.coe_substAlgHom]
    rw [PowerSeries.subst_comp_subst_apply (.X_pow (by decide)) (.X_pow (by decide)),
      PowerSeries.subst_pow (.X_pow (by decide)), PowerSeries.subst_X (.X_pow (by decide)), ← pow_mul]
  have hfix : z = ψ z + X^2 * (a'^2 * ψ (ψ z)) := by
    rw [hψ, show a'^2 = PowerSeries.C (x⁻¹^2) from (map_pow _ _ _).symm]
    simpa only [ψ, PowerSeries.coe_substAlgHom] using axisSeries_eq x
  have hψa' : ψ a' = a' := AlgHom.commutes ψ x⁻¹
  have hA := jump_integral_comparison hD v v' (fun i => hcomm (v i))
  refine ⟨v, ?_, hco, ?_⟩
  · simp only [v, Matrix.cons_val_zero, map_mul, a', PowerSeries.constantCoeff_C,
      ψ, PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
      Algebra.algebraMap_self_apply, hco, inv_mul_cancel₀ hx]
  · dsimp only
    rw [hA]
    have hsc : h[k,1] * HahnSeries.C x = ((X * a : O) : K) := by
      rw [PowerSeries.coe_mul, PowerSeries.coe_X, show a = PowerSeries.C x from rfl,
        PowerSeries.coe_C]
    have hsmul : ((X * a : O) : K) • integralVectors 2 v =
        integralVectors 2 ((X * a) • v) :=
      (algebraMap_smul K (X * a) _).trans ((integralVectors 2).map_smul _ _).symm
    rw [hsc, hsmul]
    congr 1
    let A : Mat O 2 := jumpMatrix a (PowerSeries.C 0) X
    change A.mulVec v' = (X*a) • v
    have e₀ : A.mulVec v' 0 = X*ψ z := by
      simp [A, v, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e₁ : A.mulVec v' 1 = X^3*(a'*ψ (ψ z)) + a*X*ψ z := by
      simp [A, v, v', jumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hψa']
    funext i
    fin_cases i
    · change A.mulVec v' 0 = X*a*(a'*ψ z)
      rw [e₀]
      calc
        _ = X * (a * a' * ψ z) := by rw [haa, one_mul]
        _ = _ := by ring
    · change A.mulVec v' 1 = X*a*z
      rw [e₁]
      have hmul := congrArg (fun p : O => X*a*p) hfix
      change X*a*z = X*a*(ψ z + X^2*(a'^2*ψ (ψ z))) at hmul
      rw [hmul]
      calc
        X ^ 3 * (a' * ψ (ψ z)) + a * X * ψ z =
            X*a*ψ z + X^3 * (a*a') * a' * ψ (ψ z) := by rw [haa, mul_one]; ring
        _ = X*a*(ψ z + X^2*(a'^2*ψ (ψ z))) := by ring

private theorem cycle_axis_line_slope (D : SlopeCycle k Unit 2) (hq : D.q = 2)
    (hN : D.N = 4) (v : Fin 2 → O) (hv : PowerSeries.constantCoeff (v 0) = 1)
    (μ : K) (hμ : μ ≠ 0) (ho : μ.order = 1)
    (hm : (D.C ()).mulVec (closedFrob k D.q D.hq ∘ integralVectors 2 v) =
      μ • integralVectors 2 v) :
    let W := fun _ : Unit => Submodule.span K {integralVectors 2 v}
    W ≠ ⊥ ∧ D.slope ⊥ W = -1 := by
  intro W
  have hu : IsUnit (v 0) := PowerSeries.isUnit_iff_constantCoeff.mpr (hv ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hu
  let a := ((↑u⁻¹ : O) : K)
  let w := integralVectors 2 v
  let vv := (↑u⁻¹ : O) • v
  have hvv : vv 0 = 1 := by
    change (↑u⁻¹ : O) * v 0 = 1
    rw [← hu, Units.inv_mul]
  have hw : w ≠ 0 := by
    intro h
    have hh : (v 0 : K) = 0 := congrFun h 0
    exact u.ne_zero (hu ▸ HahnSeries.ofPowerSeries_injective (hh.trans PowerSeries.coe_zero.symm))
  have ha : a ≠ 0 := (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ k)
    HahnSeries.ofPowerSeries_injective).2 (u⁻¹).ne_zero
  let φ := closedFrob k D.q D.hq
  let ν := φ a * μ * a⁻¹
  have hφa : φ a ≠ 0 := (map_ne_zero_iff _ φ.injective).2 ha
  have hν : ν ≠ 0 := mul_ne_zero (mul_ne_zero hφa hμ) (inv_ne_zero ha)
  have haa : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have hvw : integralVectors 2 vv = a • w := by
    rw [map_smul]
    exact (algebraMap_smul K _ _).symm
  have he : φ ∘ integralVectors 2 vv = φ a • (φ ∘ w) := by
    rw [hvw]
    funext i
    exact map_mul _ _ _
  have hh : (D.C ()).mulVec (φ ∘ integralVectors 2 vv) = ν • integralVectors 2 vv := by
    rw [he, Matrix.mulVec_smul, hm, hvw, smul_smul, smul_smul]
    dsimp only [ν, w]
    rw [mul_assoc (φ a * μ), haa, mul_one]
  have haord : a.order = 0 := integralUnit_order (u⁻¹).isUnit
  have hainv : (a⁻¹).order = 0 := by
    have ho' := congrArg HahnSeries.order haa
    rw [HahnSeries.order_mul (inv_ne_zero ha) ha, haord, add_zero, HahnSeries.order_one] at ho'
    exact ho'
  have hνorder : ν.order = 1 := by
    dsimp only [ν]
    rw [HahnSeries.order_mul (mul_ne_zero hφa hμ) (inv_ne_zero ha),
      HahnSeries.order_mul hφa hμ, closedFrob_order D.q D.hq ha, haord, hainv, ho,
      mul_zero, add_zero, zero_add]
  have hW : W = fun _ : Unit => Submodule.span K {integralVectors 2 vv} := by
    apply unitTuple_eq
    rw [hvw, Submodule.span_singleton_smul_eq ha.isUnit]
  have hr : Module.finrank K (W ()) = 1 := finrank_span_singleton hw
  have hor := cycle_line_order D vv hvv ν hν hh
  rw [← hW, hνorder, hq, hN] at hor
  have hord : D.restrictedOrder W () = 1 := hor
  refine ⟨fun h => hw (Submodule.span_singleton_eq_bot.mp (congrFun h ())), ?_⟩
  simp only [SlopeCycle.slope, SlopeCycle.degree, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one,
    div_one, Pi.bot_apply, finrank_bot, hr, Nat.cast_zero, sub_zero, cycle_order_bot, Int.cast_zero,
    hq, hord]
  norm_num

end

/-- Paper: Complete Example IV.2.4.5.2, p. 423. The lift of (1,x) on the
punctured x-axis gives an invariant line of slope −1. -/
theorem jump_axis (x : k) (hx : x ≠ 0) (D : SlopeCycle k Unit 2) (hD : isJump x 0 D) :
    ¬ cycleSemistable D ∧ D.slope ⊥ ⊤ = -2 ∧
    ∃ v : Fin 2 → PowerSeries k, PowerSeries.constantCoeff (v 0) = 1 ∧
      PowerSeries.constantCoeff (v 1) = x ∧
      let w := fun i => (v i : LaurentSeries k)
      let W := fun _ : Unit => Submodule.span (LaurentSeries k) {w}
      (D.C ()).mulVec (closedFrob k D.q D.hq ∘ w) =
        (HahnSeries.single 1 x : LaurentSeries k) • w ∧ D.stable W ∧ D.slope ⊥ W = -1 := by
  obtain ⟨v, h₀, h₁, hv⟩ := axisEigenvector x hx D hD
  let μ : LaurentSeries k := h[k,1] * HahnSeries.C x
  have hμ' : μ = h[k,1] * HahnSeries.single 0 x := by
    exact congrArg (fun z : LaurentSeries k => h[k,1] * z) (HahnSeries.C_apply x)
  have hμ : μ = HahnSeries.single 1 x := by
    rw [hμ', HahnSeries.single_mul_single, add_zero, one_mul]
  have hm : μ ≠ 0 := hμ.symm ▸ HahnSeries.single_ne_zero hx
  have ho : μ.order = 1 := by rw [hμ, HahnSeries.order_single hx]
  have hs := stable_span_of_eigenvector D (integralVectors 2 v) hm hv
  obtain ⟨hn, hdeg⟩ := cycle_axis_line_slope D hD.2.1 hD.2.2.1 v h₀ μ hm ho hv
  refine ⟨?_, jump_full_slope D hD, ⟨v, h₀, h₁, (show μ = _ from hμ) ▸ hv, hs, hdeg⟩⟩
  intro h
  have hf := h _ hs hn
  rw [hdeg, jump_full_slope D hD] at hf
  norm_num at hf

/-- Paper: Complete Example IV.2.4.5.2, p. 423. No integral order can solve
the valuation equation for an invariant ratio at the origin. -/
theorem jump_no_order (a : ℤ) : 3*a ≠ 2 := by omega

/-- Paper: Complete Example IV.2.4.5.2, p. 423. The origin is semistable
and has no invariant line. -/
theorem jump_origin (D : SlopeCycle k Unit 2) (hD : isJump 0 0 D) :
    cycleSemistable D ∧ (∀ W, D.stable W → W = ⊥ ∨ W = ⊤) ∧
    ∀ z : LaurentSeries k, z * closedFrob k D.q D.hq z ≠ HahnSeries.single 2 1 := by
  obtain ⟨_, hq, _, hC⟩ := hD
  let h : LaurentSeries k := HahnSeries.single 1 1
  let φ := closedFrob k D.q D.hq
  have hh : h ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hpow : h ^ 2 = HahnSeries.single 2 1 := by
    simp only [h, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    rfl
  have hratio (z : LaurentSeries k) : z * φ z ≠ HahnSeries.single 2 1 := by
    intro he
    have hz : z ≠ 0 := by
      rintro rfl
      rw [zero_mul] at he
      exact HahnSeries.single_ne_zero one_ne_zero he.symm
    have hf : φ z ≠ 0 := (map_ne_zero_iff _ φ.injective).2 hz
    have ho := congrArg HahnSeries.order he
    rw [HahnSeries.order_mul hz hf, closedFrob_order D.q D.hq hz,
      HahnSeries.order_single one_ne_zero, hq] at ho
    exact jump_no_order z.order (by omega)
  have hcases (W : Unit → Sub k 2) (hw : D.stable W) : W = ⊥ ∨ W = ⊤ := by
    by_cases hbot : W () = ⊥
    · exact Or.inl (unitTuple_eq _ _ hbot)
    by_cases htop : W () = ⊤
    · exact Or.inr (unitTuple_eq _ _ htop)
    exfalso
    have hrank : Module.finrank (LaurentSeries k) (W ()) = 1 := by
      have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
      simp only [finrank_bot] at hpos
      simp only [finrank_top, Module.finrank_pi, Fintype.card_fin]
        at hlt
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hrank hv hv0
    have hCv := cycle_image_mem hw hv
    rw [hspan] at hCv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hCv
    have e₀ : a * v 0 = h * φ (v 1) := by
      simpa [hC, jumpMatrix, h, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun ha 0
    have e₁ : a * v 1 = h^3 * φ (v 0) := by
      simpa [hC, jumpMatrix, h, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun ha 1
    have hv₀ : v 0 ≠ 0 := by
      intro hzero
      have hv₁ : v 1 = 0 := φ.injective <| by
        rw [map_zero]
        exact (mul_eq_zero.mp ((mul_zero a).symm.trans (hzero ▸ e₀)).symm).resolve_left hh
      exact hv0 (funext fun i => by fin_cases i <;> assumption)
    let z := v 1 / v 0
    have hφv : φ (v 0) ≠ 0 := (map_ne_zero_iff _ φ.injective).2 hv₀
    apply hratio z
    rw [← hpow]
    dsimp only [z]
    rw [map_div₀, div_mul_div_comm, div_eq_iff (mul_ne_zero hv₀ hφv)]
    apply mul_left_cancel₀ hh
    calc
      h * (v 1 * φ (v 1)) = (h * φ (v 1)) * v 1 := by ring
      _ = (a * v 1) * v 0 := by rw [← e₀]; ring
      _ = h * (h ^ 2 * (v 0 * φ (v 0))) := by rw [e₁]; ring
  refine ⟨?_, hcases, hratio⟩
  intro W hw hn
  rw [(hcases W hw).resolve_left hn]

/-- Paper: Complete Example IV.2.4.5.2, p. 423. The semistable locus on
Spec 𝔽₂[x,y], evaluated at geometric points with the indicated kernel. -/
@[expose] def jumpLocus : Set (PrimeSpectrum (MvPolynomial (Fin 2) (ZMod 2))) :=
  {p | ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (_ : IsAlgClosed k)
    (f : MvPolynomial (Fin 2) (ZMod 2) →+* k) (D : SlopeCycle k Unit 2),
    RingHom.ker f = p.asIdeal ∧ isJump (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) D ∧
      cycleSemistable D}

section
local notation "R" => MvPolynomial (Fin 2) (ZMod 2)

private theorem jump_geometric_point (p : PrimeSpectrum R) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (_ : IsAlgClosed k)
      (f : R →+* k), RingHom.ker f = p.asIdeal := by
  let κ := p.asIdeal.ResidueField
  let k := AlgebraicClosure κ
  let f := (algebraMap κ k).comp (algebraMap R κ)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP k 2 :=
    charP_of_injective_ringHom (RingHom.injective (f.comp MvPolynomial.C)) 2
  refine ⟨k, inferInstance, inferInstance, inferInstance, f, ?_⟩
  change RingHom.ker ((algebraMap κ k).comp (algebraMap R κ)) = p.asIdeal
  rw [RingHom.ker_comp_of_injective _ (algebraMap κ k).injective]
  exact p.asIdeal.ker_algebraMap_residueField

private theorem jump_dense_axis (S : Set (PrimeSpectrum R))
    (hopen : ∀ p, MvPolynomial.X 0 * MvPolynomial.X 1 ∉ p.asIdeal → p ∈ S)
    (horigin : ∀ p, MvPolynomial.X 0 ∈ p.asIdeal → MvPolynomial.X 1 ∈ p.asIdeal → p ∈ S)
    (haxis : ∀ p, MvPolynomial.X 1 ∈ p.asIdeal → MvPolynomial.X 0 ∉ p.asIdeal → p ∉ S) :
    ¬ IsLocallyClosed S := by
  have hbot : (⊥ : PrimeSpectrum R) ∈ S := by
    apply hopen
    rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  have hcl : closure S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact closure_mono (Set.singleton_subset_iff.mpr hbot)
      ((PrimeSpectrum.le_iff_mem_closure ⊥ p).mp bot_le)
  rintro ⟨U, Z, hU, hZ, he⟩
  have hZU : Z = Set.univ := by
    have hsub : S ⊆ Z := he ▸ Set.inter_subset_right
    rw [← Set.univ_subset_iff, ← hcl]
    exact closure_minimal hsub hZ
  have hs : IsOpen S := by rwa [he, hZU, Set.inter_univ]
  let f : R →+* (ZMod 2)[X] :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  let a : PrimeSpectrum R := PrimeSpectrum.comap f ⊥
  let o : PrimeSpectrum R := PrimeSpectrum.comap (Polynomial.constantCoeff.comp f) ⊥
  have hfx : f (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  have hfy : f (MvPolynomial.X 1) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have hY : MvPolynomial.X 1 ∈ a.asIdeal := by
    change f (MvPolynomial.X 1) ∈ (⊥ : Ideal ((ZMod 2)[X]))
    rw [hfy, Ideal.mem_bot]
  have hX : MvPolynomial.X 0 ∉ a.asIdeal := by
    change f (MvPolynomial.X 0) ∉ (⊥ : Ideal ((ZMod 2)[X]))
    rw [hfx, Ideal.mem_bot]
    exact Polynomial.X_ne_zero
  have ho : o ∈ S := by
    apply horigin
    · change Polynomial.constantCoeff (f (MvPolynomial.X 0)) ∈ (⊥ : Ideal (ZMod 2))
      rw [hfx, Ideal.mem_bot]
      simp [Polynomial.constantCoeff]
    · change Polynomial.constantCoeff (f (MvPolynomial.X 1)) ∈ (⊥ : Ideal (ZMod 2))
      rw [hfy, map_zero, Ideal.mem_bot]
  have hle : a ≤ o := by
    intro u hu
    change f u ∈ (⊥ : Ideal ((ZMod 2)[X])) at hu
    change Polynomial.constantCoeff (f u) ∈ (⊥ : Ideal (ZMod 2))
    rw [Ideal.mem_bot.mp hu, map_zero, Ideal.mem_bot]
  exact (haxis a hY hX) ((PrimeSpectrum.le_iff_specializes a o).mp hle |>.mem_open hs ho)

end

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Dense open and origin
included, punctured x-axis excluded. -/
theorem jump_not_locally_closed :
    let X := MvPolynomial.X (R := ZMod 2) (σ := Fin 2) 0
    let Y := MvPolynomial.X (R := ZMod 2) (σ := Fin 2) 1
    (∀ p, X*Y ∉ p.asIdeal → p ∈ jumpLocus) ∧
    (∀ p, X ∈ p.asIdeal → Y ∈ p.asIdeal → p ∈ jumpLocus) ∧
    (∀ p, Y ∈ p.asIdeal → X ∉ p.asIdeal → p ∉ jumpLocus) ∧
    ¬ IsLocallyClosed jumpLocus := by
  intro xPoly yPoly
  let R := MvPolynomial (Fin 2) (ZMod 2)
  have h₁ (p : PrimeSpectrum R) (hp : xPoly*yPoly ∉ p.asIdeal) : p ∈ jumpLocus := by
    obtain ⟨k, hk, hc, ha, f, hf⟩ := jump_geometric_point p
    let := hk
    let := hc
    let := ha
    have hxy : f xPoly*f yPoly ≠ 0 := fun he => hp (hf ▸ (RingHom.mem_ker.mpr ((map_mul f xPoly yPoly).trans he)))
    obtain ⟨D, hD, _, _⟩ := jump_bounded (f xPoly) (f yPoly)
    exact ⟨k, hk, hc, ha, f, D, hf, hD, (jump_open _ _ hxy D hD).1⟩
  have h₂ (p : PrimeSpectrum R) (hx : xPoly ∈ p.asIdeal) (hy : yPoly ∈ p.asIdeal) :
      p ∈ jumpLocus := by
    obtain ⟨k, hk, hc, ha, f, hf⟩ := jump_geometric_point p
    let := hk
    let := hc
    let := ha
    have hfx : f xPoly = 0 := RingHom.mem_ker.mp (hf.symm ▸ hx)
    have hfy : f yPoly = 0 := RingHom.mem_ker.mp (hf.symm ▸ hy)
    obtain ⟨D, hD, _, _⟩ := jump_bounded (0 : k) 0
    exact ⟨k, hk, hc, ha, f, D, hf, hfx.symm ▸ hfy.symm ▸ hD, (jump_origin D hD).1⟩
  have h₃ (p : PrimeSpectrum R) (hy : yPoly ∈ p.asIdeal) (hx : xPoly ∉ p.asIdeal) :
      p ∉ jumpLocus := by
    rintro ⟨k, hk, hc, ha, f, D, hf, hD, hs⟩
    let := hk
    let := hc
    let := ha
    have hfx : f xPoly ≠ 0 := fun he => hx (hf ▸ RingHom.mem_ker.mpr he)
    have hfy : f yPoly = 0 := RingHom.mem_ker.mp (hf.symm ▸ hy)
    have hD' : isJump (f xPoly) 0 D := hfy ▸ hD
    exact (jump_axis (f xPoly) hfx D hD').1 hs
  exact ⟨h₁, h₂, h₃, jump_dense_axis _ h₁ h₂ h₃⟩


section
variable {k : Type*} [Field k] {r : ℕ}
open Polynomial
local notation "P" => k[X]
local notation "O" => PowerSeries k
local notation "ι₀" => Polynomial.coeToPowerSeries.ringHom (R := k)

private theorem frame_finite (U : Submodule P (Fin r → P)) (n : ℕ)
    (hl : ∀ v : Fin r → P, (X : P)^n • v ∈ U) :
    Module.Finite k ((Fin r → P) ⧸ U.restrictScalars k) := by
  let := Module.Finite.equiv (degreeLTEquiv k n).symm
  let g : (Fin r → degreeLT k n) →ₗ[k] (Fin r → P) :=
    { toFun := fun v j => (v j).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_surjective ((U.restrictScalars k).mkQ.comp g)
  intro y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let w := fun j => divByMonic (v j) (X^n)
  let z : Fin r → degreeLT k n := fun j => ⟨modByMonic (v j) (X^n), mem_degreeLT.mpr
    (by simpa only [degree_X_pow] using degree_modByMonic_lt (v j) (monic_X_pow n))⟩
  have hz : g z + (X : P)^n • w = v := funext fun j => modByMonic_add_div (v j) (X^n)
  refine ⟨z, ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_of_eq_add hz.symm, map_sub,
    Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
      (show (X : P)^n • w ∈ U.restrictScalars k from hl w), sub_zero]

private theorem frame_map_mulVec (A : Mat P r) (v : Fin r → P) :
    ι₀ ∘ A.mulVec v = (A.map ι₀).mulVec (ι₀ ∘ v) :=
  funext (RingHom.map_mulVec ι₀ A v)

-- Polynomial division by X^(n+d) transports the range condition from series to polynomials.
private theorem frame_range (A B : Mat P r) {d : ℕ}
    (hab : A * B = (X : P)^d • (1 : Mat P r))
    (hba : B * A = (X : P)^d • (1 : Mat P r)) (n : ℕ) (u : Fin r → P) :
    (∃ v, u = (X : P)^n • A.mulVec v) ↔
    ∃ v, ι₀ ∘ u = (PowerSeries.X : O)^n • (A.map ι₀).mulVec v := by
  have hm : (B.map ι₀) * (A.map ι₀) = (PowerSeries.X : O)^d • (1 : Mat O r) := by
    rw [← Matrix.map_mul, hba]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow,
      Matrix.one_apply, apply_ite (ι₀), map_one, map_zero, show ι₀ X = PowerSeries.X from coe_X]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨ι₀ ∘ v, ?_⟩
    rw [← frame_map_mulVec]
    funext j
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow,
      show ι₀ X = PowerSeries.X from coe_X]
  rintro ⟨v,hv⟩
  have hh : ι₀ ∘ B.mulVec u = (PowerSeries.X : O)^(n+d) • v := by
    rw [frame_map_mulVec, hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hm,
      Matrix.smul_mulVec, Matrix.one_mulVec, pow_add, mul_smul]
  have hd (j : Fin r) : X^(n+d) ∣ B.mulVec u j := by
    have hp : PowerSeries.X^(n+d) ∣ ι₀ (B.mulVec u j) := ⟨v j, congrFun hh j⟩
    rw [X_pow_dvd_iff]
    exact fun m h => (coeff_coe _ _).symm.trans (PowerSeries.X_pow_dvd_iff.mp hp m h)
  choose w hw using hd
  have hw' : B.mulVec u = (X : P)^(n+d) • w := funext hw
  refine ⟨w, smul_right_injective (Fin r → P) (pow_ne_zero d (X_ne_zero (R := k))) ?_⟩
  dsimp only
  rw [← Matrix.one_mulVec u, ← Matrix.smul_mulVec, ← hab, ← Matrix.mulVec_mulVec,
    hw', Matrix.mulVec_smul, add_comm n, pow_add, mul_smul]

end

section
variable {k : Type*} [Field k] {r : ℕ}
open Polynomial
local notation "P" => k[X]
local notation "O" => PowerSeries k
local notation "ι₀" => Polynomial.coeToPowerSeries.ringHom (R := k)

private theorem frame_lifts (A B M : Mat P r) {d : ℕ}
    (hab : A * B = (X : P)^d • (1 : Mat P r))
    (hba : B * A = (X : P)^d • (1 : Mat P r)) (n : ℕ) :
    (∀ x, ∃ z ∈ A.mulVecLin.range, (M-A).mulVec x = (X : P)^n • z) ↔
      ∃ Z : Mat O r, M.map ι₀ = A.map ι₀ * (1 + (PowerSeries.X : O)^n • Z) := by
  have hmap (x : Fin r → P) :
      ι₀ ∘ (M-A).mulVec x = (M.map ι₀ - A.map ι₀).mulVec (ι₀ ∘ x) := by
    rw [frame_map_mulVec, Matrix.map_sub _ (map_sub _)]
  constructor
  · intro h
    have hc (j : Fin r) : ∃ v, (M.map ι₀ - A.map ι₀).col j =
        (PowerSeries.X : O)^n • (A.map ι₀).mulVec v := by
      obtain ⟨z, ⟨w, rfl⟩, hz⟩ := h (Pi.single j 1)
      have ht := (frame_range A B hab hba n _).mp ⟨w, hz⟩
      rw [hmap, show ι₀ ∘ Pi.single j 1 = Pi.single j 1 from by
        funext l; simp only [Function.comp_apply, Pi.single_apply, apply_ite (ι₀), map_one, map_zero],
        Matrix.mulVec_single_one] at ht
      exact ht
    choose v hv using hc
    let Z : Mat O r := Matrix.of fun i j => v j i
    refine ⟨Z, ?_⟩
    rw [mul_add, mul_one, add_comm, ← sub_eq_iff_eq_add, Matrix.mul_smul]
    exact Matrix.ext fun i j => congrFun (hv j) i
  · rintro ⟨Z, hz⟩ x
    have ht : ∃ v, ι₀ ∘ (M-A).mulVec x = (PowerSeries.X : O)^n • (A.map ι₀).mulVec v := by
      refine ⟨Z.mulVec (ι₀ ∘ x), ?_⟩
      rw [hmap, hz, mul_add, mul_one, add_sub_cancel_left, Matrix.mul_smul,
        Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    obtain ⟨v, hv⟩ := (frame_range A B hab hba n _).mpr ht
    exact ⟨_, ⟨v, rfl⟩, hv⟩

private theorem frame_exists (A B : Mat P r)
    (hab : A * B = (X : P)^4 • (1 : Mat P r))
    (hba : B * A = (X : P)^4 • (1 : Mat P r)) :
    ∃ x : BoundedFrame ((X : P)^(2-1)) 4 9 r, presentsFrame (A.map ι₀) x := by
  let U := A.mulVecLin.range
  have hl (v : Fin r → P) : (X : P)^8 • v ∈ U := by
    refine ⟨B.mulVec ((X : P)^4 • v), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hab, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, ← pow_add]
  let β := {M : Mat P r | ∀ x, ∃ z ∈ U, (M-A).mulVec x = (X : P)^9 • z}
  have hb : frameModulo 9 U β := by
    refine ⟨A, fun v => ⟨v, rfl⟩, ?_, ?_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, 0, U.zero_mem, by rw [smul_zero, add_zero, Matrix.mulVecLin_apply]⟩
    · rintro v ⟨_, ⟨w, rfl⟩, hw⟩ j
      have he := congrArg B.mulVec hw
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hba, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_comm ((X : P)^9)] at he
      have hv := smul_right_injective (Fin r → P) (pow_ne_zero 4 (X_ne_zero (R := k))) he
      exact ⟨w j, congrFun hv j⟩
  let x : BoundedFrame ((X : P)^(2-1)) 4 9 r :=
    ⟨U, fun v => by rw [show 2-1 = 1 from rfl, pow_one]; exact hl v,
      frame_finite U 8 hl, inferInstance, β, hb⟩
  refine ⟨x, ?_, fun M => frame_lifts A B M hab hba 9⟩
  intro u
  have ht := frame_range A B hab hba 0 u
  simp only [pow_zero, one_smul] at ht
  rw [← ht]
  exact ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩
end

section
variable {k : Type*} [Field k] [CharP k 2]
open Polynomial
local notation "P" => k[X]
local notation "O" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "ι₀" => Polynomial.coeToPowerSeries.ringHom (R := k)

private theorem axis_frame (D : SlopeCycle k Unit 2) (hD : isJump 1 0 D) :
    ∃ x : Unit → BoundedFrame ((X : P)^(2-1)) 4 9 2, cycleLift (q := 2) 1 x D := by
  let B := jumpMatrix (1 : P) 0 X
  have hd : B.det = X^4 := jump_det _ _ _
  have hab := Matrix.adjugate_mul B
  have hba := Matrix.mul_adjugate B
  rw [hd] at hab hba
  obtain ⟨x, hx⟩ := frame_exists B.adjugate B hab hba
  refine ⟨fun _ => x, Subsingleton.elim _ _, hD.2.1, hD.2.2.1, fun ⟨⟩ => ⟨_, hx, ?_⟩⟩
  let j := algebraMap O K
  have he : (B.map ι₀).map j = D.C () := by
    rw [hD.2.2.2, ← jumpMatrix_map]
    have h : B.map ι₀ = jumpMatrix (PowerSeries.C (1 : k)) (PowerSeries.C (0 : k)) PowerSeries.X := by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [B, jumpMatrix, show ι₀ X = PowerSeries.X from coe_X]
    rw [h]
  rw [← he, ← Matrix.map_mul, ← Matrix.map_mul, hba]
  have h : ((X : P)^4 • (1 : Mat P 2)).map ι₀ = (PowerSeries.X : O)^4 • (1 : Mat O 2) := by
    ext i l
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, Matrix.one_apply,
      apply_ite (ι₀), map_one, map_zero, show ι₀ X = PowerSeries.X from coe_X]
  rw [h]
  apply Matrix.ext fun i l => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply,
    apply_ite j, map_one, map_zero]
  have hX : j (PowerSeries.X ^ 4) = h[k,4] := by
    dsimp only [j]
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]
    rfl
  rw [hX]
  rfl

private theorem axis_order (D : SlopeCycle k Unit 2) (hD : isJump 1 0 D)
    (W : Unit → Sub k 2) (hs : D.slope ⊥ W = -1) :
    W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank K (W ()) = 1 ∧ D.restrictedOrder W () = 1 := by
  have hb : W ≠ ⊥ := by
    rintro rfl
    simp only [SlopeCycle.slope, sub_self, zero_div] at hs
    norm_num at hs
  have ht : W ≠ ⊤ := by
    rintro rfl
    rw [jump_full_slope D hD] at hs
    norm_num at hs
  have hlo := Submodule.finrank_lt_finrank_of_lt
    (bot_lt_iff_ne_bot.mpr (show W () ≠ ⊥ from fun h => hb (unitTuple_eq W ⊥ h)))
  have hhi := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (show W () ≠ ⊤ from fun h => ht (unitTuple_eq W ⊤ h)))
  simp only [finrank_bot] at hlo
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hhi
  have hr : Module.finrank K (W ()) = 1 := by omega
  refine ⟨hb, ht, hr, ?_⟩
  simp only [SlopeCycle.slope, SlopeCycle.degree, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one,
    div_one, Pi.bot_apply, finrank_bot, hr, Nat.cast_zero, sub_zero, cycle_order_bot,
    Int.cast_zero, hD.2.1] at hs
  norm_num at hs
  exact_mod_cast hs
end

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Joint nonzero witness for the
incidence and filtration problems, on the punctured x-axis. Here m = 9
satisfies 2m−2b > m and n = 9 is an allowed order for the atlas. -/
theorem cycle_nonvacuity (k : Type u) [Field k] [CharP k 2] [IsAlgClosed k] :
    ∃ (D : SlopeCycle k Unit 2) (x : Unit → BoundedFrame ((Polynomial.X : k[X])^(2-1)) 4 9 2)
      (W : Unit → Sub k 2) (p : LTSeries (Unit → Sub k 2)),
      isJump 1 0 D ∧ cycleLift (q := 2) 1 x D ∧ D.isFiltration p ∧
      D.stable W ∧ D.slope ⊥ W = -1 ∧ D.slope ⊥ ⊤ = -2 ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ D.restrictedOrder W () = 1 ∧
      let U := integralPart ∘ W
      saturatedTuple 1 U ∧ D.saturate U = U ∧ sameLatticeJet 9 U (D.saturate U) ∧
        D.Z U () ≠ ⊥ := by
  obtain ⟨D, hD, htop, _⟩ := jump_bounded (1 : k) 0
  obtain ⟨x, hx⟩ := axis_frame D hD
  obtain ⟨p, hp, _⟩ := cycle_filtration D
  obtain ⟨_, _, v, _, _, _, hw, hs⟩ := jump_axis 1 one_ne_zero D hD
  let W := fun _ : Unit => Submodule.span (LaurentSeries k) {fun i => (v i : LaurentSeries k)}
  obtain ⟨hb, ht, hr, ho⟩ := axis_order D hD W hs
  have he := stable_saturate D (W := W) hw
  refine ⟨D, x, W, p, hD, hx, hp, hw, hs, htop, hb, ht, ho,
    fun ⟨⟩ => ⟨W (), hr, rfl⟩, he, ?_, ?_⟩
  · rw [he]
    exact fun _ => rfl
  · intro hz
    have h : Submodule.span (LaurentSeries k) (D.Z (integralPart ∘ W) () :
        Set (Fin 2 → LaurentSeries k)) = W () := (Z_span D () W).trans (hw ()).symm
    rw [hz, Submodule.bot_coe, Submodule.span_singleton_eq_bot.mpr rfl] at h
    exact hb (unitTuple_eq W ⊥ h.symm)

/-- Paper: Complete Example IV.2.4.5.2, p. 423. Both behaviours occur on
the specified affine plane. -/
theorem jump_locus_nontrivial : jumpLocus.Nonempty ∧ jumpLocusᶜ.Nonempty := by
  have h := jump_not_locally_closed.2.2.2
  constructor
  · by_contra he
    exact h ((Set.not_nonempty_iff_eq_empty.mp he).symm ▸ isClosed_empty.isLocallyClosed)
  · by_contra he
    have hu : jumpLocus = Set.univ := Set.eq_univ_of_forall fun x =>
      Classical.byContradiction fun hx => he ⟨x, hx⟩
    rw [hu] at h
    exact h isClosed_univ.isLocallyClosed
end Jump

end Masullo.PartIV.Shtukas
