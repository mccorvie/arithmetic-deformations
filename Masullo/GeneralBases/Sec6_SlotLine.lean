module

public import Masullo.GeneralBases.Sec3a
public import Masullo.GeneralBases.Sec4_Contraction

/-! A PD polynomial line over an affine thickening, with the joint factorial
truncation. We use its mapping property also with different source and target
precisions. The construction follows the private polynomial construction in §3. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open DividedPowers

/-- The bound at precision n+1. -/
@[expose] public def Bound (X : Cris S) (n : ℕ) : Prop :=
  (pdSystem X.B.dividedPowers).level (n+1) = ⊥

/-- Increasing the precision preserves the vanishing condition. -/
public theorem Bound.mono {X : Cris S} {n m : ℕ} (h : Bound X n) (hn : n ≤ m) :
    Bound X m :=
  le_bot_iff.mp (((pdSystem X.B.dividedPowers).anti (Nat.succ_le_succ hn)).trans_eq h)

/-- A truncated line represents the choice of a single element of the PD ideal.
The quotient description lets us integrate its coefficients. -/
public structure Line (X : Cris S) (n : ℕ) where
  Y : Cris S
  incl : X ⟶ Y
  t : Y.B
  mem : t ∈ Y.B.ideal
  bound : Bound Y n
  lift : ∀ {Z : Cris S} (f : X ⟶ Z), Bound Z n → ∀ z : Z.B, z ∈ Z.B.ideal →
    ∃! g : Y ⟶ Z, incl ≫ g = f ∧ g.hom t = z
  quot : PDPoly X.B 1 →+* Y.B
  onto : Function.Surjective quot
  coeff : ∀ x, quot (algebraMap X.B (PDPoly X.B 1) x) = incl.hom x
  basis : ∀ k, quot (PDPoly.lineBasis X.B k) = Y.B.dividedPowers.dpow k t
  ker : RingHom.ker quot = PDPoly.Mixed.jointLevel X.B 1 (n+1)

section

private theorem polynomialPowers_extend (D : DividedPowerRing.{u}) (d : ℕ)
    {J : Ideal D} (ε : DividedPowers J) (hD : D.dividedPowers.IsDPMorphism ε (RingHom.id D)) :
    let E := DividedPowerRing.of D J ε
    (dividedPowerPolynomialDividedPowers D (Fin d)).IsDPMorphism
      (dividedPowerPolynomialDividedPowers E (Fin d)) (RingHom.id _) := by
  intro E
  let δ := dividedPowerPolynomialDividedPowers D (Fin d)
  let δ' := dividedPowerPolynomialDividedPowers E (Fin d)
  let W := DividedPowerAlgebra D (Fin d →₀ D)
  let f := algebraMap D W
  have hle : D.ideal ≤ J := by simpa only [Ideal.map_id] using hD.ideal_comp
  have hvar (B : DividedPowerRing.{u}) (i : Fin d) (n : ℕ) :
      (dividedPowerPolynomialDividedPowers B (Fin d)).dpow n
          (DividedPowerAlgebra.dp B 1 (Finsupp.single i 1)) =
        DividedPowerAlgebra.dp B n (Finsupp.single i 1) :=
    dividedPowerPolynomialDividedPowers_dpow_variable B (Fin d) i n
  apply IsDPMorphism.on_span δ δ' (span_union_eq_dividedPowerPolynomialIdeal D.ideal (Fin d))
  · rintro _ (⟨a, ha, rfl⟩ | ⟨j, i, hj, rfl⟩)
    · exact coefficient_mem_polynomialIdeal E (hle ha)
    · exact augIdeal_le_dividedPowerPolynomialIdeal J (Fin d) (DividedPowerAlgebra.dp_mem_augIdeal hj _)
  · intro n x hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨j, i, hj, rfl⟩
    · have hc := dividedPowerPolynomialCoefficient_isDPMorphism D (Fin d)
      have hc' := dividedPowerPolynomialCoefficient_isDPMorphism E (Fin d)
      exact (hc.dpow_comp (n := n) a ha).trans
        ((congrArg f (hD.dpow_comp a ha).symm).trans (hc'.dpow_comp a (hle ha)).symm)
    · exact (dpow_dp_single_of_dpow_variable D (Fin d) δ (hvar D) n j i hj).trans
        (dpow_dp_single_of_dpow_variable E (Fin d) δ' (hvar E) n j i hj).symm

private theorem polyCompatible (D : DividedPowerRing.{u}) (d : ℕ) (a : A →+* D)
    (h : Crystalline.DividedPowerRing.IsCompatible A D a) :
    let W := dividedPowerPolynomialDividedPowerRing D (Fin d)
    Crystalline.DividedPowerRing.IsCompatible A W ((algebraMap D (PDPoly D d)).comp a) := by
  intro W
  obtain ⟨ε, hA, hD⟩ := h
  let E := DividedPowerRing.of D (D.ideal + A.ideal.map a) ε
  let f := algebraMap D (DividedPowerAlgebra D (Fin d →₀ D))
  have he : dividedPowerPolynomialIdeal D.ideal (Fin d) + A.ideal.map (f.comp a) =
      dividedPowerPolynomialIdeal E.ideal (Fin d) := by
    change (D.ideal.map f + dividedPowerPolynomialPositiveIdeal D (Fin d)) + A.ideal.map (f.comp a) =
      (D.ideal + A.ideal.map a).map f + dividedPowerPolynomialPositiveIdeal D (Fin d)
    simp only [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map, sup_right_comm]
  show ∃ γ : DividedPowers (dividedPowerPolynomialIdeal D.ideal (Fin d) + A.ideal.map (f.comp a)),
    A.dividedPowers.IsDPMorphism γ (f.comp a) ∧
      (dividedPowerPolynomialDividedPowers D (Fin d)).IsDPMorphism γ (RingHom.id _)
  rw [he]
  exact ⟨_, (dividedPowerPolynomialCoefficient_isDPMorphism E (Fin d)).comp _ hA,
    polynomialPowers_extend D d ε hD⟩

private theorem polynomialAug_ker {R C : Type*} [CommRing R] [CommRing C]
    (f : R →+* C) (d : ℕ) :
    let e := (dividedPowerPolynomialAugmentation R (Fin d)).toRingHom
    RingHom.ker (f.comp e) = dividedPowerPolynomialIdeal (RingHom.ker f) (Fin d) := by
  intro e
  let i := algebraMap R (DividedPowerAlgebra R (Fin d →₀ R))
  have hi (a : R) : e (i a) = a := (dividedPowerPolynomialAugmentation R (Fin d)).commutes a
  change _ = (RingHom.ker f).map i + RingHom.ker e
  rw [Ideal.add_eq_sup]
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · have hx' : e x ∈ RingHom.ker f := hx
    have ht : x - i (e x) ∈ RingHom.ker e := RingHom.mem_ker.mpr (by rw [map_sub, hi, sub_self])
    exact Submodule.mem_sup.mpr ⟨i (e x), Ideal.mem_map_of_mem _ hx', _, ht, add_sub_cancel _ _⟩
  · exact Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (RingHom.mem_ker.mpr (by
      change f (e (i x)) = 0
      rw [hi]; exact hx))
  · exact fun x hx ↦ RingHom.mem_ker.mpr ((congrArg f (RingHom.mem_ker.mp hx)).trans f.map_zero)

end

section Diagonal

/-- The truncated polynomial thickening over any object, with joint powers
on the coefficient ideal and the new variables. -/
private def diagonal (X : Cris S) (d : ℕ) (m n : ℕ+) : Cris S :=
  let W := dividedPowerPolynomialDividedPowerRing X.B (Fin d)
  let K := truncationIdeal W m n
  let hK := truncationIdeal_isSubDPIdeal W m n
  let hInf : W.dividedPowers.IsSubDPIdeal (K ⊓ W.ideal) := (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let Q := DividedPowerRing.of (W ⧸ K) (W.ideal.map (Ideal.Quotient.mk K))
    (DividedPowers.Quotient.dividedPowers W.dividedPowers hInf)
  let q := Ideal.Quotient.mk K
  let hq : W.dividedPowers.IsDPMorphism Q.dividedPowers q :=
    DividedPowers.Quotient.isDPMorphism W.dividedPowers hInf
  let i : X.B →+* W := algebraMap X.B (PDPoly X.B d)
  let e : W →+* X.B := (dividedPowerPolynomialAugmentation X.B (Fin d)).toRingHom
  let a := algebraMap A X.B
  let v := X.augmentation.toRingHom.comp e
  have hv : RingHom.ker v = W.ideal :=
    (polynomialAug_ker X.augmentation.toRingHom d).trans
      (congrArg (dividedPowerPolynomialIdeal · (Fin d)) X.ker_eq)
  let hK0 : ∀ x ∈ K, v x = 0 := fun _ hx ↦ RingHom.mem_ker.mp (hv.symm ▸ hK.isSubideal hx)
  let aug := Ideal.Quotient.lift K v hK0
  let : Algebra A Q := ((q.comp i).comp a).toAlgebra
  let D : CompatibleTarget A a (⊥ : Ideal X.B) := {
    object := W, map := i, carries := by rw [Ideal.map_bot]; exact bot_le
    compat := polyCompatible X.B d a X.compatible }
  { B := Q
    compatible := CompatibleTarget.quotient_compatible A a ⊥ D K hK.isSubideal _ hq
    augmentation := { __ := aug
                      commutes' := fun b ↦ (congrArg X.augmentation
                        ((dividedPowerPolynomialAugmentation X.B (Fin d)).commutes (a b))).trans
                        (X.augmentation.commutes b) }
    surjective := fun r ↦ by
      obtain ⟨b, hb⟩ := X.surjective r
      exact ⟨q (i b), (congrArg X.augmentation
        ((dividedPowerPolynomialAugmentation X.B (Fin d)).commutes b)).trans hb⟩
    ker_eq := (Ideal.ker_quotient_lift v hK0).trans (congrArg (Ideal.map q) hv)
    bounded := ⟨m, n, by
      have hk : (((m : ℕ) : W) • W.dividedPowers.pdFiltration n).map q = ⊥ := Ideal.map_quotient_self K
      rw [Ideal.map_pointwise_smul, map_natCast, hq.map_pdFiltration_eq (show W.ideal.map q = Q.ideal from rfl) n] at hk
      exact hk⟩ }

private def polynomialQuot (X : Cris S) (d : ℕ) (m n : ℕ+) :
    PDPoly X.B d →+* (diagonal X d m n).B :=
  Ideal.Quotient.mk (truncationIdeal (dividedPowerPolynomialDividedPowerRing X.B (Fin d)) m n)

private theorem polynomialQuot_pd (X : Cris S) (d : ℕ) (m n : ℕ+) :
    (dividedPowerPolynomialDividedPowers X.B (Fin d)).IsDPMorphism
      (diagonal X d m n).B.dividedPowers (polynomialQuot X d m n) := by
  let W := dividedPowerPolynomialDividedPowerRing X.B (Fin d)
  let hK := truncationIdeal_isSubDPIdeal W m n
  exact DividedPowers.Quotient.isDPMorphism W.dividedPowers ((inf_eq_left.mpr hK.isSubideal).symm ▸ hK)

private def coefficientArrow (X : Cris S) (d : ℕ) (m n : ℕ+) : X ⟶ diagonal X d m n :=
  let i := algebraMap X.B (PDPoly X.B d)
  let p := polynomialQuot X d m n
  { hom := { __ := p.comp i, commutes' := fun _ ↦ rfl }
    pd := (polynomialQuot_pd X d m n).comp _ (dividedPowerPolynomialCoefficient_isDPMorphism X.B (Fin d))
    «over» := AlgHom.ext fun x ↦ congrArg X.augmentation
      ((dividedPowerPolynomialAugmentation X.B (Fin d)).commutes x) }

private def differenceVar (X : Cris S) (d : ℕ) (m n : ℕ+) (i : Fin d) : (diagonal X d m n).B.ideal :=
  ⟨polynomialQuot X d m n (dividedPowerPolynomialVariable X.B i),
    (polynomialQuot_pd X d m n).ideal_comp (Ideal.mem_map_of_mem _ (variable_mem_polynomialIdeal X.B i))⟩

end Diagonal

section Maps

private theorem diagonalBound (X : Cris S) (d : ℕ) (m n : ℕ+) :
    let Y := diagonal X d m n
    ((m : ℕ) : Y.B) • Y.B.dividedPowers.pdFiltration n = ⊥ := by
  intro Y
  let W := dividedPowerPolynomialDividedPowerRing X.B (Fin d)
  let p : W →+* Y.B := polynomialQuot X d m n
  have hp : W.dividedPowers.IsDPMorphism Y.B.dividedPowers p := polynomialQuot_pd X d m n
  have hk : (((m : ℕ) : W) • W.dividedPowers.pdFiltration n).map p = ⊥ :=
    Ideal.map_quotient_self (truncationIdeal W m n)
  rw [Ideal.map_pointwise_smul, map_natCast, hp.map_pdFiltration_eq (show W.ideal.map p = Y.B.ideal from rfl) n] at hk
  exact hk

private theorem over_of_agree {X Y Z : Cris S} (i : X ⟶ Y) (f : X ⟶ Z)
    (g : Y.B →ₐ[A] Z.B) (hpd : Y.B.dividedPowers.IsDPMorphism Z.B.dividedPowers g.toRingHom)
    (h : ∀ b, g (i.hom b) = f.hom b) : Z.augmentation.comp g = Y.augmentation := by
  ext y
  obtain ⟨b, hb⟩ := X.surjective (Y.augmentation y)
  have hi : Y.augmentation (i.hom b) = Y.augmentation y := (AlgHom.congr_fun i.over b).trans hb
  have hy : y - i.hom b ∈ Y.B.ideal := Y.ker_eq ▸ RingHom.mem_ker.mpr
    ((Y.augmentation.map_sub _ _).trans (sub_eq_zero.mpr hi.symm))
  have hz := hpd.ideal_comp (Ideal.mem_map_of_mem g.toRingHom hy)
  have h0 : Z.augmentation (g (y - i.hom b)) = 0 := RingHom.mem_ker.mp (Z.ker_eq.symm ▸ hz)
  rw [map_sub, map_sub, h, sub_eq_zero] at h0
  exact h0.trans ((AlgHom.congr_fun f.over b).trans hb)

/-- At equal truncation, the joint polynomial object represents a map from
the coefficient thickening together with an arbitrary tuple of ideal elements. -/
private theorem diagonalLift {X Z : Cris S} (f : X ⟶ Z) (d : ℕ) (m n : ℕ+)
    (hZ : ((m : ℕ) : Z.B) • Z.B.dividedPowers.pdFiltration n = ⊥)
    (z : Fin d → Z.B.ideal) :
    ∃! g : diagonal X d m n ⟶ Z, coefficientArrow X d m n ≫ g = f ∧
      ∀ j, g.hom (differenceVar X d m n j) = z j := by
  let W := dividedPowerPolynomialDividedPowerRing X.B (Fin d)
  let Y := diagonal X d m n
  let p : W →+* Y.B := polynomialQuot X d m n
  let i := coefficientArrow X d m n
  let a := DPMorphism.mk' f.pd
  let K := truncationIdeal W m n
  obtain ⟨b, ⟨hba, hbz⟩, hbu⟩ := existsUnique_dPMorphism_from_dividedPowerPolynomial X.B (Fin d) Z.B a z
  let v : W →+* Z.B := b.toRingHom
  have hb : W.dividedPowers.IsDPMorphism Z.B.dividedPowers v := b.isDPMorphism
  have hK : K.map v ≤ ⊥ := by
    change (((m : ℕ) : W) • W.dividedPowers.pdFiltration n).map v ≤ ⊥
    rw [Ideal.map_pointwise_smul, map_natCast, ← hZ]
    exact smul_mono_right _ (hb.map_pdFiltration_le n)
  let g := Ideal.Quotient.lift K v fun x hx ↦ Ideal.mem_bot.mp (hK (Ideal.mem_map_of_mem _ hx))
  have hg (x : W) : g (p x) = b x := rfl
  have hgi (x : X.B) : g (i.hom x) = f.hom x :=
    congrArg (fun v : DPMorphism X.B.dividedPowers Z.B.dividedPowers ↦ v x) hba
  let g' : Y.B →ₐ[A] Z.B := { __ := g, commutes' := fun c ↦ (hgi (algebraMap A X.B c)).trans (f.hom.commutes c) }
  have hg' : Y.B.dividedPowers.IsDPMorphism Z.B.dividedPowers g'.toRingHom :=
    IsDPMorphism.of_comp _ _ _ p g rfl (polynomialQuot_pd X d m n) hb
  let G : Y ⟶ Z := ⟨g', hg', over_of_agree i f g' hg' hgi⟩
  refine ⟨G, ⟨Cris.Hom.ext (AlgHom.ext hgi), hbz⟩, ?_⟩
  rintro g₂ ⟨h₂, hv⟩
  let b₂ := DPMorphism.mk' (g₂.pd.comp _ (polynomialQuot_pd X d m n))
  have h₂a : b₂.comp (dividedPowerPolynomialCoefficientDPMorphism X.B (Fin d)) = a :=
    DPMorphism.ext (funext fun x ↦ congrArg (fun u : X ⟶ Z ↦ u.hom x) h₂)
  have he := hbu b₂ ⟨h₂a, hv⟩
  apply Cris.Hom.ext
  apply AlgHom.ext
  intro x
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
  exact congrArg (fun u : DPMorphism W.dividedPowers Z.B.dividedPowers ↦ u w) he

end Maps

/-- Existence by truncating the joint polynomial divided powers. -/
public theorem line_exists (X : Cris S) (n : ℕ) : Nonempty (Line X n) := by
  let a : ℕ+ := ⟨(n+1).factorial, Nat.factorial_pos _⟩
  let b : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
  let t := differenceVar X 1 a b 0
  let K := truncationIdeal (dividedPowerPolynomialDividedPowerRing X.B (Fin 1)) a b
  refine ⟨⟨diagonal X 1 a b, coefficientArrow X 1 a b, t, t.property,
    diagonalBound X 1 a b, ?_, polynomialQuot X 1 a b, Ideal.Quotient.mk_surjective (I := K),
    fun _ ↦ rfl, ?_, Ideal.mk_ker (I := K)⟩⟩
  · intro Z f h z hz
    let v : Fin 1 → Z.B.ideal := fun _ ↦ ⟨z,hz⟩
    obtain ⟨g, ⟨hi,hg⟩,hu⟩ := diagonalLift f 1 a b h v
    exact ⟨g, ⟨hi,hg 0⟩, fun g' hg' ↦ hu _ ⟨hg'.1, fun j ↦ by
      rw [Subsingleton.elim j 0]; exact hg'.2⟩⟩
  · intro k
    refine (congrArg (polynomialQuot X 1 a b) ((PDPoly.lineBasis_apply X.B k).trans
      ((PDPoly.dpow_X X.B 1 k 0).trans
        (dividedPowerPolynomialDividedPowers_dpow_variable X.B (Fin 1) 0 k).symm))).trans ?_
    exact (polynomialQuot_pd X 1 a b).map_dpow (variable_mem_polynomialIdeal X.B 0)

end Masullo.Slot
