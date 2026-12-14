module

public import Masullo.GeneralBases.Sec3b
public import Masullo.GeneralBases.Sec2a
import Masullo.GeneralBases.Sec3_Imports

/-! # The equivalence between affine crystals and systems with connection

GB v1, §3 and ADI v1, Appendix A.3. The forward functor is specified by
evaluation at the factorial quotients and the first-order connection there.
-/

public section
noncomputable section
namespace Masullo
open CategoryTheory Opposite
open scoped TensorProduct Classical

universe u

section Equivalence
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S}

/-- Paper: GB Proposition 3.2.8, p. 13. The objects on the module side for
a fixed smooth presentation and a choice of étale parameters. -/
structure CrystalMIC (q : T.Frame) where
  system : T.ModuleSystem
  connection : Connection system
  cartesian : connection.IsCartesian
  integrable : connection.IsIntegrable q
  quasiNilpotent : connection.IsPDQuasiNilpotent q

/-- Paper: GB Definition 3.2.6, p. 12. A horizontal map consists of a linear map
on the limit and finite linear maps inducing it. For cartesian connections,
the projections exhaust the finite modules, so the last condition is precisely
horizontality for each finite connection. Also ADI Definition A.3.2.11, p. 112. -/
@[ext] structure Connection.Hom {M N : T.ModuleSystem} (c : Connection M) (c' : Connection N) where
  hom : M.limit →ₗ[T.CompletedRing] N.limit
  app : ∀ r, M.level r →ₗ[(T.fiber r).B] N.level r
  commutes : ∀ r m, app r (M.proj r m) = N.proj r (hom m)
  horizontal : ∀ r m, (app r).rTensor (T.fiber r).Omega (c.eval r m) = c'.eval r (hom m)

namespace CrystalMIC
variable {q : T.Frame}

/-- Paper: ADI Definition A.3.2.11, p. 112. Identity and composition act on
the limit and on every finite component by identity and composition of linear maps. -/
instance instCategory : Category (CrystalMIC q) where
  Hom X Y := Connection.Hom X.connection Y.connection
  id _ := { hom := LinearMap.id, app := fun _ ↦ LinearMap.id,
            commutes := fun _ _ ↦ rfl, horizontal := fun _ _ ↦ LinearMap.rTensor_id_apply .. }
  comp f g := {
    hom := g.hom.comp f.hom
    app := fun r ↦ (g.app r).comp (f.app r)
    commutes := fun r m ↦ (congrArg (g.app r) (f.commutes r m)).trans (g.commutes r _)
    horizontal := fun r m ↦ by
      rw [LinearMap.rTensor_comp_apply, f.horizontal, g.horizontal, LinearMap.comp_apply] }
  id_comp _ := Connection.Hom.ext rfl rfl
  comp_id _ := Connection.Hom.ext rfl rfl
  assoc _ _ _ := Connection.Hom.ext rfl rfl

/-- Paper: ADI Definition A.3.2.11, p. 112. Surjectivity of every projection
makes the finite components unique for the given map on limits. -/
theorem hom_ext_limit {X Y : CrystalMIC q} (f g : X ⟶ Y) (h : f.hom = g.hom) :
    f = g := by
  apply Connection.Hom.ext h
  funext r
  ext x
  obtain ⟨m, rfl⟩ := X.system.proj_surjective r x
  rw [f.commutes, g.commutes, h]

end CrystalMIC

/-- Paper: GB §3.2, p. 10. The adjacent quotient map is a morphism of augmented
PD thickenings, hence any crystal can be evaluated on it. -/
theorem CrystalPresentation.exists_fiberArrow (T : CrystalPresentation S) (r : ℕ) :
    ∃ f : T.fiber (r+1) ⟶ T.fiber r, f.hom.toRingHom = T.ringStep r := by
  let k (n : ℕ) : ℕ+ := ⟨(n+1).factorial, Nat.factorial_pos _⟩
  let n (j : ℕ) : ℕ+ := ⟨j+1, Nat.zero_lt_succ _⟩
  let J := RingHom.ker T.π.toRingHom
  let X := T.fiber (r+1)
  let Y := T.fiber r
  let g := T.ringStep r
  let p (j : ℕ) := Ideal.Quotient.mk (T.filtration.level (j+1))
  have hstep : g.comp (p (r+1)) = p r := by
    exact RingHom.ext fun _ ↦ rfl
  have hparam : g.comp (T.parameterMap (r+1)) = T.parameterMap r := by
    exact (RingHom.comp_assoc T.envelope.map (p (r+1)) g).symm.trans
      (congrArg (fun f ↦ f.comp T.envelope.map) hstep)
  have hdp (j : ℕ) : T.envelope.object.dividedPowers.IsDPMorphism
      (T.fiber j).B.dividedPowers (p j) :=
    truncatedCompatibleEnvelope_isDPMorphism A (algebraMap A T.P) J (k j) (n j)
  have hpd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers g :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ rfl (hdp (r+1)) (hstep.symm ▸ hdp r)
  let gAlg : X.B →ₐ[A] Y.B :=
    { __ := g
      commutes' := fun a ↦ DFunLike.congr_fun hparam (algebraMap A T.P a) }
  have haug (j : ℕ) (t : T.P) : (T.fiber j).augmentation (T.parameterMap j t) = T.π t :=
    DFunLike.congr_fun
      (Cris.presentation_augmentation S T.π T.surjective (k j) (n j)).choose_spec.1 t
  refine ⟨⟨gAlg, hpd, ?_⟩, rfl⟩
  ext x
  obtain ⟨t, ht⟩ := T.surjective (X.augmentation x)
  have hz : x - T.parameterMap (r+1) t ∈ X.B.ideal := by
    rw [← X.ker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, haug, ht, sub_self]
  have hy := hpd.ideal_comp (Ideal.mem_map_of_mem g hz)
  have hgt : g (T.parameterMap (r+1) t) = T.parameterMap r t :=
    DFunLike.congr_fun hparam t
  rw [← Y.ker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, map_sub, hgt, haug, ht, sub_eq_zero] at hy
  exact hy

end Equivalence

/-! ### Taylor transport for GB Proposition 3.2.8

We use the joint divided power polynomial thickening over an arbitrary object of the
site. Iterated square-zero extensions extract its Taylor coefficients. Reducing by
the level factorial allows extraction in every degree at that same level. Without
reduction we use higher levels for the finitely many low degrees that matter.

For the converse, Taylor transport identifies the universal semilinear maps for
different lifts to the presentation. This gives the crystal and its base changes.
-/

namespace CrystalTransport
open scoped Pointwise

section Chart
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
variable {T : CrystalPresentation S}

/-- Formal unramifiedness plus finite generation gives uniqueness even when
the ideal of the thickening is only locally nilpotent. -/

private theorem nilLift_unique {P B C : Type*} [CommRing P] [CommRing B] [CommRing C]
    [Algebra P B] [Algebra P C] [Algebra.FiniteType P B] [Algebra.FormallyUnramified P B]
    (I : Ideal C) (hn : Ideal.IsLocallyNilpotent I) {f g : B →ₐ[P] C}
    (h : ∀ b, f b - g b ∈ I) : f = g := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := P) (A := B)
  let D := (fun b ↦ f b - g b) '' (s : Set B)
  let J := Ideal.span D
  have hJ : IsNilpotent J := isNilpotent_of_fg hn
    (Ideal.span_le.mpr (by rintro _ ⟨b, _, rfl⟩; exact h b))
    (Submodule.fg_span (s.finite_toSet.image _))
  apply Algebra.FormallyUnramified.ext J hJ
  have heq : (Ideal.Quotient.mkₐ P J).comp f = (Ideal.Quotient.mkₐ P J).comp g := by
    refine AlgHom.ext_of_adjoin_eq_top hs (fun b hb ↦ ?_)
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨b, hb, rfl⟩)
  exact AlgHom.congr_fun heq

/-- Prescribing lifts of the étale coordinates gives a unique lift of the
entire presenting algebra on any crystalline thickening. -/

private theorem coordinateLift (q : T.Frame) (X : Cris S) (v : Fin q.dim → X.B)
    (hv : ∀ i, X.augmentation (v i) = T.π (q.coord i)) :
    ∃! f : T.P →ₐ[A] X.B, X.augmentation.comp f = T.π ∧ ∀ j, f (q.coord j) = v j := by
  let C := MvPolynomial (Fin q.dim) A
  let p := MvPolynomial.aeval (R := A) q.coord
  let h := MvPolynomial.aeval (R := A) v
  let : Algebra C T.P := p.toRingHom.toAlgebra
  let : Algebra C X.B := h.toRingHom.toAlgebra
  let : Algebra.Etale C T.P := q.etale
  have he : X.augmentation.comp h = T.π.comp p := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, h, p, MvPolynomial.aeval_X, hv]
  let I := RingHom.ker X.augmentation.toRingHom
  have hn : Ideal.IsLocallyNilpotent I := by
    rw [show I = X.B.ideal from X.ker_eq]
    obtain ⟨m, n, hb⟩ := X.bounded
    exact fun x hx ↦ ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot X.B.dividedPowers
      m.pos n.pos hb x hx⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective X.surjective
  let g : T.P →ₐ[C] X.B ⧸ I := {
    __ := (e.symm.toAlgHom.comp T.π).toRingHom
    commutes' := fun c ↦ e.injective (by
      change e (e.symm (T.π (p c))) = e (Ideal.Quotient.mk I (h c))
      exact (e.apply_symm_apply _).trans ((AlgHom.congr_fun he c).symm.trans
        (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective (h c)).symm)) }
  obtain ⟨l, hl⟩ := main_theorem07K4 C T.P X.B I hn g
  let f : T.P →ₐ[A] X.B := {
    __ := l.toRingHom
    commutes' := fun a ↦ (congrArg l (MvPolynomial.aeval_C q.coord a).symm).trans
      ((l.commutes (MvPolynomial.C a)).trans (MvPolynomial.aeval_C v a)) }
  have hf : X.augmentation.comp f = T.π := AlgHom.ext fun x ↦
    (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective (f x)).symm.trans
      ((congrArg e (AlgHom.congr_fun hl x)).trans (e.apply_symm_apply _))
  refine ⟨f, ⟨hf, fun j ↦ (congrArg l (MvPolynomial.aeval_X q.coord j).symm).trans
    ((l.commutes (MvPolynomial.X j)).trans (MvPolynomial.aeval_X v j))⟩, ?_⟩
  intro f' hf'
  have hp : f'.comp p = h := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, h, p, MvPolynomial.aeval_X, hf'.2]
  let l' : T.P →ₐ[C] X.B := { __ := f'.toRingHom, commutes' := AlgHom.congr_fun hp }
  have hl' : l' = l := nilLift_unique I hn fun b ↦ by
    apply RingHom.mem_ker.mpr
    exact (X.augmentation.map_sub _ _).trans
      (sub_eq_zero.mpr ((AlgHom.congr_fun hf'.1 b).trans (AlgHom.congr_fun hf b).symm))
  exact AlgHom.ext fun x ↦ congrArg (fun z : T.P →ₐ[C] X.B ↦ z x) hl'

end Chart

section Polynomial
open DividedPowers
variable {A : DividedPowerRing.{u}}

/-- Extending the powers on the coefficient ideal also extends the joint
powers on the polynomial algebra. -/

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

end Polynomial

section Diagonal
open DividedPowers
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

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
open DividedPowers
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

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

section CoordinateArrows
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem factor_at_level (T : CrystalPresentation S) (r : ℕ) (X : Cris S)
    (hb : (((r+1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (r+1) = ⊥)
    (f : T.P →ₐ[A] X.B) (hf : X.augmentation.comp f = T.π) :
    ∃! h : T.fiber r ⟶ X, h.hom.toRingHom.comp (T.parameterMap r) = f.toRingHom := by
  let m : ℕ+ := ⟨(r+1).factorial, Nat.factorial_pos _⟩
  let n : ℕ+ := ⟨r+1, Nat.zero_lt_succ _⟩
  let J := RingHom.ker T.π.toRingHom
  let U : CompatibleTarget A (algebraMap A T.P) J := {
    object := X.B
    map := f.toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx => by
      rw [← X.ker_eq]
      exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hf x).trans (RingHom.mem_ker.mp hx))
    compat := f.comp_algebraMap ▸ X.compatible }
  obtain ⟨g, hg, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A _ J m n U hb
  let g' : (T.fiber r).B →ₐ[A] X.B :=
    { __ := g
      commutes' := fun a => (DFunLike.congr_fun hg.1 (algebraMap A T.P a)).trans (f.commutes a) }
  let Y := T.fiber r
  have haug (t : T.P) : Y.augmentation (T.parameterMap r t) = T.π t :=
    DFunLike.congr_fun (Cris.presentation_augmentation S T.π T.surjective m n).choose_spec.1 t
  have hover : X.augmentation.comp g' = Y.augmentation := by
    ext y
    obtain ⟨t, ht⟩ := T.surjective (Y.augmentation y)
    have hz : y - T.parameterMap r t ∈ Y.B.ideal := by
      rw [← Y.ker_eq]
      apply RingHom.mem_ker.mpr
      change Y.augmentation (y - T.parameterMap r t) = 0
      rw [map_sub Y.augmentation, haug, ht, sub_self]
    have hz' := hg.2.ideal_comp (Ideal.mem_map_of_mem g hz)
    have hh : X.augmentation (g' (y - T.parameterMap r t)) = 0 :=
      RingHom.mem_ker.mp (X.ker_eq.symm ▸ hz')
    have he : g' (T.parameterMap r t) = f t := DFunLike.congr_fun hg.1 t
    rw [map_sub g', map_sub X.augmentation, he, show X.augmentation (f t) = T.π t from AlgHom.congr_fun hf t, ht,
      sub_eq_zero] at hh
    exact hh
  refine ⟨⟨g', hg.2, hover⟩, hg.1, fun h hh => ?_⟩
  exact Cris.Hom.ext (AlgHom.toRingHom_injective (huniq h.hom.toRingHom ⟨hh, h.pd⟩))

private theorem fiberCoordinateLift (T : CrystalPresentation S) (q : T.Frame) (r : ℕ) (Z : Cris S)
    (hZ : (((r+1).factorial : ℕ) : Z.B) • Z.B.dividedPowers.pdFiltration (r+1) = ⊥)
    (v : Fin q.dim → Z.B) (hv : ∀ j, Z.augmentation (v j) = T.π (q.coord j)) :
    ∃! g : T.fiber r ⟶ Z, ∀ j, g.hom (T.parameterMap r (q.coord j)) = v j := by
  obtain ⟨f, ⟨hf, hfq⟩, hfu⟩ := coordinateLift q Z v hv
  obtain ⟨g, hg, hgu⟩ := factor_at_level T r Z hZ f hf
  refine ⟨g, fun j ↦ (DFunLike.congr_fun hg (q.coord j)).trans (hfq j), fun g' hg' ↦ hgu g' ?_⟩
  let p : T.P →ₐ[A] (T.fiber r).B := { __ := T.parameterMap r, commutes' := fun _ ↦ rfl }
  have hau : (T.fiber r).augmentation.comp p = T.π :=
    AlgHom.ext fun t ↦ DFunLike.congr_fun (Cris.presentation_augmentation S T.π T.surjective
      ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, r.succ_pos⟩).choose_spec.1 t
  exact congrArg AlgHom.toRingHom (hfu (g'.hom.comp p) ⟨by rw [← AlgHom.comp_assoc, g'.over, hau], hg'⟩)

private theorem arrow_ext_coordinates (T : CrystalPresentation S) (q : T.Frame) (r : ℕ) {Z : Cris S}
    (hZ : (((r+1).factorial : ℕ) : Z.B) • Z.B.dividedPowers.pdFiltration (r+1) = ⊥)
    (f g : T.fiber r ⟶ Z)
    (h : ∀ j, f.hom (T.parameterMap r (q.coord j)) = g.hom (T.parameterMap r (q.coord j))) :
    f = g := by
  let v (j : Fin q.dim) := g.hom (T.parameterMap r (q.coord j))
  have hv (j) : Z.augmentation (v j) = T.π (q.coord j) :=
    (AlgHom.congr_fun g.over _).trans (DFunLike.congr_fun (Cris.presentation_augmentation S T.π T.surjective
      ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, r.succ_pos⟩).choose_spec.1 (q.coord j))
  exact (fiberCoordinateLift T q r Z hZ v hv).unique h (fun _ ↦ rfl)

end CoordinateArrows

section Reduction
variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

private def multiples (m : ℕ) : Submodule R V := LinearMap.range (m • (LinearMap.id : V →ₗ[R] V))
variable {V}

private theorem mod_kills (m : ℕ) (x : V ⧸ multiples R V m) : m • x = 0 := by
  obtain ⟨v, rfl⟩ := (multiples R V m).mkQ_surjective x
  rw [← map_nsmul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩

variable {W : Type*} [AddCommGroup W] (B : Type*) [CommRing B] [Module B W]

private def modMap (m : ℕ) (a : V →+ W) : (V ⧸ multiples R V m) →+ W ⧸ multiples B W m :=
  QuotientAddGroup.map _ _ a (by
    rintro x ⟨v, rfl⟩
    exact ⟨a v, (map_nsmul a m v).symm⟩)

private def modEquiv (m : ℕ) (e : V ≃+ W) : (V ⧸ multiples R V m) ≃+ W ⧸ multiples B W m where
  __ := modMap R B m e.toAddMonoidHom
  invFun := modMap B R m e.symm.toAddMonoidHom
  left_inv x := by
    obtain ⟨v, rfl⟩ := (multiples R V m).mkQ_surjective x
    exact congrArg (multiples R V m).mkQ (e.symm_apply_apply v)
  right_inv x := by
    obtain ⟨w, rfl⟩ := (multiples B W m).mkQ_surjective x
    exact congrArg (multiples B W m).mkQ (e.apply_symm_apply w)

private theorem tensorReduction (m : ℕ) {U : Type*} [AddCommGroup U] [Module R U] :
    ∃ e : (V ⊗[R] U ⧸ multiples R (V ⊗[R] U) m) ≃ₗ[R] (V ⧸ multiples R V m) ⊗[R] U,
      ∀ v u, e ((multiples R _ m).mkQ (v ⊗ₜ[R] u)) = (multiples R V m).mkQ v ⊗ₜ[R] u := by
  let N := multiples R V m
  let f := N.mkQ.rTensor U
  have he : f.ker = multiples R _ m := by
    rw [show f.ker = _ from rTensor_mkQ U N]
    let h := m • (LinearMap.id : V →ₗ[R] V)
    rw [show N = h.range from rfl, ← LinearMap.rTensor_range]
    have hh : h.rTensor U = m • LinearMap.id := by
      change (LinearMap.rTensorHom U) (m • (LinearMap.id : V →ₗ[R] V)) = _
      rw [map_nsmul]
      exact congrArg (m • ·) (LinearMap.rTensor_id U V)
    rw [hh]
    rfl
  have hs : Function.Surjective f := LinearMap.rTensor_surjective U N.mkQ_surjective
  refine ⟨(Submodule.quotEquivOfEq _ _ he.symm).trans (f.quotKerEquivOfSurjective hs), ?_⟩
  exact fun _ _ ↦ rfl

end Reduction

section ReducedCrystal
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
variable (F : Crystal S)

/-- Evaluation of the crystal after reduction by an integer. -/

private def reduced (m : ℕ) (X : Cris S) : ModuleCat X.B :=
  ModuleCat.of X.B (F.value X ⧸ multiples X.B (F.value X) m)

private def reducedRes (m : ℕ) {X Y : Cris S} (f : X ⟶ Y) : reduced F m X →ₛₗ[f.hom.toRingHom] reduced F m Y :=
  (multiples X.B (F.value X) m).mapQ _ (F.obj.restrictₛₗ f.op.op) (by
    rintro x ⟨v, rfl⟩
    exact ⟨_, (map_nsmul (F.obj.restrictₛₗ f.op.op) m v).symm⟩)

private theorem reducedRes_comp (m : ℕ) {X Y Z : Cris S} (f : X ⟶ Y) (g : Y ⟶ Z) (x : reduced F m X) :
    reducedRes F m g (reducedRes F m f x) = reducedRes F m (f ≫ g) x := by
  obtain ⟨v, rfl⟩ := (multiples X.B (F.value X) m).mkQ_surjective x
  exact congrArg (multiples Z.B (F.value Z) m).mkQ (F.obj.map_comp_apply f.op.op g.op.op v).symm

private def res {X Y : Cris S} (f : X ⟶ Y) : F.value X →ₛₗ[f.hom.toRingHom] F.value Y :=
  F.obj.restrictₛₗ f.op.op

private theorem baseChange (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y) :
    letI := f.hom.toRingHom.toAlgebra
    ∃ e : F.value X ⊗[X.B] Y.B ≃+ F.value Y, ∀ v y,
      e (v ⊗ₜ[X.B] y) = y • res F f v := by
  let φ := f.hom.toRingHom
  let := φ.toAlgebra
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv (F.value X) (F.value Y)
  let g := adj.symm (F.obj.map f.op.op)
  have : IsIso g := F.property f
  let e : Y.B ⊗[X.B] F.value X ≃ₗ[Y.B] F.value Y := (asIso g).toLinearEquiv
  have h1 (v : F.value X) : e ((1 : Y.B) ⊗ₜ[X.B] v) = res F f v :=
    congrArg (fun h : F.value X ⟶ (ModuleCat.restrictScalars φ).obj (F.value Y) ↦ h v)
      (adj.apply_symm_apply _)
  refine ⟨(TensorProduct.comm X.B (F.value X) Y.B).toAddEquiv.trans e.toAddEquiv, fun v y ↦ ?_⟩
  change e (y ⊗ₜ[X.B] v) = _
  have hy : y • ((1 : Y.B) ⊗ₜ[X.B] v) = y ⊗ₜ[X.B] v :=
    (TensorProduct.smul_tmul' y (1 : Y.B) v).trans (congrArg (· ⊗ₜ[X.B] v) (mul_one y))
  exact (congrArg e hy.symm).trans ((e.map_smul _ _).trans (congrArg (y • ·) (h1 v)))

private theorem reducedBaseChange (m : ℕ) {X Y : Cris S} (f : X ⟶ Y) :
    letI := f.hom.toRingHom.toAlgebra
    ∃ e : reduced F m X ⊗[X.B] Y.B ≃+ reduced F m Y, ∀ v y,
      e (v ⊗ₜ[X.B] y) = y • reducedRes F m f v := by
  let := f.hom.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := baseChange F f
  obtain ⟨t, ht⟩ := tensorReduction (V := F.value X) (U := Y.B) X.B m
  refine ⟨t.symm.toAddEquiv.trans (modEquiv X.B Y.B m e), fun v y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (multiples X.B (F.value X) m).mkQ_surjective v
  have h := t.symm_apply_eq.mpr (ht z y).symm
  change modEquiv X.B Y.B m e (t.symm ((multiples X.B (F.value X) m).mkQ z ⊗ₜ[X.B] y)) = _
  rw [h]
  exact congrArg (multiples Y.B (F.value Y) m).mkQ (he z y)

end ReducedCrystal

section Taylor
open DividedPowers Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private def monomial {B : DividedPowerRing.{u}} {d : ℕ} (b : Fin d → B.ideal) (k : Fin d →₀ ℕ) : B :=
  ∏ i, B.dividedPowers.dpow (k i) (b i)

private theorem monomial_zero {B : DividedPowerRing.{u}} {d : ℕ} (b : Fin d → B.ideal) : monomial b 0 = 1 :=
  Finset.prod_eq_one (fun i _ ↦ B.dividedPowers.dpow_zero (b i).property)

private theorem monomial_map {B C : DividedPowerRing.{u}} {f : B →+* C}
    (hf : B.dividedPowers.IsDPMorphism C.dividedPowers f) {d : ℕ} {b : Fin d → B.ideal}
    {c : Fin d → C.ideal} (h : ∀ i, f (b i) = c i) (k : Fin d →₀ ℕ) :
    f (monomial b k) = monomial c k := by
  rw [monomial, map_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ (hf.map_dpow (b i).property).trans (congrArg _ (h i)))

private theorem monomial_add {B : DividedPowerRing.{u}} {d : ℕ} (b c : Fin d → B.ideal) (k : Fin d →₀ ℕ) :
    monomial (b+c) k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, monomial b p.1 * monomial c p.2 :=
  B.dividedPowers.prod_dpow_add Finset.univ (fun i _ ↦ (b i).property)
    (fun i _ ↦ (c i).property) k (Finset.subset_univ _)

private theorem polynomialQuot_basis (X : Cris S) (d : ℕ) (m n : ℕ+) (k : Fin d →₀ ℕ) :
    polynomialQuot X d m n (PDPoly.basis X.B d k) = monomial (differenceVar X d m n) k := by
  rw [PDPoly.basis_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let δ := dividedPowerPolynomialDividedPowers X.B (Fin d)
  have he : (PDPoly.gamma X.B d).dpow (k i) (PDPoly.X X.B d i) = δ.dpow (k i) (dividedPowerPolynomialVariable X.B i) :=
    (PDPoly.dpow_X X.B d (k i) i).trans (dividedPowerPolynomialDividedPowers_dpow_variable X.B (Fin d) i (k i)).symm
  exact (congrArg (polynomialQuot X d m n) he).trans
    ((polynomialQuot_pd X d m n).map_dpow (variable_mem_polynomialIdeal X.B i))

end Taylor

section Tangents
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem extension_dpow_succ {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (k : ℕ) (y : TrivSqZeroExt B L) (hy : y ∈ Crystalline.firstOrderExtensionIdeal B L) :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow (k + 1) y =
      (B.dividedPowers.dpow (k + 1) y.fst, B.dividedPowers.dpow k y.fst • y.snd) := by
  cases k with
  | zero =>
    have hy' : y.fst ∈ B.ideal := hy
    rw [(Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow_one hy,
      B.dividedPowers.dpow_one hy', B.dividedPowers.dpow_zero hy', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨hfst, hsnd⟩ :=
      (Crystalline.firstOrderExtension_dividedPowers B L).choose_spec.1 (k + 2) y (by omega) hy
    exact TrivSqZeroExt.ext hfst hsnd

private theorem extension_compatible {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (f : A →+* B) (hf : Crystalline.DividedPowerRing.IsCompatible A B f) :
    Crystalline.DividedPowerRing.IsCompatible A
      (.of (TrivSqZeroExt B L) _ (Crystalline.firstOrderExtension_dividedPowers B L).choose)
      ((TrivSqZeroExt.inlHom B L).comp f) := by
  obtain ⟨ε, hA, hB⟩ := hf
  let C := DividedPowerRing.of B _ ε
  let R := TrivSqZeroExt B L
  let i := TrivSqZeroExt.inlHom B L
  let p := (TrivSqZeroExt.fstHom B B L).toRingHom
  let J := Crystalline.firstOrderExtensionIdeal B L
  let J' := Crystalline.firstOrderExtensionIdeal C L
  have hsum : J + A.ideal.map (i.comp f) = J' := by
    rw [Ideal.add_eq_sup, ← Ideal.map_map]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact Ideal.comap_mono (show B.ideal ≤ B.ideal + A.ideal.map f by
        rw [Ideal.add_eq_sup]; exact le_sup_left)
    · exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦
        show p (i x) ∈ C.ideal from (show A.ideal.map f ≤ C.ideal by
          rw [show C.ideal = B.ideal + A.ideal.map f from rfl, Ideal.add_eq_sup]
          exact le_sup_right) hx)
    · intro y hy
      have hy' : y.fst ∈ B.ideal ⊔ A.ideal.map f := by
        rw [← Ideal.add_eq_sup]; exact hy
      obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp hy'
      let a : TrivSqZeroExt B L := (x, y.snd)
      have hyx : a ∈ J := hx
      have hdecomp : a + i z = y := TrivSqZeroExt.ext he (add_zero y.snd)
      exact hdecomp ▸ Submodule.add_mem_sup hyx (Ideal.mem_map_of_mem i hz)
  let δ := (Crystalline.firstOrderExtension_dividedPowers C L).choose
  let γ := (Crystalline.firstOrderExtension_dividedPowers B L).choose
  have hbase : A.dividedPowers.IsDPMorphism δ (i.comp f) :=
    (Crystalline.firstOrderExtension_dividedPowers C L).choose_spec.2.comp _ hA
  have hJ : J ≤ J' := by rw [← hsum, Ideal.add_eq_sup]; exact le_sup_left
  have hpres : γ.IsDPMorphism δ (RingHom.id R) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_id]; exact hJ, fun n hn y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hy' : y.fst ∈ B.ideal := hy
    show δ.dpow (k + 1) y = γ.dpow (k + 1) y
    refine (extension_dpow_succ (B := C) k y (hJ hy)).trans
      (Eq.trans ?_ (extension_dpow_succ (B := B) k y hy).symm)
    exact TrivSqZeroExt.ext (hB.dpow_comp (n := k + 1) _ hy')
      (congrArg (· • y.snd) (hB.dpow_comp (n := k) _ hy'))
  show ∃ η : DividedPowers (J + A.ideal.map (i.comp f)), _ ∧ _
  exact hsum.symm ▸ (show ∃ η : DividedPowers J',
    A.dividedPowers.IsDPMorphism η (i.comp f) ∧ γ.IsDPMorphism η (RingHom.id R) from
    ⟨δ, hbase, hpres⟩)

private theorem extensionProjection_pd {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L] :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B L).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow_succ (B := B) k y hy)).symm

variable (X : Cris S) (L : Type u) [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private theorem tangentBound (m n : ℕ+) (hm : ∀ x : L, (m : ℕ) • x = 0)
    (hX : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    let γ := (firstOrderExtension_dividedPowers X.B L).choose
    ((m : ℕ) : TrivSqZeroExt X.B L) • γ.pdFiltration n = ⊥ := by
  intro γ
  let f := (TrivSqZeroExt.fstHom X.B X.B L).toRingHom
  have hpd : γ.IsDPMorphism X.B.dividedPowers f := extensionProjection_pd
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hval := hpd.map_pdFiltration_le n (Ideal.mem_map_of_mem f hx)
  have hzero := Ideal.mem_bot.mp (hX ▸ Submodule.smul_mem_pointwise_smul _ ((m : ℕ) : X.B) _ hval)
  apply Ideal.mem_bot.mpr
  rw [Nat.cast_smul_eq_nsmul]
  exact TrivSqZeroExt.ext ((map_nsmul f (m : ℕ) x).trans ((Nat.cast_smul_eq_nsmul _ _ _).symm.trans hzero))
    ((map_nsmul (TrivSqZeroExt.sndHom X.B L) (m : ℕ) x).trans (hm _))

variable {X}

private theorem coordinates_inclusion_left (b : X.B) :
    X.exists_principalParts_coordinates.choose
      ((Ideal.Quotient.mk X.dividedSquare) (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := (Ideal.Quotient.mk X.dividedSquare)
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨_, hr, hk, _, _⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨hb, hdb⟩ := X.d_apply b
  let z : X.iOne.carrier := ⟨_, hb⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  have he : e (q z) = (0, X.d b) := (hk z).trans (congrArg (fun w ↦ ((0 : X.B), w)) hdb.symm)
  have hright : e (q (X.inclusion .right b)) = (b, 0) := hr b
  show e (q (X.inclusion .left b)) = _
  rw [← hz, map_add q, e.map_add, he, hright]
  exact Prod.ext (zero_add b) (add_zero (X.d b))

end Tangents

section FirstCoefficients
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private def redMk (F : Crystal S) (m : ℕ) (X : Cris S) : F.value X →ₗ[X.B] reduced F m X :=
  (multiples X.B (F.value X) m).mkQ

/-- Mapping the first-order difference along a tangent vector reads the
connection on a section with the specified expansion in exact forms. -/

private theorem firstOrderDifference (F : Crystal S) {X Z : Cris S} (a g : X ⟶ Z)
    (l r : X ⟶ X.firstOrder) (b : X.firstOrder ⟶ Z)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (hgl : l ≫ b = g) (har : r ≫ b = a)
    {d : ℕ} (v : F.value X) (t : Fin d → X.B) (w : Fin d → F.value X)
    (hconn : F.connection X v = ∑ j, w j ⊗ₜ[X.B] X.d (t j)) :
    res F g v - res F a v = ∑ j, (g.hom (t j) - a.hom (t j)) • res F a (w j) := by
  let Q := Ideal.Quotient.mk X.dividedSquare
  obtain ⟨ι, _, hι, hd⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  have hval : ι (F.connection X v) = res F l v - res F r v := hd v
  have hres {U V W : Cris S} (p : U ⟶ V) (q : V ⟶ W) (x : F.value U) :
      res F q (res F p x) = res F (p ≫ q) x := (F.obj.map_comp_apply p.op.op q.op.op x).symm
  have hpair (x : F.value X) (z : X.B) :
      ι (x ⊗ₜ[X.B] X.d z) = (l.hom z - r.hom z) • res F r x := by
    obtain ⟨hz, hdz⟩ := X.d_apply z
    have hq : (Q (X.inclusion .left z - X.inclusion .right z) : X.firstOrder.B) = l.hom z - r.hom z :=
      (Q.map_sub _ _).trans (congrArg₂ (· - ·) (DFunLike.congr_fun hl z).symm (DFunLike.congr_fun hr z).symm)
    rw [hdz]
    exact (hι x ⟨_, hz⟩).trans (congrArg (· • res F r x) hq)
  calc
    _ = res F b (ι (F.connection X v)) := by
      rw [hval, map_sub, hres, hres, hgl, har]
    _ = _ := by
      rw [hconn, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpair, map_smulₛₗ, hres, har]
      exact congrArg (· • res F a (w j)) ((b.hom.map_sub _ _).trans (congrArg₂ (· - ·)
        (congrArg (fun f : X ⟶ Z ↦ f.hom (t j)) hgl) (congrArg (fun f : X ⟶ Z ↦ f.hom (t j)) har)))

private theorem scalarTangentRead (F : Crystal S) (X : Cris S) (m : ℕ) :
    let L := X.B ⧸ multiples X.B X.B m
    ∃ w : L →ₗ[X.B] Module.End X.B (reduced F m X),
      w ((multiples X.B X.B m).mkQ 1) = LinearMap.id := by
  intro L
  let E := reduced F m X
  let w : X.B →ₐ[X.B] Module.End X.B E := Algebra.lsmul X.B X.B E
  refine ⟨(multiples X.B X.B m).liftQ w.toLinearMap ?_, w.map_one⟩
  rintro _ ⟨b, rfl⟩
  apply LinearMap.ext
  intro x
  exact (congrArg (fun h : Module.End X.B E ↦ h x) (map_nsmul w m b)).trans (mod_kills X.B m _)

end FirstCoefficients

section Axes
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem monomial_axis {B : DividedPowerRing.{u}} {d : ℕ} (j : Fin d) (v : Fin d → B.ideal)
    (h0 : ∀ i, i ≠ j → (v i : B) = 0)
    (h2 : ∀ k, B.dividedPowers.dpow (k+2) (v j) = 0) (k : Fin d →₀ ℕ) :
    monomial v k = if k = 0 then 1 else if k = Finsupp.single j 1 then (v j : B) else 0 := by
  classical
  by_cases h : ∃ i, i ≠ j ∧ k i ≠ 0
  · obtain ⟨i, hij, hi⟩ := h
    have hk : k ≠ 0 := fun e ↦ hi (congrArg (fun l : Fin d →₀ ℕ ↦ l i) e)
    have hk' : k ≠ Finsupp.single j 1 := fun e ↦ hi ((congrArg (fun l : Fin d →₀ ℕ ↦ l i) e).trans
      (Finsupp.single_eq_of_ne hij))
    rw [ite_eq_right hk, ite_eq_right hk']
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0 i hij]; exact B.dividedPowers.dpow_eval_zero hi)
  · have hoff (i : Fin d) (hij : i ≠ j) : k i = 0 := by
      by_contra hi
      exact h ⟨i, hij, hi⟩
    have hk : k = Finsupp.single j (k j) := by
      ext i
      by_cases hi : i = j
      · subst i; rw [Finsupp.single_eq_same]
      · rw [hoff i hi, Finsupp.single_eq_of_ne hi]
    have hp : monomial v k = B.dividedPowers.dpow (k j) (v j) := by
      apply Finset.prod_eq_single j
      · intro i _ hij
        rw [hoff i hij, B.dividedPowers.dpow_zero (v i).property]
      · exact fun hf ↦ False.elim (hf (Finset.mem_univ j))
    cases hj : k j with
    | zero =>
      rw [hj, Finsupp.single_zero] at hk
      rw [ite_eq_left hk, hp, hj, B.dividedPowers.dpow_zero (v j).property]
    | succ a =>
      have hn : k ≠ 0 := fun e ↦ Nat.succ_ne_zero a (hj.symm.trans (congrArg (fun l : Fin d →₀ ℕ ↦ l j) e))
      rw [ite_eq_right hn, hp, hj]
      cases a with
      | zero =>
        rw [hj] at hk
        rw [ite_eq_left hk, B.dividedPowers.dpow_one (v j).property]
      | succ a =>
        have hne : k ≠ Finsupp.single j 1 := by
          intro e
          have he := congrArg (fun l : Fin d →₀ ℕ ↦ l j) e
          change k j = Finsupp.single j 1 j at he
          rw [Finsupp.single_eq_same, hj] at he
          omega
        rw [ite_eq_right hne, h2]

end Axes

/-! #### Evaluation on the factorial tower and naturality of the first-order connection -/

section Objects
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem extend_value {V : ℕ → Type u} (s : ∀ r, V (r+1) → V r) (h : ∀ r, Function.Surjective (s r))
    (r : ℕ) (v : V r) : ∃ z : ∀ i, V i, (∀ i, s i (z (i+1)) = z i) ∧ z r = v := by
  induction r generalizing V with
  | zero =>
    let z : ∀ k, V k := Nat.rec (motive := V) v (fun k x ↦ (h k x).choose)
    exact ⟨z, fun i ↦ (h i (z i)).choose_spec, rfl⟩
  | succ r ih =>
    obtain ⟨z, hz, hv⟩ := ih (V := fun i ↦ V (i+1)) (fun i ↦ s (i+1)) (fun i ↦ h (i+1)) v
    let z' (i : ℕ) : V i := Nat.casesOn i (s 0 (z 0)) z
    exact ⟨z', fun i ↦ by cases i with
      | zero => rfl
      | succ i => exact hz i, hv⟩

private theorem tensorStep {R B V W : Type u} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module B W] (φ : R →+* B) (hφ : Function.Surjective φ) (f : V →ₛₗ[φ] W) :
    letI := φ.toAlgebra
    (∃ e : V ⊗[R] B ≃+ W, ∀ v y, e (v ⊗ₜ[R] y) = y • f v) →
    Function.Surjective f ∧ ∀ v, f v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule R V) := by
  let := φ.toAlgebra
  rintro ⟨e, he⟩
  let I := RingHom.ker φ
  let b := RingHom.quotientKerEquivOfSurjective hφ
  let b' : (R ⧸ I) ≃ₐ[R] B :=
    { __ := b
      map_smul' := fun x y ↦ (b.map_mul (Ideal.Quotient.mk I x) y).trans
        (congrArg (· * b y) (RingHom.quotientKerEquivOfSurjective_apply_mk hφ x)) }
  let c := (((b'.toLinearEquiv.rTensor V).trans (TensorProduct.comm R B V)).toAddEquiv).trans e
  let i : V →ₗ[R] (R ⧸ I) ⊗[R] V := TensorProduct.mk R (R ⧸ I) V 1
  have hc (v : V) : c (i v) = f v := by
    change e ((TensorProduct.comm R B V) ((b'.toLinearEquiv.rTensor V) ((1 : R ⧸ I) ⊗ₜ[R] v))) = _
    rw [LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, he]
    exact (congrArg (· • f v) b'.map_one).trans (one_smul _ _)
  have hi : Function.Surjective i := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x'+y', i.map_add _ _⟩
    | tmul b v =>
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨t • v, ?_⟩
      change (1 : R ⧸ I) ⊗ₜ[R] (t • v) = _
      rw [← TensorProduct.smul_tmul]
      exact congrArg (· ⊗ₜ[R] v) (by rw [Algebra.smul_def, mul_one]; rfl)
  refine ⟨fun x ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hi (c.symm x)
    exact ⟨v, (hc v).symm.trans ((congrArg c hv).trans (c.apply_symm_apply x))⟩
  · rw [← hc, map_eq_zero_iff c c.injective]
    exact (LinearMap.mem_ker (f := i)).symm.trans (by rw [show i.ker = I • ⊤ from LinearMap.ker_tensorProductMk _])

/-- Make the compatible families into a module system. Only the adjacent
surjectivity and kernel statements have to be checked on the finite modules. -/
private def systemOfSteps (T : CrystalPresentation S) (V : ∀ r, ModuleCat.{u} (T.fiber r).B)
    (s : ∀ r, V (r+1) →ₛₗ[T.ringStep r] V r) (hs : ∀ r, Function.Surjective (s r))
    (hk : ∀ r v, s r v = 0 ↔ v ∈ RingHom.ker (T.ringStep r) • (⊤ : Submodule (T.fiber (r+1)).B (V (r+1)))) :
    T.ModuleSystem :=
  letI (r : ℕ) : Module T.CompletedRing (V r) := Module.compHom _ (T.scalarProjection r)
  let W : Submodule T.CompletedRing (∀ r, V r) := {
    carrier := {z | ∀ r, s r (z (r+1)) = z r}
    zero_mem' := fun r ↦ (s r).map_zero
    add_mem' := fun hx hy r ↦ ((s r).map_add _ _).trans (congrArg₂ (· + ·) (hx r) (hy r))
    smul_mem' := fun a z hz r ↦ ((s r).map_smulₛₗ _ _).trans (congrArg₂ (· • ·)
      (show T.ringStep r (T.scalarProjection (r+1) a) = T.scalarProjection r a from
        T.filtration.compat (T.completionEquiv a) (Nat.le_succ (r+1))) (hz r)) }
  let b := T.toCompletion.comp (algebraMap A T.P)
  { limit := (ModuleCat.restrictScalars b).obj (ModuleCat.of T.CompletedRing W)
    scalars := inferInstanceAs (Module T.CompletedRing W)
    base_smul := fun _ _ ↦ rfl
    level := V
    proj := fun r ↦ { toFun := fun z ↦ z.val r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    proj_surjective := fun r x ↦ by
      obtain ⟨z, hz, hx⟩ := extend_value (V := fun i ↦ V i) (fun i ↦ s i) hs r x
      exact ⟨⟨z, hz⟩, hx⟩
    step := s
    compat := fun r z ↦ z.property r
    kernel := hk
    lift := fun z hz ↦ ⟨⟨z, hz⟩, fun _ ↦ rfl⟩
    separated := fun _ _ h ↦ Subtype.ext (funext h) }

private def evalStep (F : Crystal S) (T : CrystalPresentation S) (r : ℕ) :
    F.value (T.fiber (r+1)) →ₛₗ[T.ringStep r] F.value (T.fiber r) :=
  let f := (T.exists_fiberArrow r).choose
  { __ := (res F f).toAddHom
    map_smul' := fun a x ↦ ((res F f).map_smulₛₗ a x).trans
      (congrArg (· • res F f x) (DFunLike.congr_fun (T.exists_fiberArrow r).choose_spec a)) }

private theorem evalStep_apply (F : Crystal S) (T : CrystalPresentation S) (r : ℕ)
    (f : T.fiber (r+1) ⟶ T.fiber r) (hf : f.hom.toRingHom = T.ringStep r) (z) :
    evalStep F T r z = res F f z := by
  have he : (T.exists_fiberArrow r).choose = f :=
    Cris.Hom.ext (AlgHom.toRingHom_injective ((T.exists_fiberArrow r).choose_spec.trans hf.symm))
  exact congrArg (fun g ↦ res F g z) he

private theorem evalStep_props (F : Crystal S) (T : CrystalPresentation S) (r : ℕ) :
    Function.Surjective (evalStep F T r) ∧ ∀ z, evalStep F T r z = 0 ↔
      z ∈ RingHom.ker (T.ringStep r) • (⊤ : Submodule (T.fiber (r+1)).B (F.value (T.fiber (r+1)))) := by
  let f := (T.exists_fiberArrow r).choose
  have hf : f.hom.toRingHom = T.ringStep r := (T.exists_fiberArrow r).choose_spec
  have hs : Function.Surjective f.hom.toRingHom := by
    rw [hf]
    exact Ideal.Quotient.factor_surjective (T.filtration.anti (Nat.le_succ (r+1)))
  obtain ⟨hsur, hker⟩ := tensorStep f.hom.toRingHom hs (res F f) (baseChange F f)
  refine ⟨fun z ↦ ?_, fun z ↦
    (congrArg (· = 0) (evalStep_apply F T r f hf z)).to_iff.trans (by rw [← hf]; exact hker z)⟩
  obtain ⟨v, hv⟩ := hsur z
  exact ⟨v, (evalStep_apply F T r f hf v).trans hv⟩

private def evaluated (F : Crystal S) (T : CrystalPresentation S) : T.ModuleSystem :=
  systemOfSteps T (fun r ↦ F.value (T.fiber r)) (evalStep F T)
    (fun r ↦ (evalStep_props F T r).1) (fun r ↦ (evalStep_props F T r).2)

end Objects

section Forward
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem res_comp (F : Crystal S) {X Y Z : Cris S} (f : X ⟶ Y) (g : Y ⟶ Z) (v : F.value X) :
    res F g (res F f v) = res F (f ≫ g) v := (F.obj.map_comp_apply f.op.op g.op.op v).symm

-- Naturality of the first-order connection, as in GB §3.1 (Sec3a).

private theorem omegaMap {X Y : Cris S} (f : X ⟶ Y) :
    ∃ g : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega, ∀ b, g (X.d b) = Y.d (f.hom b) := by
  let φ := f.hom.toRingHom
  let : Algebra X.B Y.B := φ.toAlgebra
  let : Module X.B Y.Omega := Module.compHom Y.Omega φ
  let : IsScalarTower X.B Y.B Y.Omega := IsScalarTower.of_compHom X.B Y.B Y.Omega
  let D : DividedPowerDerivation A X.B (algebraMap A X.B) Y.Omega :=
    { toDerivation := Y.d.toDerivation.compAlgebraMap X.B
      map_ringHom' := fun a ↦ (congrArg Y.d (f.hom.commutes a)).trans (Y.d.map_ringHom a)
      map_dpow' := fun n hn x hx ↦
        (congrArg Y.d (f.pd.map_dpow hx)).trans
          ((Y.d.map_dpow n hn (φ x) (f.pd.ideal_comp (Ideal.mem_map_of_mem φ hx))).trans
            (congrArg (· • Y.d (φ x)) (f.pd.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := X.d_universal D
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem principalMap {X Y : Cris S} (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) :
    ∃ g : X.principalParts →+* Y.principalParts,
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (f.hom (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism Y.principalParts.dividedPowers g := by
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega :=
    f.hom.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (f.hom (e y).1, τ (e y).2) :=
    e'.apply_symm_apply _
  have he : e (1 : X.principalParts) = (1, 0) :=
    (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans (hsection 1)
  have he' : e' (1 : Y.principalParts) = (1, 0) :=
    (congrArg e' ((q'.comp (Y.inclusion .right)).map_one).symm).trans (hsection' 1)
  let g : X.principalParts →+* Y.principalParts :=
    { g₀ with
      map_one' := e'.injective (by
        show e' (g₀ 1) = e' 1
        rw [hg, he, he', map_one, map_zero])
      map_mul' := fun x y ↦ e'.injective (by
        show e' (g₀ (x * y)) = e' (g₀ x * g₀ y)
        rw [hg, hmul, hmul', hg, hg]
        exact Prod.ext (f.hom.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (f.hom (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact f.pd.ideal_comp (Ideal.mem_map_of_mem f.hom.toRingHom ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (f.hom (e y).1),
        Y.B.dividedPowers.dpow k (f.hom (e y).1) • τ (e y).2) := by
    have hmem : f.hom (e y).1 ∈ Y.B.ideal :=
      f.pd.ideal_comp (Ideal.mem_map_of_mem f.hom.toRingHom ((hideal y).mp hy))
    have h := Y.principalParts_dpow (f.hom (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (f.hom (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (f.pd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (f.pd.dpow_comp _ ((hideal y).mp hy)))

private theorem principalProjection_coord (X : Cris S) (p : X.firstOrder ⟶ X)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (y : X.firstOrder.B) : p.hom y = (X.exists_principalParts_coordinates.choose y).1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (DFunLike.congr_fun hp z).trans (X.exists_principalParts_coordinates.choose_spec.1 z).symm

private theorem firstOrderMap {X Y : Cris S} (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.hom b))
    (p : X.firstOrder ⟶ X) (p' : Y.firstOrder ⟶ Y)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (hp' : p'.hom.toRingHom.comp (Ideal.Quotient.mk Y.dividedSquare) = Y.multiplication.toRingHom)
    (l r : X ⟶ X.firstOrder) (l' r' : Y ⟶ Y.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (hl' : l'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .left))
    (hr' : r'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .right)) :
    ∃ g : X.firstOrder ⟶ Y.firstOrder,
      l ≫ g = f ≫ l' ∧ r ≫ g = f ≫ r' ∧
      ∀ y, Y.exists_principalParts_coordinates.choose (g.hom y) =
        (f.hom (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2) := by
  obtain ⟨g₀, hg₀, hpd⟩ := principalMap f τ
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  have hg (y : X.firstOrder.B) : e' (g₀ y) = (f.hom (e y).1, τ (e y).2) := hg₀ y
  have hL (b : X.B) : g₀ (l.hom b) = l'.hom (f.hom b) := e'.injective (by
    have h₁ : e (l.hom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (coordinates_inclusion_left (X := X) b)
    have h₂ : e' (l'.hom (f.hom b)) = (f.hom b, Y.d (f.hom b)) :=
      (congrArg e' (DFunLike.congr_fun hl' (f.hom b))).trans (coordinates_inclusion_left (X := Y) _)
    rw [hg, h₁, h₂]
    exact Prod.ext rfl (hτ b))
  have hR (b : X.B) : g₀ (r.hom b) = r'.hom (f.hom b) := e'.injective (by
    have h₁ : e (r.hom b) = (b, 0) := (congrArg e (DFunLike.congr_fun hr b)).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)
    have h₂ : e' (r'.hom (f.hom b)) = (f.hom b, 0) :=
      (congrArg e' (DFunLike.congr_fun hr' (f.hom b))).trans
        (Y.exists_principalParts_coordinates.choose_spec.2.1 (f.hom b))
    rw [hg, h₁, h₂]
    exact Prod.ext rfl τ.map_zero)
  let g₁ : X.firstOrder.B →ₐ[A] Y.firstOrder.B :=
    { __ := g₀
      commutes' := fun a ↦ (congrArg g₀ (r.hom.commutes a).symm).trans
        ((hR _).trans ((congrArg r'.hom (f.hom.commutes a)).trans (r'.hom.commutes a))) }
  have hP (y : X.firstOrder.B) : p'.hom (g₁ y) = f.hom (p.hom y) :=
    (principalProjection_coord Y p' hp' _).trans
      ((congrArg Prod.fst (hg y)).trans (congrArg f.hom (principalProjection_coord X p hp y).symm))
  let g : X.firstOrder ⟶ Y.firstOrder := ⟨g₁, hpd, AlgHom.ext fun y ↦
    (DFunLike.congr_fun p'.over (g₁ y)).symm.trans
      ((congrArg Y.augmentation (hP y)).trans
        ((DFunLike.congr_fun f.over (p.hom y)).trans (DFunLike.congr_fun p.over y)))⟩
  exact ⟨g, Cris.Hom.ext (AlgHom.ext hL), Cris.Hom.ext (AlgHom.ext hR), hg⟩

private theorem connection_natural {X Y : Cris S} (F : Crystal S) (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.hom b))
    (m : F.value X) :
    TensorProduct.map (res F f) τ (F.connection X m) =
      F.connection Y (res F f m) := by
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨p', hp', hsec'⟩ := Y.firstOrder_sections
  obtain ⟨l', hl', _⟩ := hsec' .left
  obtain ⟨r', hr', _⟩ := hsec' .right
  obtain ⟨g, hgl, hgr, hg⟩ := firstOrderMap f τ hτ p p' hp hp' l r l' r' hl hr hl' hr'
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.firstOrder.B := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨ι, _, hι, hιc⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨ι', hi', hι', hιc'⟩ := (F.existsUnique_connection Y).exists.choose_spec l' r' hl' hr'
  have hmap (t : F.value X ⊗[X.B] X.Omega) :
      res F g (ι t) = ι' (TensorProduct.map (res F f) τ t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, map_add, map_add, ht, hu]
    | tmul n w =>
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (τ (Submodule.Quotient.mk z))
        have hq (z : X.iOne.carrier) :
            X.exists_principalParts_coordinates.choose (q z) = (0, Submodule.Quotient.mk z) :=
          X.exists_principalParts_coordinates.choose_spec.2.2.1 z
        have hq' : Y.exists_principalParts_coordinates.choose (q' z') =
            (0, Submodule.Quotient.mk z') := Y.exists_principalParts_coordinates.choose_spec.2.2.1 z'
        have hgq : g.hom (q z) = q' z' :=
          Y.exists_principalParts_coordinates.choose.injective (by
            rw [hg, hq, hq']
            exact Prod.ext f.hom.map_zero hz'.symm)
        let α : X.Omega := Submodule.Quotient.mk z
        let β : Y.Omega := Submodule.Quotient.mk z'
        have hβα : β = τ α := hz'
        have hi : ι (n ⊗ₜ[X.B] α) =
            q z • res F r n := hι n z
        show res F g (ι (n ⊗ₜ[X.B] α)) =
          ι' (TensorProduct.map (res F f) τ (n ⊗ₜ[X.B] α))
        rw [hi, map_smulₛₗ, TensorProduct.map_tmul, ← hβα]
        refine Eq.trans ?_ (hι' _ _).symm
        rw [res_comp, hgr, ← res_comp]
        exact congrArg (· • res F r' (res F f n)) hgq
  have hc : ι (F.connection X m) = res F l m - res F r m := hιc m
  have hc' : ι' (F.connection Y (res F f m)) =
      res F l' (res F f m) -
        res F r' (res F f m) := hιc' _
  apply hi'
  rw [← hmap, hc, hc', map_sub, res_comp, res_comp, hgl, hgr,
    ← res_comp, ← res_comp]

private theorem step_connection (F : Crystal S) (T : CrystalPresentation S) (r : ℕ) (v : F.value (T.fiber (r+1))) :
    (evaluated F T).formStep r (F.connection (T.fiber (r+1)) v) =
      F.connection (T.fiber r) (evalStep F T r v) := by
  let M := evaluated F T
  let f := (T.exists_fiberArrow r).choose
  have hf := (T.exists_fiberArrow r).choose_spec
  obtain ⟨τ, hτ⟩ := omegaMap f
  let g := (TensorProduct.map (res F f) τ).toAddMonoidHom
  have hg : g = M.formStep r := (M.existsUnique_formStep r).unique (fun x b ↦ by
    refine (TensorProduct.map_tmul (res F f) τ x ((T.fiber (r+1)).d b)).trans ?_
    exact congrArg₂ (fun z t ↦ z ⊗ₜ[(T.fiber r).B] t) (evalStep_apply F T r f hf x).symm
      ((hτ b).trans (congrArg (T.fiber r).d (DFunLike.congr_fun hf b)))) (M.formStep_tmul_d r)
  exact (congrArg (fun h ↦ h (F.connection (T.fiber (r+1)) v)) hg.symm).trans
    ((connection_natural F f τ hτ v).trans (congrArg (F.connection _) (evalStep_apply F T r f hf v).symm))

private def evaluatedConnection (F : Crystal S) (T : CrystalPresentation S) : Connection (evaluated F T) where
  eval r := (F.connection (T.fiber r)).toAddMonoidHom.comp ((evaluated F T).proj r).toAddMonoidHom
  compat r z := (step_connection F T r _).trans (congrArg (F.connection _) ((evaluated F T).compat r z))
  continuous r := ⟨r, fun z hz ↦ (congrArg (F.connection _) hz).trans (map_zero _)⟩
  leibniz r a z := by
    change F.connection _ ((evaluated F T).proj r (a • z)) = _
    rw [map_smulₛₗ]
    exact ((F.connection (T.fiber r)).leibniz _ _).trans (add_comm _ _)

private theorem evaluated_cartesian (F : Crystal S) (T : CrystalPresentation S) :
    (evaluatedConnection F T).IsCartesian := fun r ↦ ⟨F.connection (T.fiber r), fun _ ↦ rfl⟩

private theorem evaluated_integrable (F : Crystal S) (T : CrystalPresentation S) (q : T.Frame) :
    (evaluatedConnection F T).IsIntegrable q := by
  let c := evaluatedConnection F T
  let hc := evaluated_cartesian F T
  apply (c.isIntegrable_iff_levels hc q).mpr
  intro r
  have hh : (hc r).choose = F.connection (T.fiber r) := by
    ext z
    obtain ⟨x, rfl⟩ := (evaluated F T).proj_surjective r z
    exact (hc r).choose_spec x
  exact hh ▸ F.differential_comp (T.fiber r) 0

end Forward

/-! #### Extracting Taylor coefficients by square-zero extensions -/

section SquareZero
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

section

/-- The module component of a product of divided powers of total weight
`k + 1` lies in the action of filtration step `k` on the square-zero summand. -/
private def moduleFiltration {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (F : ℕ → Ideal B) : ℕ → Submodule B M
  | 0 => ⊥
  | k + 1 => F k • ⊤

private theorem moduleFiltration_smul {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {F : ℕ → Ideal B} (hF : ∀ j k, F j * F k ≤ F (j + k))
    {j k : ℕ} {b : B} {z : M} (hb : b ∈ F j) (hz : z ∈ moduleFiltration F k) :
    b • z ∈ moduleFiltration F (j + k) := by
  cases k with
  | zero =>
    have hz0 : z = 0 := by
      simpa only [Submodule.mem_bot] using (show z ∈ (⊥ : Submodule B M) from hz)
    rw [hz0, smul_zero]
    exact Submodule.zero_mem _
  | succ k =>
    show b • z ∈ F (j + k) • (⊤ : Submodule B M)
    apply Submodule.smul_mono_left (hF j k)
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hb hz

variable (X : Cris S) (L : Type u) [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private theorem tangentWord (l : List (ℕ × (TrivSqZeroExt X.B L)))
    (hl : ∀ p ∈ l, p.2 ∈ firstOrderExtensionIdeal X.B L) :
    let F := X.B.dividedPowers.pdFiltration
    let w := (l.map Prod.fst).sum
    let y := (l.map fun p ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2).prod
    y.fst ∈ F w ∧ y.snd ∈ moduleFiltration F w := by
  let F := X.B.dividedPowers.pdFiltration
  have ht : (1 : X.B) ∈ F 0 := by unfold F; rw [X.B.dividedPowers.pdFiltration_zero]; exact Submodule.mem_top
  have hpow (n : ℕ) (y : (TrivSqZeroExt X.B L)) (hy : y ∈ firstOrderExtensionIdeal X.B L) :
      ((firstOrderExtension_dividedPowers X.B L).choose.dpow n y).fst ∈ F n ∧
        ((firstOrderExtension_dividedPowers X.B L).choose.dpow n y).snd ∈ moduleFiltration F n := by
    cases n with
    | zero =>
      rw [(firstOrderExtension_dividedPowers X.B L).choose.dpow_zero hy]
      exact ⟨ht, Submodule.zero_mem _⟩
    | succ k =>
      rw [extension_dpow_succ k y hy]
      exact ⟨X.B.dividedPowers.dpow_mem_pdFiltration (show y.fst ∈ X.B.ideal from hy),
        Submodule.smul_mem_smul
          (X.B.dividedPowers.dpow_mem_pdFiltration (show y.fst ∈ X.B.ideal from hy)) Submodule.mem_top⟩
  induction l with
  | nil => exact ⟨ht, Submodule.zero_mem _⟩
  | cons p l ih =>
    obtain ⟨hp₁, hp₂⟩ := hpow p.1 p.2 (hl p List.mem_cons_self)
    obtain ⟨ht₁, ht₂⟩ := ih fun _ hx ↦ hl _ (List.mem_cons_of_mem _ hx)
    let w := (l.map Prod.fst).sum
    let z := (l.map fun p ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2).prod
    refine ⟨X.B.dividedPowers.pdFiltration_mul_le p.1 w (Ideal.mul_mem_mul hp₁ ht₁), ?_⟩
    show ((firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2 * z).snd ∈ moduleFiltration F (p.1+w)
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    have hF := X.B.dividedPowers.pdFiltration_mul_le
    exact (moduleFiltration F (p.1 + w)).add_mem
      (moduleFiltration_smul hF hp₁ ht₂)
      (Nat.add_comm w p.1 ▸ moduleFiltration_smul hF ht₁ hp₂)

/-- A square-zero extension increases the required order by at most one.
When the added module is killed by the multiplier, `tangentBound` keeps the order unchanged. -/
private theorem tangentNext (m n : ℕ+)
    (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    ((m : ℕ) : TrivSqZeroExt X.B L) •
      (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration ((n : ℕ) + 1) = ⊥ := by
  let c : X.B := (m : ℕ)
  let F := X.B.dividedPowers.pdFiltration
  have hkill (b : X.B) (h : b ∈ F n) : c * b = 0 :=
    Ideal.mem_bot.mp (hb ▸ Submodule.smul_mem_pointwise_smul b c (F n) h)
  have hkill' (z : L) (h : z ∈ F n • (⊤ : Submodule X.B L)) : c • z = 0 := by
    refine Submodule.smul_induction_on h (fun b hb v _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← mul_smul, hkill b hb, zero_smul]
    · rw [smul_add, hu, hv, add_zero]
  let f := DistribSMul.toLinearMap (TrivSqZeroExt X.B L) (TrivSqZeroExt X.B L) ((m : ℕ) : (TrivSqZeroExt X.B L))
  have hle : (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration ((n : ℕ) + 1) ≤
      (LinearMap.ker f : Ideal (TrivSqZeroExt X.B L)) := by
    apply (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration_le_iff.mpr
    intro l hl hw
    let p := (l.map fun q ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow q.1 q.2).prod
    have ⟨hfst, hsnd⟩ := tangentWord X L l hl
    have h₁ : p.fst ∈ F n :=
      X.B.dividedPowers.pdFiltration_antitone (by omega) hfst
    have h₂ : p.snd ∈ F n • (⊤ : Submodule X.B L) := by
      let w := (l.map Prod.fst).sum
      have h : p.snd ∈ moduleFiltration F w := hsnd
      cases hw' : w with
      | zero => exact (by omega : False).elim
      | succ k =>
        rw [hw'] at h
        exact Submodule.smul_mono_left (X.B.dividedPowers.pdFiltration_antitone
          (show (n : ℕ) ≤ k by omega)) h
    apply LinearMap.mem_ker.mpr

    show ((m : ℕ) : (TrivSqZeroExt X.B L)) • p = 0
    rw [Nat.cast_smul_eq_nsmul]
    apply TrivSqZeroExt.ext
    · exact (map_nsmul (TrivSqZeroExt.fstHom X.B X.B L) (m : ℕ) p).trans
        ((Nat.cast_smul_eq_nsmul X.B _ _).symm.trans (hkill _ h₁))
    · exact (map_nsmul (TrivSqZeroExt.sndHom X.B L) (m : ℕ) p).trans
        ((Nat.cast_smul_eq_nsmul X.B _ _).symm.trans (hkill' _ h₂))
  apply le_bot_iff.mp
  rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  exact hle
end

section
variable (X : Cris S) (L : Type u) [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private def dual : Cris S :=
  let E := DividedPowerRing.of (TrivSqZeroExt X.B L) _ (firstOrderExtension_dividedPowers X.B L).choose
  let i := TrivSqZeroExt.inlHom X.B L
  let : Algebra A E := (i.comp (algebraMap A X.B)).toAlgebra
  { B := E
    compatible := extension_compatible _ X.compatible
    augmentation := { __ := X.augmentation.toRingHom.comp (TrivSqZeroExt.fstHom X.B X.B L).toRingHom
                      commutes' := X.augmentation.commutes }
    surjective := fun y ↦ by obtain ⟨b, hb⟩ := X.surjective y; exact ⟨i b, hb⟩
    ker_eq := congrArg (Ideal.comap (TrivSqZeroExt.fstHom X.B X.B L).toRingHom) X.ker_eq
    bounded := X.bounded.elim fun m h ↦ h.elim fun n hn ↦ ⟨m, n+1, tangentNext X L m n hn⟩ }

variable {X L}

private def inc : X ⟶ dual X L :=
  { hom := { __ := TrivSqZeroExt.inlHom X.B L, commutes' := fun _ ↦ rfl }
    pd := (firstOrderExtension_dividedPowers X.B L).choose_spec.2
    «over» := AlgHom.ext fun _ ↦ rfl }

private def pr : dual X L ⟶ X :=
  { hom := { __ := (TrivSqZeroExt.fstHom X.B X.B L).toRingHom, commutes' := fun _ ↦ rfl }
    pd := extensionProjection_pd
    «over» := AlgHom.ext fun _ ↦ rfl }

end

section
variable {X Y : Cris S} {L : Type u} [AddCommGroup L] [Module Y.B L] [Module Y.Bᵐᵒᵖ L] [IsCentralScalar Y.B L]

private theorem dual_omega (a : X ⟶ Y) (g : X ⟶ dual Y L) (hg : g ≫ pr = a) :
    ∃ τ : X.Omega →ₛₗ[a.hom.toRingHom] L, ∀ b, τ (X.d b) = (g.hom b : TrivSqZeroExt Y.B L).snd := by
  let G : X.B →+* TrivSqZeroExt Y.B L := g.hom.toRingHom
  have hfst (x : X.B) : (G x).fst = a.hom x := congrArg (fun f : X ⟶ Y ↦ f.hom x) hg
  let : Module X.B L := Module.compHom L a.hom.toRingHom
  let D : DividedPowerDerivation A X.B (algebraMap A X.B) L := {
    toFun := fun x ↦ (G x).snd
    map_add' := fun x y ↦ congrArg TrivSqZeroExt.snd (map_add G x y)
    map_smul' := fun z x ↦ by change (G (z • x)).snd = z • (G x).snd; rw [map_zsmul]; rfl
    map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one G)
    leibniz' := fun x y ↦ by
      change (G (x*y)).snd = _
      rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hfst, hfst]
      rfl
    map_ringHom' := fun a ↦ congrArg (TrivSqZeroExt.snd : TrivSqZeroExt Y.B L → L) (g.hom.commutes a)
    map_dpow' := fun k hk x hx ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have h : G (X.B.dividedPowers.dpow (k+1) x) =
          (firstOrderExtension_dividedPowers Y.B L).choose.dpow (k+1) (G x) := g.pd.map_dpow hx
      rw [extension_dpow_succ (B := Y.B) k (G x) (g.pd.ideal_comp (Ideal.mem_map_of_mem _ hx)), hfst] at h
      exact (congrArg TrivSqZeroExt.snd h).trans (congrArg (· • (G x).snd) (a.pd.dpow_comp (n := k) x hx)) }
  obtain ⟨τ, hτ, _⟩ := X.d_universal D
  exact ⟨{toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smul}, hτ⟩

private theorem dualMap (a₀ : X ⟶ Y) (f : X.Omega →ₛₗ[a₀.hom.toRingHom] L) :
    ∃ F : X.principalParts →+* TrivSqZeroExt Y.B L,
      (∀ y, let e := X.exists_principalParts_coordinates.choose
        F y = (a₀.hom (e y).1, f (e y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers Y.B L).choose F := by
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨_, hr, _, hi, hm⟩ := X.exists_principalParts_coordinates.choose_spec
  have hone : e 1 = (1, 0) := (congrArg e
    (((Ideal.Quotient.mk X.dividedSquare)).comp (X.inclusion .right)).map_one).symm.trans (hr 1)
  let φ (y : X.B × X.Omega) : TrivSqZeroExt Y.B L := (a₀.hom y.1, f y.2)
  let F : X.principalParts →+* TrivSqZeroExt Y.B L := {
    toFun := fun y ↦ φ (e y)
    map_zero' := by rw [e.map_zero]; exact TrivSqZeroExt.ext a₀.hom.map_zero (f.map_zero)
    map_one' := by rw [hone]; exact TrivSqZeroExt.ext a₀.hom.map_one (f.map_zero)
    map_add' y z := by rw [e.map_add]; exact TrivSqZeroExt.ext (a₀.hom.map_add _ _) (f.map_add _ _)
    map_mul' y z := by
      have he : e (y * z) = ((e y).1 * (e z).1,
          (e y).1 • (e z).2 + (e z).1 • (e y).2) := hm y z
      rw [he]
      refine TrivSqZeroExt.ext (a₀.hom.map_mul _ _) ?_
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      show f ((e y).1 • (e z).2 + (e z).1 • (e y).2) =
        a₀.hom.toRingHom (e y).1 • f (e z).2 + a₀.hom.toRingHom (e z).1 • f (e y).2
      rw [f.map_add, f.map_smulₛₗ, f.map_smulₛₗ] }
  refine ⟨F, fun _ ↦ rfl, ?_⟩
  show X.principalParts.dividedPowers.IsDPMorphism
    (firstOrderExtension_dividedPowers Y.B L).choose F
  apply (DividedPowers.isDPMorphism_iff _ _ F).mpr
  have hmem (y : X.principalParts) (hy : y ∈ X.principalParts.ideal) :
      F y ∈ firstOrderExtensionIdeal Y.B L := a₀.pd.ideal_comp (Ideal.mem_map_of_mem _ ((hi y).mp hy))
  refine ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let a := (e y).1
  let z := (e y).2
  have hd : e (X.principalParts.dividedPowers.dpow (k + 1) (e.symm (a, z))) =
      (X.B.dividedPowers.dpow (k + 1) a, X.B.dividedPowers.dpow k a • z) :=
    X.principalParts_dpow a ((hi y).mp hy) z k
  have hy' : e.symm (a, z) = y := e.symm_apply_apply y
  rw [hy'] at hd
  rw [extension_dpow_succ (B := Y.B) k _ (hmem y hy)]
  refine Eq.trans ?_ (congrArg φ hd).symm
  refine TrivSqZeroExt.ext (a₀.pd.dpow_comp a ((hi y).mp hy)) ?_
  exact (congrArg (· • f z) (a₀.pd.dpow_comp (n := k) a ((hi y).mp hy))).trans (f.map_smulₛₗ _ _).symm

private theorem dualFirstOrder (a : X ⟶ Y) (g : X ⟶ dual Y L) (hg : g ≫ pr = a)
    (l r : X ⟶ X.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right)) :
    ∃ k : X.firstOrder ⟶ dual Y L, l ≫ k = g ∧ r ≫ k = a ≫ inc := by
  obtain ⟨τ, ht⟩ := dual_omega a g hg
  obtain ⟨k, hk, hpd⟩ := dualMap a τ
  have hright (b : X.B) : k (r.hom b) = TrivSqZeroExt.inl (a.hom b) := by
    refine (congrArg k (DFunLike.congr_fun hr b)).trans ((hk _).trans ?_)
    exact (congrArg (fun z : X.B × X.Omega ↦ (show TrivSqZeroExt Y.B L from (a.hom z.1, τ z.2)))
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)).trans (TrivSqZeroExt.ext rfl τ.map_zero)
  have hleft (b : X.B) : k (l.hom b) = g.hom b := by
    refine (congrArg k (DFunLike.congr_fun hl b)).trans ((hk _).trans ?_)
    exact (congrArg (fun z : X.B × X.Omega ↦ (show TrivSqZeroExt Y.B L from (a.hom z.1, τ z.2)))
      (coordinates_inclusion_left (X := X) b)).trans
      (TrivSqZeroExt.ext (congrArg (fun f : X ⟶ Y ↦ f.hom b) hg).symm (ht b))
  let k' : X.firstOrder.B →ₐ[A] (dual Y L).B := {
    __ := k
    commutes' := fun a₁ ↦ (congrArg k (r.hom.commutes a₁).symm).trans
      ((hright _).trans (congrArg TrivSqZeroExt.inl (a.hom.commutes a₁))) }
  exact ⟨⟨k', hpd, over_of_agree r (a ≫ inc) k' hpd hright⟩,
    Cris.Hom.ext (AlgHom.ext hleft), Cris.Hom.ext (AlgHom.ext hright)⟩

end

private theorem dualRead (F : Crystal S) (X : Cris S) (L : Type u)
    [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]
    (m : ℕ)
    (w : L →ₗ[X.B] Module.End X.B (reduced F m X)) :
    let Z := dual X L
    let a : X ⟶ Z := inc
    ∃ ρ : reduced F m Z →+ reduced F m X, ∀ (z : Z.B) x,
      ρ (z • reducedRes F m a x) = w (z : TrivSqZeroExt X.B L).snd x := by
  intro Z a
  let : Algebra X.B Z.B := a.hom.toRingHom.toAlgebra
  let E := reduced F m X
  let b : Z.B →ₗ[X.B] Module.End X.B E := {
    toFun := fun z ↦ w (z : TrivSqZeroExt X.B L).snd
    map_add' := fun x y ↦ w.map_add _ _
    map_smul' := fun a z ↦ by
      have h : ((algebraMap X.B Z.B a * z : Z.B) : TrivSqZeroExt X.B L).snd = a • (z : TrivSqZeroExt X.B L).snd :=
        congrArg TrivSqZeroExt.snd (TrivSqZeroExt.inl_mul_eq_smul a (z : TrivSqZeroExt X.B L))
      exact (congrArg w h).trans (w.map_smul _ _) }
  obtain ⟨e, he⟩ := reducedBaseChange F m a
  refine ⟨(TensorProduct.lift b.flip).toAddMonoidHom.comp e.symm.toAddMonoidHom, fun z x ↦ ?_⟩
  change TensorProduct.lift b.flip (e.symm (z • reducedRes F m a x)) = _
  rw [← he, e.symm_apply_apply]
  rfl

private theorem dual_axis {X : Cris S} {L : Type u} [AddCommGroup L] [Module X.B L]
    [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]
    (z : L) (k : ℕ) :
    let Z := dual X L
    Z.B.dividedPowers.dpow (k+2) (TrivSqZeroExt.inr z : TrivSqZeroExt X.B L) = 0 := by
  intro Z
  refine (extension_dpow_succ (B := X.B) (k+1) _
    (show (TrivSqZeroExt.inr z) ∈ firstOrderExtensionIdeal X.B L from X.B.ideal.zero_mem)).trans ?_
  exact TrivSqZeroExt.ext (X.B.dividedPowers.dpow_eval_zero (by omega))
    (by change X.B.dividedPowers.dpow (k+1) 0 • z = 0; rw [X.B.dividedPowers.dpow_eval_zero (by omega), zero_smul])

end SquareZero

/-! ### Composite operators of a commuting family (inlined helpers)

Private copies of the pure-algebra helpers of `StacksFrontier.AlgebraicGeometry.Crystalline`
(`IsThetaMonomialFamily`, `exists_isThetaMonomialFamily`, `thetaPow_smul_eq`), inlined here so
that this module does not import those files (which transitively import
`StacksFrontier.RingTheory.Flat.BaseChangeAlongFlatAlgebra`, colliding with
`TauCeti.RingTheory.Flat.TensorProduct`). -/

section ThetaMonomial
open Finset.HasAntidiagonal
open scoped IsMulCommutative

/-- The family `θ_K = ∏_i θ_i^{k_i}`: identity at `0`, and `θ_{K + e_i} = θ_i ∘ θ_K`. -/
private def IsThetaMonomialFamily (M : Type*) {ι : Type*} (theta : ι → (M → M))
    (thetaPow : (ι →₀ ℕ) → (M → M)) : Prop :=
  thetaPow 0 = id ∧
    ∀ (i : ι) (k : ι →₀ ℕ), thetaPow (k + Finsupp.single i 1) = theta i ∘ thetaPow k

private theorem IsThetaMonomialFamily.apply_zero {M ι : Type*} {theta : ι → (M → M)}
    {thetaPow : (ι →₀ ℕ) → (M → M)} (h : IsThetaMonomialFamily M theta thetaPow) :
    thetaPow 0 = id := h.1

private theorem IsThetaMonomialFamily.add_single {M ι : Type*} {theta : ι → (M → M)}
    {thetaPow : (ι →₀ ℕ) → (M → M)} (h : IsThetaMonomialFamily M theta thetaPow)
    (K : ι →₀ ℕ) (i : ι) (b : ℕ) :
    thetaPow (K + Finsupp.single i b) = (theta i)^[b] ∘ thetaPow K := by
  induction b with
  | zero => rw [Finsupp.single_zero, add_zero, Function.iterate_zero, Function.id_comp]
  | succ b ih =>
      have hK : K + Finsupp.single i (b + 1) = K + Finsupp.single i b + Finsupp.single i 1 := by
        rw [add_assoc, ← Finsupp.single_add]
      rw [hK, h.2, ih, Function.iterate_succ']
      rfl

private theorem IsThetaMonomialFamily.single {M ι : Type*} {theta : ι → (M → M)}
    {thetaPow : (ι →₀ ℕ) → (M → M)} (h : IsThetaMonomialFamily M theta thetaPow)
    (i : ι) (b : ℕ) : thetaPow (Finsupp.single i b) = (theta i)^[b] := by
  have hz := h.add_single 0 i b
  rw [zero_add, h.apply_zero, Function.comp_id] at hz
  exact hz

/-- The composite operators compose along addition: `θ_{K + L} = θ_L ∘ θ_K`. -/
private theorem IsThetaMonomialFamily.add {M ι : Type*} {theta : ι → (M → M)}
    {thetaPow : (ι →₀ ℕ) → (M → M)} (h : IsThetaMonomialFamily M theta thetaPow)
    (K L : ι →₀ ℕ) : thetaPow (K + L) = thetaPow L ∘ thetaPow K := by
  classical
  induction L using Finsupp.induction with
  | zero => rw [add_zero, h.apply_zero, Function.id_comp]
  | single_add a b L _ _ ih =>
      have h1 : K + (Finsupp.single a b + L) = K + L + Finsupp.single a b := by abel
      have h2 : Finsupp.single a b + L = L + Finsupp.single a b := by abel
      rw [h1, h.add_single, ih, h2, h.add_single]
      rfl

/-- The submonoid of `Function.End M` generated by a family of self-maps. -/
private def thetaSubmonoid {M ι : Type*} (theta : ι → (M → M)) : Submonoid (Function.End M) :=
  Submonoid.closure (Set.range fun i ↦ (theta i : Function.End M))

private def thetaGen {M ι : Type*} (theta : ι → (M → M)) (i : ι) : thetaSubmonoid theta :=
  ⟨theta i, Submonoid.subset_closure ⟨i, rfl⟩⟩

private theorem thetaSubmonoid_isMulCommutative {M ι : Type*} (theta : ι → (M → M))
    (hcomm : ∀ i j, theta i ∘ theta j = theta j ∘ theta i) :
    IsMulCommutative (thetaSubmonoid theta) := by
  refine Submonoid.isMulCommutative_closure _ ?_
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ -
  exact hcomm i j

/-- A commuting family of self-maps has composite operators `θ_K = ∏_i θ_i^{k_i}`. -/
private theorem exists_isThetaMonomialFamily {M ι : Type*} (theta : ι → (M → M))
    (hcomm : ∀ i j, theta i ∘ theta j = theta j ∘ theta i) :
    ∃ thetaPow : (ι →₀ ℕ) → (M → M), IsThetaMonomialFamily M theta thetaPow := by
  let := thetaSubmonoid_isMulCommutative theta hcomm
  refine ⟨fun K ↦ ((K.prod fun i k ↦ thetaGen theta i ^ k : thetaSubmonoid theta) :
    Function.End M), ?_, ?_⟩
  · exact congrArg Subtype.val
      (Finsupp.prod_zero_index (h := fun i k ↦ thetaGen theta i ^ k))
  · intro i K
    refine congrArg Subtype.val (?_ : _ = thetaGen theta i * _)
    rw [Finsupp.prod_add_index' (fun a ↦ pow_zero (thetaGen theta a))
      (fun a b₁ b₂ ↦ pow_add (thetaGen theta a) b₁ b₂), mul_comm,
      Finsupp.prod_single_index (h := fun j k ↦ thetaGen theta j ^ k)
        (pow_zero (thetaGen theta i)), pow_one]

private theorem thetaIterate_map_add {M : Type*} [AddCommGroup M] {f : M → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (b : ℕ) (x y : M) :
    f^[b] (x + y) = f^[b] x + f^[b] y := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, hf]

/-- The composite operators are additive when the `θ_i` are. -/
private theorem IsThetaMonomialFamily.map_add {M ι : Type*} [AddCommGroup M]
    {theta : ι → (M → M)} {thetaPow : (ι →₀ ℕ) → (M → M)}
    (h : IsThetaMonomialFamily M theta thetaPow)
    (hadd : ∀ (i : ι) (x y : M), theta i (x + y) = theta i x + theta i y) (K : ι →₀ ℕ)
    (x y : M) : thetaPow K (x + y) = thetaPow K x + thetaPow K y := by
  classical
  induction K using Finsupp.induction with
  | zero => rw [h.apply_zero]; rfl
  | single_add a b K _ _ ih =>
      have h2 : Finsupp.single a b + K = K + Finsupp.single a b := by abel
      rw [h2, h.add_single]
      change (theta a)^[b] (thetaPow K (x + y)) = _
      rw [ih, thetaIterate_map_add (hadd a)]
      rfl

private theorem thetaIterate_map_sum {M : Type*} [AddCommGroup M] {f : M → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (b : ℕ) {α : Type*}
    (s : Finset α) (g : α → M) : f^[b] (∑ x ∈ s, g x) = ∑ x ∈ s, f^[b] (g x) :=
  map_sum (AddMonoidHom.mk' f^[b] (thetaIterate_map_add hf b)) g s

private theorem thetaIterate_map_nsmul {M : Type*} [AddCommGroup M] {f : M → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (b c : ℕ) (x : M) :
    f^[b] (c • x) = c • f^[b] x :=
  (AddMonoidHom.mk' f^[b] (thetaIterate_map_add hf b)).map_nsmul c x

/-- The Leibniz rule for the iterates of one operator. -/
private theorem thetaIterate_smul_eq {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    {th : M → M} {de : D → D} (hth : ∀ x y, th (x + y) = th x + th y)
    (hleib : ∀ (a : D) (m : M), th (a • m) = a • th m + de a • m) (n : ℕ) (a : D) (m : M) :
    th^[n] (a • m) = ∑ q ∈ antidiagonal n, n.choose q.1 • (de^[q.1] a • th^[q.2] m) := by
  induction n generalizing a m with
  | zero => simp
  | succ n ih =>
      have hA : th^[n] (a • th m) =
          ∑ q ∈ antidiagonal (n + 1), n.choose q.1 • (de^[q.1] a • th^[q.2] m) := by
        rw [Finset.Nat.sum_antidiagonal_succ' (f := fun q : ℕ × ℕ ↦
            n.choose q.1 • (de^[q.1] a • th^[q.2] m)), Nat.choose_succ_self, zero_smul,
          zero_add, ih a (th m)]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Function.iterate_succ_apply]
      have hB : th^[n] (de a • m) =
          ∑ q ∈ antidiagonal n, n.choose q.1 • (de^[q.1 + 1] a • th^[q.2] m) := by
        rw [ih (de a) m]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Function.iterate_succ_apply]
      rw [Function.iterate_succ_apply, hleib, thetaIterate_map_add hth, hA, hB,
        Finset.Nat.sum_antidiagonal_succ (f := fun q : ℕ × ℕ ↦
          (n + 1).choose q.1 • (de^[q.1] a • th^[q.2] m)),
        Finset.Nat.sum_antidiagonal_succ (f := fun q : ℕ × ℕ ↦
          n.choose q.1 • (de^[q.1] a • th^[q.2] m)),
        add_assoc, ← Finset.sum_add_distrib]
      refine congrArg₂ _ (by rw [Nat.choose_zero_right, Nat.choose_zero_right])
        (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [Nat.choose_succ_succ', add_smul, add_comm]

/-- The Leibniz rule for the composite operators:
`θ_L (a · m) = ∑_{J + K = L} (∏_i binom(l_i, j_i)) · (∂_J a · θ_K m)`. -/
private theorem thetaPow_smul_eq {D M ι : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    [DecidableEq ι] {theta : ι → (M → M)} {thetaPow : (ι →₀ ℕ) → (M → M)}
    {delta : ι → (D → D)} {deltaPow : (ι →₀ ℕ) → (D → D)}
    (hfamM : IsThetaMonomialFamily M theta thetaPow)
    (hfamD : IsThetaMonomialFamily D delta deltaPow)
    (hthAdd : ∀ (i : ι) (x y : M), theta i (x + y) = theta i x + theta i y)
    (hleib : ∀ (i : ι) (a : D) (m : M), theta i (a • m) = a • theta i m + delta i a • m)
    (a : D) (m : M) (s : Finset ι) (L : ι →₀ ℕ) (hL : L.support ⊆ s) :
    thetaPow L (a • m) =
      ∑ P ∈ antidiagonal L,
        (∏ i ∈ s, (L i).choose (P.1 i)) • (deltaPow P.1 a • thetaPow P.2 m) := by
  classical
  induction s using Finset.induction generalizing L with
  | empty =>
      have hL0 : L = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hL)
      subst hL0
      simp [hfamM.apply_zero, hfamD.apply_zero]
  | @insert j s hj ih =>
      have hne : ∀ i ∈ s, i ≠ j := fun i hi ↦ ne_of_mem_of_not_mem hi hj
      have hL' : (L.erase j).support ⊆ s := by
        intro i hi
        rw [Finsupp.support_erase, Finset.mem_erase] at hi
        exact (Finset.mem_insert.mp (hL hi.2)).resolve_left hi.1
      have heq : L.erase j + Finsupp.single j (L j) = L := by
        rw [add_comm]; exact Finsupp.single_add_erase j L
      have hthetaL : thetaPow L (a • m) =
          (theta j)^[L j] (thetaPow (L.erase j) (a • m)) :=
        congrFun (heq ▸ hfamM.add_single (L.erase j) j (L j)) (a • m)
      have hterm : ∀ P ∈ antidiagonal (L.erase j),
          (theta j)^[L j] ((∏ i ∈ s, ((L.erase j) i).choose (P.1 i)) •
              (deltaPow P.1 a • thetaPow P.2 m)) =
            ∑ uv ∈ antidiagonal (L j),
              (∏ i ∈ insert j s, (L i).choose ((Finsupp.single j uv.1 + P.1) i)) •
                (deltaPow (Finsupp.single j uv.1 + P.1) a •
                  thetaPow (Finsupp.single j uv.2 + P.2) m) := by
        intro P hP
        rw [mem_antidiagonal] at hP
        have hP1j : P.1 j = 0 := by
          have h := congrArg (fun g : ι →₀ ℕ ↦ g j) hP
          simp only [Finsupp.add_apply, Finsupp.erase_same] at h
          omega
        rw [thetaIterate_map_nsmul (hthAdd j) (L j),
          thetaIterate_smul_eq (hthAdd j) (hleib j) (L j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun uv _ ↦ ?_
        have hd : (delta j)^[uv.1] (deltaPow P.1 a) =
            deltaPow (Finsupp.single j uv.1 + P.1) a := by
          have h2 : Finsupp.single j uv.1 + P.1 = P.1 + Finsupp.single j uv.1 := add_comm _ _
          rw [h2, congrFun (hfamD.add_single P.1 j uv.1) a]
          rfl
        have ht : (theta j)^[uv.2] (thetaPow P.2 m) =
            thetaPow (Finsupp.single j uv.2 + P.2) m := by
          have h2 : Finsupp.single j uv.2 + P.2 = P.2 + Finsupp.single j uv.2 := add_comm _ _
          rw [h2, congrFun (hfamM.add_single P.2 j uv.2) m]
          rfl
        have hcoef : (∏ i ∈ insert j s, (L i).choose ((Finsupp.single j uv.1 + P.1) i)) =
            (∏ i ∈ s, ((L.erase j) i).choose (P.1 i)) * (L j).choose uv.1 := by
          rw [Finset.prod_insert hj, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hne i hi), zero_add,
              Finsupp.erase_ne (hne i hi)]
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hP1j, add_zero]
        rw [hd, ht, hcoef, smul_smul]
      rw [hthetaL, ih (L.erase j) hL', thetaIterate_map_sum (hthAdd j) (L j),
        Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact (Finsupp.sum_antidiagonal_eq_sum_antidiagonal_erase j L
        (fun uu vv ↦ (∏ i ∈ insert j s, (L i).choose (uu i)) •
          (deltaPow uu a • thetaPow vv m))).symm

end ThetaMonomial

section LinearTerms
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

private def delta {X Z : Cris S} (f g : X ⟶ Z) (b : X.B) : Z.B.ideal :=
  ⟨f.hom b - g.hom b, Z.ker_eq ▸ RingHom.mem_ker.mpr ((Z.augmentation.map_sub _ _).trans
    (sub_eq_zero.mpr ((AlgHom.congr_fun f.over b).trans (AlgHom.congr_fun g.over b).symm)))⟩

private theorem reducedRes_id (F : Crystal S) (m : ℕ) (X : Cris S) (z : reduced F m X) :
    reducedRes F m (𝟙 X) z = z := by
  obtain ⟨v, rfl⟩ := (multiples X.B (F.value X) m).mkQ_surjective z
  apply congrArg (multiples X.B (F.value X) m).mkQ
  change F.obj.map (𝟙 (op (op X))) v = v
  rw [F.obj.map_id]; rfl

open Finset.HasAntidiagonal

/-- The factorial bound at printed level `r + 1`. -/
private def Bound (X : Cris S) (r : ℕ) : Prop :=
  (((r+1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (r+1) = ⊥

private theorem Bound.mono {X : Cris S} {r s : ℕ} (h : Bound X r) (hrs : r ≤ s) : Bound X s :=
  le_bot_iff.mp (((pdSystem X.B.dividedPowers).anti (Nat.succ_le_succ hrs)).trans
    (show (pdSystem X.B.dividedPowers).level (r+1) ≤ ⊥ from le_of_eq h))

private theorem fiberBound (T : CrystalPresentation S) (r : ℕ) : Bound (T.fiber r) r :=
  truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A _ _
    ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, r.succ_pos⟩

private theorem aug_param (T : CrystalPresentation S) (r : ℕ) (t : T.P) :
    (T.fiber r).augmentation (T.parameterMap r t) = T.π t :=
  DFunLike.congr_fun (Cris.presentation_augmentation S T.π T.surjective
    ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, r.succ_pos⟩).choose_spec.1 t

private def param (q : T.Frame) (s : ℕ) (j : Fin q.dim) := T.parameterMap s (q.coord j)

private def push {Y Z : Cris S} (i : Y ⟶ Z) (x : Y.B.ideal) : Z.B.ideal :=
  ⟨i.hom x, i.pd.ideal_comp (Ideal.mem_map_of_mem _ x.property)⟩

private theorem shiftLift (q : T.Frame) {s : ℕ} {Z : Cris S} (hZ : Bound Z s)
    (a : T.fiber s ⟶ Z) (v : Fin q.dim → Z.B.ideal) :
    ∃ g : T.fiber s ⟶ Z, ∀ j, g.hom (param q s j) = a.hom (param q s j) + v j := by
  refine (fiberCoordinateLift T q s Z hZ _ ?_).exists
  intro j
  have hv : Z.augmentation (v j) = 0 := RingHom.mem_ker.mp (Z.ker_eq.symm ▸ (v j).property)
  rw [map_add, hv, add_zero]
  exact (AlgHom.congr_fun a.over _).trans (aug_param T s _)

private theorem zeroMonomial {B : DividedPowerRing.{u}} {d : ℕ} (l : Fin d →₀ ℕ) (hl : l ≠ 0) :
    monomial (0 : Fin d → B.ideal) l = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hl
  exact Finset.prod_eq_zero (Finset.mem_univ i) (B.dividedPowers.dpow_eval_zero hi)

private theorem indexInd {ι : Type*} {P : (ι →₀ ℕ) → Prop}
    (zero : P 0) (step : ∀ k i, P k → P (k + Finsupp.single i 1)) (k : ι →₀ ℕ) : P k := by
  refine Finsupp.induction k zero fun i n l _ hn0 ih ↦ ?_
  clear hn0
  induction n with
  | zero => rw [Finsupp.single_zero, zero_add]; exact ih
  | succ n hn =>
    rw [show n+1 = n + 1 from rfl, Finsupp.single_add, add_right_comm]
    exact step _ _ hn

private theorem extendRead {V W R U : Type*} [AddCommGroup V] [AddCommGroup W] [CommRing R] [Module R W]
    [AddCommGroup U] {d : ℕ} {B : DividedPowerRing.{u}} [Module B U]
    (i : R →+* B) (a : W →ₛₗ[i] U) (p : U →+ W) (b : V → W) (c : W →+ V)
    (v : Fin d → B.ideal) (w : Fin d → B.ideal) (j : Fin d)
    (k : Fin d →₀ ℕ) (t : (Fin d →₀ ℕ) → R)
    (hv : ∀ l, monomial v l = i (t l))
    (hp : ∀ l z, p (monomial w l • a z) = if l = Finsupp.single j 1 then z else 0)
    (hc : ∀ l x, c (t l • b x) = if l = k then x else 0) (l : Fin d →₀ ℕ) (x : V) :
    c (p (monomial (v+w) l • a (b x))) = if l = k + Finsupp.single j 1 then x else 0 := by
  rw [monomial_add, Finset.sum_smul, map_sum, map_sum]
  let u := Finsupp.single j 1
  refine Eq.trans (b := ∑ z ∈ antidiagonal l, if (k, u) = z then x else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hv, mul_comm, mul_smul, ← a.map_smulₛₗ, hp]
    by_cases h : (k, u) = z
    · subst z; rw [ite_eq_left rfl, ite_eq_left rfl, hc, ite_eq_left rfl]
    rw [ite_eq_right h]
    split_ifs with h'
    · rw [hc, ite_eq_right (fun e ↦ h (Prod.ext e.symm h'.symm))]
    · exact c.map_zero
  · simp only [Finset.sum_ite_eq, mem_antidiagonal, u, eq_comm (a := l)]

private def iterates {M : T.ModuleSystem} (c : Connection M) (q : T.Frame) (h : c.IsIntegrable q) :=
  (exists_isThetaMonomialFamily (fun j ↦ ⇑(c.component q j)) (fun i j ↦
    funext ((c.isIntegrable_iff_commute q).mp h i j))).choose

private theorem iterates_spec {M : T.ModuleSystem} (c : Connection M) (q : T.Frame) (h : c.IsIntegrable q) :
    IsThetaMonomialFamily M.limit (fun j ↦ c.component q j) (iterates c q h) :=
  (exists_isThetaMonomialFamily (fun j ↦ ⇑(c.component q j)) (fun i j ↦
    funext ((c.isIntegrable_iff_commute q).mp h i j))).choose_spec

private def powers (M : CrystalMIC q) := iterates M.connection q M.integrable

private theorem powers_spec (M : CrystalMIC q) :
    IsThetaMonomialFamily M.system.limit (fun j ↦ M.connection.component q j) (powers M) :=
  iterates_spec M.connection q M.integrable

private def ev (F : Crystal S) (T : CrystalPresentation S) (r : ℕ) :
    (evaluated F T).limit →ₛₗ[T.scalarProjection r] F.value (T.fiber r) := (evaluated F T).proj r

/-- Shift only coordinate `j` by the square-zero class of 1. Projection to
the new summand extracts the linear monomial and acts on crystal sections by
the corresponding connection component, reduced modulo `m`. -/
private theorem dualStep (F : Crystal S) (q : T.Frame) (s m : ℕ) (j : Fin q.dim)
    {Y : Cris S} (hY : Bound Y s) (f : T.fiber s ⟶ Y)
    (hZ : Bound (dual Y (Y.B ⧸ multiples Y.B Y.B m)) s) :
    let Z := dual Y (Y.B ⧸ multiples Y.B Y.B m)
    let a : Y ⟶ Z := inc
    ∃ (g : T.fiber s ⟶ Z) (v : Fin q.dim → Z.B.ideal) (ρ : reduced F m Z →+ reduced F m Y),
      (∀ i, g.hom (param q s i) = a.hom (f.hom (param q s i)) + v i) ∧
      (∀ l y, ρ (monomial v l • reducedRes F m a y) =
        if l = Finsupp.single j 1 then y else 0) ∧
      ∀ x, ρ (redMk F m Z (res F g (ev F T s x))) =
        redMk F m Y (res F f (ev F T s ((evaluatedConnection F T).component q j x))) := by
  intro Z a
  let L := Y.B ⧸ multiples Y.B Y.B m
  let u := (multiples Y.B Y.B m).mkQ 1
  let ε : Z.B := TrivSqZeroExt.inr u
  let v (i : Fin q.dim) : Z.B.ideal := ⟨if i = j then ε else 0, by
    split_ifs
    · exact Y.B.ideal.zero_mem
    · exact Z.B.ideal.zero_mem⟩
  have vj : (v j : Z.B) = ε := ite_eq_left rfl
  have vi (i : Fin q.dim) (hne : i ≠ j) : (v i : Z.B) = 0 := ite_eq_right hne
  have h2 (k : ℕ) : Z.B.dividedPowers.dpow (k+2) (v j) = 0 := by
    rw [vj]
    exact dual_axis u k
  obtain ⟨g, hg⟩ := shiftLift q hZ (f ≫ a) v
  have hgp : g ≫ pr = f := by
    apply arrow_ext_coordinates T q s hY
    intro i
    change (g.hom (param q s i) : TrivSqZeroExt Y.B L).fst = _
    rw [hg]
    change f.hom (param q s i) + ((v i : Z.B) : TrivSqZeroExt Y.B L).fst = _
    by_cases hi : i = j
    · subst i; rw [vj]; exact add_zero _
    · rw [vi i hi]; exact add_zero _
  obtain ⟨w, hw⟩ := scalarTangentRead F Y m
  obtain ⟨ρ, hρ⟩ := dualRead F Y L m w
  have hbase (y : reduced F m Y) : ρ (reducedRes F m a y) = 0 := by
    have h := hρ (1 : Z.B) y
    rw [one_smul] at h
    exact h.trans (congrArg (fun l : Module.End Y.B (reduced F m Y) ↦ l y) w.map_zero)
  have hread (y : reduced F m Y) : ρ (ε • reducedRes F m a y) = y :=
    (hρ ε y).trans (congrArg (fun l : Module.End Y.B (reduced F m Y) ↦ l y) hw)
  refine ⟨g, v, ρ, hg, fun l y ↦ ?_, fun x ↦ ?_⟩
  · rw [monomial_axis j v vi h2, vj]
    by_cases h : l = 0
    · subst l
      rw [ite_eq_left rfl, one_smul, hbase, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
    rw [ite_eq_right h]
    split_ifs
    · exact hread _
    · rw [zero_smul, map_zero]
  obtain ⟨_, _, hsec⟩ := (T.fiber s).firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨k, hk, hk'⟩ := dualFirstOrder f g hgp l r hl hr
  let w' i := ev F T s ((evaluatedConnection F T).component q i x)
  have hd := congrArg ρ (congrArg (redMk F m Z) (firstOrderDifference F (f ≫ a) g l r k hl hr hk hk' (ev F T s x)
    (param q s) w' ((evaluatedConnection F T).eval_eq_sum q s x)))
  have hres (y) : redMk F m Z (res F (f ≫ a) y) = reducedRes F m a (redMk F m Y (res F f y)) :=
    congrArg (redMk F m Z) (res_comp F f a y).symm
  simp only [map_sub, map_sum, map_smul, hres, hbase, sub_zero, hg, add_sub_cancel_left] at hd
  refine hd.trans ((Finset.sum_eq_single j ?_ (fun h ↦ False.elim (h (Finset.mem_univ j)))).trans ?_)
  · intro i _ hij
    rw [vi i hij, zero_smul, map_zero]
  · rw [vj, hread]

end LinearTerms

section Coefficients
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

/-- Starting at index `r`, the level needed to extract a coefficient of
degree `d` modulo `m`. We use `m = 0` to recover integral coefficients. -/
private def depth (r m d : ℕ) : ℕ := if m = (r+1).factorial then r else r+d

private theorem depth_step {r m d : ℕ} {Y : Cris S} (hY : Bound Y (depth r m d)) :
    Bound (dual Y (Y.B ⧸ multiples Y.B Y.B m)) (depth r m (d+1)) := by
  let L := Y.B ⧸ multiples Y.B Y.B m
  let n := depth r m d
  let a : ℕ+ := ⟨(n+1).factorial, Nat.factorial_pos _⟩
  let b : ℕ+ := ⟨n+1, n.succ_pos⟩
  by_cases h : m = (r+1).factorial
  · have hn : depth r m (d+1) = n := by simp only [depth, n, ite_eq_left h]
    have ha : (a : ℕ) = m := by change (depth r m d + 1).factorial = m; rw [depth, ite_eq_left h, h]
    rw [hn]
    exact tangentBound Y L a b (fun x ↦ by rw [ha]; exact mod_kills Y.B m x) hY
  · have hn : depth r m (d+1) = n+1 := by simp only [depth, n, ite_eq_right h, Nat.add_assoc]
    rw [hn]
    have he := tangentNext Y L a b hY
    let Z := dual Y L
    have hz : (((n+1).factorial : ℕ) : Z.B) • Z.B.dividedPowers.pdFiltration (n+1+1) = ⊥ := he
    unfold Bound
    rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, hz, Submodule.smul_bot']

/-- Iterate the square-zero construction once per factor of a multi-index.
The resulting additive map selects just the specified divided monomial. On
sections pulled back via the shifted lift it computes the iterated connection. -/
private theorem reader (F : Crystal S) (q : T.Frame) {s r : ℕ} {X : Cris S}
    (hX : Bound X r) (a : T.fiber s ⟶ X) (m : ℕ) (k : Fin q.dim →₀ ℕ)
    (h : depth r m k.degree ≤ s) :
    ∃ (Y : Cris S) (_ : Bound Y (depth r m k.degree)) (i : X ⟶ Y)
        (g : T.fiber s ⟶ Y) (v : Fin q.dim → Y.B.ideal) (c : reduced F m Y →+ reduced F m X),
      (∀ j, g.hom (param q s j) = i.hom (a.hom (param q s j)) + v j) ∧
      (∀ l x, c (monomial v l • reducedRes F m i x) = if l = k then x else 0) ∧
      ∀ x, c (redMk F m Y (res F g (ev F T s x))) =
        redMk F m X (res F a (ev F T s (iterates (evaluatedConnection F T) q (evaluated_integrable F T q) k x))) := by
  induction k using indexInd with
  | zero =>
    have h0 : depth r m (0 : Fin q.dim →₀ ℕ).degree = r := by simp [depth]
    refine ⟨X, by rw [h0]; exact hX, 𝟙 X, a, 0, AddMonoidHom.id _,
      fun _ ↦ (add_zero _).symm, fun l x ↦ ?_, fun x ↦ ?_⟩
    · rw [reducedRes_id, AddMonoidHom.id_apply]
      split_ifs with h'
      · rw [h', monomial_zero, one_smul]
      · rw [zeroMonomial _ h', zero_smul]
    · rw [(iterates_spec _ _ (evaluated_integrable F T q)).apply_zero]; rfl
  | step k j ih =>
    rw [map_add, Finsupp.degree_single] at h ⊢
    have h' : depth r m k.degree ≤ s := le_trans (by unfold depth; split <;> omega) h
    obtain ⟨Y, hY, i, g, v, c, hg, hc, hv⟩ := ih h'
    let Z := dual Y (Y.B ⧸ multiples Y.B Y.B m)
    have hz : Bound Z (depth r m (k.degree+1)) := depth_step hY
    obtain ⟨g', w, ρ, hg', hw, hρ⟩ := dualStep F q s m j (hY.mono h') g (hz.mono h)
    let b : Y ⟶ Z := inc
    refine ⟨Z, hz, i ≫ b, g', (fun j ↦ push b (v j)) + w, c.comp ρ,
      fun t ↦ ?_, fun l x ↦ ?_, fun x ↦ ?_⟩
    · rw [hg', hg, map_add, add_assoc]; rfl
    · rw [← reducedRes_comp]
      exact extendRead b.hom.toRingHom (reducedRes F m b) ρ (reducedRes F m i) c
        (fun j ↦ push b (v j)) w j k (monomial v)
        (fun l ↦ (monomial_map b.pd (fun _ ↦ rfl) l).symm) hw hc l x
    · rw [AddMonoidHom.comp_apply, hρ, hv, add_comm k,
        (iterates_spec _ _ (evaluated_integrable F T q)).add,
        (iterates_spec _ _ (evaluated_integrable F T q)).single]
      rfl

private theorem expansion (F : Crystal S) (X : Cris S) (d : ℕ) (m n : ℕ+) :
    let Y := diagonal X d m n
    let a := coefficientArrow X d m n
    let u := differenceVar X d m n
    ∀ z : F.value Y, ∃ c : (Fin d →₀ ℕ) →₀ F.value X,
      z = c.sum (fun k x ↦ monomial u k • res F a x) := by
  intro Y a u z
  let : Algebra X.B Y.B := a.hom.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := baseChange F a
  obtain ⟨w, rfl⟩ := e.surjective z
  let f := Finsupp.liftAddHom (fun k ↦ (DistribSMul.toLinearMap Y.B (F.value Y)
    (monomial u k)).toAddMonoidHom.comp (res F a).toAddMonoidHom)
  suffices e w ∈ f.range by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.symm⟩
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact f.range.add_mem hx hy
  | tmul x y =>
    obtain ⟨p, rfl⟩ : ∃ p, polynomialQuot X d m n p = y := Ideal.Quotient.mk_surjective y
    rw [he]
    have h := (PDPoly.basis X.B d).span_eq
    have hp : p ∈ Submodule.span X.B (Set.range (PDPoly.basis X.B d)) := by rw [h]; trivial
    clear h
    induction hp using Submodule.span_induction generalizing x with
    | mem p hp =>
      obtain ⟨k, rfl⟩ := hp
      rw [polynomialQuot_basis]
      exact ⟨Finsupp.single k x, Finsupp.liftAddHom_apply_single _ _ _⟩
    | zero => rw [map_zero, zero_smul]; exact f.range.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_smul]; exact f.range.add_mem (hx _) (hy _)
    | smul b p _ hp =>
      rw [Algebra.smul_def, map_mul, mul_comm, mul_smul]
      have h := hp (b • x)
      rw [map_smulₛₗ] at h
      exact h

end Coefficients

section Expansions
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

private theorem res_id (F : Crystal S) (X : Cris S) (x : F.value X) :
    res F (𝟙 X) x = x := by
  change F.obj.map (𝟙 (op (op X))) x = x
  rw [F.obj.map_id]; rfl

/-- A section on the polynomial thickening is a finite sum by crystal base
change. Substituting any allowed tuple of differences gives the same formula
with the same coefficients, even when the initial expansion is nonunique. -/
private theorem universalExpansion (F : Crystal S) (q : T.Frame) {s : ℕ} {X : Cris S}
    (a : T.fiber s ⟶ X) (x : F.value (T.fiber s)) :
    ∃ c : (Fin q.dim →₀ ℕ) →₀ F.value X, ∀ (Y : Cris S), Bound Y s → ∀ (i : X ⟶ Y)
      (g : T.fiber s ⟶ Y) (v : Fin q.dim → Y.B.ideal),
      (∀ j, g.hom (param q s j) = i.hom (a.hom (param q s j)) + v j) →
      res F g x = c.sum (fun k y ↦ monomial v k • res F i y) := by
  let m : ℕ+ := ⟨(s+1).factorial, Nat.factorial_pos _⟩
  let n : ℕ+ := ⟨s+1, s.succ_pos⟩
  let b := coefficientArrow X q.dim m n
  let u := differenceVar X q.dim m n
  obtain ⟨p, hp⟩ := shiftLift q (diagonalBound X q.dim m n) (a ≫ b) u
  obtain ⟨c, hc⟩ := expansion F X q.dim m n (res F p x)
  refine ⟨c, fun Y hy i g v hg ↦ ?_⟩
  obtain ⟨l, ⟨hl, hv⟩, _⟩ := diagonalLift i q.dim m n hy v
  have he : p ≫ l = g := by
    apply arrow_ext_coordinates T q s hy
    intro j
    change l.hom (p.hom (param q s j)) = g.hom (param q s j)
    rw [hp, hg, map_add, hv]
    exact congrArg (· + (v j : Y.B)) (congrArg (fun f : X ⟶ Y ↦ f.hom (a.hom (param q s j))) hl)
  rw [← he, ← res_comp, hc, map_finsuppSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [map_smulₛₗ, res_comp, hl, monomial_map l.pd hv]

private theorem readExpansion (F : Crystal S) (q : T.Frame) {s r : ℕ} {X : Cris S}
    (hX : Bound X r) (a : T.fiber s ⟶ X) (x : (evaluated F T).limit)
    (c : (Fin q.dim →₀ ℕ) →₀ F.value X)
    (hc : ∀ (Y : Cris S), Bound Y s → ∀ (i : X ⟶ Y) (g : T.fiber s ⟶ Y) (v : Fin q.dim → Y.B.ideal),
      (∀ j, g.hom (param q s j) = i.hom (a.hom (param q s j)) + v j) →
      res F g (ev F T s x) = c.sum (fun k y ↦ monomial v k • res F i y))
    (m : ℕ) (k : Fin q.dim →₀ ℕ) (hk : depth r m k.degree ≤ s) :
    redMk F m X (res F a (ev F T s (iterates (evaluatedConnection F T) q (evaluated_integrable F T q) k x))) =
      redMk F m X (c k) := by
  obtain ⟨Y, hY, i, g, v, ρ, hg, hρ, hr⟩ := reader F q hX a m k hk
  rw [← hr, hc Y (hY.mono hk) i g v hg, map_finsuppSum, map_finsuppSum]
  rw [Finsupp.sum, Finset.sum_eq_single k]
  · rw [map_smul]
    exact (hρ k (redMk F m X (c k))).trans (ite_eq_left rfl)
  · intro l _ hl
    rw [map_smul]
    exact (hρ l (redMk F m X (c l))).trans (ite_eq_right hl)
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, map_zero, smul_zero, map_zero, map_zero]

end Expansions

section QuasiNilpotence
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

/-- The expansion at level r has finite support. Modulo the level factorial we
can read all pure iterates from it, so each axis is eventually zero. -/

private theorem evaluated_quasiNilpotent (F : Crystal S) (T : CrystalPresentation S) (q : T.Frame) :
    (evaluatedConnection F T).IsPDQuasiNilpotent q := by
  refine ⟨evaluated_cartesian F T, fun x r j ↦ ?_⟩
  let X := T.fiber r
  obtain ⟨c, hc⟩ := universalExpansion F q (𝟙 X) (ev F T r x)
  refine ⟨c.support.sup (fun k ↦ k j) + 1, fun n hn ↦ ?_⟩
  have hk : Finsupp.single j n ∉ c.support := by
    intro h
    have ht := Finset.le_sup (s := c.support) (f := fun k ↦ k j) h
    rw [Finsupp.single_eq_same] at ht
    exact Nat.not_succ_le_self _ (hn.trans ht)
  have he := readExpansion F q (fiberBound T r) (𝟙 X) x c hc (r+1).factorial (Finsupp.single j n)
    (by rw [depth, ite_eq_left rfl])
  rw [res_id, Finsupp.notMem_support_iff.mp hk, map_zero,
    (iterates_spec _ _ (evaluated_integrable F T q)).single] at he
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero
    (multiples X.B (F.value X) (r+1).factorial)).mp he
  exact ⟨y, hy.symm⟩

private def evaluatedMIC (F : Crystal S) (T : CrystalPresentation S) (q : T.Frame) : CrystalMIC q where
  system := evaluated F T
  connection := evaluatedConnection F T
  cartesian := evaluated_cartesian F T
  integrable := evaluated_integrable F T q
  quasiNilpotent := evaluated_quasiNilpotent F T q

end QuasiNilpotence

section Morphisms
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
variable {F G : Crystal S}

private def crystalApp (f : F ⟶ G) (X : Cris S) : F.value X →ₗ[X.B] G.value X :=
  (f.hom.app (op (op X))).hom

private theorem crystalApp_natural (f : F ⟶ G) {X Y : Cris S} (p : X ⟶ Y) (z : F.value X) :
    crystalApp f Y (res F p z) = res G p (crystalApp f X z) :=
  ConcreteCategory.congr_hom (f.hom.naturality p.op.op) z

private theorem crystalApp_horizontal (f : F ⟶ G) (X : Cris S) (x : F.value X) :
    (crystalApp f X).rTensor X.Omega (F.connection X x) = G.connection X (crystalApp f X x) := by
  obtain ⟨_, _, hs⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hs .left
  obtain ⟨r, hr, _⟩ := hs .right
  obtain ⟨i, _, hi, hi'⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨j, hinj, hj, hj'⟩ := (G.existsUnique_connection X).exists.choose_spec l r hl hr
  have h (z : F.value X ⊗[X.B] X.Omega) :
      j ((crystalApp f X).rTensor X.Omega z) = crystalApp f X.firstOrder (i z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul v w =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have hleft := congrArg j (LinearMap.rTensor_tmul X.Omega (crystalApp f X) (Submodule.Quotient.mk z) v)
      refine hleft.trans ((hj _ z).trans ?_)
      rw [hi]
      let qz : X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare z
      exact (congrArg (qz • ·) (crystalApp_natural f r v).symm).trans ((crystalApp f X.firstOrder).map_smul qz _).symm
  have hF : i (F.connection X x) = res F l x - res F r x := hi' x
  have hG : j (G.connection X (crystalApp f X x)) = res G l (crystalApp f X x) - res G r (crystalApp f X x) := hj' _
  apply hinj
  rw [h, hF, map_sub, hG, crystalApp_natural, crystalApp_natural]

private theorem step_natural (f : F ⟶ G) (T : CrystalPresentation S) (r : ℕ) (z : F.value (T.fiber (r+1))) :
    evalStep G T r (crystalApp f _ z) = crystalApp f _ (evalStep F T r z) := by
  let p := (T.exists_fiberArrow r).choose
  have hp := (T.exists_fiberArrow r).choose_spec
  rw [evalStep_apply G T r p hp, evalStep_apply F T r p hp, crystalApp_natural]

private def evaluatedMap (T : CrystalPresentation S) (q : T.Frame) (f : F ⟶ G) :
    evaluatedMIC F T q ⟶ evaluatedMIC G T q :=
  let h : (evaluated F T).limit →ₗ[T.CompletedRing] (evaluated G T).limit := {
    toFun := fun z ↦ ⟨fun r ↦ crystalApp f _ ((evaluated F T).proj r z), fun r ↦
      (step_natural f T r _).trans (congrArg (crystalApp f _) ((evaluated F T).compat r z))⟩
    map_add' := fun x y ↦ Subtype.ext (funext fun r ↦ (crystalApp f (T.fiber r)).map_add (x.val r) (y.val r))
    map_smul' := fun a x ↦ Subtype.ext (funext fun r ↦
      (crystalApp f (T.fiber r)).map_smul (T.scalarProjection r a) (x.val r)) }
  { hom := h
    app := fun r ↦ crystalApp f (T.fiber r)
    commutes := fun _ _ ↦ rfl
    horizontal := fun r z ↦ crystalApp_horizontal f (T.fiber r) ((evaluated F T).proj r z) }

private def evaluationFunctor (T : CrystalPresentation S) (q : T.Frame) : Crystal S ⥤ CrystalMIC q where
  obj F := evaluatedMIC F T q
  map f := evaluatedMap T q f
  map_id F := by
    apply CrystalMIC.hom_ext_limit
    ext x
    rfl
  map_comp f g := by
    apply CrystalMIC.hom_ext_limit
    ext x
    rfl

private theorem evaluationFunctor_spec (T : CrystalPresentation S) (q : T.Frame) :
    let E := evaluationFunctor T q
    ∃ e : ∀ (F : Crystal S) r, (E.obj F).system.level r ≃ₗ[(T.fiber r).B] F.value (T.fiber r),
      (∀ F r (f : T.fiber (r+1) ⟶ T.fiber r), f.hom.toRingHom = T.ringStep r →
        ∀ m, e F r ((E.obj F).system.step r m) = F.obj.map f.op.op (e F (r+1) m)) ∧
      (∀ F r m, (e F r).toLinearMap.rTensor (T.fiber r).Omega ((E.obj F).connection.eval r m) =
        F.connection (T.fiber r) (e F r ((E.obj F).system.proj r m))) ∧
      (∀ (F G : Crystal S) (f : F ⟶ G) r m, e G r ((E.map f).app r m) =
        f.hom.app (op (op (T.fiber r))) (e F r m)) := by
  intro E
  exact ⟨fun _ _ ↦ LinearEquiv.refl _ _, fun F r f hf m ↦ evalStep_apply F T r f hf m,
    fun F r m ↦ LinearMap.rTensor_id_apply .., fun _ _ _ _ _ ↦ rfl⟩

end Morphisms

/-! #### Taylor comparison for two lifts of the same presentation -/

section TaylorFormula
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

private theorem kills {X : Cris S} {d : ℕ} (v : Fin d → X.B.ideal) {r : ℕ} (h : Bound X r)
    {k : Fin d →₀ ℕ} (hk : r+1 ≤ k.degree) : (r+1).factorial • monomial v k = 0 := by
  rw [nsmul_eq_mul]
  exact Ideal.mem_bot.mp (h ▸ Submodule.smul_mem_pointwise_smul _ _ _
    (X.B.dividedPowers.prod_dpow_mem_pdFiltration (fun i _ ↦ (v i).property)
      ((Finsupp.degree_eq_sum k) ▸ hk)))

private theorem liftReduction (F : Crystal S) (X : Cris S) (m : ℕ) (z : X.B) (hz : m • z = 0)
    (x y : F.value X) (h : redMk F m X x = redMk F m X y) : z • x = z • y := by
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero (multiples X.B (F.value X) m)).mp
    (show redMk F m X (x-y) = 0 by rw [map_sub, h, sub_self])
  change m • v = x - y at hv
  rw [← sub_eq_zero, ← smul_sub, ← hv, smul_comm, ← smul_assoc, hz, zero_smul]

private def diff {s : ℕ} {X : Cris S} (q : T.Frame) (f g : T.fiber s ⟶ X) (j : Fin q.dim) :=
  delta f g (param q s j)

/-- At degrees at most `r` the extra `r` levels recover coefficients exactly.
For all higher degrees the corresponding monomials kill the ambiguity modulo
`(r+1)!`, so the formula holds in the original module. -/
private theorem crystalFormula (F : Crystal S) (q : T.Frame) {s r : ℕ} {X : Cris S}
    (hX : Bound X r) (hrs : r+r ≤ s) (f g : T.fiber s ⟶ X) (x : (evaluated F T).limit) :
    res F f (ev F T s x) = ∑ᶠ k, monomial (diff q f g) k •
      res F g (ev F T s (powers (evaluatedMIC F T q) k x)) := by
  have h : r ≤ s := by omega
  obtain ⟨c, hc⟩ := universalExpansion F q g (ev F T s x)
  have ht (k) : monomial (diff q f g) k • res F g (ev F T s (powers (evaluatedMIC F T q) k x)) =
      monomial (diff q f g) k • c k := by
    by_cases hk : r+1 ≤ k.degree
    · exact liftReduction F X _ _ (kills _ hX hk) _ _ (readExpansion F q hX g x c hc _ k
        (by rw [depth, ite_eq_left rfl]; exact h))
    · exact liftReduction F X 0 _ (zero_smul ℕ _) _ _ (readExpansion F q hX g x c hc 0 k
        (by unfold depth; split <;> omega))
  rw [hc X (hX.mono h) (𝟙 X) f (diff q f g) (fun j ↦ (add_sub_cancel _ _).symm),
    finsum_congr ht, finsum_eq_sum_of_support_subset _ (s := c.support) ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [res_id]
  · intro i hi
    exact Finsupp.mem_support_iff.mpr fun e ↦ hi (by dsimp only; rw [e, smul_zero])

private theorem upLevel (T : CrystalPresentation S) {r s : ℕ} (h : r ≤ s) :
    ∃ u : T.fiber s ⟶ T.fiber r,
      (∀ t, u.hom (T.parameterMap s t) = T.parameterMap r t) ∧
      (∀ x, u.hom (T.scalarProjection s x) = T.scalarProjection r x) ∧
      ∀ (F : Crystal S) x, res F u (ev F T s x) = ev F T r x := by
  induction h with
  | refl => exact ⟨𝟙 _, fun _ ↦ rfl, fun _ ↦ rfl, fun F x ↦ res_id F _ _⟩
  | @step s hs ih =>
    obtain ⟨u, hu, hv, hw⟩ := ih
    obtain ⟨v, h⟩ := T.exists_fiberArrow s
    refine ⟨v ≫ u, fun t ↦ ?_, fun x ↦ ?_, fun F x ↦ ?_⟩
    · exact (congrArg u.hom (DFunLike.congr_fun h (T.parameterMap (s+1) t))).trans (hu t)
    · exact (congrArg u.hom ((DFunLike.congr_fun h (T.scalarProjection (s+1) x)).trans
        (show T.ringStep s (T.scalarProjection (s+1) x) = T.scalarProjection s x from
          T.filtration.compat (T.completionEquiv x) (Nat.le_succ (s+1))))).trans (hv x)
    · rw [← res_comp, ← evalStep_apply F T s v h]
      exact (congrArg (res F u) ((evaluated F T).compat s x)).trans (hw F x)

private theorem transportFormula (F : Crystal S) (q : T.Frame) {s : ℕ} {X : Cris S}
    (hX : Bound X s) (f g : T.fiber s ⟶ X) (x : (evaluated F T).limit) :
    res F f (ev F T s x) = ∑ᶠ k, monomial (diff q f g) k •
      res F g (ev F T s (powers (evaluatedMIC F T q) k x)) := by
  obtain ⟨u, hu, _, hw⟩ := upLevel T (Nat.le_add_right s s)
  have hd : diff q (u ≫ f) (u ≫ g) = diff q f g := by
    funext j
    apply Subtype.ext
    exact congrArg (fun z ↦ f.hom z - g.hom z) (hu _)
  have hf := crystalFormula F q hX le_rfl (u ≫ f) (u ≫ g) x
  rw [hd, ← res_comp, hw] at hf
  exact hf.trans (finsum_congr fun k ↦ by
    rw [← res_comp]
    exact congrArg (fun y ↦ monomial (diff q f g) k • res F g y) (hw F _))

end TaylorFormula

section Scalars
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

section
variable (T : CrystalPresentation S)

private theorem scalarProjection_coord (r : ℕ) (x : T.CompletedRing) :
    T.scalarProjection r x = (T.completionEquiv x).val (r+1) := rfl

private theorem scalarProjection_surjective (r : ℕ) :
    Function.Surjective (T.scalarProjection r) := by
  intro x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨T.completionEquiv.symm (T.filtration.of y),
    (scalarProjection_coord T r _).trans (congrArg (fun z : T.filtration.limit ↦ z.val (r+1))
      (T.completionEquiv.apply_symm_apply _)) |>.trans hy⟩

private theorem regularLimit_lift (x : ∀ r, (T.fiber r).B)
    (hx : ∀ r, T.ringStep r (x (r+1)) = x r) :
    ∃ m : T.CompletedRing, ∀ r, T.scalarProjection r m = x r := by
  let F := T.filtration
  let y : (n : ℕ) → T.envelope.object ⧸ F.level n
    | 0 => F.step 0 (x 0)
    | n+1 => x n
  have hy : y ∈ F.limit := by
    show y ∈ TauCeti.ringTowerLimit F.step
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    cases n with
    | zero => rfl
    | succ n => exact hx n
  refine ⟨T.completionEquiv.symm ⟨y, hy⟩, fun r ↦ ?_⟩
  rw [scalarProjection_coord T, T.completionEquiv.apply_symm_apply]

private theorem regularLimit_separated (x y : T.CompletedRing)
    (h : ∀ r, T.scalarProjection r x = T.scalarProjection r y) : x = y := by
  apply T.completionEquiv.injective
  refine Subtype.ext (funext fun n ↦ ?_)
  cases n with
  | succ n => exact h n
  | zero =>
      exact (T.filtration.compat (T.completionEquiv x) (Nat.le_succ 0)).symm.trans
        ((congrArg (T.filtration.step 0) (h 0)).trans
          (T.filtration.compat (T.completionEquiv y) (Nat.le_succ 0)))

private def regular : T.CompletedRing ≃ (evaluated (structureCrystal S) T).limit := by
  let F := structureCrystal S
  let f : T.CompletedRing → (evaluated F T).limit := fun x ↦ ⟨fun r ↦ T.scalarProjection r x, fun r ↦
    (show (T.exists_fiberArrow r).choose.hom.toRingHom (T.scalarProjection (r+1) x) = T.scalarProjection r x from
      (DFunLike.congr_fun (T.exists_fiberArrow r).choose_spec _).trans
        (T.filtration.compat (T.completionEquiv x) (Nat.le_succ (r+1))))⟩
  refine Equiv.ofBijective f ⟨fun x y h ↦ regularLimit_separated T x y (fun r ↦ congrArg (ev F T r) h), ?_⟩
  intro z
  obtain ⟨x, hx⟩ := regularLimit_lift T (fun r ↦ ev F T r z) (fun r ↦
    (DFunLike.congr_fun (T.exists_fiberArrow r).choose_spec _).symm.trans ((evaluated F T).compat r z))
  exact ⟨x, (evaluated F T).separated _ _ hx⟩
end

private def scalarPowers (q : T.Frame) (k : Fin q.dim →₀ ℕ) (x : T.CompletedRing) :=
  (regular T).symm (powers (evaluatedMIC (structureCrystal S) T q) k (regular T x))

private def partialScalar (q : T.Frame) (j : Fin q.dim) (x : T.CompletedRing) :=
  (regular T).symm ((evaluatedConnection (structureCrystal S) T).component q j (regular T x))

private theorem scalarSpec (q : T.Frame) :
    IsThetaMonomialFamily T.CompletedRing (partialScalar q) (scalarPowers q) := by
  have h := powers_spec (evaluatedMIC (structureCrystal S) T q)
  constructor
  · funext x
    unfold scalarPowers
    rw [h.1]; exact (regular T).symm_apply_apply _
  · intro i k
    funext x
    simp only [scalarPowers, partialScalar, h.2, Function.comp_apply]
    exact congrArg (fun z ↦ (regular T).symm ((evaluatedConnection (structureCrystal S) T).component q i z))
      ((regular T).apply_symm_apply _).symm

/-- The structure crystal gives the scalar Taylor formula on the completion. -/
private theorem scalarTaylor (q : T.Frame) {s : ℕ} {X : Cris S}
    (hX : Bound X s) (f g : T.fiber s ⟶ X) (x : T.CompletedRing) :
    f.hom (T.scalarProjection s x) = ∑ᶠ k, monomial (diff q f g) k *
      g.hom (T.scalarProjection s (scalarPowers q k x)) := by
  refine (transportFormula (structureCrystal S) q hX f g (regular T x)).trans (finsum_congr fun k ↦ ?_)
  have he (z : (evaluated (structureCrystal S) T).limit) :
      T.scalarProjection s ((regular T).symm z) = (ev (structureCrystal S) T s z : (T.fiber s).B) :=
    congrArg (ev (structureCrystal S) T s) ((regular T).apply_symm_apply z)
  exact congrArg (fun a ↦ monomial (diff q f g) k * g.hom a) (he _).symm

private theorem connection_one (X : Cris S) :
    (structureCrystal S).connection X (1 : X.B) = 0 := by
  obtain ⟨_, _, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨ι, hi, _, hd⟩ := ((structureCrystal S).existsUnique_connection X).exists.choose_spec l r hl hr
  apply hi
  exact (hd (1 : X.B)).trans (((congrArg₂ (fun a b : X.firstOrder.B ↦ a - b) l.hom.map_one
    r.hom.map_one).trans (sub_self _)).trans ι.map_zero.symm)

private theorem scalarD (q : T.Frame) (s : ℕ) (x : T.CompletedRing) :
    (T.fiber s).d (T.scalarProjection s x) =
      ∑ j, T.scalarProjection s (partialScalar q j x) • (T.fiber s).d (param q s j) := by
  let X := T.fiber s
  let F := structureCrystal S
  let c := evaluatedConnection F T
  let a := T.scalarProjection s x
  let e := TensorProduct.lid X.B X.Omega
  have he (z : (evaluated F T).limit) :
      T.scalarProjection s ((regular T).symm z) = (ev F T s z : X.B) :=
    congrArg (ev F T s) ((regular T).apply_symm_apply z)
  let b (j : Fin q.dim) : X.B := ev F T s (c.component q j (regular T x))
  have h : F.connection X a = ∑ j, b j ⊗ₜ[X.B]
      X.d (param q s j) := c.eval_eq_sum q s (regular T x)
  have h1 : F.connection X a = (1 : X.B) ⊗ₜ[X.B] X.d a := by
    have ha : a • (1 : X.B) = a := mul_one _
    have hl := (F.connection X).leibniz a (1 : X.B)
    exact (congrArg (F.connection X) ha.symm).trans
      (hl.trans (by rw [show F.connection X (1 : X.B) = 0 from connection_one X, smul_zero]; rw [zero_add]; rfl))
  have h' : e ((1 : X.B) ⊗ₜ[X.B] X.d a) = _ := congrArg e (h1.symm.trans h)
  rw [TensorProduct.lid_tmul, one_smul, map_sum] at h'
  refine h'.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [TensorProduct.lid_tmul]; exact congrArg (· • X.d (param q s j)) (he _).symm

section
variable {M : T.ModuleSystem}

private def frameEquiv (q : T.Frame) : KaehlerDifferential A T.P ≃ₗ[T.P] (Fin q.dim → T.P) :=
  letI : Algebra (MvPolynomial (Fin q.dim) A) T.P :=
    (MvPolynomial.aeval (R := A) q.coord).toRingHom.toAlgebra
  letI : IsScalarTower A (MvPolynomial (Fin q.dim) A) T.P :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (MvPolynomial.aeval_C _ a).symm
  letI : Algebra.Etale (MvPolynomial (Fin q.dim) A) T.P := q.etale
  let e₁ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin q.dim) A) T.P
  let e₂ := (KaehlerDifferential.mvPolynomialBasis A (Fin q.dim)).equivFun
  let e₃ : T.P ⊗[MvPolynomial (Fin q.dim) A] (Fin q.dim → MvPolynomial (Fin q.dim) A) ≃ₗ[T.P]
      (Fin q.dim → T.P) :=
    (TensorProduct.piRight (MvPolynomial (Fin q.dim) A) T.P T.P
      (fun _ : Fin q.dim ↦ MvPolynomial (Fin q.dim) A)).trans
      (LinearEquiv.piCongrRight fun _ ↦
        TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P)
  e₁.symm.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T.P T.P) e₂).trans e₃)

private theorem frameEquiv_D_coord (q : T.Frame) (j : Fin q.dim) :
    frameEquiv (T := T) q (KaehlerDifferential.D A T.P (q.coord j)) = Pi.single j 1 := by
  let _ : Algebra (MvPolynomial (Fin q.dim) A) T.P :=
    (MvPolynomial.aeval (R := A) q.coord).toRingHom.toAlgebra
  let _ : IsScalarTower A (MvPolynomial (Fin q.dim) A) T.P :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (MvPolynomial.aeval_C _ a).symm
  have _ : Algebra.Etale (MvPolynomial (Fin q.dim) A) T.P := q.etale
  have hcoord : q.coord j = algebraMap (MvPolynomial (Fin q.dim) A) T.P (MvPolynomial.X j) :=
    (MvPolynomial.aeval_X q.coord j).symm
  ext k
  unfold frameEquiv
  simp only [LinearEquiv.trans_apply]
  rw [hcoord, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    Module.Basis.equivFun_apply, KaehlerDifferential.mvPolynomialBasis_repr_D_X,
    Finsupp.single_apply, Pi.single_apply]
  by_cases h : k = j
  · subst h
    simp only [↓reduceIte]
    change TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P (1 ⊗ₜ 1) = 1
    simp only [TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
  · simp only [h, Ne.symm h, ↓reduceIte]
    change TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin q.dim) A) T.P T.P (1 ⊗ₜ 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]

private def tensorFrameEquiv (q : T.Frame) (N : Type*) [AddCommGroup N] [Module T.P N] :
    N ⊗[T.P] KaehlerDifferential A T.P ≃ₗ[T.P] (Fin q.dim → N) :=
  (LinearEquiv.lTensor N (frameEquiv (T := T) q)).trans
    ((TensorProduct.piRight T.P T.P N (fun _ : Fin q.dim ↦ T.P)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid T.P N))

private theorem tensorFrameEquiv_tmul (q : T.Frame) (N : Type*) [AddCommGroup N] [Module T.P N]
    (n : N) (ω : KaehlerDifferential A T.P) (j : Fin q.dim) :
    tensorFrameEquiv (T := T) q N (n ⊗ₜ[T.P] ω) j = frameEquiv (T := T) q ω j • n := by
  simp only [tensorFrameEquiv, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
    TensorProduct.rid_tmul]

private theorem tensorFrameEquiv_symm_apply (q : T.Frame) (N : Type*) [AddCommGroup N]
    [Module T.P N] (v : Fin q.dim → N) :
    (tensorFrameEquiv (T := T) q N).symm v =
      ∑ j, v j ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord j) := by
  apply (tensorFrameEquiv (T := T) q N).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  ext k
  simp only [Finset.sum_apply, tensorFrameEquiv_tmul, frameEquiv_D_coord, Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem component_unique_at (c : Connection M) (q : T.Frame) (m : M.limit)
    (v : Fin q.dim → M.limit)
    (hv : ∀ r, c.eval r m = ∑ j,
      M.proj r (v j) ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.parameterMap r (q.coord j)))
    (j : Fin q.dim) :
    c.component q j m = v j := by
  let _ : Module T.P M.limit := Module.compHom M.limit T.toCompletion
  obtain ⟨p, ⟨hp_gen, hp_inj, _⟩, _⟩ := M.tensorForms_comparison
  have hp_eq : p (∑ i, c.component q i m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) =
      p (∑ i, v i ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) := by
    funext r
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    have h1 : (∑ i, p (c.component q i m ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) r) =
        c.eval r m := by
      rw [c.eval_eq_sum q r m]
      exact Finset.sum_congr rfl fun i _ ↦ hp_gen (c.component q i m) (q.coord i) r
    have h2 : (∑ i, p (v i ⊗ₜ[T.P] KaehlerDifferential.D A T.P (q.coord i)) r) =
        c.eval r m := by
      rw [hv r]
      exact Finset.sum_congr rfl fun i _ ↦ hp_gen (v i) (q.coord i) r
    exact h1.trans h2.symm
  have hz := hp_inj hp_eq
  rw [← tensorFrameEquiv_symm_apply, ← tensorFrameEquiv_symm_apply] at hz
  exact congrFun ((tensorFrameEquiv (T := T) q M.limit).symm.injective hz) j

private theorem componentSmul (c : Connection M) (q : T.Frame) (j : Fin q.dim)
    (a : T.CompletedRing) (m : M.limit) :
    c.component q j (a • m) = a • c.component q j m + partialScalar q j a • m := by
  refine component_unique_at c q (a • m) (fun i ↦ a • c.component q i m + partialScalar q i a • m)
    (fun r ↦ ?_) j
  rw [c.leibniz, add_comm, scalarD q, TensorProduct.tmul_sum, c.eval_eq_sum q r m,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smulₛₗ, map_smulₛₗ, TensorProduct.add_tmul, TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul]
  rfl

private theorem horizontalPowers {M N : CrystalMIC q} (f : M ⟶ N) (k : Fin q.dim →₀ ℕ)
    (x : M.system.limit) : f.hom (powers M k x) = powers N k (f.hom x) := by
  induction k using indexInd with
  | zero => rw [(powers_spec M).1, (powers_spec N).1]; rfl
  | step k i ih =>
    rw [(powers_spec M).2, (powers_spec N).2, Function.comp_apply, Function.comp_apply, ← ih]
    symm
    refine component_unique_at N.connection q _ (fun j ↦ f.hom (M.connection.component q j (powers M k x)))
      (fun r ↦ ?_) i
    rw [← f.horizontal, M.connection.eval_eq_sum q, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.rTensor_tmul, f.commutes]
end

end Scalars

/-! #### Finiteness, continuity and composition of Taylor transport -/

section Continuity
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

section
variable {M : T.ModuleSystem}

private theorem scalar_compat (T : CrystalPresentation S) (k : ℕ) (a : T.CompletedRing) :
    T.ringStep k (T.scalarProjection (k+1) a) = T.scalarProjection k a :=
  T.filtration.compat (T.completionEquiv a) (Nat.le_succ (k+1))

private theorem scalar_zero_le {n k : ℕ} (h : n ≤ k) (a : T.CompletedRing)
    (hzero : T.scalarProjection k a = 0) : T.scalarProjection n a = 0 := by
  induction h with
  | refl => exact hzero
  | step h ih =>
    apply ih
    rw [← scalar_compat, hzero, map_zero]

private theorem proj_zero_le {n k : ℕ} (h : n ≤ k) (m : M.limit)
    (hzero : M.proj k m = 0) : M.proj n m = 0 := by
  induction h with
  | refl => exact hzero
  | step h ih =>
    apply ih
    rw [← M.compat, hzero, map_zero]

private theorem step_kernel_lift {n k : ℕ} (hnk : n ≤ k) {W : Type*} [AddCommGroup W]
    [Module (T.fiber n).B W] (t : M.limit →ₛₗ[T.scalarProjection n] W)
    (x : M.level (k+1)) (hx : M.step k x = 0) :
    ∃ z : M.limit, M.proj (k+1) z = x ∧ t z = 0 := by
  refine Submodule.smul_induction_on ((M.kernel k x).mp hx) ?_ ?_
  · intro a ha y _
    obtain ⟨b, hb⟩ := scalarProjection_surjective T (k+1) a
    obtain ⟨v, hv⟩ := M.proj_surjective (k+1) y
    have hb0 : T.scalarProjection k b = 0 :=
      (scalar_compat T k b).symm.trans ((congrArg (T.ringStep k) hb).trans ha)
    exact ⟨b • v, by rw [map_smulₛₗ, hb, hv],
      by rw [map_smulₛₗ, scalar_zero_le hnk b hb0, zero_smul]⟩
  · intro a b ha hb
    obtain ⟨z, hz, htz⟩ := ha
    obtain ⟨w, hw, htw⟩ := hb
    exact ⟨z + w, by rw [map_add, hz, hw], by rw [map_add, htz, htw, zero_add]⟩

/-- Semilinearity permits descent from any level witnessing continuity to
the level through which the scalars act. Remove one adjacent kernel at a time. -/
private theorem descent_kernel (n : ℕ) {W : Type*} [AddCommGroup W] [Module (T.fiber n).B W]
    (t : M.limit →ₛₗ[T.scalarProjection n] W)
    (hc : ∃ s, ∀ m, M.proj s m = 0 → t m = 0) :
    ∀ m, M.proj n m = 0 → t m = 0 := by
  obtain ⟨s, hs⟩ := hc
  rcases le_total s n with h | h
  · exact fun m hm => hs m (proj_zero_le h m hm)
  induction h with
  | refl => exact hs
  | @step k h ih =>
    apply ih
    intro m hm
    obtain ⟨z, hz, htz⟩ := step_kernel_lift h t (M.proj (k+1) m) ((M.compat k m).trans hm)
    have hdiff : t (m - z) = 0 := hs _ (by rw [map_sub, hz, sub_self])
    exact (sub_eq_zero.mp ((t.map_sub m z).symm.trans hdiff)).trans htz

private theorem descend_continuous_semilinear (n : ℕ) {W : Type*} [AddCommGroup W]
    [Module (T.fiber n).B W] (t : M.limit →ₛₗ[T.scalarProjection n] W)
    (hc : ∃ s, ∀ m, M.proj s m = 0 → t m = 0) :
    ∃! u : M.level n →ₗ[(T.fiber n).B] W, ∀ m, u (M.proj n m) = t m := by
  have hinv (m m' : M.limit) (h : M.proj n m = M.proj n m') : t m = t m' :=
    sub_eq_zero.mp ((t.map_sub m m').symm.trans (descent_kernel n t hc _ (by rw [map_sub, h, sub_self])))
  choose l hl using M.proj_surjective n
  let u : M.level n →ₗ[(T.fiber n).B] W := {
    toFun := fun x => t (l x)
    map_add' := fun x y => (hinv _ (l x + l y) (by rw [hl, map_add, hl, hl])).trans (t.map_add _ _)
    map_smul' := fun a x => by
      obtain ⟨b, rfl⟩ := scalarProjection_surjective T n a
      exact (hinv _ (b • l x) (by rw [hl, map_smulₛₗ, hl])).trans (t.map_smulₛₗ _ _) }
  refine ⟨u, fun m => hinv _ _ (hl _), fun v hv => ?_⟩
  exact LinearMap.ext (fun x => (congrArg v (hl x)).symm.trans (hv (l x)))

private def ContinuousOnTower (f : M.limit → M.limit) : Prop :=
  ∀ r, ∃ s, ∀ m, M.proj s m = 0 → M.proj r (f m) = 0

private theorem tower_comp {f g : M.limit → M.limit}
    (hf : ContinuousOnTower f) (hg : ContinuousOnTower g) : ContinuousOnTower (f ∘ g) := by
  intro r
  obtain ⟨s, hs⟩ := hf r
  obtain ⟨k, hk⟩ := hg s
  exact ⟨k, fun m hm => hs _ (hk m hm)⟩

end
open Finset.HasAntidiagonal Function

private theorem groupPairs {ι V : Type*} [DecidableEq ι] [AddCommGroup V] (f : (ι →₀ ℕ) × (ι →₀ ℕ) → V)
    (h : HasFiniteSupport f) :
    (∑ᶠ k, ∑ p ∈ antidiagonal k, f p) = ∑ᶠ i, ∑ᶠ j, f (i, j) := by
  classical
  let g (p : (ι →₀ ℕ) × (ι →₀ ℕ)) := p.1+p.2
  let s := h.toFinset
  rw [← finsum_curry f h, finsum_eq_sum_of_support_subset f (s := s) (fun _ hx ↦ h.mem_toFinset.mpr hx)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (s := s) (t := s.image g)
    (fun _ hp ↦ Finset.mem_image_of_mem _ hp)]
  rw [finsum_eq_sum_of_support_subset _ (s := s.image g) ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ Eq.symm (Finset.sum_subset ?_ ?_)
    · exact fun p hp ↦ mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
    · exact fun p hp hn ↦ by_contra fun h' ↦ hn (Finset.mem_filter.mpr
        ⟨h.mem_toFinset.mpr h', mem_antidiagonal.mp hp⟩)
  · intro k hk
    obtain ⟨p, hp, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact Finset.mem_image.mpr ⟨p, h.mem_toFinset.mpr hf, mem_antidiagonal.mp hp⟩

private theorem powersContinuous (M : CrystalMIC q) (k : Fin q.dim →₀ ℕ) :
    ContinuousOnTower (M := M.system) (powers M k) := by
  induction k using indexInd with
  | zero => rw [(powers_spec M).1]; exact fun r ↦ ⟨r, fun _ h ↦ h⟩
  | step k j ih =>
    rw [(powers_spec M).2]
    exact tower_comp ((M.connection.existsUnique_components q).exists.choose_spec.1 j) ih

private theorem preserveMultiple (M : CrystalMIC q) (r : ℕ) (k : Fin q.dim →₀ ℕ) (x : M.system.limit)
    (h : M.system.proj r x ∈ M.system.factorialMultiples r) :
    M.system.proj r (powers M k x) ∈ M.system.factorialMultiples r := by
  induction k using indexInd with
  | zero => rw [(powers_spec M).1]; exact h
  | step k j ih =>
    rw [(powers_spec M).2, comp_apply, ← Submodule.Quotient.mk_eq_zero]
    let V := M.system.factorialMultiples r
    have he : V.mkQ (M.system.proj r (powers M k x)) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ih
    exact (M.connection.quotientComponent_mk q r j _).symm.trans
      ((congrArg (M.connection.quotientComponent q r j) he).trans (map_zero _))

/-- Commutativity lets us apply a high pure power first. Further components
preserve factorial multiples, leaving finitely many possible exceptions. -/
private theorem finiteExceptional (M : CrystalMIC q) (r : ℕ) (x : M.system.limit) :
    {k | k.degree ≤ r ∨ M.system.proj r (powers M k x) ∉ M.system.factorialMultiples r}.Finite := by
  choose b hb using M.quasiNilpotent.2 x r
  refine Set.Finite.union (t := {k | M.system.proj r (powers M k x) ∉ M.system.factorialMultiples r})
    (Finsupp.finite_of_degree_le (σ := Fin q.dim) r) ?_
  let u := Finsupp.indicator Finset.univ (fun i _ ↦ b i)
  refine (Finset.finite_toSet (Finset.Iic u)).subset fun k hk ↦ Finset.mem_Iic.mpr ?_
  refine Finsupp.le_def.mpr fun i ↦ ?_
  rw [show u i = b i from Finsupp.indicator_of_mem (Finset.mem_univ i) (fun i _ ↦ b i)]
  by_contra! hi
  obtain ⟨z, hz⟩ := hb i (k i) hi.le
  obtain ⟨l, hl⟩ := exists_add_of_le (show Finsupp.single i (k i) ≤ k from Finsupp.single_le_iff.mpr le_rfl)
  apply hk
  rw [hl, (powers_spec M).add, comp_apply, (powers_spec M).single]
  exact preserveMultiple M r _ _ ⟨z, hz.symm⟩

variable {X : Cris S} {W : Type u} [AddCommGroup W] [Module X.B W]

private def LocalAt (M : CrystalMIC q) (r : ℕ) (p : M.system.limit →+ W) : Prop :=
  ∀ x, M.system.proj r x = 0 → p x = 0

private theorem vanishes (M : CrystalMIC q) {r : ℕ} (p : M.system.limit →+ W) (hp : LocalAt M r p)
    {x : M.system.limit} (hx : M.system.proj r x ∈ M.system.factorialMultiples r)
    {b : X.B} (hb : (r+1).factorial • b = 0) : b • p x = 0 := by
  obtain ⟨y, hy⟩ := hx
  change (r+1).factorial • y = M.system.proj r x at hy
  obtain ⟨z, rfl⟩ := M.system.proj_surjective r y
  have he := hp (x - (r+1).factorial • z) (by rw [map_sub, map_nsmul, hy, sub_self])
  rw [map_sub, sub_eq_zero, map_nsmul] at he
  rw [he, smul_comm, ← smul_assoc, hb, zero_smul]

private theorem finiteTerms (M : CrystalMIC q) {r : ℕ} (hX : Bound X r)
    (v : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W) (hp : LocalAt M r p)
    (x : M.system.limit) :
    HasFiniteSupport (fun k ↦ monomial v k • p (powers M k x)) := by
  refine (finiteExceptional M r x).subset fun k hk ↦ or_iff_not_imp_left.mpr fun h e ↦ ?_
  exact hk (vanishes M p hp e (kills v hX (Nat.lt_of_not_ge h)))

/-- Taylor transport of an additive map out of the limit. The sum has finite
support on each element when the map factors through a bounded level. -/
private def shift (M : CrystalMIC q) (v : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W)
    (x : M.system.limit) := ∑ᶠ k, monomial v k • p (powers M k x)

private theorem shiftAdd (M : CrystalMIC q) {r : ℕ} (hX : Bound X r)
    (v : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W) (hp : LocalAt M r p)
    (x y : M.system.limit) : shift M v p (x+y) = shift M v p x + shift M v p y := by
  refine (finsum_congr (fun k ↦ ?_)).trans
    (finsum_add_distrib (finiteTerms M hX v p hp x) (finiteTerms M hX v p hp y))
  rw [(powers_spec M).map_add (fun i ↦ (M.connection.component q i).map_add), map_add, smul_add]

/-- For the finitely many low degrees use continuity of the iterates.
All higher terms vanish on the kernel at level `r` by factorial divisibility. -/
private theorem shiftContinuous (M : CrystalMIC q) {r : ℕ} (hX : Bound X r)
    (v : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W) (hp : LocalAt M r p) :
    ∃ s, ∀ x, M.system.proj s x = 0 → shift M v p x = 0 := by
  choose s hs using fun k ↦ powersContinuous M k r
  let low := (Finsupp.finite_of_degree_le (σ := Fin q.dim) r).toFinset
  refine ⟨max r (low.sup s), fun x hx ↦ finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_⟩
  by_cases hk : k.degree ≤ r
  · have h : s k ≤ low.sup s := Finset.le_sup (f := s) ((Set.Finite.mem_toFinset _).mpr hk)
    exact (congrArg (monomial v k • ·) (hp _ (hs k x (proj_zero_le
      (h.trans (le_max_right _ _)) x hx)))).trans (smul_zero _)
  · exact vanishes M p hp (preserveMultiple M r k x (by rw [proj_zero_le (le_max_left _ _) x hx]
                                                        exact Submodule.zero_mem _))
      (kills v hX (Nat.lt_of_not_ge hk))

end Continuity

section Composition
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

open Finset.HasAntidiagonal Function
variable {X : Cris S} {W : Type u} [AddCommGroup W] [Module X.B W]

private theorem shift_zero (M : CrystalMIC q) (p : M.system.limit →+ W) (x : M.system.limit) :
    shift M (0 : Fin q.dim → X.B.ideal) p x = p x := by
  unfold shift
  rw [finsum_eq_single _ 0 (fun k hk ↦ by rw [zeroMonomial k hk, zero_smul]),
    monomial_zero, one_smul, (powers_spec M).1]
  rfl

/-- Regroup the finite double sum by total multi-index to prove the cocycle law. -/
private theorem shift_shift (M : CrystalMIC q) {r : ℕ} (hX : Bound X r)
    (v w : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W) (hp : LocalAt M r p)
    (x : M.system.limit) :
    (∑ᶠ i, monomial v i • shift M w p (powers M i x)) = shift M (v+w) p x := by
  let f (z : (Fin q.dim →₀ ℕ) × (Fin q.dim →₀ ℕ)) :=
    (monomial v z.1 * monomial w z.2) • p (powers M (z.1+z.2) x)
  have hf : HasFiniteSupport f := by
    have h := finiteExceptional M r x
    refine (h.biUnion (fun k _ ↦ (antidiagonal k).finite_toSet)).subset fun z hz ↦
      Set.mem_iUnion₂.mpr ?_
    refine ⟨z.1+z.2, or_iff_not_imp_left.mpr (fun h' h'' ↦ hz ?_), mem_antidiagonal.mpr rfl⟩
    apply vanishes M p hp h''
    rw [nsmul_eq_mul]
    have hw := X.B.dividedPowers.prod_dpow_mem_pdFiltration (s := Finset.univ)
      (x := fun i ↦ (w i : X.B)) (e := fun i ↦ z.2 i) (fun i _ ↦ (w i).property) le_rfl
    have hv := X.B.dividedPowers.prod_dpow_mem_pdFiltration (s := Finset.univ)
      (x := fun i ↦ (v i : X.B)) (e := fun i ↦ z.1 i) (fun i _ ↦ (v i).property) le_rfl
    rw [map_add, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h'
    exact Ideal.mem_bot.mp (hX ▸ Submodule.smul_mem_pointwise_smul _ _ _
      (X.B.dividedPowers.pdFiltration_antitone (Nat.lt_of_not_ge h')
        (X.B.dividedPowers.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul hv hw))))
  refine Eq.trans (b := ∑ᶠ i, ∑ᶠ j, f (i, j)) (finsum_congr fun i ↦ ?_) ?_
  · rw [shift, smul_finsum' _ (finiteTerms M hX w p hp _)]
    exact finsum_congr fun j ↦ by simp only [f, (powers_spec M).add, Function.comp_apply, mul_smul]
  · rw [← groupPairs f hf]
    refine finsum_congr fun k ↦ ?_
    rw [monomial_add, Finset.sum_smul]
    exact Finset.sum_congr rfl fun z hz ↦ by dsimp only [f]; rw [mem_antidiagonal.mp hz]

private theorem finiteScalar (q : T.Frame) {r : ℕ} (hX : Bound X r) (g : T.fiber r ⟶ X)
    (v : Fin q.dim → X.B.ideal) (a : T.CompletedRing) :
    HasFiniteSupport (fun k ↦ monomial v k * g.hom (T.scalarProjection r (scalarPowers q k a))) := by
  let F := structureCrystal S
  let M := evaluatedMIC F T q
  let p : M.system.limit →+ X.B := (res F g).toAddMonoidHom.comp (ev F T r).toAddMonoidHom
  have hp : LocalAt M r p := fun x hx ↦ (congrArg (res F g) hx).trans (map_zero _)
  refine (finiteTerms M hX v p hp (regular T a)).subset fun k hk he ↦ hk ?_
  have he' (z : (evaluated F T).limit) : T.scalarProjection r ((regular T).symm z) = (ev F T r z : (T.fiber r).B) :=
    congrArg (ev F T r) ((regular T).apply_symm_apply z)
  exact (congrArg (fun y ↦ monomial v k * g.hom y) (he' _)).trans he

/-- The multi-index Leibniz rule and the Taylor formula for completed
scalars change the semilinearity of a map from the lift `g` to the lift `f`. -/
private theorem shift_smul (M : CrystalMIC q) {r : ℕ} (hX : Bound X r) (f g : T.fiber r ⟶ X)
    (p : M.system.limit →+ W) (hp : LocalAt M r p)
    (hs : ∀ a x, p (a • x) = g.hom (T.scalarProjection r a) • p x)
    (a : T.CompletedRing) (x : M.system.limit) :
    shift M (diff q f g) p (a • x) = f.hom (T.scalarProjection r a) • shift M (diff q f g) p x := by
  let v := diff q f g
  let b k := monomial v k * g.hom (T.scalarProjection r (scalarPowers q k a))
  let c k := monomial v k • p (powers M k x)
  let H (z : (Fin q.dim →₀ ℕ) × (Fin q.dim →₀ ℕ)) := b z.1 • c z.2
  have hb : HasFiniteSupport b := finiteScalar q hX g v a
  have hc : HasFiniteSupport c := finiteTerms M hX v p hp x
  have hf : HasFiniteSupport H := by
    refine (hb.prod hc).subset fun z hz ↦ ⟨fun h ↦ hz ?_, fun h ↦ hz ?_⟩
    · exact (congrArg (· • c z.2) h).trans (zero_smul _ _)
    · exact (congrArg (b z.1 • ·) h).trans (smul_zero _)
  rw [scalarTaylor q hX f g, finsum_smul' hb]
  refine Eq.trans (b := ∑ᶠ i, ∑ᶠ j, H (i, j)) ?_ (finsum_congr fun i ↦ (smul_finsum' (b i) hc).symm)
  rw [← groupPairs H hf]
  refine finsum_congr fun k ↦ ?_
  rw [thetaPow_smul_eq (powers_spec M) (scalarSpec q)
    (fun i ↦ (M.connection.component q i).map_add) (componentSmul M.connection q) a x
      Finset.univ k (Finset.subset_univ _), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  dsimp only [H, b, c]
  rw [map_nsmul, hs, smul_comm _ (_ : ℕ), ← smul_assoc, ← mul_smul, ← mul_smul,
    mul_right_comm (monomial v z.1), ← mem_antidiagonal.mp hz]
  have hm : monomial v z.1 * monomial v z.2 =
      (∏ i, ((z.1+z.2) i).choose (z.1 i)) • monomial v (z.1+z.2) := by
    simp only [monomial, Finsupp.add_apply, nsmul_eq_mul, Nat.cast_prod]
    exact X.B.dividedPowers.prod_dpow_mul _ (fun i _ ↦ (v i).property) _ _
  rw [hm]

end Composition

/-! #### Reconstructing the crystal by extension of scalars -/

section Lifts
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

variable {X Y Z : Cris S}

private theorem bounded (X : Cris S) : ∃ r, Bound X r := by
  obtain ⟨m, n, h⟩ := X.bounded
  refine ⟨max (m : ℕ) n - 1, ?_⟩
  unfold Bound
  rw [Nat.sub_add_cancel (le_trans m.pos (le_max_left _ _))]
  exact factorial_smul_pdFiltration_eq_bot X.B.dividedPowers m.pos n.pos h

/-- A lift to the thickening, recorded on the completion so that raising
the level of its representative does not change the lift. -/
private structure Lift (T : CrystalPresentation S) (X : Cris S) where
  val : T.CompletedRing →+* X.B
  realizes : ∃ r, Bound X r ∧ ∃ f : T.fiber r ⟶ X, val = f.hom.toRingHom.comp (T.scalarProjection r)

namespace Lift

private theorem ext {a b : Lift T X} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private def ofArrow {r : ℕ} (hX : Bound X r) (f : T.fiber r ⟶ X) : Lift T X :=
  ⟨_, r, hX, f, rfl⟩

private theorem exists_lift (T : CrystalPresentation S) (X : Cris S) : Nonempty (Lift T X) := by
  obtain ⟨r, hX⟩ := bounded X
  obtain ⟨a, ha⟩ := X.exists_lift T.π T.surjective
  obtain ⟨f, _⟩ := (factor_at_level T r X hX a ha).exists
  exact ⟨ofArrow hX f⟩

private theorem increase (a : Lift T X) :
    ∃ r, ∀ s ≥ r, ∃ h : Bound X s, ∃ f : T.fiber s ⟶ X, a = ofArrow h f := by
  obtain ⟨r, h, f, hf⟩ := a.realizes
  refine ⟨r, fun s hs ↦ ?_⟩
  obtain ⟨i, _, hi, _⟩ := upLevel T hs
  refine ⟨h.mono hs, i ≫ f, ext (hf.trans (RingHom.ext fun x ↦ ?_))⟩
  exact congrArg f.hom (hi x).symm

private def map (a : Lift T X) (i : X ⟶ Y) : Lift T Y where
  val := i.hom.toRingHom.comp a.val
  realizes := by
    obtain ⟨r, h⟩ := a.increase
    obtain ⟨s, hs⟩ := bounded Y
    obtain ⟨_, f, he⟩ := h _ (le_max_left r s)
    exact ⟨_, hs.mono (le_max_right r s), f ≫ i, by rw [he]; rfl⟩

private theorem common (a b : Lift T X) : ∃ r, ∃ h : Bound X r, ∃ f g : T.fiber r ⟶ X,
    a = ofArrow h f ∧ b = ofArrow h g := by
  obtain ⟨r, hr⟩ := a.increase
  obtain ⟨s, hs⟩ := b.increase
  obtain ⟨h, f, hf⟩ := hr _ (le_max_left r s)
  obtain ⟨_, g, hg⟩ := hs _ (le_max_right r s)
  exact ⟨_, h, f, g, hf, hg⟩

private theorem aug (a : Lift T X) (t : T.P) : X.augmentation (a.val (T.toCompletion t)) = T.π t := by
  obtain ⟨_, _, f, h⟩ := a.realizes
  rw [h, RingHom.comp_apply, T.scalarProjection_toCompletion]
  exact (AlgHom.congr_fun f.over _).trans (aug_param T _ _)

private def sub (q : T.Frame) (a b : Lift T X) (j : Fin q.dim) : X.B.ideal :=
  ⟨a.val (T.toCompletion (q.coord j)) - b.val (T.toCompletion (q.coord j)),
    X.ker_eq ▸ RingHom.mem_ker.mpr ((X.augmentation.map_sub _ _).trans
      (sub_eq_zero.mpr ((a.aug _).trans (b.aug _).symm)))⟩

private theorem sub_arrow (q : T.Frame) {r : ℕ} (hX : Bound X r) (f g : T.fiber r ⟶ X) :
    sub q (ofArrow hX f) (ofArrow hX g) = diff q f g := by
  funext j
  apply Subtype.ext
  exact congrArg (fun t ↦ f.hom t - g.hom t) (T.scalarProjection_toCompletion r _)
end Lift

variable {W U : Type u} [AddCommGroup W] [AddCommGroup U]

private structure Along (M : CrystalMIC q) (a : Lift T X) [Module X.B W] (p : M.system.limit →+ W) : Prop where
  continuous : ∃ r, LocalAt M r p
  smul : ∀ t x, p (t • x) = a.val t • p x

private theorem Along.localAt [Module X.B W] {M : CrystalMIC q} {r : ℕ} {f : T.fiber r ⟶ X}
    {h : Bound X r} {p : M.system.limit →+ W} (hp : Along M (Lift.ofArrow h f) p) : LocalAt M r p := by
  let : Module (T.fiber r).B W := Module.compHom W f.hom.toRingHom
  let t : M.system.limit →ₛₗ[T.scalarProjection r] W := { __ := p, map_smul' := hp.smul }
  exact descent_kernel r t hp.continuous

private theorem Along.move [Module X.B W] {M : CrystalMIC q} {a : Lift T X}
    {p : M.system.limit →+ W} (hp : Along M a p) (b : Lift T X) :
    ∃ p' : M.system.limit →+ W, Along M b p' ∧ ∀ x, p' x = shift M (Lift.sub q b a) p x := by
  obtain ⟨r, h, f, g, rfl, rfl⟩ := Lift.common b a
  rw [Lift.sub_arrow]
  exact ⟨AddMonoidHom.mk' _ (shiftAdd M h _ p hp.localAt),
    ⟨shiftContinuous M h _ p hp.localAt, shift_smul M h f g p hp.localAt hp.smul⟩, fun _ ↦ rfl⟩

private theorem composeShift [Module X.B W] {M : CrystalMIC q} {a b c : Lift T X}
    {p p' : M.system.limit →+ W} (hp : Along M a p)
    (hb : ∀ x, p' x = shift M (Lift.sub q b a) p x) (x : M.system.limit) :
    shift M (Lift.sub q c b) p' x = shift M (Lift.sub q c a) p x := by
  obtain ⟨r, h, f, g, rfl, _⟩ := Lift.common a b
  have he : Lift.sub q c b + Lift.sub q b (Lift.ofArrow h f) = Lift.sub q c (Lift.ofArrow h f) :=
    funext fun _ ↦ Subtype.ext (sub_add_sub_cancel ..)
  rw [← he, ← shift_shift M h _ _ p hp.localAt]
  exact finsum_congr fun k ↦ congrArg (_ • ·) (hb _)

private theorem mapShift [Module X.B W] [Module Y.B U] {M N : CrystalMIC q}
    {a : Lift T X} {p : M.system.limit →+ W} (hp : Along M a p) (b : Lift T X)
    (i : X ⟶ Y) (f : M ⟶ N) (d : W →ₛₗ[i.hom.toRingHom] U) (t : N.system.limit →+ U)
    (hd : ∀ x, d (p x) = t (f.hom x)) (x : M.system.limit) :
    d (shift M (Lift.sub q b a) p x) =
      shift N (Lift.sub q (b.map i) (a.map i)) t (f.hom x) := by
  obtain ⟨r, h, g, _, rfl, _⟩ := Lift.common a b
  refine (map_finsum d (finiteTerms M h _ p hp.localAt x)).trans (finsum_congr fun k ↦ ?_)
  rw [map_smulₛₗ, hd, horizontalPowers]
  exact congrArg (· • _) (monomial_map i.pd (fun j ↦ i.hom.map_sub _ _) _)

private theorem linearShift [Module X.B W] [Module X.B U] {M : CrystalMIC q}
    {a : Lift T X} {p : M.system.limit →+ W} (hp : Along M a p) (b : Lift T X)
    (d : W →ₗ[X.B] U) (t : M.system.limit →+ U)
    (hd : ∀ x, d (p x) = t x) (x : M.system.limit) :
    d (shift M (Lift.sub q b a) p x) = shift M (Lift.sub q b a) t x := by
  obtain ⟨r, h, g, _, rfl, _⟩ := Lift.common a b
  refine (map_finsum d (finiteTerms M h _ p hp.localAt x)).trans (finsum_congr fun k ↦ ?_)
  rw [map_smul, hd]

end Lifts

section Universality
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

section
variable {R B : Type u} [CommRing R] [CommRing B] {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}

private def Extends (i : R →+* B) (p : V →ₛₗ[i] W) : Prop :=
  ∀ U : ModuleCat.{u} B, ∀ t : V →ₛₗ[i] U, ∃! f : W →ₗ[B] U, ∀ x, f (p x) = t x

private def semiHom (i : R →+* B) (p : V →ₛₗ[i] W) : V ⟶ (ModuleCat.restrictScalars i).obj W :=
  (ModuleCat.homEquiv (M := V) (N := (ModuleCat.restrictScalars i).obj W)).symm
    (show V →ₗ[R] (ModuleCat.restrictScalars i).obj W from
      { toFun := fun x ↦ p x, map_add' := p.map_add, map_smul' := p.map_smulₛₗ })

private theorem semiSurj (i : R →+* B) (t : V ⟶ (ModuleCat.restrictScalars i).obj W) :
    ∃ p : V →ₛₗ[i] W, semiHom i p = t := by
  exact ⟨{ toFun := t, map_add' := t.hom.map_add, map_smul' := t.hom.map_smul }, rfl⟩

private theorem extends_iff (i : R →+* B) (p : V →ₛₗ[i] W) :
    Extends i p ↔ IsIso (((ModuleCat.extendRestrictScalarsAdj i).homEquiv V W).symm (semiHom i p)) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} i
  let e (U : ModuleCat.{u} B) := adj.homEquiv V U
  let b := (e W).symm (semiHom i p)
  have he (U : ModuleCat.{u} B) (f : W ⟶ U) (x : V) : e U (b ≫ f) x = f (p x) := by
    have hb : e U (b ≫ f) = semiHom i p ≫ (ModuleCat.restrictScalars i).map f :=
      (adj.homEquiv_naturality_right b f).trans (congrArg (· ≫ _) ((e W).apply_symm_apply _))
    rw [hb]; rfl
  rw [isIso_iff_coyoneda_map_bijective]
  constructor
  · intro h U
    constructor
    · intro f g hfg
      let t : V →ₛₗ[i] U := { toFun := fun x ↦ f (p x)
                              map_add' := fun x y ↦ by rw [map_add, map_add]
                              map_smul' := fun a x ↦ by rw [map_smulₛₗ, map_smul] }
      refine ModuleCat.hom_ext ((h U t).unique (fun _ ↦ rfl) (fun x ↦ ?_))
      exact (he U g x).symm.trans ((congrArg (fun m ↦ e U m x) hfg.symm).trans (he U f x))
    · intro y
      let t : V →ₛₗ[i] U :=
        { toFun := e U y, map_add' := (e U y).hom.map_add, map_smul' := (e U y).hom.map_smul }
      obtain ⟨f, hf⟩ := (h U t).exists
      exact ⟨ModuleCat.ofHom f, (e U).injective (ModuleCat.hom_ext
        (LinearMap.ext fun x ↦ (he U (ModuleCat.ofHom f) x).trans (hf x)))⟩
  · intro h U t
    obtain ⟨f, hf⟩ := (h U).surjective ((e U).symm (semiHom i t))
    have hft : e U (b ≫ f) = semiHom i t := (congrArg (e U) hf).trans ((e U).apply_symm_apply _)
    refine ⟨f.hom, fun x ↦ ?_, fun g hg ↦ ?_⟩
    · have hfx := congrArg (fun k : V ⟶ (ModuleCat.restrictScalars i).obj U ↦ k x) hft
      exact (he U f x).symm.trans hfx
    suffices ModuleCat.ofHom g = f from congrArg ModuleCat.Hom.hom this
    apply (h U).injective
    apply (e U).injective
    refine Eq.trans ?_ hft.symm
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (he U (ModuleCat.ofHom g) x).trans (hg x))

private theorem existsExtension (i : R →+* B) (V : ModuleCat.{u} R) :
    ∃ (W : ModuleCat.{u} B) (p : V →ₛₗ[i] W), Extends i p := by
  let W := (ModuleCat.extendScalars i).obj V
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} i
  let b := adj.homEquiv V W (𝟙 W)
  obtain ⟨p, hp⟩ := semiSurj i b
  refine ⟨W, p, (extends_iff i p).mpr ?_⟩
  change IsIso ((adj.homEquiv V W).symm (semiHom i p))
  rw [hp, show (adj.homEquiv V W).symm b = 𝟙 W from (adj.homEquiv V W).symm_apply_apply _]
  infer_instance
end

variable {X Y : Cris S} {M N : CrystalMIC q} {W : ModuleCat.{u} X.B}

/-- The universal property of the base change along `a`, expressed using
continuous semilinear maps out of the limit. -/
private def Universal (M : CrystalMIC q) (a : Lift T X) (p : M.system.limit →+ W) : Prop :=
  ∀ U : ModuleCat.{u} X.B, ∀ t : M.system.limit →+ U, Along M a t →
    ∃! f : W →ₗ[X.B] U, ∀ x, f (p x) = t x

private theorem Universal.ext {a : Lift T X} {p : M.system.limit →+ W}
    (hu : Universal M a p) (hp : Along M a p) {U : ModuleCat.{u} X.B} (f g : W →ₗ[X.B] U)
    (h : ∀ x, f (p x) = g (p x)) : f = g := by
  obtain ⟨r, hr⟩ := hp.continuous
  have hg : Along M a (g.toAddMonoidHom.comp p) :=
    ⟨⟨r, fun x hx ↦ (congrArg g (hr x hx)).trans (map_zero _)⟩,
      fun t x ↦ (congrArg g (hp.smul t x)).trans (g.map_smul _ _)⟩
  exact (hu U _ hg).unique h (fun _ ↦ rfl)

private theorem projected (M : CrystalMIC q) {r : ℕ} (h : Bound X r) (f : T.fiber r ⟶ X)
    (b : M.system.level r →ₛₗ[f.hom.toRingHom] W) (he : Extends f.hom.toRingHom b) :
    let p := b.toAddMonoidHom.comp (M.system.proj r).toAddMonoidHom
    Along M (Lift.ofArrow h f) p ∧ Universal M (Lift.ofArrow h f) p := by
  intro p
  refine ⟨⟨⟨r, fun x hx ↦ (congrArg b hx).trans (map_zero _)⟩,
    fun a x ↦ (congrArg b ((M.system.proj r).map_smulₛₗ a x)).trans (b.map_smulₛₗ _ _)⟩,
    fun U t ht ↦ ?_⟩
  let : Module (T.fiber r).B U := Module.compHom U f.hom.toRingHom
  let y : M.system.limit →ₛₗ[T.scalarProjection r] U := { __ := t, map_smul' := ht.smul }
  obtain ⟨c, hc⟩ := (descend_continuous_semilinear r y ht.continuous).exists
  let z : M.system.level r →ₛₗ[f.hom.toRingHom] U :=
    { toFun := c, map_add' := c.map_add, map_smul' := c.map_smul }
  obtain ⟨d, hd, hu⟩ := he U z
  refine ⟨d, fun x ↦ (hd _).trans (hc x), fun e he' ↦ hu e ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := M.system.proj_surjective r v
  exact (he' x).trans (hc x).symm

private theorem moveUniversal {a b : Lift T X} {p p' : M.system.limit →+ W}
    (hp : Along M a p) (hu : Universal M a p) (hp' : Along M b p')
    (h : ∀ x, p' x = shift M (Lift.sub q b a) p x) : Universal M b p' := by
  have inv {V : ModuleCat.{u} X.B} {a b : Lift T X} {s t : M.system.limit →+ V}
      (hs : Along M a s) (he : ∀ x, t x = shift M (Lift.sub q b a) s x) (x) :
      shift M (Lift.sub q a b) t x = s x := by
    rw [composeShift hs he, show Lift.sub q a a = 0 from funext fun _ ↦ Subtype.ext (sub_self _)]
    exact shift_zero M s x
  intro U t ht
  obtain ⟨u, hu', he⟩ := ht.move a
  obtain ⟨d, hd, huniq⟩ := hu U u hu'
  refine ⟨d, fun x ↦ ?_, fun e he' ↦ huniq e (fun x ↦ ?_)⟩
  · rw [h, linearShift hp b d u hd, inv ht he]
  · rw [← inv hp h x, linearShift hp' a e t he', he]

end Universality

section Reconstruction
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

variable {X Y Z : Cris S} {M N : CrystalMIC q}

/-- One module on a thickening with compatible universal maps for all lifts.
It suffices to construct one by extension of scalars and transport it to the others. -/
private structure Fibre (M : CrystalMIC q) (X : Cris S) where
  obj : ModuleCat.{u} X.B
  gen : Lift T X → M.system.limit →+ obj
  along : ∀ a, Along M a (gen a)
  univ : ∀ a, Universal M a (gen a)
  comparison : ∀ a b x, gen b x = shift M (Lift.sub q b a) (gen a) x

private theorem existsFibre (M : CrystalMIC q) (X : Cris S) : Nonempty (Fibre M X) := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  obtain ⟨r, h, f, _⟩ := a.realizes
  obtain ⟨W, b, he⟩ := existsExtension f.hom.toRingHom (M.system.level r)
  obtain ⟨hp, hu⟩ := projected M h f b he
  choose p hq hc using hp.move
  exact ⟨W, p, hq, fun a ↦ moveUniversal hp hu (hq a) (hc a),
    fun a b x ↦ (hc b x).trans (composeShift hp (hc a) x).symm⟩

namespace Fibre

private theorem ext (P : Fibre M X) {W : ModuleCat.{u} Y.B} {i : X ⟶ Y}
    (d e : P.obj →ₛₗ[i.hom.toRingHom] W) (a : Lift T X)
    (h : ∀ x, d (P.gen a x) = e (P.gen a x)) : d = e := by
  have he := (P.univ a).ext (P.along a) (semiHom i.hom.toRingHom d).hom
    (semiHom i.hom.toRingHom e).hom h
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun he x

private theorem induced (P : Fibre M X) (Q : Fibre N Y) (i : X ⟶ Y) (f : M ⟶ N) :
    ∃ d : P.obj →ₛₗ[i.hom.toRingHom] Q.obj, ∀ a x, d (P.gen a x) = Q.gen (a.map i) (f.hom x) := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  let W := (ModuleCat.restrictScalars i.hom.toRingHom).obj Q.obj
  let t : M.system.limit →+ W := (Q.gen (a.map i)).comp f.hom.toAddMonoidHom
  have ht : Along M a t := by
    obtain ⟨r, hr⟩ := (Q.along (a.map i)).continuous
    refine ⟨⟨r, fun x hx ↦ hr _ ?_⟩, fun c x ↦ ?_⟩
    · change N.system.proj r (f.hom x) = 0; rw [← f.commutes, hx, map_zero]
    · exact (congrArg (Q.gen (a.map i)) (f.hom.map_smul c x)).trans
        ((Q.along (a.map i)).smul c _)
  obtain ⟨d, hd⟩ := (P.univ a W t ht).exists
  let e : P.obj →ₛₗ[i.hom.toRingHom] Q.obj :=
    { toFun := d, map_add' := d.map_add, map_smul' := d.map_smul }
  refine ⟨e, fun b x ↦ ?_⟩
  rw [P.comparison a b, Q.comparison (a.map i) (b.map i)]
  exact mapShift (P.along a) b i f e _ hd x

private def arrow (P : Fibre M X) (Q : Fibre M Y) (i : X ⟶ Y) :
    P.obj →ₛₗ[i.hom.toRingHom] Q.obj := (induced P Q i (𝟙 M)).choose

private theorem arrow_gen (P : Fibre M X) (Q : Fibre M Y) (i : X ⟶ Y) (a : Lift T X) (x) :
    arrow P Q i (P.gen a x) = Q.gen (a.map i) x := (induced P Q i (𝟙 M)).choose_spec a x

private theorem arrow_extends (P : Fibre M X) (Q : Fibre M Y) (i : X ⟶ Y) :
    Extends i.hom.toRingHom (P.arrow Q i) := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  intro U t
  let b := t.toAddMonoidHom.comp (P.gen a)
  have hb : Along M (a.map i) b := by
    obtain ⟨r, hr⟩ := (P.along a).continuous
    exact ⟨⟨r, fun x hx ↦ (congrArg t (hr x hx)).trans t.map_zero⟩,
      fun u x ↦ (congrArg t ((P.along a).smul u x)).trans (t.map_smulₛₗ _ _)⟩
  obtain ⟨d, hd, hu⟩ := Q.univ (a.map i) U b hb
  let e : P.obj →ₛₗ[i.hom.toRingHom] U :=
    { toFun := fun x ↦ d (P.arrow Q i x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [map_smulₛₗ, map_smul] }
  have he : e = t := P.ext (i := i) e t a fun x ↦ (congrArg d (arrow_gen P Q i a x)).trans (hd x)
  exact ⟨d, DFunLike.congr_fun he, fun g hg ↦ hu g (fun x ↦
    (congrArg g (arrow_gen P Q i a x).symm).trans (hg _))⟩

private theorem arrow_id (P : Fibre M X) (x : P.obj) : P.arrow P (𝟙 X) x = x := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  let e : P.obj →ₛₗ[(𝟙 X : X ⟶ X).hom.toRingHom] P.obj :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (P.ext (i := 𝟙 X) (P.arrow P _) e a (fun z ↦
    (arrow_gen P P _ a z).trans (congrArg (fun b ↦ P.gen b z) (Lift.ext rfl)))) x

private theorem arrow_comp (P : Fibre M X) (Q : Fibre M Y) (R : Fibre M Z)
    (i : X ⟶ Y) (j : Y ⟶ Z) (x : P.obj) :
    P.arrow R (i ≫ j) x = Q.arrow R j (P.arrow Q i x) := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  let e : P.obj →ₛₗ[(i ≫ j).hom.toRingHom] R.obj :=
    { toFun := fun x ↦ Q.arrow R j (P.arrow Q i x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [map_smulₛₗ, map_smulₛₗ]; rfl }
  refine DFunLike.congr_fun (P.ext (i := i ≫ j) (P.arrow R _) e a (fun z ↦ ?_)) x
  change _ = Q.arrow R j (P.arrow Q i _)
  rw [arrow_gen, arrow_gen, arrow_gen]
  exact congrArg (fun b ↦ R.gen b z) (Lift.ext rfl)

private def crystal (P : ∀ X : Cris S, Fibre M X) : Crystal S :=
  let H : PresheafOfModules.{u} (crystallineRings S) := {
    obj X := (P X.unop.unop).obj
    map {X Y} i := semiHom i.unop.unop.hom.toRingHom ((P X.unop.unop).arrow (P Y.unop.unop) i.unop.unop)
    map_id X := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (P X.unop.unop).arrow_id x)
    map_comp {X Y Z} i j := ModuleCat.hom_ext (LinearMap.ext fun x ↦
      arrow_comp (P X.unop.unop) (P Y.unop.unop) (P Z.unop.unop) i.unop.unop j.unop.unop x) }
  ⟨H, fun {X Y} i ↦ (extends_iff i.hom.toRingHom (arrow (P X) (P Y) i)).mp (arrow_extends (P X) (P Y) i)⟩

end Fibre

end Reconstruction

/-! #### Full faithfulness and essential surjectivity of evaluation -/

section Faithful
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

-- Detection of crystal morphisms on the presentation levels.
private theorem crystal_hom_ext_on_levels (T : CrystalPresentation S) {F G : Crystal S} (a b : F ⟶ G)
    (hab : ∀ r, a.hom.app (op (op (T.fiber r))) = b.hom.app (op (op (T.fiber r)))) :
    a = b := by
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro Z
  let X := Z.unop.unop
  obtain ⟨c⟩ := Lift.exists_lift T X
  obtain ⟨r, _, f, _⟩ := c.realizes
  let adj := ModuleCat.extendRestrictScalarsAdj f.hom.toRingHom
  let j := (adj.homEquiv (F.value (T.fiber r)) (F.value X)).symm (F.obj.map f.op.op)
  have : IsIso j := F.property f
  apply (cancel_epi j).mp
  have hn := (a.hom.naturality f.op.op).trans
    ((congrArg (· ≫ G.obj.map f.op.op) (hab r)).trans (b.hom.naturality f.op.op).symm)
  let e := adj.homEquiv (F.value (T.fiber r)) (G.value X)
  exact (adj.homEquiv_naturality_right_symm (F.obj.map f.op.op) (a.hom.app Z)).symm.trans
    ((congrArg e.symm hn).trans (adj.homEquiv_naturality_right_symm _ _))

private theorem evaluationFunctor_faithful (T : CrystalPresentation S) (q : T.Frame) :
    (evaluationFunctor T q).Faithful where
  map_injective {F G} {f g} h := by
    apply crystal_hom_ext_on_levels T
    intro r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact congrArg (fun k : (evaluationFunctor T q).obj F ⟶ (evaluationFunctor T q).obj G ↦ k.app r m) h

end Faithful

section Fullness
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

variable {X Y : Cris S} {F G : Crystal S}

private theorem resExtends (F : Crystal S) (i : X ⟶ Y) : Extends i.hom.toRingHom (res F i) :=
  (extends_iff i.hom.toRingHom (res F i)).mpr (F.property i)

private def Tracks (f : evaluatedMIC F T q ⟶ evaluatedMIC G T q)
    (d : F.value X →ₗ[X.B] G.value X) {r : ℕ} (g : T.fiber r ⟶ X) :=
  ∀ x, d (res F g (ev F T r x)) = res G g (ev G T r (f.hom x))

private theorem sameLevel (f : evaluatedMIC F T q ⟶ evaluatedMIC G T q)
    (d : F.value X →ₗ[X.B] G.value X) {r : ℕ} (g a : T.fiber r ⟶ X)
    (hX : Bound X r) (h : Tracks f d g) : Tracks f d a := by
  intro x
  let p := (res F g).toAddMonoidHom.comp (ev F T r).toAddMonoidHom
  have hp : LocalAt (evaluatedMIC F T q) r p := fun y hy ↦ (congrArg (res F g) hy).trans (map_zero _)
  rw [transportFormula F q hX a g x, transportFormula G q hX a g (f.hom x)]
  refine (map_finsum d (finiteTerms (evaluatedMIC F T q) hX (diff q a g) p hp x)).trans (finsum_congr fun k ↦ ?_)
  refine (d.map_smul _ _).trans (congrArg (_ • ·) ((h _).trans ?_))
  exact congrArg (fun z ↦ res G g (ev G T r z)) (horizontalPowers f k x)

private theorem higher (f : evaluatedMIC F T q ⟶ evaluatedMIC G T q)
    (d : F.value X →ₗ[X.B] G.value X) {r s : ℕ} (g : T.fiber r ⟶ X)
    (i : T.fiber s ⟶ T.fiber r) (hi : ∀ (E : Crystal S) x, res E i (ev E T s x) = ev E T r x) :
    Tracks f d (i ≫ g) ↔ Tracks f d g := by
  unfold Tracks
  exact forall_congr' fun x ↦ by rw [← res_comp, ← res_comp, hi F x, hi G (f.hom x)]

/-- Extend a horizontal map along one lift. Compatibility with all iterates
makes this extension agree with the given map along every other lift. -/
private theorem fullAt (f : evaluatedMIC F T q ⟶ evaluatedMIC G T q) (X : Cris S) :
    ∃ d : F.value X →ₗ[X.B] G.value X, ∀ r, Bound X r → ∀ g : T.fiber r ⟶ X, Tracks f d g := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  obtain ⟨r, hr, g, _⟩ := a.realizes
  let t : F.value (T.fiber r) →ₛₗ[g.hom.toRingHom] G.value X :=
    (res G g).comp (show F.value (T.fiber r) →ₗ[(T.fiber r).B] G.value (T.fiber r) from f.app r)
  obtain ⟨d, hd⟩ := (resExtends F g (G.value X) t).exists
  have h : Tracks f d g := fun x ↦ (hd _).trans (congrArg (res G g) (f.commutes r x))
  refine ⟨d, fun s _ b ↦ ?_⟩
  obtain ⟨i, _, _, hi⟩ := upLevel T (le_max_left r s)
  obtain ⟨j, _, _, hj⟩ := upLevel T (le_max_right r s)
  exact (higher f d b j hj).mp (sameLevel f d (i ≫ g) (j ≫ b) (hr.mono (le_max_left _ _))
    ((higher f d g i hi).mpr h))

private theorem fullNatural (f : evaluatedMIC F T q ⟶ evaluatedMIC G T q)
    (d : ∀ X : Cris S, F.value X →ₗ[X.B] G.value X)
    (hd : ∀ X r, Bound X r → ∀ g : T.fiber r ⟶ X, Tracks f (d X) g)
    (i : X ⟶ Y) (x : F.value X) : d Y (res F i x) = res G i (d X x) := by
  obtain ⟨a⟩ := Lift.exists_lift T X
  obtain ⟨r, hr⟩ := a.increase
  obtain ⟨s, hs⟩ := bounded Y
  obtain ⟨hx, g, _⟩ := hr _ (le_max_left r s)
  let U := (ModuleCat.restrictScalars i.hom.toRingHom).obj (G.value Y)
  let l : F.value X →ₗ[X.B] U :=
    { toFun := fun y ↦ d Y (res F i y)
      map_add' := fun y z ↦ by rw [map_add, map_add]; rfl
      map_smul' := fun c y ↦ by rw [map_smulₛₗ, map_smul]; rfl }
  let b := (semiHom i.hom.toRingHom (res G i)).hom.comp (d X)
  have he : l = b := by
    let t : F.value (T.fiber (max r s)) →ₛₗ[g.hom.toRingHom] U := b.comp (res F g)
    refine (resExtends F g U t).unique (fun z ↦ ?_) (fun _ ↦ rfl)
    obtain ⟨y, rfl⟩ := (evaluated F T).proj_surjective (max r s) z
    change d Y (res F i (res F g (ev F T _ y))) = res G i (d X (res F g (ev F T _ y)))
    rw [res_comp, hd X _ hx g y, res_comp]
    exact hd Y _ (hs.mono (le_max_right _ _)) (g ≫ i) y
  exact DFunLike.congr_fun he x

private theorem evaluationFull (T : CrystalPresentation S) (q : T.Frame) :
    (evaluationFunctor T q).Full where
  map_surjective {F G} f := by
    choose d hd using fullAt (F := F) (G := G) (q := q) f
    let g : F ⟶ G := ObjectProperty.homMk {
      app X := ModuleCat.ofHom (d X.unop.unop)
      naturality i := ModuleCat.hom_ext (LinearMap.ext fun x ↦ fullNatural f d hd i.unop.unop x) }
    refine ⟨g, CrystalMIC.hom_ext_limit _ _ (LinearMap.ext fun x ↦ ?_)⟩
    apply (evaluated G T).separated
    intro r
    have h := hd (T.fiber r) r (fiberBound T r) (𝟙 _) x
    rw [res_id, res_id] at h
    exact h

end Fullness

section FirstOrder
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

private theorem firstOrderHigh (X : Cris S) (l r : X ⟶ X.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    {d : ℕ} (t : Fin d → X.B) (v : Fin d → X.firstOrder.B.ideal)
    (hv : ∀ i, (v i : X.firstOrder.B) = l.hom (t i) - r.hom (t i))
    (k : Fin d →₀ ℕ) (hk : 2 ≤ k.degree) : monomial v k = 0 := by
  let p : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let h := X.iOne.toIsSubDPIdeal
  let δ := h.dividedPowers X.bOne.dividedPowers
  have hp : X.bOne.dividedPowers.IsDPMorphism X.firstOrder.B.dividedPowers p :=
    DividedPowers.Quotient.isDPMorphism X.bOne.dividedPowers
      ((inf_eq_left.mpr X.dividedSquare_isSubDPIdeal.isSubideal).symm ▸ X.dividedSquare_isSubDPIdeal)
  let b i := X.inclusion .left (t i) - X.inclusion .right (t i)
  have hb (i) : b i ∈ X.iOne.carrier := (X.d_apply (t i)).1
  have h0 : p (∏ i, δ.dpow (k i) (b i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (δ.prod_dpow_mem_pdFiltration
      (fun i _ ↦ hb i) ((Finsupp.degree_eq_sum k) ▸ hk))
  rw [map_prod] at h0
  refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) h0
  have hv' : p (b i) = v i := (p.map_sub _ _).trans ((congrArg₂ (· - ·)
    (DFunLike.congr_fun hl (t i)).symm (DFunLike.congr_fun hr (t i)).symm).trans (hv i).symm)
  exact (congrArg _ hv'.symm).trans ((hp.dpow_comp _ (h.isSubideal (hb i))).trans
    (congrArg p (h.dpow_eq_of_mem X.bOne.dividedPowers (hb i)).symm))

private theorem linearShiftFormula {X : Cris S} {W : Type u} [AddCommGroup W] [Module X.B W]
    (M : CrystalMIC q) (v : Fin q.dim → X.B.ideal) (p : M.system.limit →+ W)
    (hv : ∀ k, 2 ≤ k.degree → monomial v k = 0) (x : M.system.limit) :
    shift M v p x - p x = ∑ i, (v i : X.B) • p (M.connection.component q i x) := by
  let u (i : Fin q.dim) := Finsupp.single i 1
  let s := Finset.univ.image u
  have hz : (0 : Fin q.dim →₀ ℕ) ∉ s := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact Finsupp.single_ne_zero.mpr one_ne_zero hi
  have hm (i) : monomial v (u i) = v i := by
    rw [monomial, Finset.prod_eq_single i]
    · rw [show u i i = 1 from Finsupp.single_eq_same, X.B.dividedPowers.dpow_one (v i).property]
    · intro j _ hj
      rw [show u i j = 0 from Finsupp.single_eq_of_ne hj, X.B.dividedPowers.dpow_zero (v j).property]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  unfold shift
  rw [finsum_eq_sum_of_support_subset _ (s := insert 0 s) ?_, Finset.sum_insert hz,
    monomial_zero, one_smul, (powers_spec M).1, id_eq, add_sub_cancel_left]
  · rw [Finset.sum_image (show Set.InjOn u _ from (Finsupp.single_left_injective one_ne_zero).injOn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm, show powers M (u i) = _ from (powers_spec M).single i 1, Function.iterate_one]
  · intro k hk
    by_cases h : 2 ≤ k.degree
    · exact (hk ((congrArg (· • p (powers M k x)) (hv k h)).trans (zero_smul _ _))).elim
    rcases (show k.degree = 0 ∨ k.degree = 1 by omega) with h0|h1
    · exact Finset.mem_insert.mpr (.inl ((Finsupp.degree_eq_zero_iff k).mp h0))
    have hu : k ∈ Set.range u := by rw [show Set.range u = _ from Finsupp.range_single_one]; exact h1
    obtain ⟨i, rfl⟩ := hu
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- On first principal parts the divided monomials of degree at least two
vanish. The difference of the two restrictions recovers the connection. -/
private theorem recover (F : Crystal S) (X : Cris S) (M : CrystalMIC q) (m : M.system.limit)
    (g : M.system.limit →+ F.value X) (t : Fin q.dim → X.B)
    (l r : X ⟶ X.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (v : Fin q.dim → X.firstOrder.B.ideal)
    (hv : ∀ i, (v i : X.firstOrder.B) = l.hom (t i) - r.hom (t i))
    (h : res F l (g m) = shift M v ((res F r).toAddMonoidHom.comp g) m) :
    F.connection X (g m) = ∑ i, g (M.connection.component q i m) ⊗ₜ[X.B] X.d (t i) := by
  let Q := Ideal.Quotient.mk X.dividedSquare
  obtain ⟨ι, hi, hι, hd⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  apply hi
  rw [show ι (F.connection X (g m)) = res F l (g m) - res F r (g m) from hd _, h, map_sum]
  refine (linearShiftFormula M v ((res F r).toAddMonoidHom.comp g)
    (firstOrderHigh X l r hl hr t v hv) m).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨hz, hdz⟩ := X.d_apply (t i)
  have hq : (Q (X.inclusion .left (t i) - X.inclusion .right (t i)) : X.firstOrder.B) = (v i : X.firstOrder.B) :=
    (Q.map_sub _ _).trans ((congrArg₂ (· - ·) (DFunLike.congr_fun hl _).symm
      (DFunLike.congr_fun hr _).symm).trans (hv i).symm)
  rw [hdz]
  exact ((hι _ ⟨_, hz⟩).trans (congrArg (· • res F r _) hq)).symm

end FirstOrder

section EssentialSurjectivity
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {q : T.Frame}

private def canonical (T : CrystalPresentation S) (r : ℕ) : Lift T (T.fiber r) :=
  Lift.ofArrow (fiberBound T r) (𝟙 _)

private theorem finiteEquiv (M : CrystalMIC q) (r : ℕ) (P : Fibre M (T.fiber r)) :
    ∃ e : M.system.level r ≃ₗ[(T.fiber r).B] P.obj,
      ∀ x, e (M.system.proj r x) = P.gen (canonical T r) x := by
  let a := canonical T r
  let p := P.gen a
  have hp : Along M a p := P.along a
  let d : M.system.limit →ₛₗ[T.scalarProjection r] P.obj := { __ := p, map_smul' := hp.smul }
  obtain ⟨e, he⟩ := (descend_continuous_semilinear r d hp.continuous).exists
  have ht : Along M a (M.system.proj r).toAddMonoidHom :=
    ⟨⟨r, fun _ h ↦ h⟩, fun _ _ ↦ (M.system.proj r).map_smulₛₗ _ _⟩
  obtain ⟨b, hb⟩ := (P.univ a _ _ ht).exists
  have hl : b.comp e = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := M.system.proj_surjective r y
    exact (congrArg b (he x)).trans (hb x)
  have hr : e.comp b = LinearMap.id :=
    (P.univ a).ext hp _ _ (fun x ↦ (congrArg e (hb x)).trans (he x))
  exact ⟨LinearEquiv.ofLinearMap e b hr hl, he⟩

private theorem finiteConnection (M : CrystalMIC q) (P : ∀ X : Cris S, Fibre M X)
    (r : ℕ) (x : M.system.limit) :
    let X := T.fiber r
    let a := canonical T r
    let F := Fibre.crystal P
    let g := (P X).gen a
    F.connection X (g x) = ∑ i, g (M.connection.component q i x) ⊗ₜ[X.B] X.d (param q r i) := by
  intro X a F g
  obtain ⟨_, _, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨b, hb, _⟩ := hsec .right
  let v := Lift.sub q (a.map l) (a.map b)
  have hv (i) : (v i : X.firstOrder.B) = l.hom (param q r i) - b.hom (param q r i) :=
    congrArg (fun z ↦ l.hom z - b.hom z) (T.scalarProjection_toCompletion r (q.coord i))
  refine recover F X M x g _ l b hl hb v hv ?_
  have hg (j : X ⟶ X.firstOrder) (y) :
      res F j (g y) = (P X.firstOrder).gen (a.map j) y :=
    Fibre.arrow_gen (P X) (P X.firstOrder) j a y
  have he : (res F b).toAddMonoidHom.comp g =
      (show M.system.limit →+ F.value X.firstOrder from (P X.firstOrder).gen (a.map b)) :=
    AddMonoidHom.ext (hg b)
  rw [he]
  exact (hg l x).trans ((P X.firstOrder).comparison (a.map b) (a.map l) x)

private theorem finiteStep (M : CrystalMIC q) (P : ∀ X : Cris S, Fibre M X) (r : ℕ) (x : M.system.limit) :
    evalStep (Fibre.crystal P) T r ((P (T.fiber (r+1))).gen (canonical T (r+1)) x) =
      (P (T.fiber r)).gen (canonical T r) x := by
  obtain ⟨i, hi⟩ := T.exists_fiberArrow r
  have h : (canonical T (r+1)).map i = canonical T r :=
    Lift.ext (RingHom.ext fun a ↦ (DFunLike.congr_fun hi (T.scalarProjection (r+1) a)).trans (scalar_compat T r a))
  exact (evalStep_apply (Fibre.crystal P) T r i hi _).trans
    ((Fibre.arrow_gen _ _ i _ _).trans (congrArg (fun a ↦ (P _).gen a x) h))

/-- Assemble compatible horizontal equivalences on the levels into an
isomorphism, using the lifting and separation properties of both limits. -/
private theorem isoOfLevels (M N : CrystalMIC q)
    (e : ∀ r, M.system.level r ≃ₗ[(T.fiber r).B] N.system.level r)
    (hs : ∀ r x, N.system.step r (e (r+1) (M.system.proj (r+1) x)) = e r (M.system.proj r x))
    (hc : ∀ r x y, (∀ k, N.system.proj k y = e k (M.system.proj k x)) →
      (e r).toLinearMap.rTensor (T.fiber r).Omega (M.connection.eval r x) =
        N.connection.eval r y) : Nonempty (M ≅ N) := by
  choose f hf using fun x ↦ N.system.lift (fun r ↦ e r (M.system.proj r x)) (fun r ↦ hs r x)
  let g : M.system.limit →ₗ[T.CompletedRing] N.system.limit := {
    toFun := f
    map_add' := fun x y ↦ N.system.separated _ _ fun r ↦ by rw [map_add, hf, hf, hf, map_add, map_add]
    map_smul' := fun c x ↦ N.system.separated _ _ fun r ↦ by rw [hf, map_smulₛₗ, map_smul, map_smulₛₗ, hf]; rfl }
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      exact M.system.separated x y fun r ↦ (e r).injective
        ((hf x r).symm.trans ((congrArg (N.system.proj r) h).trans (hf y r)))
    · intro y
      let z k := (e k).symm (N.system.proj k y)
      have hz (r) : M.system.step r (z (r+1)) = z r := by
        obtain ⟨x, hx⟩ := M.system.proj_surjective (r+1) (z (r+1))
        rw [← hx, M.system.compat]
        apply (e r).injective
        rw [← hs, hx]
        dsimp only [z]
        rw [LinearEquiv.apply_symm_apply, N.system.compat, LinearEquiv.apply_symm_apply]
      obtain ⟨x, hx⟩ := M.system.lift z hz
      exact ⟨x, N.system.separated _ _ fun r ↦ (hf x r).trans
        ((congrArg (e r) (hx r)).trans ((e r).apply_symm_apply _))⟩
  let b := LinearEquiv.ofBijective g hbij
  have h (x r) : N.system.proj r (b x) = e r (M.system.proj r x) := hf x r
  let a : M ⟶ N := {
    hom := b.toLinearMap
    app := fun r ↦ (e r).toLinearMap
    commutes := fun r x ↦ (h x r).symm
    horizontal := fun r x ↦ hc r x _ (h x) }
  let a' : N ⟶ M := {
    hom := b.symm.toLinearMap
    app := fun r ↦ (e r).symm.toLinearMap
    commutes := fun r y ↦ by
      obtain ⟨x, rfl⟩ := b.surjective y
      rw [h, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, b.symm_apply_apply]
      exact (e r).symm_apply_apply _
    horizontal := fun r y ↦ by
      obtain ⟨x, rfl⟩ := b.surjective y
      rw [LinearEquiv.coe_toLinearMap, b.symm_apply_apply, ← hc r x _ (h x), ← LinearMap.rTensor_comp_apply,
        LinearEquiv.symm_comp, LinearMap.rTensor_id_apply] }
  exact ⟨⟨a, a', CrystalMIC.hom_ext_limit _ _ (LinearMap.ext fun x ↦ b.symm_apply_apply x),
    CrystalMIC.hom_ext_limit _ _ (LinearMap.ext fun x ↦ b.apply_symm_apply x)⟩⟩

private theorem evaluationEssSurj (T : CrystalPresentation S) (q : T.Frame) :
    (evaluationFunctor T q).EssSurj where
  mem_essImage M := by
    let P (X : Cris S) := Classical.choice (existsFibre M X)
    let F := Fibre.crystal P
    choose e he using fun r ↦ finiteEquiv M r (P (T.fiber r))
    refine ⟨F, Nonempty.map Iso.symm (isoOfLevels M (evaluatedMIC F T q) e ?_ ?_)⟩
    · intro r x
      exact (congrArg (evalStep F T r) (he (r+1) x)).trans ((finiteStep M P r x).trans (he r x).symm)
    · intro r x y hy
      have he' (j) : (e r) (M.system.proj r (M.connection.component q j x)) =
          (P (T.fiber r)).gen (canonical T r) (M.connection.component q j x) := he _ _
      have hy' : ev F T r y = (P (T.fiber r)).gen (canonical T r) x := (hy r).trans (he r x)
      refine Eq.trans ?_ ((finiteConnection M P r x).symm.trans
        (congrArg (F.connection (T.fiber r)) hy'.symm))
      rw [M.connection.eval_eq_sum q, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[(T.fiber r).B] (T.fiber r).d (param q r j)) (he' j)

end EssentialSurjectivity

section TrivialChart
open Crystalline
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S} {X Y : Cris S}

/-- Pullback along a compatible family of chart maps intertwines the coordinate
operators with those of the evaluated crystal on the limit. -/
private theorem chartPullback (F : Crystal S) (q : T.Frame)
    (i : ∀ r, X ⟶ T.fiber r)
    (hi : ∀ r (f : T.fiber (r+1) ⟶ T.fiber r), f.hom.toRingHom = T.ringStep r →
      i (r+1) ≫ f = i r)
    (t : Fin q.dim → X.B) (ht : ∀ r j, (i r).hom (t j) = param q r j)
    (θ : Fin q.dim → F.value X →+ F.value X)
    (hθ : ∀ x, F.connection X x = ∑ j, θ j x ⊗ₜ[X.B] X.d (t j)) :
    ∃ u : F.value X → (evaluated F T).limit,
      (∀ x r, ev F T r (u x) = res F (i r) x) ∧
      ∀ j, Function.Semiconj u (θ j) ((evaluatedConnection F T).component q j) := by
  have compat (x : F.value X) (r : ℕ) :
      evalStep F T r (res F (i (r+1)) x) = res F (i r) x := by
    obtain ⟨f, hf⟩ := T.exists_fiberArrow r
    rw [evalStep_apply F T r f hf, res_comp, hi r f hf]
  choose u hu using fun x ↦ (evaluated F T).lift (fun r ↦ res F (i r) x) (compat x)
  refine ⟨u, hu, fun j x ↦ Eq.symm ?_⟩
  apply component_unique_at (evaluatedConnection F T) q (u x) (fun k ↦ u (θ k x)) _ j
  intro r
  obtain ⟨τ, hτ⟩ := omegaMap (i r)
  change F.connection (T.fiber r) ((evaluated F T).proj r (u x)) = _
  rw [hu, ← connection_natural F (i r) τ hτ, hθ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.map_tmul, hτ, ht, hu]
  rfl

/-- Paper: GB Proposition 3.2.8, p. 13, and ADIV Theorem 4.1.4, pp. 20–21.
On a smooth trivial thickening with étale coordinates the coefficients of
crystalline transport start with pullback along the first lift. Increasing
one exponent amounts to applying that connection operator before pullback.
After multiplication by the divided monomials the family has finite support. -/
theorem exists_taylor_coefficients (F : Crystal S) (X : Cris S) [Algebra.Smooth A X.B]
    (hX : X.B.ideal = ⊥) {d : ℕ} (t : Fin d → X.B)
    (het : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
           Algebra.Etale (MvPolynomial (Fin d) A) X.B)
    (θ : Fin d → F.value X →+ F.value X)
    (hθ : ∀ x, F.connection X x = ∑ j, θ j x ⊗ₜ[X.B] X.d (t j))
    (p₀ p₁ : X ⟶ Y) :
    ∃ D : (Fin d →₀ ℕ) → F.value X → F.value Y,
      (∀ x, D 0 x = F.obj.map p₀.op.op x) ∧
      (∀ k j n x, D (k + Finsupp.single j n) x = D k ((θ j)^[n] x)) ∧
      ∀ x, let term := fun k : Fin d →₀ ℕ ↦
        (∏ j, Y.B.dividedPowers.dpow (k j) (p₁.hom (t j) - p₀.hom (t j))) • D k x
      Function.HasFiniteSupport term ∧ F.obj.map p₁.op.op x = ∑ᶠ k, term k := by
  let P : CrystalPresentation S := { P := X.B, π := X.augmentation, surjective := X.surjective }
  let q : P.Frame := ⟨d, t, het⟩
  let i (r : ℕ) : X ⟶ P.fiber r := {
    hom := { __ := P.parameterMap r, commutes' := fun _ ↦ rfl }
    pd := DividedPowers.IsDPMorphism.on_span _ _ (hX.trans Ideal.span_empty.symm)
      (fun _ h ↦ (Set.notMem_empty _ h).elim) (fun _ h ↦ (Set.notMem_empty _ h).elim)
    «over» := AlgHom.ext (aug_param P r) }
  obtain ⟨u, hu, hθu⟩ := chartPullback F q i
    (fun _ f hf ↦ Cris.Hom.ext (AlgHom.ext fun b ↦ DFunLike.congr_fun hf ((i _).hom b)))
    t (fun _ _ ↦ rfl) θ hθ
  obtain ⟨r, hY⟩ := bounded Y
  have factor (p : X ⟶ Y) : ∃ f : P.fiber r ⟶ Y, i r ≫ f = p := by
    obtain ⟨f, hf⟩ := (factor_at_level P r Y hY p.hom p.over).exists
    exact ⟨f, Cris.Hom.ext (AlgHom.toRingHom_injective hf)⟩
  obtain ⟨f, hf⟩ := factor p₁
  obtain ⟨g, hg⟩ := factor p₀
  subst p₁ p₀
  let M := evaluatedMIC F P q
  let a := (res F g).toAddMonoidHom.comp (ev F P r).toAddMonoidHom
  have ha : LocalAt M r a := fun _ hx ↦ (congrArg (res F g) hx).trans (map_zero _)
  refine ⟨fun k x ↦ a (powers M k (u x)), fun x ↦ ?_, fun k j n x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [(powers_spec M).apply_zero]
    exact (congrArg (res F g) (hu x r)).trans (res_comp F (i r) g x)
  · dsimp only
    rw [add_comm k, (powers_spec M).add, (powers_spec M).single]
    exact congrArg (fun z ↦ a (powers M k z)) ((hθu j).iterate_right n x).symm
  · refine ⟨finiteTerms M hY (diff q f g) a ha (u x), ?_⟩
    exact (res_comp F (i r) f x).symm.trans
      ((congrArg (res F f) (hu x r).symm).trans (transportFormula F q hY f g (u x)))

end TrivialChart

end CrystalTransport

section Equivalence
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {T : CrystalPresentation S}

/-- Paper: GB Proposition 3.2.8, p. 13. The equivalence with horizontal maps
evaluates each crystal on the original positive factorial levels. Its finite
connections are the first-order differences, and its action on morphisms is
evaluation of the morphism of crystals. Also ADI Proposition A.3.2.13, p. 112. -/
theorem crystals_equiv_integrable_connections (T : CrystalPresentation S) (q : T.Frame) :
    ∃ E : Crystal S ≌ CrystalMIC q,
    ∃ e : ∀ (F : Crystal S) r,
      (E.functor.obj F).system.level r ≃ₗ[(T.fiber r).B] F.value (T.fiber r),
      (∀ F r (f : T.fiber (r+1) ⟶ T.fiber r), f.hom.toRingHom = T.ringStep r →
        ∀ m, e F r ((E.functor.obj F).system.step r m) =
          F.obj.map f.op.op (e F (r+1) m)) ∧
      (∀ F r m, (e F r).toLinearMap.rTensor (T.fiber r).Omega
          ((E.functor.obj F).connection.eval r m) =
        F.connection (T.fiber r)
          (e F r ((E.functor.obj F).system.proj r m))) ∧
      (∀ (F G : Crystal S) (f : F ⟶ G) r m,
        e G r ((E.functor.map f).app r m) = f.hom.app (op (op (T.fiber r))) (e F r m)) := by
  let : (CrystalTransport.evaluationFunctor T q).IsEquivalence :=
    ⟨CrystalTransport.evaluationFunctor_faithful T q, CrystalTransport.evaluationFull T q,
      CrystalTransport.evaluationEssSurj T q⟩
  exact ⟨(CrystalTransport.evaluationFunctor T q).asEquivalence,
    CrystalTransport.evaluationFunctor_spec T q⟩

end Equivalence

section

private theorem commonPowers_of_pdIso {A D H : DividedPowerRing.{u}} (e : D ≅ H)
    (a : A →+* D) (b : A →+* H) (hb : e.hom.toRingHom.comp a = b)
    (h : Crystalline.DividedPowerRing.IsCompatible A H b) :
    ∃! γ : DividedPowers (A.ideal.map a ⊔ D.ideal),
      A.dividedPowers.IsDPMorphism γ a ∧ D.dividedPowers.IsDPMorphism γ (RingHom.id D) := by
  let E : D →+* H := e.hom.toRingHom
  let F : H →+* D := e.inv.toRingHom
  have hFE : F.comp E = RingHom.id D :=
    congrArg DividedPowers.DPMorphism.toRingHom e.hom_inv_id
  have hbase : F.comp b = a := by
    rw [← hb, ← RingHom.comp_assoc]
    exact congrArg (fun f : D →+* D ↦ f.comp a) hFE
  have hF : H.ideal.map F ≤ D.ideal := e.inv.ideal_comp
  have hE : D.ideal.map E ≤ H.ideal := e.hom.ideal_comp
  have hideal : H.ideal.map F = D.ideal := by
    refine le_antisymm hF ?_
    calc
      D.ideal = (D.ideal.map E).map F := by rw [Ideal.map_map, hFE, Ideal.map_id]
      _ ≤ H.ideal.map F := Ideal.map_mono hE
  obtain ⟨δ, hA, hH⟩ := h
  have hsum : (H.ideal + A.ideal.map b).map F = A.ideal.map a ⊔ D.ideal := by
    rw [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map, hideal, hbase, sup_comm]
  let g : H ≃+* D :=
    { __ := F
      invFun := E
      left_inv := DFunLike.congr_fun
        (congrArg DividedPowers.DPMorphism.toRingHom e.inv_hom_id)
      right_inv := DFunLike.congr_fun hFE }
  let γ := DividedPowers.ofRingEquiv (e := g) hsum δ
  have hg : δ.IsDPMorphism γ F :=
    ⟨hsum.le, fun _ _ ↦ DividedPowers.ofRingEquiv_dpow_apply hsum δ⟩
  have ha : A.dividedPowers.IsDPMorphism γ a := hbase ▸ hg.comp γ hA
  have hD : D.dividedPowers.IsDPMorphism γ (RingHom.id D) := by
    have hd : D.dividedPowers.IsDPMorphism γ ((F.comp (RingHom.id H)).comp E) :=
      (hg.comp γ hH).comp γ e.hom.isDPMorphism
    rwa [RingHom.comp_id, hFE] at hd
  refine ⟨γ, ⟨ha, hD⟩, fun γ' ⟨ha', hD'⟩ ↦ ?_⟩
  apply DividedPowers.dpow_eq_from_gens γ γ'
    (S := a '' (A.ideal : Set A) ∪ (D.ideal : Set D))
  · rw [Ideal.span_union, Ideal.span_eq D.ideal]
    rfl
  · intro n x hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact (ha.dpow_comp (n := n) y hy).trans (ha'.dpow_comp y hy).symm
    · exact (hD.dpow_comp (n := n) x hx).trans (hD'.dpow_comp x hx).symm

end

section Envelopes
variable (A : DividedPowerRing.{u})

/-- Paper: GB Lemma 3.2.11, p. 14. On the zero-base envelope of a section there
are unique powers on the sum extending both sets of powers. The natural PD
isomorphism over the presenting algebra is `compatibleEnvelope_zeroBase_iso`.
ADI Lemma A.3.2.16, p. 113, applies this to a smooth algebra. -/
theorem sectionEnvelope_unique_powers {B : Type u} [CommRing B] [Algebra A B] (σ : B →ₐ[A] A) :
    let D := compatibleEnvelope (Crystalline.botDPRing A) (algebraMap A B) (RingHom.ker σ.toRingHom)
    let a := D.map.comp (algebraMap A B)
    ∃! γ : DividedPowers (A.ideal.map a ⊔ D.object.ideal),
      A.dividedPowers.IsDPMorphism γ a ∧
      D.object.dividedPowers.IsDPMorphism γ (RingHom.id D.object) := by
  dsimp only
  let D := compatibleEnvelope (Crystalline.botDPRing A) (algebraMap A B) (RingHom.ker σ.toRingHom)
  let H := compatibleEnvelope A (algebraMap A B) (RingHom.ker σ.toRingHom)
  obtain ⟨e, he, _⟩ := compatibleEnvelope_zeroBase_iso A σ
  have hb : e.hom.toRingHom.comp (D.map.comp (algebraMap A B)) =
      H.map.comp (algebraMap A B) :=
    (RingHom.comp_assoc (algebraMap A B) D.map e.hom.toRingHom).symm.trans
      (congrArg (fun f ↦ f.comp (algebraMap A B)) he)
  exact commonPowers_of_pdIso e _ _ hb H.compat

/-- Paper: GB Proposition 3.2.12, p. 14. The base change of the smooth algebra
of the section is smooth over the compatible envelope D. -/
theorem sectionBaseChange_smooth {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P]
    (J : Ideal P) {P' : Type u} [CommRing P'] [Algebra P P'] [Algebra.Smooth P P'] :
    let D := compatibleEnvelope A (algebraMap A P) J
    letI := D.map.toAlgebra
    Algebra.Smooth D.object (D.object ⊗[P] P') := by
  dsimp only
  infer_instance

section

open Algebra.TensorProduct

private theorem ker_baseChangeSection {P C B : Type*} [CommRing P] [CommRing C] [CommRing B]
    [Algebra P C] [Algebra P B] (σ : B →ₐ[P] P) :
    let r := AlgHom.liftEquiv P C B C ((Algebra.ofId P C).comp σ)
    RingHom.ker r.toRingHom = (RingHom.ker σ.toRingHom).map
      (includeRight (R := P) (A := C) (B := B)).toRingHom := by
  let r := AlgHom.liftEquiv P C B C ((Algebra.ofId P C).comp σ)
  let K := (RingHom.ker σ.toRingHom).map (includeRight (R := P) (A := C) (B := B)).toRingHom
  have ht (c : C) (b : B) : r (c ⊗ₜ[P] b) = c * algebraMap P C (σ b) := rfl
  have hd (z : C ⊗[P] B) : z - algebraMap C (C ⊗[P] B) (r z) ∈ K := by
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      rw [ht]
      have hk : b - algebraMap P B (σ b) ∈ RingHom.ker σ.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
          AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      have he : algebraMap C (C ⊗[P] B) (c * algebraMap P C (σ b)) =
          c ⊗ₜ[P] algebraMap P B (σ b) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
        calc
          (c * algebraMap P C (σ b)) ⊗ₜ[P] (1 : B) = (σ b • c) ⊗ₜ[P] (1 : B) := by
            rw [Algebra.smul_def, mul_comm]
          _ = c ⊗ₜ[P] algebraMap P B (σ b) := by
            rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, Algebra.smul_def, mul_one]
      rw [he, ← TensorProduct.tmul_sub]
      have hm := K.mul_mem_left (c ⊗ₜ[P] (1 : B))
        (Ideal.mem_map_of_mem (includeRight (R := P) (A := C) (B := B)).toRingHom hk)
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeRight_apply,
        tmul_mul_tmul, mul_one, one_mul] using hm
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact K.add_mem hx hy
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_)
  · have hz' : r z = 0 := RingHom.mem_ker.mp hz
    simpa only [hz', map_zero, sub_zero] using hd z
  · have hb' : σ b = 0 := RingHom.mem_ker.mp hb
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeRight_apply, ht, hb', map_zero, mul_zero]

end

/-- Paper: GB Proposition 3.2.12, p. 14. The extended section ideal is the
kernel of the retraction after base change. -/
theorem sectionBaseChange_kernel {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P]
    (J : Ideal P) {P' : Type u} [CommRing P'] [Algebra P P'] [Algebra.Smooth P P']
    (σ : P' →ₐ[P] P) :
    let D := compatibleEnvelope A (algebraMap A P) J
    letI := D.map.toAlgebra
    let Q := D.object ⊗[P] P'
    let r : Q →ₐ[D.object] D.object :=
      AlgHom.liftEquiv P D.object P' D.object ((Algebra.ofId P D.object).comp σ)
    RingHom.ker r.toRingHom =
      (RingHom.ker σ.toRingHom).map Algebra.TensorProduct.includeRight.toRingHom := by
  let D := compatibleEnvelope A (algebraMap A P) J
  let := D.map.toAlgebra
  exact ker_baseChangeSection (C := D.object) σ

section

private theorem restrict_pdTarget {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J L : Ideal S} {δ : DividedPowers I} {ε : DividedPowers L}
    {f : R →+* S} (h : δ.IsDPMorphism ε f) (hJ : ε.IsSubDPIdeal J)
    (hf : I.map f ≤ J) : δ.IsDPMorphism (hJ.dividedPowers ε) f := by
  refine ⟨hf, fun x hx ↦ ?_⟩
  exact (DividedPowers.IsSubDPIdeal.dpow_eq_of_mem _ hJ
    (hf (Ideal.mem_map_of_mem f hx))).trans (h.dpow_comp x hx)

private theorem isCompatible_of_extension {A B : DividedPowerRing.{u}}
    (f : A →+* B) {L : Ideal B} {ε : DividedPowers L}
    (hA : A.dividedPowers.IsDPMorphism ε f)
    (hB : B.dividedPowers.IsDPMorphism ε (RingHom.id B)) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have hI : ε.IsSubDPIdeal (A.ideal.map f) := DividedPowers.isSubDPIdeal_map hA
  have hJ : ε.IsSubDPIdeal B.ideal := by
    simpa only [Ideal.map_id] using DividedPowers.isSubDPIdeal_map hB
  have hsum : ε.IsSubDPIdeal (B.ideal + A.ideal.map f) := by
    rw [Ideal.add_eq_sup]
    exact DividedPowers.isSubDPIdeal_sup hJ hI
  exact ⟨hsum.dividedPowers ε, restrict_pdTarget hA hsum (by rw [Ideal.add_eq_sup]; exact le_sup_right),
    restrict_pdTarget hB hsum (by rw [Ideal.map_id, Ideal.add_eq_sup]; exact le_sup_left)⟩

private theorem botBase_isCompatible {R : Type u} [CommRing R] (S : DividedPowerRing.{u})
    (f : R →+* S) : Crystalline.DividedPowerRing.IsCompatible (Crystalline.botDPRing R) S f := by
  have hbot : (Crystalline.botDPRing R).dividedPowers.IsDPMorphism S.dividedPowers f := by
    refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · exact fun _ hx ↦ (Set.notMem_empty _ hx).elim
    · intro n x hx
      exact (Set.notMem_empty x hx).elim
  have hm : (Crystalline.botDPRing R).ideal.map f = (⊥ : Ideal S) :=
    Ideal.map_bot (f := f)
  have he : S.ideal + (Crystalline.botDPRing R).ideal.map f = S.ideal :=
    (congrArg (fun I : Ideal S ↦ S.ideal + I) hm).trans (add_zero _)
  exact (by rw [he]; exact ⟨S.dividedPowers, hbot, (DividedPowers.DPMorphism.id _).isDPMorphism⟩ :
    ∃ ε : DividedPowers (S.ideal + (Crystalline.botDPRing R).ideal.map f),
      (Crystalline.botDPRing R).dividedPowers.IsDPMorphism ε f ∧
      S.dividedPowers.IsDPMorphism ε (RingHom.id S))

private theorem common_section_powers {A D : DividedPowerRing.{u}} (d : A →+* D)
    (hD : Crystalline.DividedPowerRing.IsCompatible A D d)
    {Q : Type u} [CommRing Q] [Algebra D Q] (r : Q →ₐ[D] D) :
    let H := compatibleEnvelope (Crystalline.botDPRing D) (algebraMap D Q) (RingHom.ker r.toRingHom)
    let a := H.map.comp (algebraMap D Q)
    ∃ ε : DividedPowers ((D.ideal + A.ideal.map d).map a ⊔ H.object.ideal),
      H.object.dividedPowers.IsDPMorphism ε (RingHom.id H.object) ∧
      D.dividedPowers.IsDPMorphism ε a ∧ A.dividedPowers.IsDPMorphism ε (a.comp d) := by
  obtain ⟨δ, hA, hDδ⟩ := hD
  let D' := DividedPowerRing.of D _ δ
  let r' : Q →ₐ[D'] D' := r
  obtain ⟨ε, ⟨hδε, hH⟩, _⟩ := sectionEnvelope_unique_powers D' r'
  let H := compatibleEnvelope (Crystalline.botDPRing D) (algebraMap D Q) (RingHom.ker r.toRingHom)
  let a := H.map.comp (algebraMap D Q)
  have hd : D.dividedPowers.IsDPMorphism ε a := by
    simpa only [RingHom.comp_id] using hδε.comp ε hDδ
  exact ⟨ε, hH, hd, hδε.comp ε hA⟩

end

section

private theorem envelope_pd_ext {A : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : A →+* P} {J : Ideal P} {V : CompatibleTarget A f J}
    {g h : (compatibleEnvelope A f J).object →+* V.object}
    (hg : g.comp (compatibleEnvelope A f J).map = V.map)
    (hh : h.comp (compatibleEnvelope A f J).map = V.map)
    (hgd : (compatibleEnvelope A f J).object.dividedPowers.IsDPMorphism V.object.dividedPowers g)
    (hhd : (compatibleEnvelope A f J).object.dividedPowers.IsDPMorphism V.object.dividedPowers h) :
    g = h := by
  obtain ⟨_, _, hu⟩ := compatibleEnvelope_isCompatibleEnvelope A f J V
  exact (hu g ⟨hg, hgd⟩).trans (hu h ⟨hh, hhd⟩).symm

private theorem envelope_id_of_extension {A : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : A →+* P} {J : Ideal P} :
    let H := compatibleEnvelope A f J
    ∀ {L : Ideal H.object} {γ : DividedPowers L} {g : H.object →+* H.object},
      H.object.dividedPowers.IsDPMorphism γ (RingHom.id H.object) →
      H.object.dividedPowers.IsDPMorphism γ g → g.comp H.map = H.map →
      g = RingHom.id H.object := by
  intro H L γ g hγ hg h
  let G : Set H.object := {y | ∃ (n : ℕ) (x : P), 0 < n ∧ x ∈ J ∧
    y = (ambientEnvelope A f J).object.dividedPowers.dpow n (H.map x)}
  have hs : H.object.ideal = Ideal.span G := compatibleEnvelopeIdeal_eq_span A f J
  have hgmem : H.object.ideal.map g ≤ H.object.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    refine hs.le.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨n, x, hn, hx, rfl⟩
    have hxH : H.map x ∈ H.object.ideal := H.carries (Ideal.mem_map_of_mem _ hx)
    have hxg : g (H.map x) = H.map x := DFunLike.congr_fun h x
    have hd : g (H.object.dividedPowers.dpow n (H.map x)) =
        H.object.dividedPowers.dpow n (H.map x) := by
      rw [hg.map_dpow hxH, hxg]
      exact hγ.dpow_comp (H.map x) hxH
    apply Ideal.mem_comap.mpr
    have hEq : H.object.dividedPowers.dpow n (H.map x) =
        (ambientEnvelope A f J).object.dividedPowers.dpow n (H.map x) :=
      compatibleEnvelope_dpow_eq A f J n hxH
    exact hd.symm.trans (congrArg g hEq) ▸ H.object.dividedPowers.dpow_mem hn.ne' hxH
  have hgp : H.object.dividedPowers.IsDPMorphism H.object.dividedPowers g := by
    refine ⟨hgmem, ?_⟩
    intro n x hx
    exact (hγ.dpow_comp (n := n) (g x) (hgmem (Ideal.mem_map_of_mem _ hx))).symm.trans
      (hg.dpow_comp x hx)
  exact envelope_pd_ext (V := H) h (RingHom.id_comp _) hgp (DividedPowers.DPMorphism.id _).isDPMorphism

private theorem dpMorphism_of_section_generators {D H E : DividedPowerRing.{u}}
    {a : D →+* H} {g : H →+* E} {i : D →+* E}
    {γ : DividedPowers (H.ideal ⊔ D.ideal.map a)}
    (hγ : H.dividedPowers.IsDPMorphism γ (RingHom.id H))
    (ha : D.dividedPowers.IsDPMorphism γ a)
    (hg : H.dividedPowers.IsDPMorphism E.dividedPowers g)
    (hi : D.dividedPowers.IsDPMorphism E.dividedPowers i)
    (h : g.comp a = i) : γ.IsDPMorphism E.dividedPowers g := by
  have hs : H.ideal ⊔ D.ideal.map a =
      Ideal.span ((H.ideal : Set H) ∪ a '' (D.ideal : Set D)) := by
    rw [Ideal.span_union, Ideal.span_eq H.ideal]
    rfl
  apply DividedPowers.IsDPMorphism.on_span _ _ hs
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hg.ideal_comp (Ideal.mem_map_of_mem _ hx)
    · rw [show g (a y) = i y from DFunLike.congr_fun h y]
      exact hi.ideal_comp (Ideal.mem_map_of_mem _ hy)
  · intro n x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · rw [show γ.dpow n x = H.dividedPowers.dpow n x from hγ.dpow_comp x hx, hg.map_dpow hx]
    · have hiy (z : D) : g (a z) = i z := DFunLike.congr_fun h z
      rw [ha.dpow_comp y hy, hiy, hiy, hi.map_dpow hy]

end

section
open scoped TensorProduct
open Algebra.TensorProduct

private theorem exists_tensorRingHom {P D B E : Type*} [CommRing P] [CommRing D] [CommRing B]
    [CommRing E] [Algebra P D] [Algebra P B] (i : D →+* E) (j : B →+* E)
    (h : i.comp (algebraMap P D) = j.comp (algebraMap P B)) :
    ∃ f : D ⊗[P] B →+* E, f.comp (algebraMap D (D ⊗[P] B)) = i ∧
      f.comp (includeRight (R := P) (A := D) (B := B)).toRingHom = j := by
  let : Algebra P E := (j.comp (algebraMap P B)).toAlgebra
  let i' : D →ₐ[P] E := { __ := i, commutes' := DFunLike.congr_fun h }
  let j' : B →ₐ[P] E := { __ := j, commutes' := fun _ ↦ rfl }
  let f := lift i' j' (fun _ _ ↦ Commute.all _ _)
  exact ⟨f.toRingHom, congrArg AlgHom.toRingHom (lift_comp_includeLeft i' j' _),
    congrArg AlgHom.toRingHom (lift_comp_includeRight' i' j' _)⟩

private theorem carries_compositeSection {P P' D H : Type*} [CommRing P] [CommRing P']
    [CommRing D] [CommRing H] [Algebra P P'] (σ : P' →ₐ[P] P) {J : Ideal P}
    (d : P →+* D) (a : D →+* H) (b : P' →+* H) {I K : Ideal H}
    (h : b.comp (algebraMap P P') = a.comp d) (hJ : J.map (a.comp d) ≤ K)
    (hI : (RingHom.ker σ.toRingHom).map b ≤ I) :
    (J.comap σ.toRingHom).map b ≤ I ⊔ K := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hx' : σ x ∈ J := hx
  have hdiff : x - algebraMap P P' (σ x) ∈ RingHom.ker σ.toRingHom := by
    show σ (x - algebraMap P P' (σ x)) = 0
    rw [map_sub, σ.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hcomp : b (algebraMap P P' (σ x)) = a (d (σ x)) := DFunLike.congr_fun h _
  have hmem : b (algebraMap P P' (σ x)) ∈ K := hcomp ▸ hJ (Ideal.mem_map_of_mem _ hx')
  have hs := (I ⊔ K).add_mem ((le_sup_left : I ≤ I ⊔ K) (hI (Ideal.mem_map_of_mem b hdiff)))
    ((le_sup_right : K ≤ I ⊔ K) hmem)
  rw [← map_add, sub_add_cancel] at hs
  exact hs

end

/-- Paper: GB Proposition 3.2.12, p. 14. Over the compatible envelope D, the
envelope of the composite presentation is the envelope of the base-changed
section. The isomorphism fixes the presenting algebra and carries the PD ideal
to the sum with the extended ideal of D, with its common divided powers.
Also ADI Proposition A.3.2.14, p. 113, for the zero base ideal. -/
theorem sectionBaseChange_envelope {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P]
    (J : Ideal P) {P' : Type u} [CommRing P'] [Algebra P P'] [Algebra.Smooth P P']
    (σ : P' →ₐ[P] P) :
    let D := compatibleEnvelope A (algebraMap A P) J
    let D' := compatibleEnvelope A ((algebraMap P P').comp (algebraMap A P)) (J.comap σ.toRingHom)
    letI := D.map.toAlgebra
    let Q := D.object ⊗[P] P'
    let r : Q →ₐ[D.object] D.object :=
      AlgHom.liftEquiv P D.object P' D.object ((Algebra.ofId P D.object).comp σ)
    let H := compatibleEnvelope (Crystalline.botDPRing D.object) (algebraMap D.object Q)
      (RingHom.ker r.toRingHom)
    let a := H.map.comp (algebraMap D.object Q)
    let b := H.map.comp (Algebra.TensorProduct.includeRight (R := P) (A := D.object) (B := P')).toRingHom
    ∃ (i : D.object →+* D'.object) (γ : DividedPowers (H.object.ideal ⊔ D.object.ideal.map a)),
      i.comp D.map = D'.map.comp (algebraMap P P') ∧
      D.object.dividedPowers.IsDPMorphism D'.object.dividedPowers i ∧
      H.object.dividedPowers.IsDPMorphism γ (RingHom.id H.object) ∧
      D.object.dividedPowers.IsDPMorphism γ a ∧
      Crystalline.DividedPowerRing.IsCompatible A (.of H.object _ γ)
        (a.comp (D.map.comp (algebraMap A P))) ∧
      ∃! e : D'.object ≃+* H.object,
        e.toRingHom.comp i = a ∧ e.toRingHom.comp D'.map = b ∧
        D'.object.dividedPowers.IsDPMorphism γ e.toRingHom ∧
        γ.IsDPMorphism D'.object.dividedPowers e.symm.toRingHom := by
  intro D D' Q r H a b
  let := D.map.toAlgebra
  let p := algebraMap P P'
  let s := algebraMap A P
  let I := RingHom.ker r.toRingHom
  let K := RingHom.ker σ.toRingHom
  let J' := J.comap σ.toRingHom
  let j : P' →+* Q :=
    (Algebra.TensorProduct.includeRight (R := P) (A := D.object) (B := P')).toRingHom
  let l : D.object →+* Q := algebraMap D.object Q
  let di := D.map.comp s
  have hleft : j.comp p = l.comp D.map :=
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := P) (A := D.object) (B := P')).symm
  have hI : I = K.map j := ker_baseChangeSection (C := D.object) σ
  let U : CompatibleTarget A s J := {
    object := D'.object
    map := D'.map.comp p
    carries := by
      rw [← Ideal.map_map]
      apply le_trans _ D'.carries
      apply Ideal.map_mono
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      have hx' : σ (p x) = x := σ.commutes x
      exact show σ (p x) ∈ J from hx'.symm ▸ hx
    compat := D'.compat }
  obtain ⟨i, hi, _⟩ := compatibleEnvelope_isCompatibleEnvelope A s J U
  obtain ⟨f, hfl, hfj⟩ := exists_tensorRingHom i D'.map hi.1
  have hKi : K ≤ J' := by
    intro x hx
    show σ x ∈ J
    rw [show σ x = 0 from RingHom.mem_ker.mp hx]
    exact J.zero_mem
  let V : CompatibleTarget (Crystalline.botDPRing D.object) l I := {
    object := D'.object
    map := f
    carries := by
      rw [hI, Ideal.map_map, hfj]
      exact (Ideal.map_mono hKi).trans D'.carries
    compat := botBase_isCompatible _ _ }
  obtain ⟨g, hg, _⟩ := compatibleEnvelope_isCompatibleEnvelope (Crystalline.botDPRing D.object) l I V
  have hga : g.comp a = i := (RingHom.comp_assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k.comp l) hg.1 |>.trans hfl)
  have hgb : g.comp b = D'.map := (RingHom.comp_assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k.comp j) hg.1 |>.trans hfj)
  obtain ⟨ε, hHε, hDε, hAε⟩ := common_section_powers di D.compat r
  have hS₁ : ε.IsSubDPIdeal (D.object.ideal.map a) := DividedPowers.isSubDPIdeal_map hDε
  have hS₂ : ε.IsSubDPIdeal H.object.ideal := by
    simpa only [Ideal.map_id] using DividedPowers.isSubDPIdeal_map hHε
  have hS := DividedPowers.isSubDPIdeal_sup hS₂ hS₁
  let γ := hS.dividedPowers ε
  have hHγ := restrict_pdTarget hHε hS (by rw [Ideal.map_id]; exact le_sup_left)
  have hDγ := restrict_pdTarget hDε hS le_sup_right
  let W := DividedPowerRing.of H.object _ γ
  have hWε : W.dividedPowers.IsDPMorphism ε (RingHom.id H.object) := hS.isDPMorphism ε
  have hW : Crystalline.DividedPowerRing.IsCompatible A W (a.comp di) :=
    isCompatible_of_extension (B := W) (a.comp di) hAε hWε
  have hbp : b.comp p = a.comp D.map := by
    calc
      b.comp p = H.map.comp (j.comp p) := RingHom.comp_assoc p j H.map
      _ = H.map.comp (l.comp D.map) := congrArg (fun x ↦ H.map.comp x) hleft
      _ = a.comp D.map := (RingHom.comp_assoc D.map l H.map).symm
  have hJ : J.map (a.comp D.map) ≤ D.object.ideal.map a := by
    rw [← Ideal.map_map]
    exact Ideal.map_mono D.carries
  have hK : K.map b ≤ H.object.ideal := by
    show K.map (H.map.comp j) ≤ H.object.ideal
    rw [← Ideal.map_map, ← hI]
    exact H.carries
  let Z : CompatibleTarget A (p.comp s) J' := {
    object := W
    map := b
    carries := carries_compositeSection σ D.map a b hbp hJ hK
    compat := by
      have hbase : b.comp (p.comp s) = a.comp di :=
        (RingHom.comp_assoc s p b).symm.trans
          ((congrArg (fun k ↦ k.comp s) hbp).trans (RingHom.comp_assoc s D.map a))
      exact hbase.symm ▸ hW }
  obtain ⟨h, hh, _⟩ := compatibleEnvelope_isCompatibleEnvelope A (p.comp s) J' Z
  have hgi : γ.IsDPMorphism D'.object.dividedPowers g :=
    dpMorphism_of_section_generators hHγ hDγ hg.2 hi.2 hga
  have hia : h.comp i = a := by
    let U' : CompatibleTarget A s J := ⟨W, a.comp D.map, hJ.trans le_sup_right, hW⟩
    apply envelope_pd_ext (V := U') _ rfl (hh.2.comp γ hi.2) hDγ
    calc
      (h.comp i).comp D.map = h.comp (i.comp D.map) := RingHom.comp_assoc _ _ _
      _ = (h.comp D'.map).comp p := hi.1 ▸ (RingHom.comp_assoc _ _ _).symm
      _ = a.comp D.map := (congrArg (fun k ↦ k.comp p) hh.1).trans hbp
  have hgh : g.comp h = RingHom.id D'.object := by
    apply envelope_pd_ext (V := D') _ (RingHom.id_comp _) (hgi.comp _ hh.2)
      (DividedPowers.DPMorphism.id _).isDPMorphism
    exact (RingHom.comp_assoc _ _ _).trans ((congrArg (fun k ↦ g.comp k) hh.1).trans hgb)
  have hhg : h.comp g = RingHom.id H.object := by
    have hgf : (h.comp g).comp H.map = H.map := by
      apply Algebra.TensorProduct.ringHom_ext
      · calc
          ((h.comp g).comp H.map).comp l = h.comp (g.comp a) := rfl
          _ = a := (congrArg (fun k ↦ h.comp k) hga).trans hia
      · calc
          ((h.comp g).comp H.map).comp j = h.comp (g.comp b) := rfl
          _ = b := (congrArg (fun k ↦ h.comp k) hgb).trans hh.1
    exact envelope_id_of_extension hHγ (hh.2.comp γ hg.2) hgf
  let e : D'.object ≃+* H.object :=
    { __ := h, invFun := g, left_inv := DFunLike.congr_fun hgh,
      right_inv := DFunLike.congr_fun hhg }
  refine ⟨i, γ, hi.1, hi.2, hHγ, hDγ, hW, e, ⟨hia, hh.1, hh.2, hgi⟩, ?_⟩
  intro e' he'
  exact RingEquiv.toRingHom_injective (envelope_pd_ext (V := Z) he'.2.1 hh.1 he'.2.2.1 hh.2)

/-- Paper: GB (3.2.3), p. 14. Keeping the powers prescribed by η on the
base-changed section gives the same section envelope over Q. This comparison
uses the smaller section ideals on both sides. -/
theorem sectionBaseChange_prescribed_iso {P : Type u} [CommRing P] [Algebra A P]
    [Algebra.Smooth A P] (J : Ideal P) {P' : Type u} [CommRing P'] [Algebra P P']
    [Algebra.Smooth P P'] (σ : P' →ₐ[P] P) :
    let D := compatibleEnvelope A (algebraMap A P) J
    letI := D.map.toAlgebra
    let Q := D.object ⊗[P] P'
    let r : Q →ₐ[D.object] D.object :=
      AlgHom.liftEquiv P D.object P' D.object ((Algebra.ofId P D.object).comp σ)
    let I := RingHom.ker r.toRingHom
    let a := (algebraMap D.object Q).comp (D.map.comp (algebraMap A P))
    let Hη := compatibleEnvelope A a I
    let H₀ := compatibleEnvelope (Crystalline.botDPRing D.object) (algebraMap D.object Q) I
    ∃! e : H₀.object ≅ Hη.object, e.hom.toRingHom.comp H₀.map = Hη.map := by
  intro D Q r I a Hη H₀
  let := D.map.toAlgebra
  let l : D.object →+* Q := algebraMap D.object Q
  let d := D.map.comp (algebraMap A P)
  obtain ⟨ε, hHε, _, hAε⟩ := common_section_powers d D.compat r
  let U : CompatibleTarget A a I :=
    ⟨H₀.object, H₀.map, H₀.carries,
      isCompatible_of_extension (B := H₀.object) (H₀.map.comp a)
        (by simpa only [RingHom.comp_assoc] using hAε) hHε⟩
  let V : CompatibleTarget (Crystalline.botDPRing D.object) l I :=
    ⟨Hη.object, Hη.map, Hη.carries, botBase_isCompatible _ _⟩
  obtain ⟨f, hf, hfuniq⟩ := compatibleEnvelope_isCompatibleEnvelope (Crystalline.botDPRing D.object) l I V
  obtain ⟨g, hg, _⟩ := compatibleEnvelope_isCompatibleEnvelope A a I U
  have hgf : g.comp f = RingHom.id H₀.object := by
    apply envelope_pd_ext (V := H₀) _ (RingHom.id_comp _) (hg.2.comp _ hf.2)
      (DividedPowers.DPMorphism.id _).isDPMorphism
    exact (RingHom.comp_assoc _ _ _).trans ((congrArg (fun k ↦ g.comp k) hf.1).trans hg.1)
  have hfg : f.comp g = RingHom.id Hη.object := by
    apply envelope_pd_ext (V := Hη) _ (RingHom.id_comp _) (hf.2.comp _ hg.2)
      (DividedPowers.DPMorphism.id _).isDPMorphism
    exact (RingHom.comp_assoc _ _ _).trans ((congrArg (fun k ↦ f.comp k) hg.1).trans hf.1)
  let e : H₀.object ≅ Hη.object :=
    { hom := DividedPowers.DPMorphism.mk' hf.2
      inv := DividedPowers.DPMorphism.mk' hg.2
      hom_inv_id := DividedPowers.DPMorphism.ext (congrArg DFunLike.coe hgf)
      inv_hom_id := DividedPowers.DPMorphism.ext (congrArg DFunLike.coe hfg) }
  exact ⟨e, hf.1, fun e' he' ↦ Iso.ext (DividedPowers.DPMorphism.ext
    (congrArg DFunLike.coe (hfuniq e'.hom.toRingHom ⟨he', e'.hom.isDPMorphism⟩)))⟩

/-- Paper: GB Remark 3.2.13, p. 14. At a positive truncation, conormal basis lifts
on the base-changed section give the PD polynomial coordinates over D, sending
each divided power variable to its specified lift. This is the application of
`truncatedCompatibleEnvelope_coordinates` to the section in (3.2.3). -/
theorem sectionBaseChange_coordinates {P : Type u} [CommRing P] [Algebra A P]
    [Algebra.Smooth A P] (J : Ideal P) {P' : Type u} [CommRing P'] [Algebra P P']
    [Algebra.Smooth P P'] (σ : P' →ₐ[P] P) (d : ℕ) (m n : ℕ+) :
    let D := compatibleEnvelope A (algebraMap A P) J
    letI := D.map.toAlgebra
    let Q := D.object ⊗[P] P'
    let r : Q →ₐ[D.object] D.object :=
      AlgHom.liftEquiv P D.object P' D.object ((Algebra.ofId P D.object).comp σ)
    ∀ c : SmoothSectionCoordinates r d,
      let Z := PDPoly.truncatedTarget d D.object m n
      let H := truncatedCompatibleEnvelope D.object (algebraMap D.object Q) (RingHom.ker r.toRingHom) m n
      let p := Ideal.Quotient.mk (truncationIdeal (PDPoly.compatibleTarget d D.object).object m n)
      ∃! e : Z.object ≅ H.object,
        e.hom.toRingHom.comp (p.comp (algebraMap D.object (PDPoly D.object d))) =
          H.map.comp (algebraMap D.object Q) ∧ ∀ j, e.hom (p (PDPoly.X D.object d j)) = H.map (c.f j) :=
  by
    intro D Q r c
    exact truncatedCompatibleEnvelope_coordinates D.object r c m n

end Envelopes

section

open scoped Pointwise
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem fiber_augmentation_parameter (T : CrystalPresentation S) (r : ℕ) (p : T.P) :
    (T.fiber r).augmentation (T.parameterMap r p) = T.π p := by
  let k : ℕ+ := ⟨(r + 1).factorial, Nat.factorial_pos _⟩
  let n : ℕ+ := ⟨r + 1, Nat.zero_lt_succ _⟩
  exact DFunLike.congr_fun
    (Cris.presentation_augmentation S T.π T.surjective k n).choose_spec.1 p

private theorem fiber_ideal_eq_bot_of_ker_eq_bot (T : CrystalPresentation S)
    (h : RingHom.ker T.π.toRingHom = ⊥) (r : ℕ) : (T.fiber r).B.ideal = ⊥ := by
  let J := RingHom.ker T.π.toRingHom
  let E := ambientEnvelope A (algebraMap A T.P) J
  let D := T.envelope
  let G : Set D.object := {y | ∃ (n : ℕ) (x : T.P), 0 < n ∧ x ∈ J ∧
    y = E.object.dividedPowers.dpow n (E.algebraMap.toRingHom x)}
  have hD : D.object.ideal = ⊥ :=
    (compatibleEnvelopeIdeal_eq_span A (algebraMap A T.P) J).trans
      ((Ideal.span_eq_bot (s := G)).mpr (by
        rintro _ ⟨n, x, hn, hx, rfl⟩
        have hx' : x = 0 := Ideal.mem_bot.mp (h ▸ hx)
        simp only [hx', map_zero, E.object.dividedPowers.dpow_eval_zero hn.ne']
        rfl))
  let q := Ideal.Quotient.mk (T.filtration.level (r+1))
  show D.object.ideal.map q = ⊥
  exact (congrArg (Ideal.map q) hD).trans Ideal.map_bot

private theorem parameterMap_bijective (T : CrystalPresentation S) (h : Function.Injective T.π)
    (r : ℕ) : Function.Bijective (T.parameterMap r) := by
  have hJ : RingHom.ker T.π.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp h
  have hX : RingHom.ker (T.fiber r).augmentation.toRingHom = ⊥ :=
    (T.fiber r).ker_eq.trans (fiber_ideal_eq_bot_of_ker_eq_bot T hJ r)
  have hi := (RingHom.injective_iff_ker_eq_bot _).mpr hX
  constructor
  · intro x y he
    apply h
    rw [← fiber_augmentation_parameter T r x, ← fiber_augmentation_parameter T r y, he]
  · intro x
    obtain ⟨p, hp⟩ := T.surjective ((T.fiber r).augmentation x)
    exact ⟨p, hi ((fiber_augmentation_parameter T r p).trans hp)⟩

private theorem scalarProjection_step (T : CrystalPresentation S) (r : ℕ) (x : T.CompletedRing) :
    T.ringStep r (T.scalarProjection (r+1) x) = T.scalarProjection r x := by
  rw [T.scalarProjection_apply, T.scalarProjection_apply]
  exact T.filtration.compat (T.completionEquiv x) (Nat.le_succ (r+1))

private theorem toCompletion_bijective (T : CrystalPresentation S) (h : Function.Injective T.π) :
    Function.Bijective T.toCompletion := by
  have hp := parameterMap_bijective T h
  constructor
  · intro a b hab
    exact (hp 0).1 (by rw [← T.scalarProjection_toCompletion, ← T.scalarProjection_toCompletion, hab])
  · intro x
    obtain ⟨p, hp₀⟩ := (hp 0).2 (T.scalarProjection 0 x)
    have hlev (r : ℕ) : T.parameterMap r p = T.scalarProjection r x := by
      induction r with
      | zero => exact hp₀
      | succ r ih =>
        obtain ⟨r', hr'⟩ := (hp (r+1)).2 (T.scalarProjection (r+1) x)
        have hpr (p : T.P) : T.ringStep r (T.parameterMap (r+1) p) = T.parameterMap r p := by
          simp only [← T.scalarProjection_toCompletion, scalarProjection_step]
        have hs := (hp r).1 (ih.trans ((scalarProjection_step T r x).symm.trans
          ((congrArg (T.ringStep r) hr'.symm).trans (hpr r'))))
        exact hs.symm ▸ hr'
    refine ⟨p, T.completionEquiv.injective (Subtype.ext (funext fun r ↦ ?_))⟩
    cases r with
    | zero =>
      have htop : T.filtration.level 0 = ⊤ := by
        show ((0 : ℕ).factorial : T.envelope.object) •
          T.envelope.object.dividedPowers.pdFiltration 0 = ⊤
        rw [Nat.factorial_zero, Nat.cast_one, one_smul, DividedPowers.pdFiltration_zero]
      have hsub : Subsingleton (T.envelope.object ⧸ T.filtration.level 0) :=
        Ideal.Quotient.subsingleton_iff.mpr htop
      exact Subsingleton.elim _ _
    | succ r =>
      rw [← T.scalarProjection_apply, ← T.scalarProjection_apply, T.scalarProjection_toCompletion]
      exact hlev r

end

section

open scoped Pointwise

private def rankOneConnection {A B Ω : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Ω] [Module B Ω] [Module A Ω] (d : Derivation A B Ω) (ω : Ω) :
    TauCeti.ModuleConnection d B where
  toAddMonoidHom := d.moduleConnection.toAddMonoidHom +
    ((TensorProduct.mk B B Ω).flip ω).toAddMonoidHom
  leibniz' a m := by
    simp only [AddMonoidHom.add_apply, TauCeti.ModuleConnection.toAddMonoidHom_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
      d.moduleConnection.leibniz, TensorProduct.smul_tmul', smul_add]
    abel

private theorem rankOneConnection_apply {A B Ω : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Ω] [Module B Ω] [Module A Ω] (d : Derivation A B Ω) (ω : Ω) (m : B) :
    rankOneConnection d ω m = (1 : B) ⊗ₜ[B] d m + m ⊗ₜ[B] ω := by
  show d.moduleConnection m + m ⊗ₜ[B] ω = _
  rw [Derivation.moduleConnection_apply]

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

@[reducible] private def regularSystem_of_injective (T : CrystalPresentation S) (h : Function.Injective T.π) :
    T.ModuleSystem := by
  let := (T.toCompletion.comp (algebraMap A T.P)).toAlgebra
  have hp := parameterMap_bijective T h
  have hc := toCompletion_bijective T h
  have hs (r : ℕ) : Function.Bijective (T.scalarProjection r) := by
    have hh : (T.scalarProjection r : T.CompletedRing → (T.fiber r).B) ∘ T.toCompletion =
        T.parameterMap r := funext (T.scalarProjection_toCompletion r)
    exact ⟨Function.Injective.of_comp_right (hh.symm ▸ (hp r).1) hc.2,
      Function.Surjective.of_comp (hh.symm ▸ (hp r).2)⟩
  refine {
    limit := ModuleCat.of A T.CompletedRing
    scalars := inferInstanceAs (Module T.CompletedRing T.CompletedRing)
    base_smul := fun _ _ ↦ rfl
    level := fun r ↦ ModuleCat.of (T.fiber r).B (T.fiber r).B
    proj := fun r ↦ (T.scalarProjection r).toSemilinearMap
    proj_surjective := fun r ↦ (hs r).2
    step := fun r ↦ (T.ringStep r).toSemilinearMap
    compat := scalarProjection_step T
    kernel := fun r m ↦ ?_
    lift := fun x hx ↦ ?_
    separated := fun m m' he ↦ (hs 0).1 (he 0) }
  · show T.ringStep r m = 0 ↔ m ∈ RingHom.ker (T.ringStep r) • (⊤ : Ideal (T.fiber (r+1)).B)
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact Iff.rfl
  · obtain ⟨m, hm⟩ := (hs 0).2 (x 0)
    refine ⟨m, fun r ↦ ?_⟩
    have hproj (r : ℕ) : T.scalarProjection r m = x r := by
      induction r with
      | zero => exact hm
      | succ r ih =>
        obtain ⟨m', hm'⟩ := (hs (r+1)).2 (x (r+1))
        have hEq : m = m' := (hs r).1 (ih.trans
          ((hx r).symm.trans ((congrArg (T.ringStep r) hm'.symm).trans (scalarProjection_step T r m'))))
        exact hEq.symm ▸ hm'
    exact hproj r

private theorem ringStep_parameter (T : CrystalPresentation S) (r : ℕ) (x : T.P) :
    T.ringStep r (T.parameterMap (r+1) x) = T.parameterMap r x := by
  simp only [← T.scalarProjection_toCompletion, scalarProjection_step]

private def regularRankOneConnection (T : CrystalPresentation S) (h : Function.Injective T.π)
    (t : T.P) (a : A) : Connection (regularSystem_of_injective T h) := by
  let M := regularSystem_of_injective T h
  let p (r : ℕ) := T.parameterMap r t
  let a' (r : ℕ) : (T.fiber r).B := algebraMap A (T.fiber r).B a
  let c (r : ℕ) := rankOneConnection (T.fiber r).d.toDerivation (a' r • (T.fiber r).d (p r))
  refine { eval := fun r ↦ (c r).toAddMonoidHom.comp (M.proj r).toAddMonoidHom
           compat := fun r m ↦ ?_
           continuous := fun r ↦ ⟨r, fun m hm ↦ ?_⟩
           leibniz := fun r b m ↦ ?_ }
  · show M.formStep r (c (r+1) (M.proj (r+1) m)) = c r (M.proj r m)
    have hs (x : (T.fiber (r+1)).B) : M.step r x = T.ringStep r x := rfl
    have ha (r : ℕ) : a' r = T.parameterMap r (algebraMap A T.P a) := rfl
    have hproj : T.ringStep r (M.proj (r+1) m) = M.proj r m := M.compat r m
    simp only [c, rankOneConnection_apply, map_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', M.formStep_tmul_d, p, ha, hs, smul_eq_mul,
      map_mul, map_one, hproj, ringStep_parameter]
  · show c r (M.proj r m) = 0
    rw [hm, map_zero]
  · show c r (M.proj r (b • m)) =
      M.proj r m ⊗ₜ[(T.fiber r).B] (T.fiber r).d (T.scalarProjection r b) +
        T.scalarProjection r b • c r (M.proj r m)
    rw [map_smulₛₗ, (c r).leibniz, add_comm]

private theorem regularRankOneConnection_eval (T : CrystalPresentation S)
    (h : Function.Injective T.π) (t : T.P) (a : A) (r : ℕ)
    (m : (regularSystem_of_injective T h).limit) :
    (regularRankOneConnection T h t a).eval r m =
      rankOneConnection (T.fiber r).d.toDerivation
        (algebraMap A (T.fiber r).B a • (T.fiber r).d (T.parameterMap r t))
        ((regularSystem_of_injective T h).proj r m) := rfl

private theorem regularRankOneConnection_cartesian (T : CrystalPresentation S)
    (h : Function.Injective T.π) (t : T.P) (a : A) :
    (regularRankOneConnection T h t a).IsCartesian := by
  intro r
  exact ⟨rankOneConnection (T.fiber r).d.toDerivation
    (algebraMap A (T.fiber r).B a • (T.fiber r).d (T.parameterMap r t)), fun _ ↦ rfl⟩

end

section

private theorem extends_of_bot {A : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    (h : A.ideal = ⊥) (f : A →+* B) : A.dividedPowers.Extends f := by
  have hm : A.ideal.map f = ⊥ := (congrArg (Ideal.map f) h).trans Ideal.map_bot
  let ε : DividedPowers (A.ideal.map f) := hm.symm ▸ dividedPowersBot B
  refine ⟨ε, DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_⟩
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem derivation_polynomial_parameter {B Ω : Type*} [CommRing B] [AddCommGroup Ω]
    [Module B Ω] (p : Polynomial ℤ →+* B) (d : Derivation ℤ B Ω) (f : Polynomial ℤ) :
    d (p f) = p (Polynomial.derivative f) • d (p Polynomial.X) := by
  let : Module (Polynomial ℤ) Ω := Module.compHom Ω p
  let m := d.toLinearMap.toAddMonoidHom.comp p.toAddMonoidHom
  let D : Derivation ℤ (Polynomial ℤ) Ω := Derivation.mk' m.toIntLinearMap (by
    intro x y
    show d (p (x * y)) = p x • d (p y) + p y • d (p x)
    rw [map_mul, d.leibniz])
  have he : D = Polynomial.mkDerivation ℤ (d (p Polynomial.X)) :=
    Polynomial.derivation_ext (Polynomial.mkDerivation_X _ _).symm
  exact (DFunLike.congr_fun he f).trans (Polynomial.mkDerivation_apply _ _ _)

private theorem etale_constant_coordinate :
    let p := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ))
    letI := p.toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin 1) ℤ) (Polynomial ℤ) := by
  let p := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ))
  let e := MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)
  have hp : e.toAlgHom = p := by
    apply MvPolynomial.algHom_ext
    intro j
    show e (MvPolynomial.X j) = p (MvPolynomial.X j)
    rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.aeval_X, MvPolynomial.eval₂_X]
  let := p.toRingHom.toAlgebra
  let iso : MvPolynomial (Fin 1) ℤ ≃ₐ[MvPolynomial (Fin 1) ℤ] Polynomial ℤ :=
    AlgEquiv.ofCommutes e.toRingEquiv (fun x ↦ AlgHom.congr_fun hp x)
  exact Algebra.Etale.of_equiv iso

private def lineOperator {C : Type*} [CommRing C] (E : Polynomial ℤ ≃+* C) (a : ℤ) :
    C →ₗ[ℤ] C :=
  (E.toAddEquiv.toAddMonoidHom.comp ((Polynomial.derivative.toAddMonoidHom + a • AddMonoidHom.id _).comp
      E.symm.toAddEquiv.toAddMonoidHom)).toIntLinearMap

private theorem lineOperator_apply {C : Type*} [CommRing C] (E : Polynomial ℤ ≃+* C)
    (a : ℤ) (p : Polynomial ℤ) :
    lineOperator E a (E p) = E (Polynomial.derivative p + a • p) := by
  simp only [lineOperator, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply]
  show E (Polynomial.derivative (E.symm (E p)) + a • E.symm (E p)) = _
  rw [RingEquiv.symm_apply_apply]

end

section

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem wedge_same_zero (X : Cris S) (ω : X.Omega) :
    X.wedge (k := 2) (Fin.cons ω fun _ ↦ ω) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (X.alternatingRelations 2)).mpr
  apply Submodule.subset_span
  exact ⟨_, ⟨0, 1, Fin.zero_ne_one, rfl⟩, rfl⟩

private theorem rankOne_curvature (X : Cris S) (x y : X.B) :
    let V := ModuleCat.of X.B X.B
    let c : TauCeti.ModuleConnection X.d.toDerivation V :=
      rankOneConnection X.d.toDerivation (x • X.d y)
    let e : V := (1 : X.B)
    c e = e ⊗ₜ[X.B] (x • X.d y) ∧
      (X.covariantDifferential c 0 ≫ X.covariantDifferential c 1)
        (e ⊗ₜ[X.B] X.wedge (k := 0) Fin.elim0) =
          e ⊗ₜ[X.B] X.wedge (Fin.cons (X.d x) (fun _ ↦ X.d y)) := by
  intro V c e
  have hc : c e = e ⊗ₜ[X.B] (x • X.d y) := by
    show rankOneConnection X.d.toDerivation (x • X.d y) (1 : X.B) = _
    simp only [rankOneConnection_apply, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, zero_add]
    rfl
  refine ⟨hc, ?_⟩
  let w : Fin 1 → X.Omega := fun _ ↦ X.d y
  have h0 : X.covariantDifferential c 0 (e ⊗ₜ[X.B] X.wedge (k := 0) Fin.elim0) =
      (x : V) ⊗ₜ[X.B] X.wedge w := by
    have h := (X.existsUnique_covariantDifferential c 0).exists.choose_spec e Fin.elim0
    have hω : (fun i : Fin 0 ↦ X.d (Fin.elim0 i)) = Fin.elim0 := Subsingleton.elim _ _
    rw [hω] at h
    show (X.existsUnique_covariantDifferential c 0).exists.choose _ = _
    rw [h, hc, LinearMap.lTensor_tmul, map_smul,
      (X.exists_wedgeLeft (k := 0) Fin.elim0).choose_spec,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hw : Fin.cons (X.d y) Fin.elim0 = w := funext (Fin.forall_fin_one.2 rfl)
    rw [hw]
    exact congrArg (fun z : V ↦ z ⊗ₜ[X.B] X.wedge w) (mul_one x)
  have h1 : X.covariantDifferential c 1 ((x : V) ⊗ₜ[X.B] X.wedge w) =
      e ⊗ₜ[X.B] X.wedge (Fin.cons (X.d x) w) := by
    have h := (X.existsUnique_covariantDifferential c 1).exists.choose_spec x (fun _ ↦ y)
    show (X.existsUnique_covariantDifferential c 1).exists.choose _ = _
    rw [h]
    have hcx : c x = e ⊗ₜ[X.B] X.d x + (x : V) ⊗ₜ[X.B] (x • X.d y) :=
      rankOneConnection_apply _ _ _
    rw [hcx, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_smul,
      (X.exists_wedgeLeft w).choose_spec, (X.exists_wedgeLeft w).choose_spec,
      wedge_same_zero, smul_zero, TensorProduct.tmul_zero, add_zero]
  show X.covariantDifferential c 1
      (X.covariantDifferential c 0 (e ⊗ₜ[X.B] X.wedge (k := 0) Fin.elim0)) = _
  rw [h0]
  exact h1

private theorem partial_pd_forms {X : Cris S} {R : Type u} [CommRing R]
    [Algebra A R] (f : X.B →ₐ[A] R) (hker : X.B.ideal ≤ RingHom.ker f.toRingHom)
    (D : Derivation A R R) :
    letI := f.toRingHom.toAlgebra
    ∃ ℓ : X.Omega →ₗ[X.B] R, ∀ x, ℓ (X.d x) = D (f x) := by
  let : Algebra X.B R := f.toRingHom.toAlgebra
  let : Algebra A X.B := X.alg
  let : IsScalarTower A X.B R := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let D' := D.compAlgebraMap X.B
  let d : Crystalline.DividedPowerDerivation A X.B (algebraMap A X.B) R :=
    { toDerivation := D'.restrictScalars ℤ
      map_ringHom' := D'.map_algebraMap
      map_dpow' := fun n hn x hx ↦ by
        show D (f (X.B.dividedPowers.dpow n x)) = _ • D (f x)
        rw [show f (X.B.dividedPowers.dpow n x) = 0 from
          RingHom.mem_ker.mp (hker (X.B.dividedPowers.dpow_mem hn.ne' hx)),
          show f x = 0 from RingHom.mem_ker.mp (hker hx), map_zero, smul_zero] }
  obtain ⟨l, hl, _⟩ := X.d_universal d
  exact ⟨l, fun b ↦ hl b⟩

private theorem wedge_pair_nonzero (X : Cris S) {R : Type u} [CommRing R] [Nontrivial R]
    [Algebra X.B R] (l₀ l₁ : X.Omega →ₗ[X.B] R) (ω : Fin 2 → X.Omega)
    (h₀₀ : l₀ (ω 0) = 1) (h₀₁ : l₀ (ω 1) = 0)
    (h₁₀ : l₁ (ω 0) = 0) (h₁₁ : l₁ (ω 1) = 1) : X.wedge ω ≠ 0 := by
  let F (l k : X.Omega →ₗ[X.B] R) := (MultilinearMap.mkPiAlgebra X.B (Fin 2) R).compLinearMap
    (Fin.cons l (fun _ ↦ k) : Fin 2 → X.Omega →ₗ[X.B] R)
  let G := F l₀ l₁ - F l₁ l₀
  have hG (z : Fin 2 → X.Omega) : G z =
      l₀ (z 0) * l₁ (z 1) - l₁ (z 0) * l₀ (z 1) := by
    simp only [G, F, sub_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]
  let d := PiTensorProduct.lift G
  have hd : X.alternatingRelations 2 ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, ⟨i, j, hij, he⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    show PiTensorProduct.lift G (PiTensorProduct.tprod X.B z) = 0
    rw [PiTensorProduct.lift.tprod, hG]
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | have hz : z 0 = z 1 := he
        rw [hz, mul_comm (l₀ (z 1)), sub_self]
      | have hz : z 0 = z 1 := he.symm
        rw [hz, mul_comm (l₀ (z 1)), sub_self]
  let k := (X.alternatingRelations 2).liftQ d hd
  have hk : k (X.wedge ω) = 1 := by
    show PiTensorProduct.lift G (PiTensorProduct.tprod X.B ω) = 1
    rw [PiTensorProduct.lift.tprod, hG, h₀₀, h₀₁, h₁₀, h₁₁,
      one_mul, zero_mul, sub_zero]
  intro hz
  exact zero_ne_one ((map_zero k).symm.trans (hz ▸ hk))

private theorem wedge_of_augmented_coordinates (X : Cris S) (t : Fin 2 → X.B)
    (D₀ D₁ : Derivation A S.R S.R)
    (h₀₀ : D₀ (X.augmentation (t 0)) = 1) (h₀₁ : D₀ (X.augmentation (t 1)) = 0)
    (h₁₀ : D₁ (X.augmentation (t 0)) = 0) (h₁₁ : D₁ (X.augmentation (t 1)) = 1)
    [Nontrivial S.R] : X.wedge (fun i ↦ X.d (t i)) ≠ 0 := by
  let : Algebra X.B S.R := X.augmentation.toRingHom.toAlgebra
  obtain ⟨l₀, hl₀⟩ := partial_pd_forms X.augmentation X.ker_eq.ge D₀
  obtain ⟨l₁, hl₁⟩ := partial_pd_forms X.augmentation X.ker_eq.ge D₁
  exact wedge_pair_nonzero X l₀ l₁ _ ((hl₀ (t 0)).trans h₀₀) ((hl₀ (t 1)).trans h₀₁)
    ((hl₁ (t 0)).trans h₁₀) ((hl₁ (t 1)).trans h₁₁)

end

section

private theorem polynomial_augmentation_coordinates (R : Type*) [CommRing R]
    [Algebra.Smooth R (Polynomial R)] :
    Nonempty (SmoothSectionCoordinates (Polynomial.aeval (0 : R)) 1) := by
  let π : Polynomial R →ₐ[R] R := Polynomial.aeval 0
  let I := RingHom.ker π.toRingHom
  have hI : I = Ideal.span {(Polynomial.X : Polynomial R)} := by
    ext p
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    exact (congrArg (fun a : R ↦ a = 0) (Polynomial.coeff_zero_eq_aeval_zero p)).symm.to_iff
  have hX : (Polynomial.X : Polynomial R) ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self _
  let x : I := ⟨Polynomial.X, hX⟩
  let q := I.toCotangent.restrictScalars R
  let l := LinearMap.toSpanSingleton R I.Cotangent (q x)
  have hl : Function.Bijective l := by
    constructor
    · intro a b hab
      have hab' : q (a • x) = q (b • x) := by
        rw [map_smul, map_smul]
        exact hab
      have h : Polynomial.C (a - b) * Polynomial.X ∈ I ^ 2 := by
        have hm := I.toCotangent_eq.mp hab'
        change a • (Polynomial.X : Polynomial R) - b • Polynomial.X ∈ I ^ 2 at hm
        simpa only [Polynomial.smul_eq_C_mul, map_sub, sub_mul] using hm
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      obtain ⟨p, hp⟩ := h
      have hc := congrArg (fun z : Polynomial R ↦ z.coeff 1) hp
      rw [Polynomial.coeff_C_mul_X, ite_eq_left rfl, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by decide)] at hc
      exact sub_eq_zero.mp hc
    · intro z
      obtain ⟨⟨p, hp⟩, rfl⟩ := I.toCotangent_surjective z
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hI ▸ hp)
      refine ⟨w.coeff 0, ?_⟩
      show w.coeff 0 • q x = _
      rw [← map_smul q]
      apply I.toCotangent_eq.mpr
      have h : (w.coeff 0 • x : I).val - p =
          (Polynomial.C (w.coeff 0) - w) * Polynomial.X := by
        show w.coeff 0 • (Polynomial.X : Polynomial R) - p = _
        rw [Polynomial.smul_eq_C_mul, sub_mul, hw, mul_comm Polynomial.X w]
      rw [h, pow_two]
      refine Ideal.mul_mem_mul ?_ hX
      show π (Polynomial.C (w.coeff 0) - w) = 0
      rw [map_sub, Polynomial.aeval_C, ← Polynomial.coeff_zero_eq_aeval_zero]
      exact sub_self (w.coeff 0)
  let e := LinearEquiv.ofBijective l hl
  let b := (Module.Basis.singleton (Fin 1) R).map e
  have hb (i : Fin 1) : b i = q x := by
    show e ((Module.Basis.singleton (Fin 1) R) i) = q x
    rw [Module.Basis.singleton_apply]
    exact LinearMap.toSpanSingleton_apply_one R I.Cotangent (q x)
  exact ⟨⟨inferInstance, fun _ ↦ x, b, fun i ↦ (hb i).symm⟩⟩

private theorem transport_section_coordinates {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] {π : B →ₐ[R] R} {r : C →ₐ[R] R} {d : ℕ}
    (e : B ≃ₐ[R] C) (he : r.comp e.toAlgHom = π)
    (c : SmoothSectionCoordinates π d) : Nonempty (SmoothSectionCoordinates r d) := by
  let I := RingHom.ker π.toRingHom
  let J := RingHom.ker r.toRingHom
  have hI : I ≤ J.comap e.toAlgHom := fun x hx ↦ by
    show r (e x) = 0
    exact (AlgHom.congr_fun he x).trans (RingHom.mem_ker.mp hx)
  have hJ : J ≤ I.comap e.symm.toAlgHom := fun y hy ↦ by
    show π (e.symm y) = 0
    rw [← AlgHom.congr_fun he, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
    exact RingHom.mem_ker.mp hy
  let l := I.mapCotangent J e.toAlgHom hI
  let k := J.mapCotangent I e.symm.toAlgHom hJ
  have hl : Function.LeftInverse k l := by
    intro x
    obtain ⟨z, rfl⟩ := I.toCotangent_surjective x
    show J.mapCotangent I e.symm.toAlgHom hJ
        (I.mapCotangent J e.toAlgHom hI (I.toCotangent z)) = _
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
    exact congrArg I.toCotangent (Subtype.ext (e.symm_apply_apply z))
  have hk : Function.RightInverse k l := by
    intro x
    obtain ⟨z, rfl⟩ := J.toCotangent_surjective x
    show I.mapCotangent J e.toAlgHom hI
        (J.mapCotangent I e.symm.toAlgHom hJ (J.toCotangent z)) = _
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
    exact congrArg J.toCotangent (Subtype.ext (e.apply_symm_apply z))
  let L := LinearEquiv.ofBijective l ⟨hl.injective, hk.surjective⟩
  let := c.smooth
  refine ⟨⟨Algebra.Smooth.of_equiv e, fun i ↦ ⟨e (c.f i), hI (c.f i).property⟩,
      c.basis.map L, fun i ↦ ?_⟩⟩
  exact (Ideal.mapCotangent_toCotangent I J e.toAlgHom hI (c.f i)).symm.trans
    (congrArg l (c.class_eq_basis i))

private theorem baseChange_polynomial_coordinates {P C : Type*} [CommRing P] [CommRing C]
    [Algebra P C] :
    let σ : Polynomial P →ₐ[P] P := Polynomial.aeval 0
    let r := AlgHom.liftEquiv P C (Polynomial P) C ((Algebra.ofId P C).comp σ)
    Nonempty (SmoothSectionCoordinates r 1) := by
  let σ : Polynomial P →ₐ[P] P := Polynomial.aeval 0
  let r := AlgHom.liftEquiv P C (Polynomial P) C ((Algebra.ofId P C).comp σ)
  let e := polyEquivTensor' P C
  have he : r.comp e.toAlgHom = Polynomial.aeval (0 : C) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_polyEquivTensor', polyEquivTensor_apply,
      Polynomial.eval₂_X, AlgHom.liftEquiv_tmul, AlgHom.comp_apply,
      Polynomial.aeval_X, map_zero, smul_zero, Polynomial.aeval_X]
  let : Algebra.Smooth C (Polynomial C) := ⟨inferInstance, inferInstance⟩
  obtain ⟨c⟩ := polynomial_augmentation_coordinates C
  exact transport_section_coordinates e he c

end

section Witnesses

/-- Paper: GB worked example after Lemma 3.2.11, p. 14. On the same rank-one
system over the integral polynomial line, the ordinary derivative defines a
crystal and the derivative plus identity fails divisibility already at level two.
The completed parameter has nonzero residue there, and differentiating it
gives the generator for the first connection. -/
theorem polynomialLine_connections_witness :
    let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
    ∃ hη : A.dividedPowers.Extends (algebraMap A (Polynomial ℤ)),
      let S : CrisBase A := { R := Polynomial ℤ, extends_pd := hη }
      letI : Algebra.Smooth A S.R :=
        ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
         inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
      let T : CrystalPresentation S :=
        { P := S.R, π := AlgHom.id A S.R, surjective := Function.surjective_id }
      ∃ (q : T.Frame) (j : Fin q.dim) (M : T.ModuleSystem)
        (b : M.limit ≃ₗ[T.CompletedRing] T.CompletedRing) (e : M.limit) (c₀ c₁ : Connection M),
        q.dim = 1 ∧ q.coord j = Polynomial.X ∧ b e = 1 ∧
        (T.completionEquiv (T.toCompletion (q.coord j))).val 2 ≠ 0 ∧
        c₀.IsCartesian ∧ c₀.IsIntegrable q ∧ c₀.IsPDQuasiNilpotent q ∧
        c₁.IsCartesian ∧ c₁.IsIntegrable q ∧ ¬ c₁.IsPDQuasiNilpotent q ∧
        c₀.component q j e = 0 ∧ c₀.component q j (T.toCompletion (q.coord j) • e) = e ∧
        c₁.component q j e = e ∧ ¬ ∃ y : M.level 1, M.proj 1 e = 2 • y := by
  let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
  have hη := extends_of_bot (A := A) rfl (algebraMap A (Polynomial ℤ))
  refine ⟨hη, ?_⟩
  let S : CrisBase A := { R := Polynomial ℤ, extends_pd := hη }
  let : Algebra.Smooth A S.R :=
    ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
      inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
  let T : CrystalPresentation S :=
    { P := S.R, π := AlgHom.id A S.R, surjective := Function.surjective_id }
  have hπ : Function.Injective T.π := Function.injective_id
  let M := regularSystem_of_injective T hπ
  let E : Polynomial ℤ ≃+* T.CompletedRing := RingEquiv.ofBijective T.toCompletion
    (toCompletion_bijective T hπ)
  let q : T.Frame := ⟨1, fun _ ↦ Polynomial.X, etale_constant_coordinate⟩
  let c (a : ℤ) := regularRankOneConnection T hπ Polynomial.X a
  let θ (a : ℤ) : @LinearMap A A _ _ (RingHom.id A) M.limit M.limit _ _
      M.limit.isModule M.limit.isModule := by
    let : Module A M.limit := M.limit.isModule
    exact {
      toFun := lineOperator E a
      map_add' := map_add _
      map_smul' := fun n x ↦ by
        let d := T.toCompletion.comp (algebraMap A T.P)
        rw [RingHom.id_apply, M.base_smul, M.base_smul]
        show lineOperator E a (d n * x) = d n * lineOperator E a x
        have hn : d n = (n : T.CompletedRing) := map_intCast d n
        rw [hn, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul] }
  have hproj (r : ℕ) (f : Polynomial ℤ) : M.proj r (E f) = T.parameterMap r f :=
    T.scalarProjection_toCompletion r f
  have hθ (a : ℤ) : (c a).component q = fun _ ↦ θ a := by
    apply ((c a).existsUnique_components q).unique ((c a).existsUnique_components q).exists.choose_spec
    constructor
    · intro j r
      refine ⟨r, fun m hm ↦ ?_⟩
      obtain ⟨f, rfl⟩ := E.surjective m
      have hf : f = 0 := (parameterMap_bijective T hπ r).1
        ((hproj r f).symm.trans (hm.trans (map_zero _).symm))
      subst f
      rw [map_zero, map_zero, map_zero]
    · intro r m
      obtain ⟨f, rfl⟩ := E.surjective m
      let X := T.fiber r
      let p : Polynomial ℤ →+* X.B := T.parameterMap r
      let dx := X.d (p Polynomial.X)
      have hd : X.d (p f) = p (Polynomial.derivative f) • dx :=
        derivation_polynomial_parameter p X.d.toDerivation f
      have hbase : p (algebraMap ℤ (Polynomial ℤ) a) = algebraMap A X.B a :=
        (congrArg p (map_intCast _ a)).trans ((map_intCast p a).trans (map_intCast
          (algebraMap A X.B) a).symm)
      have ha : p (a • f) = algebraMap A X.B a * p f := by
        rw [Algebra.smul_def, map_mul, hbase]
      have hEval := regularRankOneConnection_eval T hπ Polynomial.X (a : A) r (E f)
      rw [show (c a).eval r (E f) = _ from hEval]
      simp only [q, Fin.sum_univ_one]
      rw [show θ a (E f) = E (Polynomial.derivative f + a • f) from lineOperator_apply E a f,
        hproj, hproj, rankOneConnection_apply, hd, map_add, ha]
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.add_tmul]
      have hcast : @algebraMap A (T.fiber r).B _ _ (T.fiber r).alg a =
          algebraMap ℤ X.B a :=
        (map_intCast (@algebraMap A (T.fiber r).B _ _ (T.fiber r).alg) a).trans
          (map_intCast (algebraMap ℤ X.B) a).symm
      rw [hcast]
  let e : M.limit := (1 : T.CompletedRing)
  have hcart (a : ℤ) : (c a).IsCartesian := regularRankOneConnection_cartesian T hπ _ _
  have hint (a : ℤ) : (c a).IsIntegrable q := (c a).isIntegrable_iff_commute q |>.mpr
    (by intro i j; rw [hθ])
  have he : E 1 = e := map_one E
  have hc0 : θ 0 e = 0 := by
    rw [← he, show θ 0 (E 1) = E (Polynomial.derivative 1 + (0 : ℤ) • 1) from lineOperator_apply E 0 1,
      Polynomial.derivative_one, zero_smul, add_zero, map_zero]
  have hc1 : θ 1 e = e := by
    rw [← he, show θ 1 (E 1) = E (Polynomial.derivative 1 + (1 : ℤ) • 1) from lineOperator_apply E 1 1,
      Polynomial.derivative_one, one_smul, zero_add]
  have hdiv : ¬ ∃ y : M.level 1, M.proj 1 e = 2 • y := by
    rintro ⟨y, hy⟩
    have h' : (1 : Polynomial ℤ) = 2 • (T.fiber 1).augmentation y := by
      have hh : M.proj 1 e = 1 := map_one (T.scalarProjection 1)
      rw [hh] at hy
      exact (map_one (T.fiber 1).augmentation).symm.trans
        ((congrArg (T.fiber 1).augmentation hy).trans (map_nsmul _ _ _))
    rw [two_nsmul] at h'
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h'
    rw [AddMonoidAlgebra.coeff_one_zero, AddMonoidAlgebra.coeff_add] at hcoeff
    let z := ((T.fiber 1).augmentation y).coeff 0
    change (1 : ℤ) = z + z at hcoeff
    omega
  refine ⟨q, 0, M, LinearEquiv.refl _ _, e, c 0, c 1, rfl, rfl, rfl, ?_,
    hcart 0, hint 0, ?_, hcart 1, hint 1, ?_, ?_, ?_, ?_, hdiv⟩
  · have hx : T.scalarProjection 1 (T.toCompletion (Polynomial.X : T.P)) ≠ 0 := by
      rw [T.scalarProjection_toCompletion]
      exact ((parameterMap_bijective T hπ 1).1.ne Polynomial.X_ne_zero).trans_eq (map_zero _)
    exact fun hz ↦ hx ((T.scalarProjection_apply 1 _).trans hz)
  · refine ⟨hcart 0, fun m r j ↦ ?_⟩
    rw [hθ]
    obtain ⟨f, rfl⟩ := E.surjective m
    have hsemi : Function.Semiconj E Polynomial.derivative (θ 0) := by
      intro p
      rw [show θ 0 (E p) = E (Polynomial.derivative p + (0 : ℤ) • p) from lineOperator_apply E 0 p,
        zero_smul, add_zero]
    refine ⟨f.natDegree+1, fun k hk ↦ ⟨0, ?_⟩⟩
    rw [← hsemi.iterate_right k f, Polynomial.iterate_derivative_eq_zero hk, map_zero, map_zero, nsmul_zero]
  · intro h
    obtain ⟨k, hk⟩ := h.2 e 1 0
    apply hdiv
    have hz := hk k le_rfl
    rw [hθ, Function.iterate_fixed hc1 k] at hz
    exact hz
  · rw [hθ]
    exact hc0
  · rw [hθ]
    show θ 0 (T.toCompletion (Polynomial.X : T.P) * e) = e
    rw [show e = 1 from rfl, mul_one, show T.toCompletion (Polynomial.X : T.P) = E Polynomial.X from rfl,
      show θ 0 (E Polynomial.X) = E (Polynomial.derivative Polynomial.X + (0 : ℤ) • Polynomial.X)
        from lineOperator_apply E 0 Polynomial.X, Polynomial.derivative_X, zero_smul, add_zero, map_one]
  · rw [hθ]
    exact hc1

/-- Paper: GB (3.1.1) and Definition 3.2.5, p. 10–12. Joint witness. On the
integral affine plane, the line connection with connection form x dy has
curvature dx ∧ dy. This tests the degree-two target and the wedge order. -/
theorem polynomialPlane_curvature_witness :
    let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
    let P := MvPolynomial (Fin 2) ℤ
    ∃ hη : A.dividedPowers.Extends (algebraMap A P),
      let S : CrisBase A := { R := P, extends_pd := hη }
      letI : Algebra.Smooth A P :=
        ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (MvPolynomial (Fin 2) ℤ)),
         inferInstanceAs (Algebra.FinitePresentation ℤ (MvPolynomial (Fin 2) ℤ))⟩
      let T : CrystalPresentation S :=
        { P := P, π := AlgHom.id A P, surjective := Function.surjective_id }
      let X := T.fiber 0
      let t : Fin 2 → X.B := fun i ↦ T.parameterMap 0 (MvPolynomial.X i)
      let V := (structureCrystal S).value X
      let e : V := (1 : X.B)
      ∃ c : TauCeti.ModuleConnection X.d.toDerivation V,
        c e = e ⊗ₜ[X.B] (t 0 • X.d (t 1)) ∧
        (X.covariantDifferential c 0 ≫ X.covariantDifferential c 1)
            (e ⊗ₜ[X.B] X.wedge (k := 0) Fin.elim0) = e ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (t i)) ∧
        e ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (t i)) ≠ 0 ∧ ¬ X.IsIntegrable c := by
  let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
  let P := MvPolynomial (Fin 2) ℤ
  have hη := extends_of_bot (A := A) rfl (algebraMap A P)
  refine ⟨hη, ?_⟩
  let S : CrisBase A := { R := P, extends_pd := hη }
  let : Algebra.Smooth A P :=
    ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (MvPolynomial (Fin 2) ℤ)),
      inferInstanceAs (Algebra.FinitePresentation ℤ (MvPolynomial (Fin 2) ℤ))⟩
  let T : CrystalPresentation S :=
    { P := P, π := AlgHom.id A P, surjective := Function.surjective_id }
  let X := T.fiber 0
  let t : Fin 2 → X.B := fun i ↦ T.parameterMap 0 (MvPolynomial.X i)
  let ω := fun i ↦ X.d (t i)
  let V := (structureCrystal S).value X
  let e : V := (1 : X.B)
  let c : TauCeti.ModuleConnection X.d.toDerivation V :=
    rankOneConnection X.d.toDerivation (t 0 • X.d (t 1))
  have ht (i : Fin 2) : X.augmentation (t i) = MvPolynomial.X i :=
    fiber_augmentation_parameter T 0 (MvPolynomial.X i)
  have hw : X.wedge ω ≠ 0 := by
    let : Nontrivial S.R := inferInstanceAs (Nontrivial P)
    apply wedge_of_augmented_coordinates X t (MvPolynomial.pderiv (0 : Fin 2))
      (MvPolynomial.pderiv (1 : Fin 2))
    · rw [ht, MvPolynomial.pderiv_X_self]
    · rw [ht, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    · rw [ht, MvPolynomial.pderiv_X_of_ne Fin.zero_ne_one]
    · rw [ht, MvPolynomial.pderiv_X_self]
  have hne : e ⊗ₜ[X.B] X.wedge ω ≠ 0 := by
    intro hz
    let L := TensorProduct.lid X.B (X.forms 2)
    have h : (1 : X.B) • X.wedge ω = 0 := calc
      _ = L ((1 : X.B) ⊗ₜ[X.B] X.wedge ω) := (TensorProduct.lid_tmul _ _).symm
      _ = L 0 := congrArg L hz
      _ = 0 := map_zero L
    exact hw ((one_smul _ _).symm.trans h)
  have hω : Fin.cons (X.d (t 0)) (fun _ ↦ X.d (t 1)) = ω := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨hc, hcurv⟩ := rankOne_curvature X (t 0) (t 1)
  have hcurv' : (X.covariantDifferential c 0 ≫ X.covariantDifferential c 1)
      (e ⊗ₜ[X.B] X.wedge (k := 0) Fin.elim0) = e ⊗ₜ[X.B] X.wedge ω := hω ▸ hcurv
  refine ⟨c, hc, hcurv', hne, fun hi ↦ ?_⟩
  apply hne
  rw [← hcurv', hi]
  rfl

/-- Paper: GB Lemma 3.2.11 and Proposition 3.2.12, p. 14. Over the rational
base with powers on the unit ideal, take the polynomial line augmented at zero
and a second polynomial variable with the zero section. Both section ideals
contain a nonzero variable and the prescribed base unit survives in the quotient.
The structure crystal on this base has a nonzero section. -/
theorem prescribedBase_section_witness :
    let A := DividedPowerRing.of ℚ ⊤ (DividedPowers.RatAlgebra.dividedPowers ⊤)
    ∃ hη : A.dividedPowers.Extends (algebraMap A A),
      let S : CrisBase A := { R := A, extends_pd := hη }
      letI : Algebra.Smooth A (Polynomial ℚ) :=
        ⟨inferInstanceAs (Algebra.FormallySmooth ℚ (Polynomial ℚ)),
         inferInstanceAs (Algebra.FinitePresentation ℚ (Polynomial ℚ))⟩
      ∃ hπ : Function.Surjective (Polynomial.aeval (R := A) (0 : S.R)),
        let T : CrystalPresentation S :=
          { P := Polynomial ℚ, π := Polynomial.aeval 0, surjective := hπ }
        let σ : Polynomial T.P →ₐ[T.P] T.P := Polynomial.aeval 0
        let D := T.envelope
        letI := D.map.toAlgebra
        let Q := D.object ⊗[T.P] Polynomial T.P
        let r : Q →ₐ[D.object] D.object :=
          AlgHom.liftEquiv T.P D.object (Polynomial T.P) D.object ((Algebra.ofId T.P D.object).comp σ)
        Nonempty (SmoothSectionCoordinates r 1) ∧ Algebra.Smooth T.P (Polynomial T.P) ∧ (1 : A) ∈ A.ideal ∧
        algebraMap A T.P 1 ∉ RingHom.ker T.π.toRingHom ∧
        (Polynomial.X : T.P) ∈ RingHom.ker T.π.toRingHom ∧ (Polynomial.X : T.P) ≠ 0 ∧
        Polynomial.X ∈ RingHom.ker σ.toRingHom ∧ (Polynomial.X : Polynomial T.P) ≠ 0 ∧
        ∃ x : (structureCrystal S).value (T.fiber 0), x ≠ 0 := by
  let A := DividedPowerRing.of ℚ ⊤ (DividedPowers.RatAlgebra.dividedPowers ⊤)
  have hη : A.dividedPowers.Extends (algebraMap A A) := by
    show ∃ δ : DividedPowers (A.ideal.map (RingHom.id A)),
      A.dividedPowers.IsDPMorphism δ (RingHom.id A)
    rw [Ideal.map_id]
    exact ⟨A.dividedPowers, (DividedPowers.DPMorphism.id _).isDPMorphism⟩
  refine ⟨hη, ?_⟩
  let S : CrisBase A := { R := A, extends_pd := hη }
  let : Algebra.Smooth A (Polynomial ℚ) :=
    ⟨inferInstanceAs (Algebra.FormallySmooth ℚ (Polynomial ℚ)),
      inferInstanceAs (Algebra.FinitePresentation ℚ (Polynomial ℚ))⟩
  have hπ : Function.Surjective (Polynomial.aeval (R := A) (0 : S.R)) :=
    fun x ↦ ⟨Polynomial.C x, Polynomial.aeval_C _ _⟩
  refine ⟨hπ, ?_⟩
  let T : CrystalPresentation S :=
    { P := Polynomial ℚ, π := Polynomial.aeval 0, surjective := hπ }
  let D := T.envelope
  let : Algebra T.P D.object := D.map.toAlgebra
  have hsm : Algebra.Smooth T.P (Polynomial T.P) := ⟨inferInstance, inferInstance⟩
  refine ⟨baseChange_polynomial_coordinates (P := T.P) (C := D.object), hsm,
    Submodule.mem_top, ?_, ?_, Polynomial.X_ne_zero, ?_, Polynomial.X_ne_zero, ?_⟩
  · intro hz
    have h : T.π (algebraMap A T.P 1) = 0 := RingHom.mem_ker.mp hz
    exact one_ne_zero ((T.π.commutes 1).symm.trans (by simpa only [map_one] using h))
  · exact RingHom.mem_ker.mpr (Polynomial.aeval_X _)
  · exact RingHom.mem_ker.mpr (Polynomial.aeval_X _)
  · let X := T.fiber 0
    refine ⟨(1 : X.B), fun hz ↦ ?_⟩
    have h : X.augmentation 1 = X.augmentation 0 := congrArg X.augmentation hz
    exact one_ne_zero (by simpa only [map_one, map_zero] using h)

end Witnesses
end Masullo
