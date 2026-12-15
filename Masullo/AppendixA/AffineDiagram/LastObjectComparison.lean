module

public import Masullo.AppendixA.AffineDiagram.ArithmeticFibre
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.AppendixA.AffineDiagram.LastObjectComparison_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–48: Lemma 4.2.11 and the compatibility of Lemmas 4.2.8 and 4.2.10 with
reduction from `m + 1` to `m` (first part; the canonical transitions of Lemma 4.2.10 are in
`Sec4l2`).

The complex `L_m(R, g) = q-Ω^•_{R,g}/hᵐ` at the last object of a string, the rational entry
`T_g⁻¹` of its comparison with the arithmetic fiber, the named term comparison
`η_{σ,m} : L_m(t σ, g) ≃ F_m(σ)` of Lemma 4.2.11 (used by Definition 4.2.17 and
Proposition 4.2.20), the precision steps of the primewise complexes and evaluations of
Lemma 4.2.8, and the strict transitions `F_{m+1}(σ) → F_m(σ)` of Lemma 4.2.10.

Both are constructed explicitly at the cochain level, following the printed proofs: `η` is induced
by the strict cochain map `L_m(t σ, g) → F_m(σ)` lifting `T_g⁻¹` and the sections `j_{R,p,m}`
into the mapping fiber with the zero homotopy ("the square commutes at the chain level", p. 49),
and the transitions are the reductions of the three entries of the fiber (4.2.14). The section
and Taylor maps of Lemma 4.2.11 commute with reduction (proof of Proposition 4.2.16, p. 51), so
the two are compatible. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ

/-! ### Private helpers: extension by zero commutes with termwise functors -/

section Sec4lExtend

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroObject C]
  [HasZeroMorphisms D] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

open scoped Classical in
/-- The termwise identification `ext(F K)ⁿ ≅ F (ext K)ⁿ`: transport along the two `extendXIso` on
the image of the embedding, and the isomorphism of zero objects off it. -/
private def sec4l_extendMapXIso (i' : ι') :
    (((F.mapHomologicalComplex c).obj K).extend e).X i' ≅
      ((F.mapHomologicalComplex c').obj (K.extend e)).X i' :=
  if h : ∃ i, e.f i = i' then
    (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec) ≪≫
      F.mapIso ((K.extendXIso e h.choose_spec).symm)
  else
    IsZero.iso (HomologicalComplex.isZero_extend_X _ e i' (fun i hi ↦ h ⟨i, hi⟩))
      (F.map_isZero (K.isZero_extend_X e i' (fun i hi ↦ h ⟨i, hi⟩)))

private theorem sec4l_extendMapXIso_hom {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4l_extendMapXIso e F K i').hom =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) := by
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  have key : ∀ (j : ι) (hj : e.f j = i'),
      (((F.mapHomologicalComplex c).obj K).extendXIso e hj).hom ≫
          F.map ((K.extendXIso e hj).inv) =
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
          F.map ((K.extendXIso e hi).inv) := by
    intro j hj
    obtain rfl : j = i := e.injective_f (hj.trans hi.symm)
    rfl
  rw [sec4l_extendMapXIso, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _

/-- Extension by zero along an embedding commutes with a termwise functor. -/
private def sec4l_extendMapIso :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (sec4l_extendMapXIso e F K) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨j, rfl⟩ := hj
        rw [sec4l_extendMapXIso_hom e F K rfl, sec4l_extendMapXIso_hom e F K rfl,
          HomologicalComplex.extend_d_eq _ e rfl rfl, Functor.mapHomologicalComplex_obj_d,
          Functor.mapHomologicalComplex_obj_d, HomologicalComplex.extend_d_eq K e rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X e j' (fun j hj' ↦ hj ⟨j, hj'⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _)

private theorem sec4l_extendMapIso_hom_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    (sec4l_extendMapIso e F K).hom.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫
        F.map ((K.extendXIso e hi).inv) :=
  (HomologicalComplex.Hom.isoOfComponents_hom_f _ _ _).trans (sec4l_extendMapXIso_hom e F K hi)

/-- Any two families of maps `ext(F K) → F(ext K)` given by the `extendXIso` on the image of the
embedding are natural with respect to extended maps. -/
private theorem sec4l_extend_naturality {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (a : ((F.mapHomologicalComplex c).obj X).extend e ⟶
      (F.mapHomologicalComplex c').obj (X.extend e))
    (b : ((F.mapHomologicalComplex c).obj Y).extend e ⟶
      (F.mapHomologicalComplex c').obj (Y.extend e))
    (ha : ∀ i, a.f (e.f i) = (((F.mapHomologicalComplex c).obj X).extendXIso e rfl).hom ≫
      F.map ((X.extendXIso e rfl).inv))
    (hb : ∀ i, b.f (e.f i) = (((F.mapHomologicalComplex c).obj Y).extendXIso e rfl).hom ≫
      F.map ((Y.extendXIso e rfl).inv)) :
    HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map f) e ≫ b =
      a ≫ (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap f e) := by
  refine HomologicalComplex.hom_ext _ _ fun i' ↦ ?_
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ha, hb,
      HomologicalComplex.extendMap_f _ e rfl, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_map_f, HomologicalComplex.extendMap_f f e rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (HomologicalComplex.isZero_extend_X _ e i' (fun i hi' ↦ hi ⟨i, hi'⟩)).eq_of_src _ _

end Sec4lExtend

/-! ### Private helpers: coefficientwise maps of Jackson complexes and the precision step -/

section Sec4lCoeffHom

variable {d : ℕ} {M₁ N₁ : Type} [AddCommGroup M₁] [AddCommGroup N₁] [Module S M₁] [Module S N₁]
  {u : Fin d → M₁ →ₗ[S] M₁} {v : Fin d → N₁ →ₗ[S] N₁}

private def sec4l_coeffWedge (g : M₁ →ₗ[S] N₁) (n : ℕ) :
    ((Fin n ↪o Fin d) → M₁) →ₗ[S] ((Fin n ↪o Fin d) → N₁) :=
  LinearMap.pi fun I ↦ g.comp (LinearMap.proj I)

/-- An `S`-linear map of coefficients commuting with the operators induces a map of Jackson
complexes, acting on the coefficient of every wedge. -/
private def sec4l_jacksonMap (hu : ∀ i j, Function.Commute (u i) (u j))
    (hv : ∀ i j, Function.Commute (v i) (v j)) (g : M₁ →ₗ[S] N₁)
    (hg : ∀ i x, g (u i x) = v i (g x)) : ADII.jacksonComplex u hu ⟶ ADII.jacksonComplex v hv :=
  CochainComplex.ofHom
  (fun n ↦ ModuleCat.ofHom (sec4l_coeffWedge (d := d) g n)) (fun n ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have hd (n : ℕ) : (ADII.jacksonComplex u hu).d n (n + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential u n) := by
      simp only [ADII.jacksonComplex, CochainComplex.of_d]
    have he (n : ℕ) : (ADII.jacksonComplex v hv).d n (n + 1) =
        ModuleCat.ofHom (Masullo.ADII.jacksonDifferential v n) := by
      simp only [ADII.jacksonComplex, CochainComplex.of_d]
    rw [hd, he]
    let z : (Fin n ↪o Fin d) → M₁ := x
    change g (Masullo.ADII.jacksonDifferential u n z I) =
      Masullo.ADII.jacksonDifferential v n (sec4l_coeffWedge g n z) I
    simp only [LinearMap.comp_apply, sec4l_coeffWedge, Masullo.ADII.jacksonDifferential,
      LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      map_sum, map_zsmul, hg])

end Sec4lCoeffHom

section Sec4lPrecStep

variable (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem sec4l_hPrecStep_val (m : ℕ) (z : envelopeHPrec p I (m + 1)) (a : ℕ)
    (y : envelopeAlg p I) (hy : z.val a = Ideal.Quotient.mk _ y) :
    (hPrecStep p I m z).val a = Ideal.Quotient.mk _ y := by
  change Ideal.quotientMap _ (RingHom.id _) _ (z.val a) = _
  rw [hy]
  rfl

private theorem sec4l_hPrecStep_jackson (m : ℕ) (i : Fin e) (x : envelopeHPrec p I (m + 1)) :
    hPrecStep p I m (jacksonHPrec p I (m + 1) i x) =
      jacksonHPrec p I m i (hPrecStep p I m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4l_hPrecStep_val p I m _ a _ (jacksonHPrec_spec p I (m + 1) i x a y hy.symm),
    jacksonHPrec_spec p I m i _ a y (sec4l_hPrecStep_val p I m x a y hy.symm)]

private theorem sec4l_hPrecStep_algebraMap (m : ℕ) (s : S) :
    hPrecStep p I m (algebraMap S (envelopeHPrec p I (m + 1)) s) =
      algebraMap S (envelopeHPrec p I m) s :=
  Subtype.ext (funext fun a ↦
    sec4l_hPrecStep_val p I m _ a (algebraMap S (envelopeAlg p I) s) rfl)

/-- The precision step `E_{p,m+1} → E_{p,m}` as an `S`-linear map. -/
private def sec4l_hPrecStepLin (m : ℕ) : envelopeHPrec p I (m + 1) →ₗ[S] envelopeHPrec p I m where
  toFun := hPrecStep p I m
  map_add' := (hPrecStep p I m).map_add
  map_smul' s x := by
    have h1 : s • x = algebraMap S (envelopeHPrec p I (m + 1)) s * x := Algebra.smul_def s x
    have h2 : s • hPrecStep p I m x = algebraMap S (envelopeHPrec p I m) s * hPrecStep p I m x :=
      Algebra.smul_def s _
    exact (congrArg (hPrecStep p I m) h1).trans (((hPrecStep p I m).map_mul _ _).trans
      ((congrArg (· * hPrecStep p I m x) (sec4l_hPrecStep_algebraMap p I m s)).trans h2.symm))

/-- The precision step of the complexes `J_{p,m+1}(P, I) → J_{p,m}(P, I)`, coefficientwise. -/
private theorem sec4l_exists_precStep (m : ℕ) :
    ∃ φ : hPrecComplex p I (m + 1) ⟶ hPrecComplex p I m,
      ∀ (r : ℕ) (x : (hPrecComplex p I (m + 1)).X r) (J : Fin r ↪o Fin e),
        φ.f r x J = hPrecStep p I m (x J) :=
  ⟨sec4l_jacksonMap (jacksonHPrec_commute p I (m + 1)) (jacksonHPrec_commute p I m)
    (sec4l_hPrecStepLin p I m) (fun i x ↦ sec4l_hPrecStep_jackson p I m i x), fun _ _ _ ↦ rfl⟩

variable {e' : ℕ}

private theorem sec4l_envelopeHPrecMap_val (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

/-- The precision step commutes with the maps of Lemma 4.1.5 induced by a polynomial factor
inclusion. -/
private theorem sec4l_hPrecStep_envelopeHPrecMap (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I (m + 1)) :
    hPrecStep p I' m (envelopeHPrecMap p I ι I' hI (m + 1) x) =
      envelopeHPrecMap p I ι I' hI m (hPrecStep p I m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4l_hPrecStep_val p I' m _ a _
      (sec4l_envelopeHPrecMap_val p I ι I' hI (m + 1) x a y hy.symm),
    sec4l_envelopeHPrecMap_val p I ι I' hI m _ a y (sec4l_hPrecStep_val p I m x a y hy.symm)]

/-- Coefficientwise precision steps commute with the exterior maps of Lemma 4.1.8. -/
private theorem sec4l_precStep_face (ι : Fin e ↪o Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (φ : hPrecComplex p I (m + 1) ⟶ hPrecComplex p I m)
    (φ' : hPrecComplex p I' (m + 1) ⟶ hPrecComplex p I' m)
    (hφ : ∀ (r : ℕ) (x : (hPrecComplex p I (m + 1)).X r) (J : Fin r ↪o Fin e),
      φ.f r x J = hPrecStep p I m (x J))
    (hφ' : ∀ (r : ℕ) (x : (hPrecComplex p I' (m + 1)).X r) (J : Fin r ↪o Fin e'),
      φ'.f r x J = hPrecStep p I' m (x J)) :
    faceHPrec p I ι I' (m + 1) hI ≫ φ' = φ ≫ faceHPrec p I ι I' m hI := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  change φ'.f r ((faceHPrec p I ι I' (m + 1) hI).f r x) K =
    (faceHPrec p I ι I' m hI).f r (φ.f r x) K
  rw [hφ']
  by_cases hK : ∃ J : Fin r ↪o Fin e, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' (m + 1) hI).1 r x J, (faceHPrec_spec p I ι I' m hI).1 r _ J, hφ,
      sec4l_hPrecStep_envelopeHPrecMap]
  · rw [(faceHPrec_spec p I ι I' (m + 1) hI).2 r x K (fun J hJ ↦ hK ⟨J, hJ⟩),
      (faceHPrec_spec p I ι I' m hI).2 r _ K (fun J hJ ↦ hK ⟨J, hJ⟩), map_zero]

end Sec4lPrecStep

/-! ### Lemma 4.2.11: the complex at the last object -/

section LastObject

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.16). `L_m(R, g) = q-Ω^•_{R,g}/hᵐ q-Ω^•_{R,g}`, the
reduction modulo `hᵐ` of the completed Aomoto–Jackson complex of a chart, as `S_m ⊗_S (−)`. -/
@[expose] def lComplex {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (toSmC m).obj g.complex

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.12, p. 517 ("on the rational entry use `T_g⁻¹`"). The rational entry of the
term comparison: the cochain map `L_m(R, g) → D_m(R) ⊗ ℚ` sending the form `b dx_I` (`b ∈ R̂`) to
`T_I⁻¹(b̄) · dg(x_{I₁}) ∧ ⋯ ∧ dg(x_{I_r})`. The coefficient `T_I⁻¹(b̄)` is written `c_m⁻¹ · y` with
`y` integral and `c_m = taylorDenom m` of (4.2.19) (`taylorDenom_clears`). -/
theorem exists_taylorEvalQ {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    ∃! φ : lComplex m g ⟶ (ratCC m).obj (dComplex m R),
      ∀ (r : ℕ) (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m),
        rmLocOf R m y = (taylorDenom m : RmLoc R m) *
            taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m)) →
          φ.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
              (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
            ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
                (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ]
              ((taylorDenom m : ℚ)⁻¹)) := by
  sorry

/-- Paper: Complete Lemma A.4.2.12, p. 517. The rational entry `T_g⁻¹ : L_m(R, g) → D_m(R) ⊗ ℚ`. -/
def taylorEvalQ {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    lComplex m g ⟶ (ratCC m).obj (dComplex m R) :=
  (exists_taylorEvalQ m g).exists.choose

open scoped Classical in
/-- Paper: Complete Lemma A.4.2.12, p. 517. `taylorEvalQ` applies `T_I⁻¹` and evaluates the wedge. -/
theorem taylorEvalQ_spec {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) (r : ℕ)
    (I : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) (y : Rm R m)
    (hy : rmLocOf R m y = (taylorDenom m : RmLoc R m) *
      taylorSetInv g m I (rmLocOf R m (AdicCompletion.evalₐ (hIdeal R) m b : Rm R m))) :
    (taylorEvalQ m g).f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
        (fun K ↦ if K = I then b else 0 : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R)) =
      ((y • exteriorPower.ιMulti (Rm R m) r (fun k ↦ KaehlerDifferential.D (Sm m) (Rm R m)
          (rmMk R m (g.map (MvPolynomial.X (I k))))) : ⋀[Rm R m]^r (Ω[Rm R m⁄Sm m])) ⊗ₜ[ℤ]
        ((taylorDenom m : ℚ)⁻¹)) :=
  (exists_taylorEvalQ m g).exists.choose_spec r I b y hy

/-- Paper: Complete Lemma A.4.2.12, p. 517. Every face inclusion inducing the identity on the last algebra
acts by an equivalence on the arithmetic fibers (4.2.14). -/
theorem isIso_faceFiber_of_last (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) (e : last.obj τ = last.obj σ)
    (he : last.map ι = eqToHom e) :
    IsIso (DerivedCategory.Q.map (faceFiber m Ch ι hσ)) := by
  sorry

end LastObject

/-! ### Lemma 4.2.8: compatibility with reduction from `m + 1` to `m` -/

section PrimePrecision

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.9, p. 514, with Definition 4.1.4, p. 40. The transition
`J_{p,m+1}(P_σ, I_σ) → J_{p,m}(P_σ, I_σ)`, applying `hPrecStep : E_{p,m+1} → E_{p,m}` to the
coefficient of each wedge. -/
theorem exists_primeStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! φ : primeComplex Ch p (m + 1) σ hσ ⟶ primeComplex Ch p m σ hσ,
      ∀ (r : ℕ) (x : (primeComplex Ch p (m + 1) σ hσ).X r) (J : Fin r ↪o Fin (vars Ch σ hσ)),
        φ.f r x J = hPrecStep p (idealAt Ch p σ hσ) m (x J) := by
  obtain ⟨φ, hφ⟩ := sec4l_exists_precStep p (idealAt Ch p σ hσ) m
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact funext fun J ↦ (hψ r x J).trans (hφ r x J).symm

/-- Paper: Complete Lemma A.4.2.9, p. 514. The precision step of primewise graph complexes. -/
def primeStep (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    primeComplex Ch p (m + 1) σ hσ ⟶ primeComplex Ch p m σ hσ :=
  (exists_primeStep Ch p m σ hσ).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `primeStep` applies `hPrecStep` coefficientwise. -/
theorem primeStep_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (r : ℕ)
    (x : (primeComplex Ch p (m + 1) σ hσ).X r) (J : Fin r ↪o Fin (vars Ch σ hσ)) :
    (primeStep Ch p m σ hσ).f r x J = hPrecStep p (idealAt Ch p σ hσ) m (x J) :=
  (exists_primeStep Ch p m σ hσ).exists.choose_spec r x J

/-- Paper: Complete Lemma A.4.2.9, p. 514, with display (A.4.2.5). The precision steps commute with the face
maps of graphs. -/
theorem primeStep_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p (m + 1) ι hσ ≫ primeStep Ch p m σ hσ =
      primeStep Ch p m τ (specialNonempty_face ι hσ) ≫ faceHPrecStr Ch p m ι hσ :=
  sec4l_precStep_face p _ (faceVars Ch ι hσ) _ (idealAt_face Ch p ι hσ) m _ _
    (primeStep_spec Ch p m τ (specialNonempty_face ι hσ)) (primeStep_spec Ch p m σ hσ)

end PrimePrecision

/-! ### Change of precision -/

section Precision

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.11, p. 516. Extension by zero commutes with restriction of scalars along
`S_{m+1} → S_m`: in each degree `n ≥ 0` both sides are the restriction of the term in degree
`n`, and both vanish in negative degrees. -/
theorem exists_extResIso (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    ∃ e : (extZ (m + 1)).obj ((resStepN m).obj Y) ≅ (resStepZ m).obj ((extZ m).obj Y),
      ∀ n : ℕ, e.hom.f (n : ℤ) =
        (((resStepN m).obj Y).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫
          (ModuleCat.restrictScalars (smStep m)).map
            ((Y.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv) :=
  ⟨sec4l_extendMapIso ComplexShape.embeddingUpNat (ModuleCat.restrictScalars (smStep m)) Y,
    fun _ ↦ sec4l_extendMapIso_hom_f ComplexShape.embeddingUpNat _ Y rfl⟩

/-- Paper: Complete Lemma A.4.2.11, p. 516. The identification `ext(res Y) ≅ res(ext Y)`. -/
def extResIso (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    (extZ (m + 1)).obj ((resStepN m).obj Y) ≅ (resStepZ m).obj ((extZ m).obj Y) :=
  (exists_extResIso m Y).choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `extResIso` is the identity on the terms of nonnegative degree. -/
theorem extResIso_hom_f (Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (n : ℕ) :
    (extResIso m Y).hom.f (n : ℤ) =
      (((resStepN m).obj Y).extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫
        (ModuleCat.restrictScalars (smStep m)).map
          ((Y.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv) :=
  (exists_extResIso m Y).choose_spec n

/-- Paper: Complete Proposition A.4.2.18, p. 521 ("the section and the Taylor maps commute with reduction").
The reduction `L_{m+1}(R, g) → L_m(R, g)` of `ℤ`-indexed complexes over `S_{m+1} → S_m`. -/
@[expose] def lStep {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) :
    (extZ (m + 1)).obj (lComplex (m + 1) g) ⟶ (resStepZ m).obj ((extZ m).obj (lComplex m g)) :=
  (extZ (m + 1)).map ((toSmStep m).app g.complex) ≫ (extResIso m (lComplex m g)).hom

/-- Paper: Complete Lemma A.4.2.11, p. 516. Restriction of scalars `D(S_m) → D(S_{m+1})` along the precision
step (an exact functor). -/
@[expose] def resStepD :
    DerivedCategory (ModuleCat.{0} (Sm m)) ⥤ DerivedCategory (ModuleCat.{0} (Sm (m + 1))) :=
  (ModuleCat.restrictScalars (smStep m)).mapDerivedCategory

/-- Paper: Complete Lemma A.4.2.11, p. 516. `resStepD` is induced by termwise restriction of scalars. -/
@[expose] def resStepDIso : DerivedCategory.Q ⋙ resStepD m ≅ resStepZ m ⋙ DerivedCategory.Q :=
  (ModuleCat.restrictScalars (smStep m)).mapDerivedCategoryFactors

/-- Paper: Complete Lemma A.4.2.11, p. 516. Extension by zero commutes with restriction of scalars naturally:
`extResIso` is natural in the complex. -/
theorem extResIso_hom_naturality {X Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (f : X ⟶ Y) :
    (extZ (m + 1)).map ((resStepN m).map f) ≫ (extResIso m Y).hom =
      (extResIso m X).hom ≫ (resStepZ m).map ((extZ m).map f) := by
  exact sec4l_extend_naturality ComplexShape.embeddingUpNat (ModuleCat.restrictScalars (smStep m)) f
    _ _ (extResIso_hom_f m X) (extResIso_hom_f m Y)

variable (Ch : Choices)

/-! ### Lemma 4.2.11: the canonical cochain-level term comparison -/

/-- Paper: Complete Lemma A.4.2.12, p. 517. The map `L_m(t σ, g) → (D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)` into
the source of the arithmetic fiber (4.2.14), given by `T_g⁻¹` (`taylorEvalQ`) on the rational entry
and by the section `j_{R,p,m}` of Lemma 4.1.9 into the block of the last position on each
primewise entry (`g` the chosen coordinates of the last algebra `R = t(σ)`). -/
@[expose] def lastObjectToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lComplex m (Ch.chart (last.obj σ)) ⟶ fiberSource m Ch σ hσ :=
  biprod.lift (taylorEvalQ m (Ch.chart (last.obj σ)))
    (Pi.lift fun p ↦ (toSmC m).map
      (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
        (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ)))

/-- Paper: Complete Lemma A.4.2.12, p. 517 ("The square commutes at the chain level"). The rational and
primewise entries of `lastObjectToSource` have the same image in `W_m(R)`: the composite with
`diag − e_σ` vanishes strictly, because the section fixes the chosen étale coordinates, so the
Taylor operators in those coordinates commute with it, and ordinary graph evaluation after the
section is the identity. -/
theorem lastObjectToSource_comp_fiberMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectToSource m Ch σ hσ ≫ fiberMap m Ch σ hσ = 0 := by
  sorry

/-- Paper: Complete Lemma A.4.2.12, p. 517. The canonical strict cochain map `L_m(t σ, g) → F_m(σ)`: the
lift of `lastObjectToSource` to the mapping fiber of `diag − e_σ` with the zero homotopy, which is
legitimate since the square into `W_m(R)` commutes at the chain level. -/
@[expose] def lastObjectMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (extZ m).obj (lComplex m (Ch.chart (last.obj σ))) ⟶ fiber m Ch σ hσ :=
  CochainComplex.mappingCocone.lift ((extZ m).map (fiberMap m Ch σ hσ))
    ((extZ m).map (lastObjectToSource m Ch σ hσ)) 0 (by
      rw [CochainComplex.HomComplex.δ_zero, zero_add, ← Functor.map_comp,
        lastObjectToSource_comp_fiberMap, Functor.map_zero,
        CochainComplex.HomComplex.Cochain.ofHom_zero])

/-- Paper: Complete Lemma A.4.2.12, p. 517. The canonical cochain map `lastObjectMap` is a quasi-isomorphism,
i.e. becomes an isomorphism in `D(S_m)`. -/
theorem isIso_lastObjectMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    IsIso (DerivedCategory.Q.map (lastObjectMap m Ch σ hσ)) := by
  sorry

/-- Paper: Complete Lemma A.4.2.12, p. 517. The term comparison `η_{σ,m} : L_m(t σ, g) ≃ F_m(σ)` in `D(S_m)`,
induced by the strict cochain map `lastObjectMap`. On the singleton string `(R)` this is the
comparison `η_{R,m}` of Definition 4.2.17. -/
@[expose] def lastObjectIso (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    DerivedCategory.Q.obj ((extZ m).obj (lComplex m (Ch.chart (last.obj σ)))) ≅
      DerivedCategory.Q.obj (fiber m Ch σ hσ) :=
  @asIso _ _ _ _ (DerivedCategory.Q.map (lastObjectMap m Ch σ hσ)) (isIso_lastObjectMap m Ch σ hσ)

/-- Paper: Complete Lemma A.4.2.12, p. 517. `η` is induced by the cochain map `lastObjectMap`. -/
theorem lastObjectIso_hom (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (lastObjectIso m Ch σ hσ).hom = DerivedCategory.Q.map (lastObjectMap m Ch σ hσ) :=
  rfl

/-- Paper: Complete Lemma A.4.2.12, p. 517. The projection of the canonical cochain map
`L_m(t σ, g) → F_m(σ)` to the source of the fiber is `lastObjectToSource`. -/
theorem lastObjectMap_fiberToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    lastObjectMap m Ch σ hσ ≫ fiberToSource m Ch σ hσ =
      (extZ m).map (lastObjectToSource m Ch σ hσ) :=
  CochainComplex.mappingCocone.lift_fst _ _ _ _

/-- Paper: Complete Lemma A.4.2.12, p. 517. On each primewise entry `η` is the section `j_{R,p,m}`. -/
theorem lastObjectIso_prime (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (p : Nat.Primes) :
    (lastObjectIso m Ch σ hσ).hom ≫ DerivedCategory.Q.map (fiberToSource m Ch σ hσ ≫
        (extZ m).map (biprod.snd ≫ Pi.π _ p)) =
      DerivedCategory.Q.map ((extZ m).map ((toSmC m).map
        (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
          (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ)))) := by
  rw [lastObjectIso_hom, ← Functor.map_comp, ← Category.assoc, lastObjectMap_fiberToSource]
  exact congrArg DerivedCategory.Q.map (((extZ m).map_comp _ _).symm.trans
    (congrArg (extZ m).map ((biprod.lift_snd_assoc _ _ _).trans (Pi.lift_comp_π _ _))))

/-- Paper: Complete Lemma A.4.2.12, p. 517. On the rational entry `η` is `T_g⁻¹`. -/
theorem lastObjectIso_rational (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (lastObjectIso m Ch σ hσ).hom ≫
        DerivedCategory.Q.map (fiberToSource m Ch σ hσ ≫ (extZ m).map biprod.fst) =
      DerivedCategory.Q.map ((extZ m).map (taylorEvalQ m (Ch.chart (last.obj σ)))) := by
  rw [lastObjectIso_hom, ← Functor.map_comp, ← Category.assoc, lastObjectMap_fiberToSource]
  exact congrArg DerivedCategory.Q.map (((extZ m).map_comp _ _).symm.trans
    (congrArg (extZ m).map (biprod.lift_fst _ _)))

end Precision

end Masullo.ADI.AffineDiagram
