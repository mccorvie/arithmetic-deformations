module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Systems

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). The de Rham side is a
polynomial tower over the rationals. Split the integral coefficient modules
first and apply the additive rational tensor functor to the splittings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ
local notation "rat(" A ")" => ModuleCat.restrictScalars (algebraMap ℤ A) ⋙
  ModuleCat.extendScalars (algebraMap ℤ ℚ)
local notation "modulo(" t "," n ")" => Ideal.Quotient.mk (Ideal.span (Set.singleton t) ^ (n+1))
local notation "coef(" t "," ι "," n ")" => coeff (RingHom.comp modulo(t,n) ι)

variable {A R : Type} [CommRing A] [CommRing R]

section Layers

variable (t : A) (ι : R →+* A) (π : A →+* R)

private theorem residue (hk : RingHom.ker π = Ideal.span {t}) (x : A) :
    π x = 0 ↔ t ∣ x := by
  rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]

private theorem power_zero (n : ℕ) (x : A) :
    modulo(t,n) x = 0 ↔ t ^ (n+1) ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change x ∈ Ideal.span {t} ^ (n+1) ↔ _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem first (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t}) :
    Nonempty (coef(t,ι,0) ≅ ModuleCat.of R R) := by
  let f : ModuleCat.of R R ⟶ coef(t,ι,0) :=
    ModuleCat.ofHom (X := R) (Y := coef(t,ι,0)) {
      toFun := fun r => modulo(t,0) (ι r)
      map_add' := fun _ _ => map_add ((modulo(t,0)).comp ι) _ _
      map_smul' := fun _ _ => map_mul ((modulo(t,0)).comp ι) _ _ }
  have h : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      change modulo(t,0) (ι r) = 0 at hr
      rw [power_zero, pow_one, ← residue t π hk, ← RingHom.comp_apply, hs] at hr
      exact hr
    · intro z
      obtain ⟨a, rfl⟩ := (show Function.Surjective modulo(t,0) from Ideal.Quotient.mk_surjective) z
      refine ⟨π a, ?_⟩
      change modulo(t,0) (ι (π a)) = modulo(t,0) a
      rw [← sub_eq_zero, ← map_sub, power_zero, pow_one, ← residue t π hk,
        map_sub, ← RingHom.comp_apply, hs, RingHom.id_apply, sub_self]
  exact ⟨(LinearEquiv.ofBijective f.hom h).toModuleIso.symm⟩

private theorem layer (ht : IsRegular t) (hs : π.comp ι = RingHom.id R)
    (hk : RingHom.ker π = Ideal.span {t}) (n : ℕ) :
    ∃ (j : ModuleCat.of R R ⟶ coef(t,ι,n+1)) (w : j ≫ reduceCoeff t ι n = 0),
      (ShortComplex.mk _ _ w).ShortExact := by
  let j : ModuleCat.of R R ⟶ coef(t,ι,n+1) :=
    ModuleCat.ofHom (X := R) (Y := coef(t,ι,n+1)) {
      toFun := fun r => modulo(t,n+1) (t^(n+1) * ι r)
      map_add' := fun r s => by rw [map_add, mul_add, map_add]; rfl
      map_smul' := fun r s => by
        change modulo(t,n+1) (t^(n+1) * ι (r * s)) =
          modulo(t,n+1) (ι r) * modulo(t,n+1) (t^(n+1) * ι s)
        rw [map_mul ι, mul_left_comm, map_mul] }
  have w : j ≫ reduceCoeff t ι n = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (power_zero t n _).mpr (dvd_mul_right _ (ι r))
  refine ⟨j, w, ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective j).mpr ?_)
    ((ModuleCat.epi_iff_surjective (reduceCoeff t ι n)).mpr ?_)⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨a, rfl⟩ := (show Function.Surjective modulo(t,n+1) from Ideal.Quotient.mk_surjective) z
    obtain ⟨y, rfl⟩ := (power_zero t n a).mp hz
    refine ⟨π y, ?_⟩
    change modulo(t,n+1) (t^(n+1) * ι (π y)) = modulo(t,n+1) (t^(n+1) * y)
    rw [← sub_eq_zero, ← map_sub, power_zero, ← mul_sub, pow_succ t (n+1)]
    apply mul_dvd_mul_left
    rw [← residue t π hk, map_sub, ← RingHom.comp_apply, hs, RingHom.id_apply, sub_self]
  · rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨a, ha⟩ := (power_zero t (n+1) (t^(n+1) * ι r)).mp hr
    rw [pow_succ t (n+1), mul_assoc] at ha
    have h := (ht.pow (n+1)).left ha
    have h0 := (residue t π hk _).mpr (show t ∣ ι r from ⟨a, h⟩)
    rw [← RingHom.comp_apply, hs] at h0
    exact h0
  · exact Ideal.Quotient.factor_surjective (S := Ideal.span {t} ^ (n+1+1))
      (T := Ideal.span {t} ^ (n+1)) (Ideal.pow_le_pow_right (Nat.le_succ _))

private theorem coeff_split (ht : IsRegular t) (hs : π.comp ι = RingHom.id R)
    (hk : RingHom.ker π = Ideal.span {t}) (n : ℕ) :
    ∃ e : coef(t,ι,n+1) ≅ coef(t,ι,n) ⊞ ModuleCat.of R R,
      e.hom ≫ biprod.fst = reduceCoeff t ι n := by
  have h (k : ℕ) (hp : Projective coef(t,ι,k)) :
      ∃ e : coef(t,ι,k+1) ≅ coef(t,ι,k) ⊞ ModuleCat.of R R,
        e.hom ≫ biprod.fst = reduceCoeff t ι k := by
    obtain ⟨j, w, hw⟩ := layer t ι π ht hs hk k
    let s := ShortComplex.mk _ _ w
    have : Projective s.X₃ := hp
    let a := hw.splittingOfProjective
    refine ⟨a.isoBinaryBiproduct ≪≫ biprod.braiding _ _, ?_⟩
    simp only [Iso.trans_hom, Category.assoc, biprod.braiding_hom, biprod.lift_fst,
      ShortComplex.Splitting.isoBinaryBiproduct_hom, biprod.lift_snd]
  apply h
  have : Projective (ModuleCat.of R R) := (IsProjective.iff_projective (R := R) R).mp inferInstance
  induction n with
  | zero =>
    obtain ⟨e⟩ := first t ι π hs hk
    exact Projective.of_iso e.symm this
  | succ n ih =>
    obtain ⟨e, _⟩ := h n ih
    exact Projective.of_iso e.symm inferInstance

end Layers

section Polynomial

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts rat_exact

private lemma map_split {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    (F : C ⥤ DerivedCategory (ModuleCat.{0} ℚ)) [F.Additive] (M : C)
    (U : ℕ → C) (r : ∀ n, U (n+1) ⟶ U n) (e : U 0 ≅ M)
    (s : ∀ n, U (n+1) ≅ U n ⊞ M) (hs : ∀ n, (s n).hom ≫ biprod.fst = r n)
    {V : DerivedCategory (ModuleCat.{0} ℚ)} (a : F.obj M ≅ V) :
    ∃ b : ∀ n, F.obj (U n) ≅ polynomials V n,
      ∀ n, F.map (r n) ≫ (b n).hom = (b (n+1)).hom ≫ biprod.fst (X := polynomials V n) (Y := V) := by
  let b : ∀ n, F.obj (U n) ≅ polynomials V n :=
    Nat.rec (motive := fun n => F.obj (U n) ≅ polynomials V n) (F.mapIso e ≪≫ a)
      (fun n w => F.mapIso (s n) ≪≫ F.mapBiprod _ _ ≪≫ biprod.mapIso w a)
  refine ⟨b, fun n => ?_⟩
  change _ = (F.map (s n).hom ≫ (F.mapBiprod _ _).hom ≫ biprod.map (b n).hom a.hom) ≫ _
  rw [Category.assoc, Category.assoc, biprod.map_fst, Functor.mapBiprod_hom,
    biprod.lift_fst_assoc, ← F.map_comp_assoc, hs]

open MonoidalCategory

private def tensorUnitIso (X : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorComplex X).obj (ModuleCat.of R R) ≅ ((rat(R)).mapHomologicalComplex upZ).obj X :=
  (NatIso.mapHomologicalComplex
    (Functor.isoWhiskerRight (leftUnitorNatIso (ModuleCat.{0} R)) (rat(R))) upZ).app X

/-- After rationalization the constant coefficient extension tower of any
complex over the base ring is the polynomial tower. The successor projection
drops precisely the last summand. -/
theorem polynomial (t : A) (ι : R →+* A) (π : A →+* R) (ht : IsRegular t)
    (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    (X : CochainComplex (ModuleCat.{0} R) ℤ) (L : DerivedCategory (ModuleCat.{0} R))
    (e : Q.obj X ≅ L) :
    Nonempty (tensorTower t ι X ⋙ Q ≅ polynomialTower ((rationalize R).obj L)) := by
  obtain ⟨e₀⟩ := first t ι π hs hk
  choose s hs' using coeff_split t ι π ht hs hk
  let F : ModuleCat.{0} R ⥤ ModuleCat.{0} ℚ := rat(R)
  let a := Q.mapIso (tensorUnitIso X) ≪≫ (F.mapDerivedCategoryFactors.app X).symm ≪≫
    (rationalize R).mapIso e
  obtain ⟨b, hb⟩ := map_split (tensorComplex X ⋙ Q) (ModuleCat.of R R)
    (fun n => coef(t,ι,n)) (reduceCoeff t ι) e₀ s hs' a
  let u : tensorTower t ι X ⋙ Q ⟶ polynomialTower ((rationalize R).obj L) :=
    NatTrans.ofOpSequence (fun n => (b n).hom) (by
      intro n
      simp only [tensorTower, polynomialTower, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
      exact (hb n).trans (congrArg ((b (n+1)).hom ≫ ·)
        (Functor.ofOpSequence_map_homOfLE_succ (X := polynomials ((rationalize R).obj L))
          (fun k => biprod.fst (X := polynomials ((rationalize R).obj L) k) (Y := (rationalize R).obj L)) n).symm))
  have hi (n : ℕᵒᵖ) : IsIso (u.app n) := inferInstanceAs (IsIso (b n.unop).hom)
  have := NatIso.isIso_of_isIso_app u
  exact ⟨asIso u⟩

end Polynomial

end Masullo.ADII.Scholze.Projectivity.GlobalRational
