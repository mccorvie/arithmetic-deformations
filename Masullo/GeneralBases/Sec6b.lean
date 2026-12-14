module

public import Masullo.GeneralBases.Sec6a
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Masullo.GeneralBases.Sec6b_Imports

/-! # Connections and finite-level tensor complexes in GB §§6.1–6.2

Sections on affine opens suffice for quasi-coherent modules and their tensors
with Kähler differentials. All chart identifications include restriction maps. -/

public section
noncomputable section
namespace Masullo.GlobalCris

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u
variable {H : Situation.{u}}

/-- Paper: GB Definition 6.1.4, p. 31. On a framed chart the iterated
coordinate operators eventually land in factorial multiples at each level. -/
theorem quasiNilpotent_on_chart {E : Embedding H} (c : EmbeddedChart E) (q : c.P.Frame)
    (M : c.P.ModuleSystem) (conn : Masullo.Connection M) :
    conn.IsPDQuasiNilpotent q ↔ conn.IsCartesian ∧ ∀ r j m, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      M.proj r (((conn.component q j)^[k]) m) ∈ M.factorialMultiples r := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h r j m
    obtain ⟨k₀, hk₀⟩ := h m r j
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨y, hy⟩ := hk₀ k hk
    exact ⟨y, hy.symm⟩
  · intro h m r j
    obtain ⟨k₀, hk₀⟩ := h r j m
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨y, hy⟩ := hk₀ k hk
    exact ⟨y, hy.symm⟩

/-- Paper: GB Remark 6.1.5, p. 31. The module of sections on the affine
open, with scalars identified with the quotient ring of the chart. -/
@[expose] def Chart.sections (c : Chart H) (M : H.X.Modules) : ModuleCat.{u} c.base.R :=
  M.val.obj (op c.U.1)

/-- Paper: GB Proposition 6.1.6, p. 32. A relative connection on a
quasi-coherent module, described on the affine basis. On a refinement the
map on one-forms sends m ⊗ db to the restrictions of m and db. -/
structure ZariskiConnection.Data (M : H.X.Modules) where
  nabla (c : Chart H) : TauCeti.ModuleConnection (KaehlerDifferential.D c.A c.base.R) (c.sections M)

/-- Paper: GB Proposition 6.1.6, p. 32. The affine connections agree under open restriction. -/
structure ZariskiConnection.Laws (M : H.X.Modules) (data : ZariskiConnection.Data M) : Prop where
  restrict {a b : Chart H} (h : a.U.1 ≤ b.U.1) (hv : a.V.1 ≤ b.V.1) :
    ∃ e : b.sections M ⊗[b.base.R] KaehlerDifferential b.A b.base.R →+
          a.sections M ⊗[a.base.R] KaehlerDifferential a.A a.base.R,
      (∀ m t, e (m ⊗ₜ[b.base.R] KaehlerDifferential.D b.A b.base.R t) =
        (show a.sections M from M.val.map (homOfLE h).op m) ⊗ₜ[a.base.R]
          KaehlerDifferential.D a.A a.base.R (H.X.presheaf.map (homOfLE h).op t)) ∧
      ∀ m, e (data.nabla b m) = data.nabla a (M.val.map (homOfLE h).op m)

/-- Paper: GB Proposition 6.1.6, p. 32. A relative connection whose local maps agree on chart restrictions. -/
structure ZariskiConnection (M : H.X.Modules) extends ZariskiConnection.Data M where
  laws : ZariskiConnection.Laws M toData

/-- Paper: GB Remark 6.1.5, p. 31. The coordinate operators are the coefficients
of the connection in the basis of differentials of the étale coordinates. -/
@[expose] def InCoordinates {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H)
    {d : ℕ} (t : Fin d → c.base.R) (θ : Fin d → (c.sections M →+ c.sections M)) : Prop :=
  ∀ m, conn.nabla c m = ∑ j, θ j m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j)

/-- Paper: GB Remark 6.1.5, p. 31. On each étale frame every coordinate
operator applied sufficiently often to a section takes values in n! M. -/
@[expose] def QuasiNilpotent (M : H.X.Modules) (conn : ZariskiConnection M) : Prop :=
  ∀ (c : Chart H) (d : ℕ) (t : Fin d → c.base.R),
    letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R →
    ∃ θ, InCoordinates conn c t θ ∧ ∀ (n : ℕ+) j m, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ y : c.sections M, ((θ j)^[k]) m = (n : ℕ).factorial • y

/-- Paper: GB Proposition 6.1.6, p. 32. Vanishing curvature on smooth X
means commutation of the operators in every étale coordinate frame. -/
@[expose] def Integrable {M : H.X.Modules} (conn : ZariskiConnection M) : Prop :=
  ∀ (c : Chart H) (d : ℕ) (t : Fin d → c.base.R),
    letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R →
    ∃ θ, InCoordinates conn c t θ ∧ ∀ i j m, θ i (θ j m) = θ j (θ i m)

/-- Paper: GB Corollary 6.2.4, p. 32. Sections of the relative forms with
coefficients on an affine chart are the tensor with the exterior power of
the module of Kähler differentials. -/
@[expose] def Chart.forms (c : Chart H) (M : H.X.Modules) (k : ℕ) : ModuleCat.{u} c.base.R :=
  ModuleCat.of c.base.R (c.sections M ⊗[c.base.R] (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R)))

/-- Paper: GB Corollary 6.2.4, p. 32. A coefficient times a wedge of exact
one-forms. These monomials span the chart module additively. -/
@[expose] def Chart.monomial (c : Chart H) (M : H.X.Modules) {k : ℕ}
    (m : c.sections M) (t : Fin k → c.base.R) : c.forms M k :=
  m ⊗ₜ[c.base.R] exteriorPower.ιMulti c.base.R k (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i))

/-- Paper: GB Corollary 6.2.4, p. 32. The ordinary coefficient de Rham
complex on X. The chart identifications specify every restriction and every
differential on generators by d(m ⊗ dt) = ∇m ∧ dt. -/
structure TwistedDeRham.Data (M : H.X.Modules) where
  complex : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ
  sections (c : Chart H) (k : ℕ) : (complex.X k).obj.obj (op c.U.1) ≃+ c.forms M k

/-- Paper: GB Corollary 6.2.4, p. 32. Restrictions and the differential have the prescribed values on exact exterior monomials. -/
structure TwistedDeRham.Laws {M : H.X.Modules} (conn : ZariskiConnection M) (data : TwistedDeRham.Data M) : Prop where
  restrict {a b : Chart H} (h : a.U.1 ≤ b.U.1) (hv : a.V.1 ≤ b.V.1)
      (k : ℕ) (m : b.sections M) (t : Fin k → b.base.R) :
    data.sections a k ((data.complex.X k).obj.map (homOfLE h).op ((data.sections b k).symm (b.monomial M m t))) =
      a.monomial M (M.val.map (homOfLE h).op m) (fun i ↦ H.X.presheaf.map (homOfLE h).op (t i))
  differential (c : Chart H) (k : ℕ) (t : Fin k → c.base.R) :
    ∃ w : c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R →+ c.forms M (k+1),
      (∀ m b, w (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R b) =
        c.monomial M m (Fin.cons b t)) ∧ ∀ m,
        data.sections c (k+1) ((data.complex.d k (k+1)).hom.app (op c.U.1)
          ((data.sections c k).symm (c.monomial M m t))) = w (conn.nabla c m)

/-- Paper: GB Corollary 6.2.4, p. 32. A complex realizing the ordinary de Rham differential of the given connection on every chart. -/
structure TwistedDeRham {M : H.X.Modules} (conn : ZariskiConnection M) extends TwistedDeRham.Data M where
  laws : TwistedDeRham.Laws conn toData

section CommonHelpers

private def kaehlerSemilinearMap {A A' R R' : Type*} [CommRing A] [CommRing A']
    [CommRing R] [CommRing R'] [Algebra A R] [Algebra A' R']
    (fA : A →+* A') (fR : R →+* R')
    (hcomm : fR.comp (algebraMap A R) = (algebraMap A' R').comp fA) :
    KaehlerDifferential A R →ₛₗ[fR] KaehlerDifferential A' R' :=
  letI : Module R (KaehlerDifferential A' R') := Module.compHom _ fR
  letI : Module A (KaehlerDifferential A' R') := Module.compHom _ (fR.comp (algebraMap A R))
  haveI : IsScalarTower A R (KaehlerDifferential A' R') :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let d : Derivation A R (KaehlerDifferential A' R') :=
    { toFun := fun r ↦ KaehlerDifferential.D A' R' (fR r)
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun a x ↦ by
        have h1 : fR (a • x) = fA a • fR x := by
          rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, hcomm, RingHom.comp_apply,
            Algebra.smul_def]
        rw [h1, (KaehlerDifferential.D A' R').map_smul (fA a) (fR x), RingHom.id_apply,
          ← algebraMap_smul R' (fA a)]
        show ((algebraMap A' R').comp fA) a • KaehlerDifferential.D A' R' (fR x) =
          fR (algebraMap A R a) • KaehlerDifferential.D A' R' (fR x)
        rw [← hcomm, RingHom.comp_apply]
      map_one_eq_zero' := by
        show KaehlerDifferential.D A' R' (fR 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun x y ↦ by
        show KaehlerDifferential.D A' R' (fR (x * y)) =
          fR x • KaehlerDifferential.D A' R' (fR y) + fR y • KaehlerDifferential.D A' R' (fR x)
        rw [fR.map_mul, Derivation.leibniz] }
  let L := d.liftKaehlerDifferential
  { toFun := L
    map_add' := L.map_add
    map_smul' := L.map_smul }

private theorem kaehlerSemilinearMap_D {A A' R R' : Type*} [CommRing A] [CommRing A']
    [CommRing R] [CommRing R'] [Algebra A R] [Algebra A' R']
    (fA : A →+* A') (fR : R →+* R')
    (hcomm : fR.comp (algebraMap A R) = (algebraMap A' R').comp fA) (r : R) :
    kaehlerSemilinearMap fA fR hcomm (KaehlerDifferential.D A R r) =
      KaehlerDifferential.D A' R' (fR r) := by
  let : Module R (KaehlerDifferential A' R') := Module.compHom _ fR
  let : Module A (KaehlerDifferential A' R') := Module.compHom _ (fR.comp (algebraMap A R))
  have : IsScalarTower A R (KaehlerDifferential A' R') :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Derivation.liftKaehlerDifferential_comp_D _ r

private def tensorSemilinearAddHom {R R' M M' W W' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W']
    {f : R →+* R'} (g : M →ₛₗ[f] M') (k : W →ₛₗ[f] W') :
    M ⊗[R] W →+ M' ⊗[R'] W' :=
  letI : Module R (M' ⊗[R'] W') := Module.compHom _ f
  let bil : M →ₗ[R] W →ₗ[R] M' ⊗[R'] W' :=
    { toFun := fun m ↦
        { toFun := fun w ↦ g m ⊗ₜ[R'] k w
          map_add' := fun w₁ w₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r w ↦ by
            rw [map_smulₛₗ, TensorProduct.tmul_smul]; rfl }
      map_add' := fun m₁ m₂ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, TensorProduct.add_tmul,
          LinearMap.add_apply]
      map_smul' := fun r m ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smulₛₗ,
          LinearMap.smul_apply]; rfl }
  (TensorProduct.lift bil).toAddMonoidHom

private theorem tensorSemilinearAddHom_tmul {R R' M M' W W' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W']
    {f : R →+* R'} (g : M →ₛₗ[f] M') (k : W →ₛₗ[f] W') (m : M) (w : W) :
    tensorSemilinearAddHom g k (m ⊗ₜ[R] w) = g m ⊗ₜ[R'] k w := rfl

private def etaleKaehlerBasis {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    Module.Basis (Fin d) R (KaehlerDifferential A R) :=
  letI : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  haveI : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  ((KaehlerDifferential.mvPolynomialBasis A (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin d) A) R)

private theorem etaleKaehlerBasis_apply {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    etaleKaehlerBasis t ht j = KaehlerDifferential.D A R (t j) := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  dsimp only [etaleKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  show KaehlerDifferential.D A R (MvPolynomial.aeval (R := A) t (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X]

private def etaleCoordDeriv {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    Derivation A R R :=
  ((etaleKaehlerBasis t ht).coord j).compDer (KaehlerDifferential.D A R)

private theorem etaleCoordDeriv_apply_coord {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j i : Fin d) :
    etaleCoordDeriv t ht j (t i) = if j = i then 1 else 0 := by
  change (etaleKaehlerBasis t ht).coord j (KaehlerDifferential.D A R (t i)) = _
  rw [← etaleKaehlerBasis_apply t ht i, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem etaleKaehler_sum {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (x : R) :
    KaehlerDifferential.D A R x =
      ∑ j, etaleCoordDeriv t ht j x • KaehlerDifferential.D A R (t j) := by
  have h := ((etaleKaehlerBasis t ht).sum_repr (KaehlerDifferential.D A R x)).symm
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [etaleKaehlerBasis_apply t ht j]
  rfl

private theorem tensor_addHom_ext_of_span {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m w =>
    have hw : w ∈ Submodule.span B (Set.range e) := he.symm ▸ Submodule.mem_top
    revert m
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun m ↦ h m i
    | zero => intro m; simp only [TensorProduct.tmul_zero, map_zero]
    | add x y _ _ ihx ihy => intro m; simp only [TensorProduct.tmul_add, map_add, ihx m, ihy m]
    | smul r x _ ih => intro m; rw [← TensorProduct.smul_tmul, ih (r • m)]

private theorem span_range_pow_eq_top {R ι : Type*} [CommRing R] (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) (e : ι → ℕ) :
    Ideal.span (Set.range fun i ↦ f i ^ e i) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hsm : Set.range f ≤ (m : Set R) := by
    rintro _ ⟨i, rfl⟩
    exact hm.isPrime.mem_of_pow_mem (e i) (hle (Ideal.subset_span ⟨i, rfl⟩))
  exact hm.ne_top (top_unique (hf ▸ Ideal.span_le.mpr hsm))

private theorem eq_zero_of_smul_pow_eq_zero {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) {x : M}
    (hx : ∀ i, ∃ n : ℕ, f i ^ n • x = 0) : x = 0 := by
  choose e he using hx
  have htop := span_range_pow_eq_top f hf e
  have h1 : (1 : R) ∈ Submodule.span R (Set.range fun i ↦ f i ^ e i) := by
    change (1 : R) ∈ Ideal.span (Set.range fun i ↦ f i ^ e i)
    rw [htop]; exact Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
  obtain ⟨c, hc⟩ := h1
  calc x = (1 : R) • x := (one_smul R x).symm
    _ = (c.sum fun i r ↦ r • f i ^ e i) • x := by rw [← hc]
    _ = ∑ i ∈ c.support, (c i * f i ^ e i) • x := by
        rw [Finsupp.sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ i ∈ c.support, (0 : M) := Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_smul, he i, smul_zero]
    _ = 0 := Finset.sum_const_zero

private theorem isLocalizedModule_smul_cancel {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {S : Submonoid R} (f : M →ₗ[R] M') [IsLocalizedModule S f]
    (r : S) {a b : M'} (h : r.val • a = r.val • b) : a = b := by
  obtain ⟨u, hu⟩ := IsLocalizedModule.map_units f r
  have h' : (u : Module.End R M') a = (u : Module.End R M') b := by
    simpa [hu, Module.algebraMap_end_apply] using h
  have h'' := congrArg (fun x ↦ ((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') x) h'
  have hmul : (((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') * (u : Module.End R M')) = 1 :=
    Units.inv_mul u
  calc a = (1 : Module.End R M') a := rfl
    _ = (((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') * (u : Module.End R M')) a := by rw [hmul]
    _ = ((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') ((u : Module.End R M') a) := rfl
    _ = ((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') ((u : Module.End R M') b) := h''
    _ = (((u⁻¹ : (Module.End R M')ˣ) : Module.End R M') * (u : Module.End R M')) b := rfl
    _ = b := by rw [hmul]; rfl

private theorem glue_linearMap_of_isLocalized {R N P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {s : Set R} (hs : Ideal.span s = ⊤)
    (Pg : s → Type*) [∀ g, AddCommGroup (Pg g)] [∀ g, Module R (Pg g)]
    (lP : ∀ g, P →ₗ[R] Pg g) [∀ g, IsLocalizedModule.Away g.val (lP g)]
    (P2 : s → s → Type*) [∀ g h, AddCommGroup (P2 g h)] [∀ g h, Module R (P2 g h)]
    (lP2 : ∀ g h, P →ₗ[R] P2 g h) [∀ g h, IsLocalizedModule.Away (g.val * h.val) (lP2 g h)]
    (resL : ∀ g h, Pg g →ₗ[R] P2 g h) (resR : ∀ g h, Pg h →ₗ[R] P2 g h)
    (hresL : ∀ g h x, resL g h (lP g x) = lP2 g h x)
    (hresR : ∀ g h x, resR g h (lP h x) = lP2 g h x)
    (ψ : ∀ g, N →ₗ[R] Pg g)
    (hcompat : ∀ g h x, resL g h (ψ g x) = resR g h (ψ h x)) :
    ∃! Φ : N →ₗ[R] P, ∀ g x, lP g (Φ x) = ψ g x := by
  have hs_range : Ideal.span (Set.range (Subtype.val : s → R)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have huniq : ∀ y₁ y₂ : P, (∀ g, lP g y₁ = lP g y₂) → y₁ = y₂ := by
    intro y₁ y₂ h
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s → R) hs_range fun g ↦ ?_
    have hz : lP g (y₁ - y₂) = 0 := by rw [map_sub, h g, sub_self]
    obtain ⟨⟨r, n, hn⟩, hr⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val) (lP g)).mp hz
    dsimp only at hn
    have hr' : r • (y₁ - y₂) = 0 := hr
    exact ⟨n, by rwa [hn]⟩
  have hex : ∀ x : N, ∃ y : P, ∀ g, lP g y = ψ g x := by
    intro x
    have hsurj : ∀ g : s, ∃ (p : P) (k : ℕ), g.val ^ k • ψ g x = lP g p := by
      intro g
      obtain ⟨⟨p, ⟨r, k, hk⟩⟩, hp⟩ := IsLocalizedModule.surj (Submonoid.powers g.val) (lP g) (ψ g x)
      dsimp only at hk
      have hp' : r • ψ g x = lP g p := hp
      exact ⟨p, k, by rwa [hk]⟩
    choose p k hpk using hsurj
    have hpair : ∀ g h : s, ∃ m : ℕ,
        (g.val * h.val) ^ m • (h.val ^ k h • p g) = (g.val * h.val) ^ m • (g.val ^ k g • p h) := by
      intro g h
      have heq : lP2 g h (h.val ^ k h • p g - g.val ^ k g • p h) = 0 := by
        rw [map_sub, map_smul, map_smul, ← hresL, ← hresR, ← hpk g, ← hpk h,
          map_smul, map_smul, hcompat g h x, smul_comm, sub_self]
      obtain ⟨⟨r, m, hm⟩, hr⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g.val * h.val)) (lP2 g h)).mp heq
      dsimp only at hm
      have hr' : r • (h.val ^ k h • p g - g.val ^ k g • p h) = 0 := hr
      refine ⟨m, sub_eq_zero.mp ?_⟩
      rw [← smul_sub, hm]
      exact hr'
    choose m hm using hpair
    have h1' : (1 : R) ∈ Submodule.span R (Set.range (Subtype.val : s → R)) := by
      change (1 : R) ∈ Ideal.span (Set.range (Subtype.val : s → R))
      rw [hs_range]; exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1'
    obtain ⟨c0, hc0⟩ := h1'
    let S : Finset s := c0.support
    let M : ℕ := S.sup fun g ↦ S.sup fun h ↦ m g h
    have hS_top : Ideal.span (Set.range fun g : S ↦ g.val.val) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      change (1 : R) ∈ Submodule.span R (Set.range fun g : S ↦ g.val.val)
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨Finsupp.onFinset Finset.univ (fun g : S ↦ c0 g.val) (fun _ _ ↦ Finset.mem_univ _), ?_⟩
      have hsum1 := Finsupp.sum_fintype (Finsupp.onFinset Finset.univ (fun g : S ↦ c0 g.val)
        (fun _ _ ↦ Finset.mem_univ _)) (fun i a ↦ a • i.val.val) (fun _ ↦ zero_smul R _)
      rw [hsum1]
      have hsum : ∑ g : S, c0 g.val • g.val.val = ∑ g ∈ S, c0 g • g.val :=
        Finset.sum_coe_sort S (fun g ↦ c0 g • g.val)
      simpa only [Finsupp.onFinset_apply] using hsum.trans hc0
    have hS_pow := span_range_pow_eq_top (fun g : S ↦ g.val.val) hS_top (fun g : S ↦ k g.val + M)
    have h1M : (1 : R) ∈ Submodule.span R (Set.range fun g : S ↦ g.val.val ^ (k g.val + M)) := by
      change (1 : R) ∈ Ideal.span (Set.range fun g : S ↦ g.val.val ^ (k g.val + M))
      rw [hS_pow]; exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1M
    obtain ⟨d, hd⟩ := h1M
    have hd_sum : ∑ g : S, d g * g.val.val ^ (k g.val + M) = 1 := by
      have hsum2 := Finsupp.sum_fintype d (fun i a ↦ a • i.val.val ^ (k i.val + M))
        (fun _ ↦ zero_smul R _)
      rw [← hd, hsum2]; rfl
    let y : P := ∑ g : S, d g • (g.val.val ^ M • p g.val)
    have hy_in : ∀ h : S, lP h.val y = ψ h.val x := by
      intro h
      have hmul : h.val.val ^ (k h.val + M) • y = h.val.val ^ M • p h.val := by
        calc h.val.val ^ (k h.val + M) • y
            = ∑ g : S, d g • (h.val.val ^ (k h.val + M) • (g.val.val ^ M • p g.val)) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              rw [smul_comm]
          _ = ∑ g : S, d g • (g.val.val ^ (k g.val + M) • (h.val.val ^ M • p h.val)) := by
              refine Finset.sum_congr rfl fun g _ ↦ congrArg (d g • ·) ?_
              have hle : m g.val h.val ≤ M := le_trans (Finset.le_sup h.2)
                (Finset.le_sup (f := fun g ↦ S.sup fun h ↦ m g h) g.2)
              obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hle
              have hstep : (g.val.val * h.val.val) ^ M • (h.val.val ^ k h.val • p g.val) =
                  (g.val.val * h.val.val) ^ M • (g.val.val ^ k g.val • p h.val) := by
                rw [hδ, pow_add, mul_comm _ (_ ^ δ), mul_smul, mul_smul, hm g.val h.val]
              have hL : h.val.val ^ (k h.val + M) • (g.val.val ^ M • p g.val) =
                  (g.val.val * h.val.val) ^ M • (h.val.val ^ k h.val • p g.val) := by
                rw [mul_pow, ← mul_smul, ← mul_smul]; congr 1; ring
              have hR : g.val.val ^ (k g.val + M) • (h.val.val ^ M • p h.val) =
                  (g.val.val * h.val.val) ^ M • (g.val.val ^ k g.val • p h.val) := by
                rw [mul_pow, ← mul_smul, ← mul_smul]; congr 1; ring
              rw [hL, hR, hstep]
          _ = (∑ g : S, d g * g.val.val ^ (k g.val + M)) • (h.val.val ^ M • p h.val) := by
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun g _ ↦ (mul_smul _ _ _).symm
          _ = h.val.val ^ M • p h.val := by rw [hd_sum, one_smul]
      have hact : h.val.val ^ (k h.val + M) • lP h.val y =
          h.val.val ^ (k h.val + M) • ψ h.val x := by
        rw [← map_smul, hmul, map_smul, ← hpk h.val, ← mul_smul, ← pow_add, add_comm M]
      exact isLocalizedModule_smul_cancel (lP h.val)
        (⟨h.val.val ^ (k h.val + M), k h.val + M, rfl⟩ : Submonoid.powers h.val.val) hact
    refine ⟨y, fun h ↦ ?_⟩
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (fun g : S ↦ g.val.val) hS_top fun g ↦ ?_
    have h2 : resR g.val h (lP h y - ψ h x) = 0 := by
      rw [map_sub, hresR, ← hcompat g.val h x, ← hy_in g, hresL, sub_self]
    obtain ⟨⟨q, ⟨r, n, hn⟩⟩, hq⟩ :=
      IsLocalizedModule.surj (Submonoid.powers h.val) (lP h) (lP h y - ψ h x)
    dsimp only at hn
    have hq' : r • (lP h y - ψ h x) = lP h q := hq
    have hq2 : lP2 g.val h q = 0 := by
      rw [← hresR, ← hq', map_smul, h2, smul_zero]
    obtain ⟨⟨r', j, hj⟩, hr'⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g.val.val * h.val)) (lP2 g.val h)).mp hq2
    dsimp only at hj
    have hr'' : r' • q = 0 := hr'
    refine ⟨j, ?_⟩
    refine isLocalizedModule_smul_cancel (lP h)
      (⟨h.val ^ (j + n), j + n, rfl⟩ : Submonoid.powers h.val) ?_
    rw [smul_zero]
    calc h.val ^ (j + n) • (g.val.val ^ j • (lP h y - ψ h x))
        = (g.val.val * h.val) ^ j • (h.val ^ n • (lP h y - ψ h x)) := by
          rw [mul_pow, ← mul_smul, ← mul_smul]; congr 1; ring
      _ = r' • lP h q := by rw [hj, hn, hq']
      _ = lP h (r' • q) := (map_smul _ _ _).symm
      _ = 0 := by rw [hr'', map_zero]
  choose Φ hΦ using hex
  refine ⟨{ toFun := Φ
            map_add' := fun x₁ x₂ ↦ huniq _ _ fun g ↦ by rw [hΦ, map_add, map_add, hΦ, hΦ]
            map_smul' := fun r x ↦ huniq _ _ fun g ↦ by
              rw [RingHom.id_apply, hΦ, map_smul, map_smul, hΦ] }, fun g x ↦ hΦ x g, ?_⟩
  intro Φ' hΦ'
  ext x
  exact huniq _ _ fun g ↦ (hΦ' g x).trans (hΦ x g).symm

private theorem isBaseChange_of_isIso_extendRestrict {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N)
    (h : IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M N).symm f)) :
    letI := φ.toAlgebra
    letI : Module R N := Module.compHom N φ
    letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange S (show M →ₗ[R] N from f.hom) := by
  let : Algebra R S := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  let : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv M N
  let g := adj.symm f
  have : IsIso g := h
  let e : S ⊗[R] M ≃ₗ[S] N := (asIso g).toLinearEquiv
  refine IsBaseChange.of_equiv e fun m ↦ ?_
  exact congrArg (fun k : M ⟶ (ModuleCat.restrictScalars φ).obj N ↦ k m) (adj.apply_symm_apply f)

private theorem isBaseChange_tensor_of_isBaseChange {R S M M' W W' : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module S W'] [IsScalarTower R S W']
    (lM : M →ₗ[R] M') (hM : IsBaseChange S lM)
    (lW : W →ₗ[R] W') (hW : IsBaseChange S lW) :
    let f : M ⊗[R] W →ₗ[R] M' ⊗[S] W' :=
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun w ↦ lM m ⊗ₜ[S] lW w
              map_add' := fun w₁ w₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r w ↦ by
                rw [map_smul, RingHom.id_apply, ← algebraMap_smul S r (lW w), TensorProduct.tmul_smul,
                  algebraMap_smul S r, TensorProduct.smul_tmul'] }
          map_add' := fun m₁ m₂ ↦ by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
            map_add, TensorProduct.add_tmul, LinearMap.add_apply]
          map_smul' := fun r m ↦ by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
            map_smul, RingHom.id_apply, LinearMap.smul_apply, TensorProduct.smul_tmul'] }
    IsBaseChange S f := by
  intro f
  let fwd : S ⊗[R] (M ⊗[R] W) →ₗ[S] M' ⊗[S] W' := f.liftBaseChange S
  let mkSW (s₁ : S) (m : M) : S ⊗[R] W →ₗ[S] S ⊗[R] (M ⊗[R] W) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s₂ ↦
          { toFun := fun w ↦ (s₁ * s₂) ⊗ₜ[R] (m ⊗ₜ[R] w)
            map_add' := fun w₁ w₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
            map_smul' := fun r w ↦ by
              rw [RingHom.id_apply, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul,
                ← algebraMap_smul S r, ← algebraMap_smul S r, TensorProduct.smul_tmul'] }
        map_add' := fun s₂ s₂' ↦ by
          ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            mul_add, TensorProduct.add_tmul]
        map_smul' := fun s s₂ ↦ by
          ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply, smul_eq_mul, TensorProduct.smul_tmul']
          exact congrArg (· ⊗ₜ[R] (m ⊗ₜ[R] w)) (by ring) }
  have hmkSW : ∀ s₁ m s₂ w, mkSW s₁ m (s₂ ⊗ₜ[R] w) = (s₁ * s₂) ⊗ₜ[R] (m ⊗ₜ[R] w) :=
    fun _ _ _ _ ↦ rfl
  let pairMap : (S ⊗[R] M) →ₗ[S] (S ⊗[R] W) →ₗ[S] S ⊗[R] (M ⊗[R] W) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s₁ ↦
          { toFun := fun m ↦ mkSW s₁ m
            map_add' := fun m₁ m₂ ↦ by
              apply TensorProduct.AlgebraTensorModule.ext; intro s₂ w
              rw [LinearMap.add_apply, hmkSW, hmkSW, hmkSW, TensorProduct.add_tmul,
                TensorProduct.tmul_add]
            map_smul' := fun r m ↦ by
              apply TensorProduct.AlgebraTensorModule.ext; intro s₂ w
              rw [LinearMap.smul_apply, RingHom.id_apply, hmkSW, hmkSW,
                ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
        map_add' := fun s₁ s₁' ↦ by
          apply LinearMap.ext; intro m
          apply TensorProduct.AlgebraTensorModule.ext; intro s₂ w
          rw [LinearMap.add_apply, LinearMap.add_apply]
          show mkSW (s₁ + s₁') m (s₂ ⊗ₜ[R] w) = mkSW s₁ m (s₂ ⊗ₜ[R] w) + mkSW s₁' m (s₂ ⊗ₜ[R] w)
          rw [hmkSW, hmkSW, hmkSW, add_mul, TensorProduct.add_tmul]
        map_smul' := fun s s₁ ↦ by
          apply LinearMap.ext; intro m
          apply TensorProduct.AlgebraTensorModule.ext; intro s₂ w
          rw [LinearMap.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
          show mkSW (s * s₁) m (s₂ ⊗ₜ[R] w) = s • mkSW s₁ m (s₂ ⊗ₜ[R] w)
          rw [hmkSW, hmkSW, TensorProduct.smul_tmul', smul_eq_mul, mul_assoc] }
  let bwd : M' ⊗[S] W' →ₗ[S] S ⊗[R] (M ⊗[R] W) :=
    TensorProduct.lift
      { toFun := fun m' ↦ (pairMap (hM.equiv.symm m')).comp hW.equiv.symm.toLinearMap
        map_add' := fun m₁' m₂' ↦ by ext w'; simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
        map_smul' := fun s m' ↦ by
          ext w'; simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, LinearMap.comp_apply] }
  have hpair : ∀ s₁ m s₂ w, pairMap (s₁ ⊗ₜ[R] m) (s₂ ⊗ₜ[R] w) = (s₁ * s₂) ⊗ₜ[R] (m ⊗ₜ[R] w) :=
    fun _ _ _ _ ↦ rfl
  have hbwd_tmul : ∀ m w, bwd (lM m ⊗ₜ[S] lW w) = (1 : S) ⊗ₜ[R] (m ⊗ₜ[R] w) := by
    intro m w
    show pairMap (hM.equiv.symm (lM m)) (hW.equiv.symm (lW w)) = _
    have hm : hM.equiv.symm (lM m) = (1 : S) ⊗ₜ[R] m :=
      hM.equiv.injective (by rw [LinearEquiv.apply_symm_apply, hM.equiv_tmul, one_smul])
    have hw : hW.equiv.symm (lW w) = (1 : S) ⊗ₜ[R] w :=
      hW.equiv.injective (by rw [LinearEquiv.apply_symm_apply, hW.equiv_tmul, one_smul])
    rw [hm, hw, hpair, mul_one]
  have hleft : ∀ z, bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s u =>
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | tmul m w =>
        have hfwd : fwd (s ⊗ₜ[R] (m ⊗ₜ[R] w)) = s • (lM m ⊗ₜ[S] lW w) := by
          simp only [fwd, LinearMap.liftBaseChange_tmul]; rfl
        rw [hfwd, map_smul, hbwd_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hright : ∀ z, fwd (bwd z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul m' w' =>
      obtain ⟨u, rfl⟩ := hM.equiv.surjective m'
      obtain ⟨v, rfl⟩ := hW.equiv.surjective w'
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hx, hy]
      | tmul s₁ m =>
        induction v using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]
        | tmul s₂ w =>
          have hb : bwd (hM.equiv (s₁ ⊗ₜ[R] m) ⊗ₜ[S] hW.equiv (s₂ ⊗ₜ[R] w)) =
              (s₁ * s₂) ⊗ₜ[R] (m ⊗ₜ[R] w) := by
            show pairMap (hM.equiv.symm (hM.equiv (s₁ ⊗ₜ[R] m))) (hW.equiv.symm (hW.equiv (s₂ ⊗ₜ[R] w))) = _
            rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hpair]
          rw [hb]
          have hfwd : fwd ((s₁ * s₂) ⊗ₜ[R] (m ⊗ₜ[R] w)) = (s₁ * s₂) • (lM m ⊗ₜ[S] lW w) := by
            simp only [fwd, LinearMap.liftBaseChange_tmul]; rfl
          rw [hfwd, hM.equiv_tmul, hW.equiv_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', smul_smul, mul_comm]
  refine IsBaseChange.of_equiv (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)) fun z ↦ ?_
  show fwd ((1 : S) ⊗ₜ[R] z) = f z
  simp only [fwd, LinearMap.liftBaseChange_tmul, one_smul]

private theorem smooth_exists_etale_basicOpen_cover [Smooth H.f] (c : Chart H) :
    ∃ s : Set c.base.R, Ideal.span s = ⊤ ∧ ∀ g ∈ s,
      ∃ (d : ℕ) (t : Fin d → Γ(H.X, H.X.basicOpen g)),
        letI : Algebra c.A Γ(H.X, H.X.basicOpen g) :=
          (H.f.appLE c.V.1 (H.X.basicOpen g) ((H.X.basicOpen_le g).trans c.over)).hom.toAlgebra
        letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
        Algebra.Etale (MvPolynomial (Fin d) c.A) Γ(H.X, H.X.basicOpen g) := by
  have hsm : (H.f.appLE c.V.1 c.U.1 c.over).hom.Smooth := H.f.smooth_appLE c.V.2 c.U.2 c.over
  have : Algebra.Smooth c.A c.base.R := hsm
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth c.A c.base.R
  refine ⟨s, hs, fun g hg ↦ ?_⟩
  have hstd_g : (algebraMap c.A (Localization.Away g)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr (hstd g hg)
  obtain ⟨d, φ, hφ_comp, hφ_et⟩ := hstd_g.exists_etale_mvPolynomial
  let : Algebra c.A Γ(H.X, H.X.basicOpen g) :=
    (H.f.appLE c.V.1 (H.X.basicOpen g) ((H.X.basicOpen_le g).trans c.over)).hom.toAlgebra
  let : Algebra c.base.R Γ(H.X, H.X.basicOpen g) :=
    (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g)).op).hom.toAlgebra
  have : IsScalarTower c.A c.base.R Γ(H.X, H.X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change (H.f.appLE c.V.1 (H.X.basicOpen g) _).hom a =
        (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g)).op).hom ((H.f.appLE c.V.1 c.U.1 c.over).hom a)
      exact (ConcreteCategory.congr_hom (H.f.appLE_map c.over (homOfLE (H.X.basicOpen_le g)).op) a).symm
  have hloc : IsLocalization.Away g Γ(H.X, H.X.basicOpen g) := c.U.2.isLocalization_basicOpen g
  let e : Localization.Away g ≃ₐ[c.base.R] Γ(H.X, H.X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  let t : Fin d → Γ(H.X, H.X.basicOpen g) := fun i ↦ e (φ (MvPolynomial.X i))
  refine ⟨d, t, ?_⟩
  let : Algebra (MvPolynomial (Fin d) c.A) (Localization.Away g) := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) c.A) (Localization.Away g) := hφ_et
  let : Algebra (MvPolynomial (Fin d) c.A) Γ(H.X, H.X.basicOpen g) :=
    (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
  have hcomm : e.toRingHom.comp φ = (MvPolynomial.aeval (R := c.A) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show e (φ (MvPolynomial.C a)) = MvPolynomial.aeval (R := c.A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
      have h1 : φ (MvPolynomial.C a) = algebraMap c.A (Localization.Away g) a :=
        RingHom.congr_fun hφ_comp a
      rw [h1, IsScalarTower.algebraMap_apply c.A c.base.R (Localization.Away g),
        e.commutes, ← IsScalarTower.algebraMap_apply c.A c.base.R Γ(H.X, H.X.basicOpen g)]
    · intro i
      show e (φ (MvPolynomial.X i)) = MvPolynomial.aeval (R := c.A) t (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]
  let e' : Localization.Away g ≃ₐ[MvPolynomial (Fin d) c.A] Γ(H.X, H.X.basicOpen g) :=
    AlgEquiv.ofCommutes e.toRingEquiv (fun p ↦ RingHom.congr_fun hcomm p)
  exact Algebra.Etale.of_equiv e'

private def globalCrystalVal (F : Crystal H) (T : Object H) : ModuleCat.{u} T.D.B :=
  ((coefficients H).obj F).obj (op T)

private def globalCrystalRes (F : Crystal H) {T₁ T₂ : Object H} (f : T₁ ⟶ T₂) :
    globalCrystalVal F T₂ →ₛₗ[f.ring] globalCrystalVal F T₁ where
  toFun m := ((coefficients H).obj F).map f.op m
  map_add' := map_add _
  map_smul' b m := ((coefficients H).obj F).map_smul f.op b m

private theorem globalOmegaMap {T₁ T₂ : Object H}
    [Algebra.FiniteType T₁.chart.A T₁.chart.base.R]
    [Algebra.FiniteType T₂.chart.A T₂.chart.base.R]
    (f : T₁ ⟶ T₂) :
    ∃ τ : T₂.D.Omega →ₛₗ[f.ring] T₁.D.Omega, ∀ b, τ (T₂.D.d b) = T₁.D.d (f.ring b) := by
  let : Algebra T₂.D.B T₁.D.B := f.ring.toAlgebra
  let : Module T₂.D.B T₁.D.Omega := Module.compHom T₁.D.Omega f.ring
  let : IsScalarTower T₂.D.B T₁.D.B T₁.D.Omega := IsScalarTower.of_compHom T₂.D.B T₁.D.B T₁.D.Omega
  let D : DividedPowerDerivation T₂.chart.A T₂.D.B (algebraMap T₂.chart.A T₂.D.B) T₁.D.Omega :=
    { toDerivation := T₁.D.d.toDerivation.compAlgebraMap T₂.D.B
      map_ringHom' := fun a ↦ (congrArg T₁.D.d (f.base_comm a)).trans (T₁.D.d.map_ringHom _)
      map_dpow' := fun n hn x hx ↦
        (congrArg T₁.D.d (f.pd.map_dpow hx)).trans
          ((T₁.D.d.map_dpow n hn (f.ring x) (f.pd.ideal_comp (Ideal.mem_map_of_mem f.ring hx))).trans
            (congrArg (· • T₁.D.d (f.ring x)) (f.pd.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := T₂.D.d_universal D
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem globalPrincipalMap {T₁ T₂ : Object H}
    [Algebra.FiniteType T₁.chart.A T₁.chart.base.R]
    [Algebra.FiniteType T₂.chart.A T₂.chart.base.R]
    (f : T₁ ⟶ T₂) (τ : T₂.D.Omega →ₛₗ[f.ring] T₁.D.Omega) :
    ∃ g : T₂.D.principalParts →+* T₁.D.principalParts,
      (∀ y, T₁.D.exists_principalParts_coordinates.choose (g y) =
        (f.ring (T₂.D.exists_principalParts_coordinates.choose y).1,
          τ (T₂.D.exists_principalParts_coordinates.choose y).2)) ∧
      T₂.D.principalParts.dividedPowers.IsDPMorphism T₁.D.principalParts.dividedPowers g := by
  let X := T₂.D
  let Y := T₁.D
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega := f.ring.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (f.ring (e y).1, τ (e y).2) :=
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
        exact Prod.ext (f.ring.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (f.ring (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact f.pd.ideal_comp (Ideal.mem_map_of_mem f.ring ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (f.ring (e y).1),
        Y.B.dividedPowers.dpow k (f.ring (e y).1) • τ (e y).2) := by
    have hmem : f.ring (e y).1 ∈ Y.B.ideal :=
      f.pd.ideal_comp (Ideal.mem_map_of_mem f.ring ((hideal y).mp hy))
    have h := Y.principalParts_dpow (f.ring (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (f.ring (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (f.pd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (f.pd.dpow_comp _ ((hideal y).mp hy)))

private theorem global_connection_natural (F : Crystal H) {T₁ T₂ : Object H}
    [Algebra.FiniteType T₁.chart.A T₁.chart.base.R]
    [Algebra.FiniteType T₂.chart.A T₂.chart.base.R]
    (f : T₁ ⟶ T₂)
    (τ : T₂.D.Omega →ₛₗ[f.ring] T₁.D.Omega) (hτ : ∀ b, τ (T₂.D.d b) = T₁.D.d (f.ring b))
    (m : (fixedCrystal F T₂.chart).value T₂.D) :
    tensorSemilinearAddHom (globalCrystalRes F f) τ
        ((fixedCrystal F T₂.chart).connection T₂.D m) =
      (fixedCrystal F T₁.chart).connection T₁.D
        (globalCrystalRes F f m) := by
  cases T₁ with
  | mk c₁ Y =>
  cases T₂ with
  | mk c₂ X =>
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.firstOrder.B := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨p', hp', hsec'⟩ := Y.firstOrder_sections
  obtain ⟨l', hl', _⟩ := hsec' .left
  obtain ⟨r', hr', _⟩ := hsec' .right
  obtain ⟨g₀, hg₀, hpd⟩ := globalPrincipalMap f τ
  have hg (y : X.firstOrder.B) : e' (g₀ y) = (f.ring (e y).1, τ (e y).2) := hg₀ y
  have hLeftCoord : ∀ {A' : DividedPowerRing.{u}} {S' : CrisBase A'} [Algebra.FiniteType A' S'.R]
      (Z : Cris S') (b : Z.B),
      Z.exists_principalParts_coordinates.choose
        (Ideal.Quotient.mk Z.dividedSquare (Z.inclusion .left b)) = (b, Z.d b) := by
    intro A' S' _ Z b
    let qZ : Z.bOne →+* Z.principalParts := Ideal.Quotient.mk Z.dividedSquare
    let eZ := Z.exists_principalParts_coordinates.choose
    obtain ⟨h, hd⟩ := Z.d_apply b
    let z : Z.iOne.carrier := ⟨_, h⟩
    have hz : (z : Z.bOne) + Z.inclusion .right b = Z.inclusion .left b := sub_add_cancel _ _
    have hq : eZ (qZ z) = (0, Z.d b) :=
      (Z.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
        (congrArg (fun w ↦ ((0 : Z.B), w)) hd.symm)
    have hr' : eZ (qZ (Z.inclusion .right b)) = (b, 0) :=
      Z.exists_principalParts_coordinates.choose_spec.2.1 b
    show eZ (qZ (Z.inclusion .left b)) = (b, Z.d b)
    rw [← hz, qZ.map_add, eZ.map_add, hq, hr']
    exact Prod.ext (zero_add _) (add_zero _)
  have hProjCoord : ∀ {A' : DividedPowerRing.{u}} {S' : CrisBase A'} [Algebra.FiniteType A' S'.R]
      (Z : Cris S') (pr : Z.firstOrder ⟶ Z)
      (_ : pr.hom.toRingHom.comp (Ideal.Quotient.mk Z.dividedSquare) = Z.multiplication.toRingHom)
      (y : Z.firstOrder.B),
      pr.hom y = (Z.exists_principalParts_coordinates.choose y).1 := by
    intro A' S' _ Z pr hpr y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (DFunLike.congr_fun hpr z).trans (Z.exists_principalParts_coordinates.choose_spec.1 z).symm
  have hL (b : X.B) : g₀ (l.hom b) = l'.hom (f.ring b) := e'.injective (by
    have h₁ : e (l.hom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (hLeftCoord X b)
    have h₂ : e' (l'.hom (f.ring b)) = (f.ring b, Y.d (f.ring b)) :=
      (congrArg e' (DFunLike.congr_fun hl' (f.ring b))).trans (hLeftCoord Y _)
    exact (hg (l.hom b)).trans ((by rw [h₁, h₂]; exact Prod.ext rfl (hτ b))))
  have hR (b : X.B) : g₀ (r.hom b) = r'.hom (f.ring b) := e'.injective (by
    have h₁ : e (r.hom b) = (b, 0) := (congrArg e (DFunLike.congr_fun hr b)).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)
    have h₂ : e' (r'.hom (f.ring b)) = (f.ring b, 0) :=
      (congrArg e' (DFunLike.congr_fun hr' (f.ring b))).trans
        (Y.exists_principalParts_coordinates.choose_spec.2.1 (f.ring b))
    exact (hg (r.hom b)).trans ((by rw [h₁, h₂]; exact Prod.ext rfl τ.map_zero)))
  have hP (y : X.firstOrder.B) : p'.hom (g₀ y) = f.ring (p.hom y) :=
    (hProjCoord Y p' hp' _).trans
      ((congrArg Prod.fst (hg y)).trans (congrArg f.ring (hProjCoord X p hp y).symm))
  let g : (⟨c₁, Y.firstOrder⟩ : Object H) ⟶ ⟨c₂, X.firstOrder⟩ :=
    { baseLE := f.baseLE
      openLE := f.openLE
      ring := g₀
      pd := hpd
      base_comm := fun a ↦
        (congrArg g₀ (r.hom.commutes a).symm).trans
          ((hR _).trans ((congrArg r'.hom (f.base_comm a)).trans (r'.hom.commutes _)))
      aug_comm := fun y ↦
        (DFunLike.congr_fun p'.over (g₀ y)).symm.trans
          ((congrArg Y.augmentation (hP y)).trans
            ((f.aug_comm (p.hom y)).trans (congrArg _ (DFunLike.congr_fun p.over y)))) }
  let fl : (⟨c₂, X.firstOrder⟩ : Object H) ⟶ ⟨c₂, X⟩ := c₂.fixed.map l.op
  let fr : (⟨c₂, X.firstOrder⟩ : Object H) ⟶ ⟨c₂, X⟩ := c₂.fixed.map r.op
  let fl' : (⟨c₁, Y.firstOrder⟩ : Object H) ⟶ ⟨c₁, Y⟩ := c₁.fixed.map l'.op
  let fr' : (⟨c₁, Y.firstOrder⟩ : Object H) ⟶ ⟨c₁, Y⟩ := c₁.fixed.map r'.op
  have hgl : g ≫ fl = fl' ≫ f := Masullo.GlobalCris.Hom.ext (RingHom.ext hL)
  have hgr : g ≫ fr = fr' ≫ f := Masullo.GlobalCris.Hom.ext (RingHom.ext hR)
  obtain ⟨ι, _, hι, hιc⟩ := ((fixedCrystal F c₂).existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨ι', hi', hι', hιc'⟩ := ((fixedCrystal F c₁).existsUnique_connection Y).exists.choose_spec l' r' hl' hr'
  have hres_comp : ∀ {A₁ A₂ A₃ : Object H} (u : A₁ ⟶ A₂) (v : A₂ ⟶ A₃) (x),
      globalCrystalRes F u (globalCrystalRes F v x) = globalCrystalRes F (u ≫ v) x := fun u v x ↦
    (((coefficients H).obj F).map_comp_apply v.op u.op x).symm
  have hmap (t : (fixedCrystal F c₂).value X ⊗[X.B] X.Omega) :
      globalCrystalRes F g (ι t) = ι' (tensorSemilinearAddHom (globalCrystalRes F f) τ t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu =>
      exact (congrArg (globalCrystalRes F g) (map_add ι t u)).trans
        ((map_add (globalCrystalRes F g) (ι t) (ι u)).trans
          ((congrArg₂ HAdd.hAdd ht hu).trans
            ((map_add ι' _ _).symm.trans (congrArg ι' (map_add _ t u).symm))))
    | tmul n w =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (τ (Submodule.Quotient.mk z))
      have hq : e (q z) = (0, Submodule.Quotient.mk z) :=
        X.exists_principalParts_coordinates.choose_spec.2.2.1 z
      have hq' : e' (q' z') = (0, Submodule.Quotient.mk z') :=
        Y.exists_principalParts_coordinates.choose_spec.2.2.1 z'
      have hgq : g.ring (q z) = q' z' := e'.injective (by
        exact (hg (q z)).trans (by rw [hq, hq']; exact Prod.ext f.ring.map_zero hz'.symm))
      have hι1 : ι (n ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) =
          q z • globalCrystalRes F fr n := hι n z
      have hι2 : ι' (globalCrystalRes F f n ⊗ₜ[Y.B] (Submodule.Quotient.mk z' : Y.Omega)) =
          q' z' • globalCrystalRes F fr' (globalCrystalRes F f n) := hι' _ z'
      show globalCrystalRes F g (ι (n ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega))) =
        ι' (globalCrystalRes F f n ⊗ₜ[Y.B] τ (Submodule.Quotient.mk z))
      have step1 := (congrArg (globalCrystalRes F g) hι1).trans
        ((globalCrystalRes F g).map_smulₛₗ (q z) (globalCrystalRes F fr n))
      have step2 : g.ring (q z) • globalCrystalRes F g (globalCrystalRes F fr n) =
          q' z' • globalCrystalRes F fr' (globalCrystalRes F f n) := by
        refine congrArg₂ HSMul.hSMul hgq ?_
        exact (hres_comp _ _ _).trans ((congrArg (fun u : _ ⟶ _ ↦ globalCrystalRes F u n) hgr).trans
          (hres_comp _ _ _).symm)
      exact step1.trans (step2.trans (hι2.symm.trans
        (congrArg (fun ω ↦ ι' (globalCrystalRes F f n ⊗ₜ[Y.B] ω)) hz')))
  have hc : ι ((fixedCrystal F c₂).connection X m) =
      globalCrystalRes F fl m - globalCrystalRes F fr m := hιc m
  have hc' : ι' ((fixedCrystal F c₁).connection Y (globalCrystalRes F f m)) =
      globalCrystalRes F fl' (globalCrystalRes F f m) -
        globalCrystalRes F fr' (globalCrystalRes F f m) := hιc' _
  apply hi'
  refine (hmap _).symm.trans ((congrArg (globalCrystalRes F g) hc).trans
    ((map_sub (globalCrystalRes F g) _ _).trans ?_))
  have h1 : globalCrystalRes F g (globalCrystalRes F fl m) =
      globalCrystalRes F fl' (globalCrystalRes F f m) :=
    (hres_comp _ _ _).trans ((congrArg (fun u : _ ⟶ _ ↦ globalCrystalRes F u m) hgl).trans
      (hres_comp _ _ _).symm)
  have h2 : globalCrystalRes F g (globalCrystalRes F fr m) =
      globalCrystalRes F fr' (globalCrystalRes F f m) :=
    (hres_comp _ _ _).trans ((congrArg (fun u : _ ⟶ _ ↦ globalCrystalRes F u m) hgr).trans
      (hres_comp _ _ _).symm)
  exact (congrArg₂ Sub.sub h1 h2).trans hc'.symm

private theorem inCoordinates_eq {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H)
    {d : ℕ} (t : Fin d → c.base.R)
    (ht : letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R)
    {θ : Fin d → (c.sections M →+ c.sections M)} (hθ : InCoordinates conn c t θ)
    (j : Fin d) (m : c.sections M) :
    θ j m = (TensorProduct.rid c.base.R (c.sections M))
      (((etaleKaehlerBasis t ht).coord j).lTensor (c.sections M) (conn.nabla c m)) := by
  rw [hθ m, map_sum, map_sum]
  calc θ j m
      = ∑ i : Fin d, if i = j then θ i m else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ j (fun i ↦ θ i m)]; simp only [Finset.mem_univ, ↓reduceIte]
    _ = ∑ i : Fin d, (TensorProduct.rid c.base.R (c.sections M))
          (((etaleKaehlerBasis t ht).coord j).lTensor (c.sections M)
            (θ i m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.lTensor_tmul, ← etaleKaehlerBasis_apply t ht i, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, TensorProduct.rid_tmul]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, one_smul]
        · simp only [h, ↓reduceIte, zero_smul]

private def exteriorPowerSemilinearMap {R S W W' : Type*}
    [CommRing R] [CommRing S] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module S W']
    {f : R →+* S} (k : ℕ) (l : W →ₛₗ[f] W') :
    (⋀[R]^k W) →ₛₗ[f] (⋀[S]^k W') :=
  letI : Module R (⋀[S]^k W') := Module.compHom _ f
  let alt : W [⋀^Fin k]→ₗ[R] (⋀[S]^k W') :=
    { toFun := fun v ↦ exteriorPower.ιMulti S k (fun i ↦ l (v i))
      map_update_add' := fun v i x y ↦ by
        have h : (fun j ↦ l (Function.update v i (x + y) j)) =
            Function.update (fun j ↦ l (v j)) i (l x + l y) := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Function.update_self, map_add]
          · simp only [Function.update_of_ne hj]
        have h1 : (fun j ↦ l (Function.update v i x j)) =
            Function.update (fun j ↦ l (v j)) i (l x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Function.update_self]
          · simp only [Function.update_of_ne hj]
        have h2 : (fun j ↦ l (Function.update v i y j)) =
            Function.update (fun j ↦ l (v j)) i (l y) := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Function.update_self]
          · simp only [Function.update_of_ne hj]
        rw [h, h1, h2, AlternatingMap.map_update_add]
      map_update_smul' := fun v i r x ↦ by
        have h : (fun j ↦ l (Function.update v i (r • x) j)) =
            Function.update (fun j ↦ l (v j)) i (f r • l x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Function.update_self, map_smulₛₗ]
          · simp only [Function.update_of_ne hj]
        have h1 : (fun j ↦ l (Function.update v i x j)) =
            Function.update (fun j ↦ l (v j)) i (l x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Function.update_self]
          · simp only [Function.update_of_ne hj]
        rw [h, h1, AlternatingMap.map_update_smul]
        rfl
      map_eq_zero_of_eq' := fun v i j hij hne ↦
        (exteriorPower.ιMulti S k).map_eq_zero_of_eq _ (congrArg l hij) hne }
  let L := exteriorPower.alternatingMapLinearEquiv alt
  { toFun := L
    map_add' := L.map_add
    map_smul' := L.map_smul }

private theorem exteriorPowerSemilinearMap_ιMulti {R S W W' : Type*}
    [CommRing R] [CommRing S] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module S W']
    {f : R →+* S} (k : ℕ) (l : W →ₛₗ[f] W') (v : Fin k → W) :
    exteriorPowerSemilinearMap k l (exteriorPower.ιMulti R k v) =
      exteriorPower.ιMulti S k (fun i ↦ l (v i)) := by
  let : Module R (⋀[S]^k W') := Module.compHom _ f
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

private theorem isBaseChange_exteriorPower {R S W W' : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] [Module S W'] [IsScalarTower R S W']
    (k : ℕ) (l : W →ₗ[R] W') (hl : IsBaseChange S l) :
    let lS : W →ₛₗ[algebraMap R S] W' :=
      { toFun := l, map_add' := l.map_add,
        map_smul' := fun r x ↦ by rw [l.map_smul, algebraMap_smul] }
    let l' : (⋀[R]^k W) →ₗ[R] (⋀[S]^k W') :=
      { toFun := exteriorPowerSemilinearMap k lS
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          rw [(exteriorPowerSemilinearMap k lS).map_smulₛₗ r x, algebraMap_smul]; rfl }
    IsBaseChange S l' := by
  intro lS l'
  let e1 : S ⊗[R] (⋀[R]^k W) ≃ₗ[S] ⋀[S]^k (S ⊗[R] W) := exteriorPower.baseChangeEquiv R W S k
  let e2 : ⋀[S]^k (S ⊗[R] W) ≃ₗ[S] ⋀[S]^k W' :=
    LinearEquiv.ofLinearMap
      (exteriorPower.map k hl.equiv.toLinearMap)
      (exteriorPower.map k hl.equiv.symm.toLinearMap)
      (by
        apply exteriorPower.linearMap_ext
        apply AlternatingMap.ext; intro v
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
          exteriorPower.map_apply_ιMulti]
        exact congrArg (exteriorPower.ιMulti S k) (funext fun i ↦ hl.equiv.apply_symm_apply (v i)))
      (by
        apply exteriorPower.linearMap_ext
        apply AlternatingMap.ext; intro v
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
          exteriorPower.map_apply_ιMulti]
        exact congrArg (exteriorPower.ιMulti S k) (funext fun i ↦ hl.equiv.symm_apply_apply (v i)))
  refine IsBaseChange.of_equiv (e1.trans e2) fun x ↦ ?_
  have hL : ((e1.trans e2).toLinearMap.restrictScalars R).comp
      (TensorProduct.mk R S (⋀[R]^k W) 1) = l' := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.mk_apply, e1, e2, exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]
    show exteriorPower.map k hl.equiv.toLinearMap
        (exteriorPower.ιMulti S k (fun j ↦ (1 : S) ⊗ₜ[R] v j)) =
      exteriorPowerSemilinearMap k lS (exteriorPower.ιMulti R k v)
    rw [exteriorPower.map_apply_ιMulti, exteriorPowerSemilinearMap_ιMulti]
    exact congrArg (exteriorPower.ιMulti S k) (funext fun i ↦ by
      simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, hl.equiv_tmul, one_smul]; rfl)
  exact LinearMap.congr_fun hL x

private theorem sum_pair_cancel {M : Type*} [AddCommGroup M] {d : ℕ}
    (a : Fin d → Fin d → M) (hdiag : ∀ i, a i i = 0) (hsym : ∀ i j, a i j + a j i = 0) :
    ∑ i : Fin d, ∑ j : Fin d, a i j = 0 := by
  induction d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hsplit : ∀ i : Fin n, ∑ j : Fin (n + 1), a i.succ j =
        a i.succ 0 + ∑ j : Fin n, a i.succ j.succ := fun i ↦ Fin.sum_univ_succ _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, hdiag 0, zero_add]
    have hrest : ∑ i : Fin n, ∑ j : Fin n, a i.succ j.succ = 0 :=
      ih (fun i j ↦ a i.succ j.succ) (fun i ↦ hdiag i.succ) (fun i j ↦ hsym i.succ j.succ)
    rw [hrest, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hsym 0 i.succ

end CommonHelpers

section TwistedDeRhamHelpers

private theorem genHyp_id (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    (Stacks.DeRham.DifferentialDescent.sourceDeRham A B).GenerationHypothesis
      (LinearMap.id : Ω[B⁄A] →ₗ[B] Ω[B⁄A]) := by
  unfold Stacks.DeRham.DifferentialDescent.SourceDeRham.GenerationHypothesis
  rw [LinearMap.ker_id]
  apply le_antisymm bot_le
  rw [Submodule.span_le]
  intro ω hω
  exact hω.1

private def chartRes {a b : Chart H} (hU : a.U.1 ≤ b.U.1) : b.base.R →+* a.base.R :=
  (H.X.presheaf.map (homOfLE hU).op).hom

private def chartSecRes (M : H.X.Modules) {a b : Chart H} (hU : a.U.1 ≤ b.U.1) :
    b.sections M →ₛₗ[chartRes hU] a.sections M where
  toFun m := M.presheaf.map (homOfLE hU).op m
  map_add' x y := map_add (M.presheaf.map (homOfLE hU).op).hom x y
  map_smul' r m := M.map_smul (homOfLE hU) r m

private def toChartForms (M : H.X.Modules) (c : Chart H) (k : ℕ) :
    (c.sections M ⊗[c.base.R] (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R))) ≃+
      c.forms M k :=
  AddEquiv.refl _

private theorem chart_derivation_vanishes_on_other_base (a : Chart H) (V : H.S.scheme.affineOpens)
    (hV : a.U.1 ≤ H.f ⁻¹ᵁ V.1) {N : Type*} [AddCommGroup N] [Module a.base.R N]
    [Module a.A N] [IsScalarTower a.A a.base.R N]
    (δ : Derivation a.A a.base.R N) (x : Γ(H.S.scheme, V.1)) :
    δ ((H.f.appLE V.1 a.U.1 hV).hom x) = 0 := by
  let fx : a.base.R := (H.f.appLE V.1 a.U.1 hV).hom x
  change δ fx = 0
  let T : Set Γ(H.S.scheme, a.V.1) := { s | H.S.scheme.basicOpen s ≤ V.1 }
  let u' : T → Γ(H.X, a.U.1) := fun s ↦ (H.f.appLE a.V.1 a.U.1 a.over).hom s.val
  let u : T → a.base.R := fun s ↦ u' s
  have hcov : a.U.1 ≤ ⨆ s : T, H.X.basicOpen (u' s) := by
    intro y hy
    have hfy_aV : H.f y ∈ a.V.1 := a.over hy
    have hfy_V : H.f y ∈ V.1 := hV hy
    obtain ⟨s, hsle, hys⟩ := a.V.2.exists_basicOpen_le (V := V.1) ⟨H.f y, hfy_V⟩ hfy_aV
    have hmem : y ∈ H.X.basicOpen (u' ⟨s, hsle⟩) := by
      have heq : H.X.basicOpen (u' ⟨s, hsle⟩) = a.U.1 ⊓ H.f ⁻¹ᵁ (H.S.scheme.basicOpen s) :=
        Scheme.basicOpen_appLE H.f a.U.1 a.V.1 a.over s
      rw [heq]
      exact ⟨hy, hys⟩
    exact le_iSup (fun s : T ↦ H.X.basicOpen (u' s)) ⟨s, hsle⟩ hmem
  have hspan : Ideal.span (Set.range u) = ⊤ := by
    have hle : a.U.1 ≤ ⨆ r : Set.range u', H.X.basicOpen r.val :=
      hcov.trans (iSup_le fun s ↦ le_iSup (fun r : Set.range u' ↦ H.X.basicOpen r.val) ⟨u' s, ⟨s, rfl⟩⟩)
    exact (a.U.2.self_le_iSup_basicOpen_iff).mp hle
  refine eq_zero_of_smul_pow_eq_zero u hspan fun s ↦ ?_
  have hsV : H.S.scheme.basicOpen s.val ≤ V.1 := s.2
  have hs_aV : H.S.scheme.basicOpen s.val ≤ a.V.1 := H.S.scheme.basicOpen_le s.val
  let : Algebra Γ(H.S.scheme, a.V.1) Γ(H.S.scheme, H.S.scheme.basicOpen s.val) :=
    (H.S.scheme.presheaf.map (homOfLE hs_aV).op).hom.toAlgebra
  have hlocS : IsLocalization.Away s.val Γ(H.S.scheme, H.S.scheme.basicOpen s.val) :=
    a.V.2.isLocalization_basicOpen s.val
  let xDs : Γ(H.S.scheme, H.S.scheme.basicOpen s.val) :=
    (H.S.scheme.presheaf.map (homOfLE hsV).op).hom x
  obtain ⟨⟨b, ⟨sm, m, hm⟩⟩, hbm⟩ := IsLocalization.surj (Submonoid.powers s.val) xDs
  dsimp only at hm hbm
  have hbm' : xDs * (H.S.scheme.presheaf.map (homOfLE hs_aV).op).hom (s.val ^ m) =
      (H.S.scheme.presheaf.map (homOfLE hs_aV).op).hom b := by
    rw [hm]; exact hbm
  have hu_over : H.X.basicOpen (u' s) ≤ H.f ⁻¹ᵁ (H.S.scheme.basicOpen s.val) := by
    rw [Scheme.basicOpen_appLE H.f a.U.1 a.V.1 a.over s.val]; exact inf_le_right
  have hu_le : H.X.basicOpen (u' s) ≤ a.U.1 := H.X.basicOpen_le (u' s)
  let resX : a.base.R →+* Γ(H.X, H.X.basicOpen (u' s)) :=
    (H.X.presheaf.map (homOfLE hu_le).op).hom
  let : Algebra a.base.R Γ(H.X, H.X.basicOpen (u' s)) := resX.toAlgebra
  have hlocX : IsLocalization.Away (u s) Γ(H.X, H.X.basicOpen (u' s)) :=
    a.U.2.isLocalization_basicOpen (u' s)
  let fb : a.base.R := (H.f.appLE a.V.1 a.U.1 a.over).hom b
  have hfx_eq : resX (fx * u s ^ m) = resX fb := by
    have hL1 : resX fx =
        (H.f.appLE (H.S.scheme.basicOpen s.val) (H.X.basicOpen (u' s)) hu_over).hom xDs := by
      have h1 := ConcreteCategory.congr_hom (H.f.appLE_map hV (homOfLE hu_le).op) x
      have h2 := ConcreteCategory.congr_hom (H.f.map_appLE hu_over (homOfLE hsV).op) x
      exact h1.trans h2.symm
    have hL2 : resX (u s ^ m) =
        (H.f.appLE (H.S.scheme.basicOpen s.val) (H.X.basicOpen (u' s)) hu_over).hom
          ((H.S.scheme.presheaf.map (homOfLE hs_aV).op).hom (s.val ^ m)) := by
      have hp : u s ^ m = (H.f.appLE a.V.1 a.U.1 a.over).hom (s.val ^ m) :=
        (map_pow (H.f.appLE a.V.1 a.U.1 a.over).hom s.val m).symm
      rw [hp]
      have h1 := ConcreteCategory.congr_hom (H.f.appLE_map a.over (homOfLE hu_le).op) (s.val ^ m)
      have h2 := ConcreteCategory.congr_hom (H.f.map_appLE hu_over (homOfLE hs_aV).op) (s.val ^ m)
      exact h1.trans h2.symm
    have hR : resX fb =
        (H.f.appLE (H.S.scheme.basicOpen s.val) (H.X.basicOpen (u' s)) hu_over).hom
          ((H.S.scheme.presheaf.map (homOfLE hs_aV).op).hom b) := by
      have h1 := ConcreteCategory.congr_hom (H.f.appLE_map a.over (homOfLE hu_le).op) b
      have h2 := ConcreteCategory.congr_hom (H.f.map_appLE hu_over (homOfLE hs_aV).op) b
      exact h1.trans h2.symm
    rw [resX.map_mul, hL1, hL2, ← map_mul, hbm', hR]
  obtain ⟨⟨c, k, hk⟩, hck⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (u s)) Γ(H.X, H.X.basicOpen (u' s))).mp hfx_eq
  dsimp only at hk hck
  rw [← hk] at hck
  refine ⟨k + m, ?_⟩
  let sA : a.A := s.val
  let bA : a.A := b
  have hmul : u s ^ (k + m) * fx = algebraMap a.A a.base.R (sA ^ k * bA) := by
    have hpow : u s ^ (k + m) * fx = u s ^ k * (fx * u s ^ m) := by ring
    rw [hpow, hck]
    show u s ^ k * algebraMap a.A a.base.R bA = algebraMap a.A a.base.R (sA ^ k * bA)
    rw [map_mul, map_pow]
    rfl
  have hd0 : δ (u s ^ (k + m) * fx) = 0 := by
    rw [hmul, Derivation.map_algebraMap]
  have hd_u : δ (u s ^ (k + m)) = 0 := by
    have hpow : u s ^ (k + m) = algebraMap a.A a.base.R (sA ^ (k + m)) :=
      (map_pow (algebraMap a.A a.base.R) sA (k + m)).symm
    rw [hpow, Derivation.map_algebraMap]
  rw [Derivation.leibniz, hd_u, smul_zero, add_zero] at hd0
  exact hd0

private def kaehlerChartMap {a b : Chart H} (hU : a.U.1 ≤ b.U.1) :
    KaehlerDifferential b.A b.base.R →ₛₗ[chartRes hU]
      KaehlerDifferential a.A a.base.R :=
  letI : Module b.base.R (KaehlerDifferential a.A a.base.R) := Module.compHom _ (chartRes hU)
  letI : Module b.A (KaehlerDifferential a.A a.base.R) :=
    Module.compHom _ ((chartRes hU).comp (algebraMap b.A b.base.R))
  haveI : IsScalarTower b.A b.base.R (KaehlerDifferential a.A a.base.R) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let d : Derivation b.A b.base.R (KaehlerDifferential a.A a.base.R) :=
    { toFun := fun r ↦ KaehlerDifferential.D a.A a.base.R (chartRes hU r)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun s x ↦ by
        let fs : a.base.R := (H.f.appLE b.V.1 a.U.1 (hU.trans b.over)).hom s
        have hs : chartRes hU (s • x) = fs * chartRes hU x := by
          rw [Algebra.smul_def, map_mul]
          exact congrArg (· * chartRes hU x) (ConcreteCategory.congr_hom
            (H.f.appLE_map b.over (homOfLE hU).op) s)
        have hvan : KaehlerDifferential.D a.A a.base.R fs = 0 :=
          chart_derivation_vanishes_on_other_base a b.V (hU.trans b.over)
            (KaehlerDifferential.D a.A a.base.R) s
        show KaehlerDifferential.D a.A a.base.R (chartRes hU (s • x)) =
          chartRes hU (algebraMap b.A b.base.R s) • KaehlerDifferential.D a.A a.base.R (chartRes hU x)
        rw [hs, Derivation.leibniz, hvan, smul_zero, add_zero]
        exact congrArg (· • _) (ConcreteCategory.congr_hom
          (H.f.appLE_map b.over (homOfLE hU).op) s).symm
      map_one_eq_zero' := by
        show KaehlerDifferential.D a.A a.base.R (chartRes hU 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun x y ↦ by
        show KaehlerDifferential.D a.A a.base.R (chartRes hU (x * y)) =
          chartRes hU x • KaehlerDifferential.D a.A a.base.R (chartRes hU y) +
          chartRes hU y • KaehlerDifferential.D a.A a.base.R (chartRes hU x)
        rw [(chartRes hU).map_mul, Derivation.leibniz] }
  let L := d.liftKaehlerDifferential
  { toFun := L
    map_add' := L.map_add
    map_smul' := L.map_smul }

private theorem kaehlerChartMap_D {a b : Chart H} (hU : a.U.1 ≤ b.U.1) (r : b.base.R) :
    kaehlerChartMap hU (KaehlerDifferential.D b.A b.base.R r) =
      KaehlerDifferential.D a.A a.base.R (chartRes hU r) := by
  let : Module b.base.R (KaehlerDifferential a.A a.base.R) := Module.compHom _ (chartRes hU)
  let : Module b.A (KaehlerDifferential a.A a.base.R) :=
    Module.compHom _ ((chartRes hU).comp (algebraMap b.A b.base.R))
  have : IsScalarTower b.A b.base.R (KaehlerDifferential a.A a.base.R) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Derivation.liftKaehlerDifferential_comp_D _ r

private theorem kaehlerChartMap_id (c : Chart H) (ω : KaehlerDifferential c.A c.base.R) :
    kaehlerChartMap (le_rfl : c.U.1 ≤ c.U.1) ω = ω := by
  have hmem : ω ∈ Submodule.span c.base.R (Set.range (KaehlerDifferential.D c.A c.base.R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun ω _ ↦ kaehlerChartMap (le_rfl : c.U.1 ≤ c.U.1) ω = ω)
    ?_ (map_zero _) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy]) (fun r x _ hx ↦ ?_) hmem
  · rintro _ ⟨t, rfl⟩
    rw [kaehlerChartMap_D]
    exact congrArg (KaehlerDifferential.D c.A c.base.R)
      (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) t)
  · rw [(kaehlerChartMap (le_rfl : c.U.1 ≤ c.U.1)).map_smulₛₗ, hx]
    exact congrArg (· • x) (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) r)

private theorem kaehlerChartMap_comp {a b c : Chart H} (h1 : a.U.1 ≤ b.U.1) (h2 : b.U.1 ≤ c.U.1)
    (ω : KaehlerDifferential c.A c.base.R) :
    kaehlerChartMap h1 (kaehlerChartMap h2 ω) = kaehlerChartMap (h1.trans h2) ω := by
  have hmem : ω ∈ Submodule.span c.base.R (Set.range (KaehlerDifferential.D c.A c.base.R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction
    (p := fun ω _ ↦ kaehlerChartMap h1 (kaehlerChartMap h2 ω) = kaehlerChartMap (h1.trans h2) ω)
    ?_ (by rw [map_zero, map_zero, map_zero])
    (fun x y _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]) (fun r x _ hx ↦ ?_) hmem
  · rintro _ ⟨t, rfl⟩
    rw [kaehlerChartMap_D, kaehlerChartMap_D, kaehlerChartMap_D]
    exact congrArg (KaehlerDifferential.D a.A a.base.R)
      (ConcreteCategory.congr_hom (H.X.presheaf.map_comp (homOfLE h2).op (homOfLE h1).op) t).symm
  · rw [(kaehlerChartMap h2).map_smulₛₗ, (kaehlerChartMap h1).map_smulₛₗ,
      (kaehlerChartMap (h1.trans h2)).map_smulₛₗ, hx]
    exact congrArg (· • _)
      (ConcreteCategory.congr_hom (H.X.presheaf.map_comp (homOfLE h2).op (homOfLE h1).op) r).symm

private def chartBasicChart (b : Chart H) (g : b.base.R) : Chart H where
  V := b.V
  U := ⟨H.X.basicOpen g, b.U.2.basicOpen g⟩
  over := (H.X.basicOpen_le g).trans b.over

private theorem isLocalizedModule_kaehlerChartMap (b : Chart H) (g : b.base.R) (a : Chart H)
    (hU : a.U.1 = H.X.basicOpen g) :
    let hle : a.U.1 ≤ b.U.1 := hU ▸ H.X.basicOpen_le g
    let : Algebra b.base.R a.base.R := (chartRes hle).toAlgebra
    let l : KaehlerDifferential b.A b.base.R →ₗ[b.base.R] KaehlerDifferential a.A a.base.R :=
      { toFun := kaehlerChartMap hle
        map_add' := map_add _
        map_smul' := fun r ω ↦ by
          rw [(kaehlerChartMap hle).map_smulₛₗ r ω]
          exact (algebraMap_smul a.base.R r (kaehlerChartMap hle ω)).symm }
    IsLocalizedModule.Away g l := by
  intro hle _ l
  let bg := chartBasicChart b g
  have hbg_le : bg.U.1 ≤ b.U.1 := H.X.basicOpen_le g
  let : Algebra b.base.R bg.base.R := (chartRes hbg_le).toAlgebra
  let : Algebra b.A bg.base.R := bg.base.alg
  have : IsScalarTower b.A b.base.R bg.base.R :=
    IsScalarTower.of_algebraMap_eq fun s ↦
      (ConcreteCategory.congr_hom (H.f.appLE_map b.over (homOfLE hbg_le).op) s).symm
  have hlocR : IsLocalization.Away g bg.base.R := b.U.2.isLocalization_basicOpen g
  have hlocBg : IsLocalizedModule.Away g (KaehlerDifferential.map b.A b.A b.base.R bg.base.R) :=
    KaehlerDifferential.isLocalizedModule_map b.A b.base.R bg.base.R (Submonoid.powers g)
  have habg : a.U.1 ≤ bg.U.1 := le_of_eq hU
  have hbga : bg.U.1 ≤ a.U.1 := le_of_eq hU.symm
  have hcomp_res : ∀ r : b.base.R, chartRes habg (chartRes hbg_le r) = chartRes hle r := fun r ↦
    (ConcreteCategory.congr_hom
      (H.X.presheaf.map_comp (homOfLE hbg_le).op (homOfLE habg).op) r).symm
  let eqBgA : KaehlerDifferential bg.A bg.base.R ≃ₗ[b.base.R] KaehlerDifferential a.A a.base.R :=
    { toFun := kaehlerChartMap habg
      invFun := kaehlerChartMap hbga
      map_add' := map_add _
      map_smul' := fun r ω ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul bg.base.R r ω,
          ← algebraMap_smul a.base.R r (kaehlerChartMap habg ω)]
        show kaehlerChartMap habg (chartRes hbg_le r • ω) =
          chartRes hle r • kaehlerChartMap habg ω
        rw [(kaehlerChartMap habg).map_smulₛₗ, hcomp_res r]
      left_inv := fun ω ↦ (kaehlerChartMap_comp hbga habg ω).trans (kaehlerChartMap_id bg ω)
      right_inv := fun ω ↦ (kaehlerChartMap_comp habg hbga ω).trans (kaehlerChartMap_id a ω) }
  have hl_eq : l = eqBgA.toLinearMap.comp (KaehlerDifferential.map b.A b.A b.base.R bg.base.R) := by
    apply LinearMap.ext
    intro ω
    have hmem : ω ∈ Submodule.span b.base.R (Set.range (KaehlerDifferential.D b.A b.base.R)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction
      (p := fun ω _ ↦ l ω = (eqBgA.toLinearMap.comp (KaehlerDifferential.map b.A b.A b.base.R bg.base.R)) ω)
      ?_ (by rw [map_zero, map_zero])
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, map_smul, hx]) hmem
    rintro _ ⟨t, rfl⟩
    have hmapD : KaehlerDifferential.map b.A b.A b.base.R bg.base.R
        (KaehlerDifferential.D b.A b.base.R t) =
        KaehlerDifferential.D bg.A bg.base.R (chartRes hbg_le t) :=
      KaehlerDifferential.map_D b.A b.A b.base.R bg.base.R t
    show kaehlerChartMap hle (KaehlerDifferential.D b.A b.base.R t) =
      kaehlerChartMap habg (KaehlerDifferential.map b.A b.A b.base.R bg.base.R
        (KaehlerDifferential.D b.A b.base.R t))
    rw [hmapD, kaehlerChartMap_D, kaehlerChartMap_D]
    exact congrArg (KaehlerDifferential.D a.A a.base.R) (hcomp_res t).symm
  rw [hl_eq]
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers g)
    (KaehlerDifferential.map b.A b.A b.base.R bg.base.R) eqBgA

private def formsChartMap (M : H.X.Modules) {a b : Chart H} (hU : a.U.1 ≤ b.U.1) (k : ℕ) :
    b.forms M k →+ a.forms M k :=
  (toChartForms M a k).toAddMonoidHom.comp
    ((tensorSemilinearAddHom (chartSecRes M hU)
      (exteriorPowerSemilinearMap k (kaehlerChartMap hU))).comp
        (toChartForms M b k).symm.toAddMonoidHom)

private theorem formsChartMap_monomial (M : H.X.Modules) {a b : Chart H} (hU : a.U.1 ≤ b.U.1)
    (k : ℕ) (m : b.sections M) (t : Fin k → b.base.R) :
    formsChartMap M hU k (b.monomial M m t) =
      a.monomial M (chartSecRes M hU m) (fun i ↦ chartRes hU (t i)) := by
  apply (toChartForms M a k).symm.injective
  show tensorSemilinearAddHom (chartSecRes M hU)
      (exteriorPowerSemilinearMap k (kaehlerChartMap hU))
      (m ⊗ₜ[b.base.R] exteriorPower.ιMulti b.base.R k
        (fun i ↦ KaehlerDifferential.D b.A b.base.R (t i))) =
    chartSecRes M hU m ⊗ₜ[a.base.R] exteriorPower.ιMulti a.base.R k
      (fun i ↦ KaehlerDifferential.D a.A a.base.R (chartRes hU (t i)))
  rw [tensorSemilinearAddHom_tmul, exteriorPowerSemilinearMap_ιMulti]
  exact congrArg (_ ⊗ₜ[a.base.R] ·)
    (congrArg (exteriorPower.ιMulti a.base.R k) (funext fun i ↦ kaehlerChartMap_D hU (t i)))

private theorem formsChartMap_smul (M : H.X.Modules) {a b : Chart H} (hU : a.U.1 ≤ b.U.1)
    (k : ℕ) (r : b.base.R) (x : b.forms M k) :
    formsChartMap M hU k (r • x) = chartRes hU r • formsChartMap M hU k x := by
  let x' := (toChartForms M b k).symm x
  change formsChartMap M hU k (toChartForms M b k (r • x')) =
    chartRes hU r • formsChartMap M hU k (toChartForms M b k x')
  induction x' using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hu, hv]
  | tmul m ω =>
    apply (toChartForms M a k).symm.injective
    rw [TensorProduct.smul_tmul']
    show tensorSemilinearAddHom (chartSecRes M hU)
        (exteriorPowerSemilinearMap k (kaehlerChartMap hU)) ((r • m) ⊗ₜ[b.base.R] ω) =
      chartRes hU r • tensorSemilinearAddHom (chartSecRes M hU)
        (exteriorPowerSemilinearMap k (kaehlerChartMap hU)) (m ⊗ₜ[b.base.R] ω)
    rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[a.base.R] _) ((chartSecRes M hU).map_smulₛₗ r m)

private theorem forms_addHom_ext {M : H.X.Modules} (c : Chart H) (k : ℕ)
    {N : Type*} [AddCommGroup N] {f g : c.forms M k →+ N}
    (h : ∀ (m : c.sections M) (t : Fin k → c.base.R),
      f (c.monomial M m t) = g (c.monomial M m t)) : f = g := by
  let ι : (Fin k → c.base.R) → (⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R)) :=
    fun t ↦ exteriorPower.ιMulti c.base.R k (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i))
  have hspan : Submodule.span c.base.R (Set.range ι) = ⊤ := by
    have hsp := exteriorPower.ιMulti_span_of_span c.base.R k (KaehlerDifferential c.A c.base.R)
      (KaehlerDifferential.span_range_derivation c.A c.base.R)
    have hset : exteriorPower.ιMulti c.base.R k ''
        {v | Set.range v ⊆ Set.range (KaehlerDifferential.D c.A c.base.R)} = Set.range ι := by
      ext ω
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hchoice : ∀ i : Fin k, ∃ r : c.base.R, KaehlerDifferential.D c.A c.base.R r = v i :=
          fun i ↦ hv ⟨i, rfl⟩
        choose t ht using hchoice
        exact ⟨t, congrArg (exteriorPower.ιMulti c.base.R k) (funext ht)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨fun i ↦ KaehlerDifferential.D c.A c.base.R (t i),
          by rintro _ ⟨i, rfl⟩; exact ⟨t i, rfl⟩, rfl⟩
    rwa [hset] at hsp
  exact tensor_addHom_ext_of_span ι hspan h

private theorem formsChartMap_id (M : H.X.Modules) (c : Chart H) (k : ℕ) (x : c.forms M k) :
    formsChartMap M (le_rfl : c.U.1 ≤ c.U.1) k x = x := by
  have heq : formsChartMap M (le_rfl : c.U.1 ≤ c.U.1) k = AddMonoidHom.id (c.forms M k) := by
    apply forms_addHom_ext
    intro m t
    rw [formsChartMap_monomial, AddMonoidHom.id_apply]
    refine congrArg₂ (c.monomial M) ?_ (funext fun i ↦ ?_)
    · exact ConcreteCategory.congr_hom (M.presheaf.map_id (op c.U.1)) m
    · exact ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) (t i)
  exact DFunLike.congr_fun heq x

private theorem formsChartMap_comp (M : H.X.Modules) {a b c : Chart H}
    (h1 : a.U.1 ≤ b.U.1) (h2 : b.U.1 ≤ c.U.1) (k : ℕ) (x : c.forms M k) :
    formsChartMap M h1 k (formsChartMap M h2 k x) = formsChartMap M (h1.trans h2) k x := by
  have heq : (formsChartMap M h1 k).comp (formsChartMap M h2 k) =
      formsChartMap M (h1.trans h2) k := by
    apply forms_addHom_ext
    intro m t
    dsimp only [AddMonoidHom.comp_apply]
    rw [formsChartMap_monomial, formsChartMap_monomial, formsChartMap_monomial]
    refine congrArg₂ (a.monomial M) ?_ (funext fun i ↦ ?_)
    · exact (ConcreteCategory.congr_hom
        (M.presheaf.map_comp (homOfLE h2).op (homOfLE h1).op) m).symm
    · exact (ConcreteCategory.congr_hom
        (H.X.presheaf.map_comp (homOfLE h2).op (homOfLE h1).op) (t i)).symm
  exact DFunLike.congr_fun heq x

private def formsChartLinearMap (M : H.X.Modules) {a b : Chart H} (hU : a.U.1 ≤ b.U.1) (k : ℕ) :
    letI : Module b.base.R (a.forms M k) := Module.compHom _ (chartRes hU)
    b.forms M k →ₗ[b.base.R] a.forms M k :=
  letI : Module b.base.R (a.forms M k) := Module.compHom _ (chartRes hU)
  { toFun := formsChartMap M hU k
    map_add' := map_add _
    map_smul' := fun r x ↦ formsChartMap_smul M hU k r x }

private theorem isLocalizedModule_formsChartMap (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (b : Chart H) (g : b.base.R) (a : Chart H) (hU : a.U.1 = H.X.basicOpen g) (k : ℕ) :
    let hle : a.U.1 ≤ b.U.1 := hU ▸ H.X.basicOpen_le g
    let : Module b.base.R (a.forms M k) := Module.compHom _ (chartRes hle)
    IsLocalizedModule.Away g (formsChartLinearMap M hle k) := by
  intro hle _
  have : M.IsQuasicoherent := hM
  let : Algebra b.base.R a.base.R := (chartRes hle).toAlgebra
  have hlocR : IsLocalization.Away g a.base.R :=
    b.U.2.isLocalization_of_eq_basicOpen g (homOfLE hle) hU
  have : IsScalarTower b.base.R a.base.R (a.forms M k) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Module b.base.R (a.sections M) :=
    Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M hle
  have : IsScalarTower b.base.R a.base.R (a.sections M) :=
    Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isScalarTowerOfLE M hle
  let lM : b.sections M →ₗ[b.base.R] a.sections M :=
    Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M hle
  have hlocM : IsLocalizedModule.Away g lM :=
    Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M b.U.2 g hU hle
  have hbcM : IsBaseChange a.base.R lM :=
    IsLocalizedModule.isBaseChange (Submonoid.powers g) a.base.R lM
  let lΩ : KaehlerDifferential b.A b.base.R →ₗ[b.base.R] KaehlerDifferential a.A a.base.R :=
    { toFun := kaehlerChartMap hle
      map_add' := map_add _
      map_smul' := fun r ω ↦ by
        rw [(kaehlerChartMap hle).map_smulₛₗ r ω]
        exact (algebraMap_smul a.base.R r (kaehlerChartMap hle ω)).symm }
  have hlocΩ : IsLocalizedModule.Away g lΩ := isLocalizedModule_kaehlerChartMap b g a hU
  have hbcΩ : IsBaseChange a.base.R lΩ :=
    IsLocalizedModule.isBaseChange (Submonoid.powers g) a.base.R lΩ
  have hbcExt := isBaseChange_exteriorPower k lΩ hbcΩ
  have hbcT := isBaseChange_tensor_of_isBaseChange lM hbcM _ hbcExt
  change IsLocalizedModule (Submonoid.powers g) (formsChartLinearMap M hle k)
  rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers g) a.base.R]
  let toChartFormsLin (c : Chart H) :
      c.sections M ⊗[c.base.R] ⋀[c.base.R]^k Ω[c.base.R⁄c.A] ≃ₗ[c.base.R] c.forms M k :=
    LinearEquiv.refl _ _
  let eL : a.base.R ⊗[b.base.R] b.forms M k ≃ₗ[a.base.R]
      a.base.R ⊗[b.base.R] (b.sections M ⊗[b.base.R] ⋀[b.base.R]^k Ω[b.base.R⁄b.A]) :=
    LinearEquiv.refl _ _
  refine IsBaseChange.of_equiv ((eL.trans hbcT.equiv).trans (toChartFormsLin a)) fun x ↦ ?_
  let x' := (toChartForms M b k).symm x
  change toChartFormsLin a (hbcT.equiv (1 ⊗ₜ[b.base.R] x')) =
    formsChartLinearMap M hle k (toChartForms M b k x')
  induction x' using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
  | tmul m ω =>
    rw [hbcT.equiv_tmul, one_smul]
    rfl

private def chartConn {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H) :
    Crystalline.Connection c.A c.base.R
      (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A]) (c.sections M) where
  toAddMonoidHom := (conn.nabla c).toAddMonoidHom
  leibniz' b m := (conn.nabla c).leibniz b m

private def chartExtConn {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H) :=
  Crystalline.extendedConnection
    (Stacks.DeRham.DifferentialDescent.sourceDeRham c.A c.base.R)
    (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A])
    Function.surjective_id
    (genHyp_id c.A c.base.R)
    (chartConn conn c)

private def chartDiff {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H) (k : ℕ) :
    c.forms M k →+ c.forms M (k + 1) :=
  let e1 := RestrictScalars.addEquiv c.A c.base.R (c.forms M k)
  let e2 := RestrictScalars.addEquiv c.A c.base.R (c.forms M (k + 1))
  e2.toAddMonoidHom.comp (((chartExtConn conn c).toLinearMap k).toAddMonoidHom.comp e1.symm.toAddMonoidHom)

private theorem chartDiff_monomial {M : H.X.Modules} (conn : ZariskiConnection M) (c : Chart H)
    (k : ℕ) (m : c.sections M) (t : Fin k → c.base.R) :
    chartDiff conn c k (c.monomial M m t) =
      TensorProduct.map LinearMap.id
        ((Crystalline.leftWedge k).flip
          (exteriorPower.ιMulti c.base.R k (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i))))
        (conn.nabla c m) := by
  let E := chartExtConn conn c
  let w : ⋀[c.base.R]^k Ω[c.base.R⁄c.A] :=
    exteriorPower.ιMulti c.base.R k (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i))
  have hz : E.deRhamDifferential k w = 0 := by
    let S₀ := Stacks.DeRham.DifferentialDescent.sourceDeRham c.A c.base.R
    let b' : Fin (k + 1) → c.base.R := Fin.cons 1 t
    have hw : exteriorPower.map k (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A])
        (Stacks.DeRham.DifferentialDescent.srcGen (A := c.A) k b') = w := by
      dsimp only [Stacks.DeRham.DifferentialDescent.srcGen, b']
      rw [map_smul, Fin.cons_zero, one_smul, exteriorPower.map_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti c.base.R k)
        (funext fun i ↦ congrArg (KaehlerDifferential.D c.A c.base.R)
          (Fin.cons_succ (α := fun _ ↦ c.base.R) 1 t i))
    rw [← hw, E.commutes, S₀.gen]
    simp only [Stacks.DeRham.DifferentialDescent.srcGenRes, exteriorPower.map_apply_ιMulti]
    exact (exteriorPower.ιMulti c.base.R (k + 1)).map_coord_zero 0
      (Derivation.map_one_eq_zero (KaehlerDifferential.D c.A c.base.R))
  have h := E.map_tmul k m w
  rw [hz, map_zero, TensorProduct.tmul_zero, add_zero] at h
  exact h

private theorem leftWedge_flip_D {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (k : ℕ) (t : Fin k → R) (b : R) :
    (Crystalline.leftWedge k).flip
      (exteriorPower.ιMulti R k (fun i ↦ KaehlerDifferential.D A R (t i)))
      (KaehlerDifferential.D A R b) =
      exteriorPower.ιMulti R (k + 1)
        (fun i ↦ KaehlerDifferential.D A R (Fin.cons (α := fun _ ↦ R) b t i)) := by
  rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
  exact congrArg (exteriorPower.ιMulti R (k + 1)) (funext fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ])

private theorem chartDiff_natural_of_baseLE {M : H.X.Modules} (conn : ZariskiConnection M)
    {a b : Chart H} (hU : a.U.1 ≤ b.U.1) (hV : a.V.1 ≤ b.V.1) (k : ℕ) (x : b.forms M k) :
    formsChartMap M hU (k + 1) (chartDiff conn b k x) =
      chartDiff conn a k (formsChartMap M hU k x) := by
  have heq : (formsChartMap M hU (k + 1)).comp (chartDiff conn b k) =
      (chartDiff conn a k).comp (formsChartMap M hU k) := by
    apply forms_addHom_ext
    intro m t
    dsimp only [AddMonoidHom.comp_apply]
    rw [formsChartMap_monomial, chartDiff_monomial, chartDiff_monomial]
    obtain ⟨e, he_gen, he_conn⟩ := conn.laws.restrict hU hV
    have he_gen' : ∀ (m' : b.sections M) (r : b.base.R),
        e (m' ⊗ₜ[b.base.R] KaehlerDifferential.D b.A b.base.R r) =
          chartSecRes M hU m' ⊗ₜ[a.base.R] KaehlerDifferential.D a.A a.base.R (chartRes hU r) :=
      fun m' r ↦ he_gen m' r
    have he_conn' : e (conn.nabla b m) = conn.nabla a (chartSecRes M hU m) := he_conn m
    rw [← he_conn']
    let wb : b.sections M ⊗[b.base.R] Ω[b.base.R⁄b.A] →+ b.forms M (k + 1) :=
      (toChartForms M b (k + 1)).toAddMonoidHom.comp
        (TensorProduct.map LinearMap.id
          ((Crystalline.leftWedge k).flip
            (exteriorPower.ιMulti b.base.R k (fun i ↦ KaehlerDifferential.D b.A b.base.R (t i))))).toAddMonoidHom
    let wa : a.sections M ⊗[a.base.R] Ω[a.base.R⁄a.A] →+ a.forms M (k + 1) :=
      (toChartForms M a (k + 1)).toAddMonoidHom.comp
        (TensorProduct.map LinearMap.id
          ((Crystalline.leftWedge k).flip
            (exteriorPower.ιMulti a.base.R k (fun i ↦
              KaehlerDifferential.D a.A a.base.R (chartRes hU (t i)))))).toAddMonoidHom
    have hcomp : (formsChartMap M hU (k + 1)).comp wb = wa.comp e := by
      apply tensor_addHom_ext_of_span (KaehlerDifferential.D b.A b.base.R)
        (KaehlerDifferential.span_range_derivation b.A b.base.R)
      intro m' r
      dsimp only [AddMonoidHom.comp_apply, wb, wa, LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, leftWedge_flip_D, he_gen' m' r,
        TensorProduct.map_tmul, LinearMap.id_apply, leftWedge_flip_D]
      change formsChartMap M hU (k + 1) (b.monomial M m' (Fin.cons r t)) =
        a.monomial M (chartSecRes M hU m') (Fin.cons (chartRes hU r) (fun i ↦ chartRes hU (t i)))
      rw [formsChartMap_monomial]
      exact congrArg (a.monomial M _) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
    exact DFunLike.congr_fun hcomp (conn.nabla b m)
  exact DFunLike.congr_fun heq x

private theorem chartDiff_natural {M : H.X.Modules} (hM : M.IsQuasicoherent)
    (conn : ZariskiConnection M) {a b : Chart H} (hU : a.U.1 ≤ b.U.1) (k : ℕ) (x : b.forms M k) :
    formsChartMap M hU (k + 1) (chartDiff conn b k x) =
      chartDiff conn a k (formsChartMap M hU k x) := by
  let T : Set Γ(H.S.scheme, a.V.1) := { s | H.S.scheme.basicOpen s ≤ b.V.1 }
  let u' : T → Γ(H.X, a.U.1) := fun s ↦ (H.f.appLE a.V.1 a.U.1 a.over).hom s.val
  let u : T → a.base.R := fun s ↦ u' s
  have hcov : a.U.1 ≤ ⨆ s : T, H.X.basicOpen (u' s) := by
    intro y hy
    have hfy_aV : H.f y ∈ a.V.1 := a.over hy
    have hfy_bV : H.f y ∈ b.V.1 := (hU.trans b.over) hy
    obtain ⟨s, hsle, hys⟩ := a.V.2.exists_basicOpen_le (V := b.V.1) ⟨H.f y, hfy_bV⟩ hfy_aV
    have hmem : y ∈ H.X.basicOpen (u' ⟨s, hsle⟩) := by
      rw [Scheme.basicOpen_appLE H.f a.U.1 a.V.1 a.over s]
      exact ⟨hy, hys⟩
    exact le_iSup (fun s : T ↦ H.X.basicOpen (u' s)) ⟨s, hsle⟩ hmem
  have hspan : Ideal.span (Set.range u) = ⊤ := by
    have hle : a.U.1 ≤ ⨆ r : Set.range u', H.X.basicOpen r.val :=
      hcov.trans (iSup_le fun s ↦ le_iSup (fun r : Set.range u' ↦ H.X.basicOpen r.val) ⟨u' s, ⟨s, rfl⟩⟩)
    exact (a.U.2.self_le_iSup_basicOpen_iff).mp hle
  apply sub_eq_zero.mp
  refine eq_zero_of_smul_pow_eq_zero u hspan fun s ↦ ?_
  have hu_over : H.X.basicOpen (u' s) ≤ H.f ⁻¹ᵁ (H.S.scheme.basicOpen s.val) := by
    rw [Scheme.basicOpen_appLE H.f a.U.1 a.V.1 a.over s.val]; exact inf_le_right
  let cs : Chart H :=
    ⟨⟨H.S.scheme.basicOpen s.val, a.V.2.basicOpen s.val⟩,
     ⟨H.X.basicOpen (u' s), a.U.2.basicOpen (u' s)⟩, hu_over⟩
  have hcs_a : cs.U.1 ≤ a.U.1 := H.X.basicOpen_le (u' s)
  have hcs_Va : cs.V.1 ≤ a.V.1 := H.S.scheme.basicOpen_le s.val
  have hcs_Vb : cs.V.1 ≤ b.V.1 := s.2
  let : Module a.base.R (cs.forms M (k + 1)) := Module.compHom _ (chartRes hcs_a)
  have hloc : IsLocalizedModule.Away (u s) (formsChartLinearMap M hcs_a (k + 1)) :=
    isLocalizedModule_formsChartMap M hM a (u s) cs rfl (k + 1)
  have hz : formsChartLinearMap M hcs_a (k + 1)
      (formsChartMap M hU (k + 1) (chartDiff conn b k x) -
        chartDiff conn a k (formsChartMap M hU k x)) = 0 := by
    show formsChartMap M hcs_a (k + 1)
        (formsChartMap M hU (k + 1) (chartDiff conn b k x) -
          chartDiff conn a k (formsChartMap M hU k x)) = 0
    rw [map_sub, formsChartMap_comp M hcs_a hU (k + 1),
      chartDiff_natural_of_baseLE conn (hcs_a.trans hU) hcs_Vb k x,
      chartDiff_natural_of_baseLE conn hcs_a hcs_Va k (formsChartMap M hU k x),
      formsChartMap_comp M hcs_a hU k x, sub_self]
  obtain ⟨⟨r, n, hn⟩, hr⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (u s))
      (formsChartLinearMap M hcs_a (k + 1))).mp hz
  dsimp only at hn
  exact ⟨n, by rwa [hn]⟩

private theorem chartDiff_isIntegrable_of_etale {M : H.X.Modules}
    (conn : ZariskiConnection M) (hi : Integrable conn) (c : Chart H)
    {d : ℕ} (t : Fin d → c.base.R)
    (ht : letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R) :
    Crystalline.Connection.IsIntegrable
      (Stacks.DeRham.DifferentialDescent.sourceDeRham c.A c.base.R)
      (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A])
      Function.surjective_id
      (genHyp_id c.A c.base.R)
      (chartConn conn c) := by
  intro m
  obtain ⟨θ, hθ, hcomm⟩ := hi c d t ht
  let toOne : c.sections M ⊗[c.base.R] Ω[c.base.R⁄c.A] →+ c.forms M 1 :=
    (toChartForms M c 1).toAddMonoidHom.comp
      (TensorProduct.map LinearMap.id
        (exteriorPower.oneEquiv c.base.R Ω[c.base.R⁄c.A]).symm.toLinearMap).toAddMonoidHom
  change (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm
      (chartDiff conn c 1 (toOne (conn.nabla c m))) =
    (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm 0
  apply congrArg (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm
  rw [hθ m, map_sum, map_sum]
  have hterm : ∀ j : Fin d,
      chartDiff conn c 1
        (toOne (θ j m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j))) =
        ∑ i : Fin d, c.monomial M (θ i (θ j m)) ![t i, t j] := by
    intro j
    have h1 : toOne (θ j m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j)) =
        c.monomial M (θ j m) ![t j] := by
      apply (toChartForms M c 1).symm.injective
      show TensorProduct.map LinearMap.id
          (exteriorPower.oneEquiv c.base.R Ω[c.base.R⁄c.A]).symm.toLinearMap
          (θ j m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (t j)) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    rw [h1, chartDiff_monomial, hθ (θ j m), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearMap.id_apply, leftWedge_flip_D]
    exact congrArg (c.monomial M (θ i (θ j m))) (funext fun p ↦ by fin_cases p <;> rfl)
  simp_rw [hterm]
  refine sum_pair_cancel (fun j i ↦ c.monomial M (θ i (θ j m)) ![t i, t j]) ?_ ?_
  · intro i
    show θ i (θ i m) ⊗ₜ[c.base.R]
        exteriorPower.ιMulti c.base.R 2
          (fun p ↦ KaehlerDifferential.D c.A c.base.R (![t i, t i] p)) = 0
    have h0 : exteriorPower.ιMulti c.base.R 2
        (fun p ↦ KaehlerDifferential.D c.A c.base.R (![t i, t i] p)) = 0 :=
      (exteriorPower.ιMulti c.base.R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [h0, TensorProduct.tmul_zero]
  · intro i j
    rw [hcomm j i m]
    show θ i (θ j m) ⊗ₜ[c.base.R]
          exteriorPower.ιMulti c.base.R 2
            (fun p ↦ KaehlerDifferential.D c.A c.base.R (![t j, t i] p)) +
        θ i (θ j m) ⊗ₜ[c.base.R]
          exteriorPower.ιMulti c.base.R 2
            (fun p ↦ KaehlerDifferential.D c.A c.base.R (![t i, t j] p)) = 0
    rw [← TensorProduct.tmul_add]
    have hswap : (fun p : Fin 2 ↦ KaehlerDifferential.D c.A c.base.R (![t j, t i] p)) =
        (fun p : Fin 2 ↦ KaehlerDifferential.D c.A c.base.R (![t i, t j] p)) ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext p; fin_cases p <;> rfl
    rw [hswap, (exteriorPower.ιMulti c.base.R 2).map_swap _ (by decide : (0 : Fin 2) ≠ 1),
      neg_add_cancel, TensorProduct.tmul_zero]

private theorem chartDiff_comp_self_eq_zero [Smooth H.f] {M : H.X.Modules}
    (hM : M.IsQuasicoherent) (conn : ZariskiConnection M) (hi : Integrable conn)
    (c : Chart H) (k : ℕ) (x : c.forms M k) :
    chartDiff conn c (k + 1) (chartDiff conn c k x) = 0 := by
  have hint : Crystalline.Connection.IsIntegrable
      (Stacks.DeRham.DifferentialDescent.sourceDeRham c.A c.base.R)
      (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A])
      Function.surjective_id
      (genHyp_id c.A c.base.R)
      (chartConn conn c) := by
    intro m
    let toOne : c.sections M ⊗[c.base.R] Ω[c.base.R⁄c.A] →+ c.forms M 1 :=
      (toChartForms M c 1).toAddMonoidHom.comp
        (TensorProduct.map LinearMap.id
          (exteriorPower.oneEquiv c.base.R Ω[c.base.R⁄c.A]).symm.toLinearMap).toAddMonoidHom
    change (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm
        (chartDiff conn c 1 (toOne (conn.nabla c m))) =
      (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm 0
    apply congrArg (RestrictScalars.addEquiv c.A c.base.R (c.forms M 2)).symm
    obtain ⟨s, hs, hcov⟩ := smooth_exists_etale_basicOpen_cover c
    have hs_range : Ideal.span (Set.range (Subtype.val : s → c.base.R)) = ⊤ := by
      rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s → c.base.R) hs_range fun g ↦ ?_
    let cg := chartBasicChart c g.val
    have hle : cg.U.1 ≤ c.U.1 := H.X.basicOpen_le g.val
    let : Module c.base.R (cg.forms M 2) := Module.compHom _ (chartRes hle)
    have hloc : IsLocalizedModule.Away g.val (formsChartLinearMap M hle 2) :=
      isLocalizedModule_formsChartMap M hM c g.val cg rfl 2
    obtain ⟨d, t, ht⟩ := hcov g.val g.2
    have hz : formsChartLinearMap M hle 2 (chartDiff conn c 1 (toOne (conn.nabla c m))) = 0 := by
      show formsChartMap M hle 2 (chartDiff conn c 1 (toOne (conn.nabla c m))) = 0
      rw [chartDiff_natural hM conn hle 1]
      obtain ⟨e, he_gen, he_conn⟩ := conn.laws.restrict hle le_rfl
      let toOne_g : cg.sections M ⊗[cg.base.R] Ω[cg.base.R⁄cg.A] →+ cg.forms M 1 :=
        (toChartForms M cg 1).toAddMonoidHom.comp
          (TensorProduct.map LinearMap.id
            (exteriorPower.oneEquiv cg.base.R Ω[cg.base.R⁄cg.A]).symm.toLinearMap).toAddMonoidHom
      have hcomm1 : formsChartMap M hle 1 (toOne (conn.nabla c m)) =
          toOne_g (conn.nabla cg (chartSecRes M hle m)) := by
        have he_conn' : e (conn.nabla c m) = conn.nabla cg (chartSecRes M hle m) := he_conn m
        rw [← he_conn']
        let fL : c.sections M ⊗[c.base.R] Ω[c.base.R⁄c.A] →+ cg.forms M 1 :=
          (formsChartMap M hle 1).comp toOne
        let fR : c.sections M ⊗[c.base.R] Ω[c.base.R⁄c.A] →+ cg.forms M 1 :=
          toOne_g.comp e
        have hLR : fL = fR := by
          apply tensor_addHom_ext_of_span (KaehlerDifferential.D c.A c.base.R)
            (KaehlerDifferential.span_range_derivation c.A c.base.R)
          intro m' r
          dsimp only [fL, fR, toOne, toOne_g, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
            AddEquiv.coe_toAddMonoidHom]
          rw [he_gen m' r, TensorProduct.map_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, LinearMap.id_apply]
          exact formsChartMap_monomial M hle 1 m' (fun _ ↦ r)
        exact DFunLike.congr_fun hLR (conn.nabla c m)
      rw [hcomm1]
      have h0 := chartDiff_isIntegrable_of_etale conn hi cg t ht (chartSecRes M hle m)
      exact (congrArg (RestrictScalars.addEquiv cg.A cg.base.R (cg.forms M 2)) h0).trans (map_zero _)
    obtain ⟨⟨r, n, hn⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val) (formsChartLinearMap M hle 2)).mp hz
    dsimp only at hn
    exact ⟨n, by rwa [hn]⟩
  have hcomp := Crystalline.extendedConnection_comp_self_eq_zero
    (Stacks.DeRham.DifferentialDescent.sourceDeRham c.A c.base.R)
    (LinearMap.id : Ω[c.base.R⁄c.A] →ₗ[c.base.R] Ω[c.base.R⁄c.A])
    Function.surjective_id
    (genHyp_id c.A c.base.R)
    (chartConn conn c)
    hint k
  have h0 := LinearMap.congr_fun hcomp
    ((RestrictScalars.addEquiv c.A c.base.R (c.forms M k)).symm x)
  exact (congrArg (RestrictScalars.addEquiv c.A c.base.R (c.forms M (k + 2))) h0).trans (map_zero _)

private structure ChartSite (H : Situation.{u}) where
  toChart : Chart H

private instance instChartSiteCat : SmallCategory (ChartSite H) where
  Hom a b := ULift.{u} (PLift (a.toChart.U.1 ≤ b.toChart.U.1))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

private def chartToOpens (H : Situation.{u}) : ChartSite H ⥤ H.X.Opens where
  obj c := c.toChart.U.1
  map f := homOfLE f.down.down

private instance instChartToOpensFull : (chartToOpens H).Full where
  map_surjective f := ⟨⟨⟨leOfHom f⟩⟩, rfl⟩

private instance instChartToOpensFaithful : (chartToOpens H).Faithful where
  map_injective := fun {a b} f g _ ↦ by
    cases f with | up f' => cases f'; cases g with | up g' => cases g'; rfl

private instance instChartToOpensCoverDense :
    (chartToOpens H).IsCoverDense (Opens.grothendieckTopology H.X.carrier) where
  is_cover U x hx := by
    obtain ⟨V, hV, hfx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := H.f x) trivial
    have hx' : x ∈ U ⊓ H.f ⁻¹ᵁ V := ⟨hx, hfx⟩
    obtain ⟨W, hW, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset hx'
    let c : ChartSite H := ⟨⟨⟨V, hV⟩, ⟨W, hW⟩, hWsub.trans inf_le_right⟩⟩
    exact ⟨W, homOfLE (hWsub.trans inf_le_left),
      ⟨⟨c, 𝟙 _, homOfLE (hWsub.trans inf_le_left), Category.id_comp _⟩⟩, hxW⟩

private def chartSheafEquiv (H : Situation.{u}) :
    Sheaf ((chartToOpens H).inducedTopology (Opens.grothendieckTopology H.X.carrier))
      AddCommGrpCat.{u} ≌
    TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier :=
  (chartToOpens H).sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u}

private theorem chartSheafEquiv_map_zero {F G : Sheaf ((chartToOpens H).inducedTopology
    (Opens.grothendieckTopology H.X.carrier)) AddCommGrpCat.{u}} :
    (chartSheafEquiv H).functor.map (0 : F ⟶ G) = 0 := by
  apply (chartSheafEquiv H).inverse.map_injective
  have h1 : (chartSheafEquiv H).inverse.map ((chartSheafEquiv H).functor.map (0 : F ⟶ G)) =
      (chartSheafEquiv H).unitIso.inv.app F ≫ (0 : F ⟶ G) ≫ (chartSheafEquiv H).unitIso.hom.app G := by
    have hnat := (chartSheafEquiv H).unitIso.hom.naturality (0 : F ⟶ G)
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
    calc (chartSheafEquiv H).inverse.map ((chartSheafEquiv H).functor.map 0)
        = (chartSheafEquiv H).unitIso.inv.app F ≫
            (chartSheafEquiv H).unitIso.hom.app F ≫
              (chartSheafEquiv H).inverse.map ((chartSheafEquiv H).functor.map 0) := by
            rw [Iso.inv_hom_id_app_assoc]
      _ = (chartSheafEquiv H).unitIso.inv.app F ≫ (0 : F ⟶ G) ≫ (chartSheafEquiv H).unitIso.hom.app G := by
            rw [← hnat]
  rw [h1, Limits.zero_comp, Limits.comp_zero]
  ext U
  rfl

private def formsPresheaf (M : H.X.Modules) (k : ℕ) : (ChartSite H)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj c := AddCommGrpCat.of (c.unop.toChart.forms M k)
  map f := AddCommGrpCat.ofHom (formsChartMap M f.unop.down.down k)
  map_id c := by
    ext x
    exact formsChartMap_id M c.unop.toChart k x
  map_comp f g := by
    ext x
    exact (formsChartMap_comp M g.unop.down.down f.unop.down.down k x).symm

private theorem formsPresheaf_isSheaf (M : H.X.Modules) (hM : M.IsQuasicoherent) (k : ℕ) :
    Presheaf.IsSheaf ((chartToOpens H).inducedTopology (Opens.grothendieckTopology H.X.carrier))
      (formsPresheaf M k) := by
  let P : (ChartSite H)ᵒᵖ ⥤ AddCommGrpCat.{u} := formsPresheaf M k
  refine ((Presheaf.isSheaf_iff_isSheaf_forget (C := ChartSite H)
    ((chartToOpens H).inducedTopology (Opens.grothendieckTopology H.X.carrier)) P
    (forget AddCommGrpCat.{u})).trans (isSheaf_iff_isSheaf_of_type _ _)).mpr ?_
  intro b S hS x hx
  have hpush : S.functorPushforward (chartToOpens H) ∈
      Opens.grothendieckTopology H.X.carrier b.toChart.U.1 :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense (chartToOpens H)
      (Opens.grothendieckTopology H.X.carrier) S).mp hS
  let basicObj (c : ChartSite H) (g : c.toChart.base.R) : ChartSite H :=
    ⟨chartBasicChart c.toChart g⟩
  let basicHom (c : ChartSite H) (g : c.toChart.base.R) : basicObj c g ⟶ c :=
    ⟨⟨H.X.basicOpen_le g⟩⟩
  let T : Set b.toChart.base.R := { g | S (basicHom b g) }
  have hcov : b.toChart.U.1 ≤ ⨆ g : T, H.X.basicOpen (show Γ(H.X, b.toChart.U.1) from g.val) := by
    intro y hy
    obtain ⟨W, iW, ⟨a, f, j, hf, hfac⟩, hyW⟩ := hpush y hy
    have hya : y ∈ a.toChart.U.1 := leOfHom j hyW
    obtain ⟨g, hgle, hyg⟩ := b.toChart.U.2.exists_basicOpen_le (V := a.toChart.U.1) ⟨y, hya⟩ hy
    have hmem : S (basicHom b g) := by
      have hcomp : (⟨⟨hgle⟩⟩ : basicObj b g ⟶ a) ≫ f = basicHom b g := rfl
      rw [← hcomp]
      exact S.downward_closed hf ⟨⟨hgle⟩⟩
    exact le_iSup (fun g : T ↦ H.X.basicOpen (show Γ(H.X, b.toChart.U.1) from g.val)) ⟨g, hmem⟩ hyg
  have hT : Ideal.span T = ⊤ := (b.toChart.U.2.self_le_iSup_basicOpen_iff).mp hcov
  have hT_range : Ideal.span (Set.range (Subtype.val : T → b.toChart.base.R)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  let toSec : b.toChart.base.R ≃+* Γ(H.X, b.toChart.U.1) := RingEquiv.refl _
  have hleL (g h : T) : (basicObj b (g.val * h.val)).toChart.U.1 ≤ (basicObj b g.val).toChart.U.1 := by
    change H.X.basicOpen (toSec (g.val * h.val)) ≤ H.X.basicOpen (toSec g.val)
    rw [map_mul, Scheme.basicOpen_mul]; exact inf_le_left
  have hleR (g h : T) : (basicObj b (g.val * h.val)).toChart.U.1 ≤ (basicObj b h.val).toChart.U.1 := by
    change H.X.basicOpen (toSec (g.val * h.val)) ≤ H.X.basicOpen (toSec h.val)
    rw [map_mul, Scheme.basicOpen_mul]; exact inf_le_right
  have hle1 (g : T) : (basicObj b g.val).toChart.U.1 ≤ b.toChart.U.1 := H.X.basicOpen_le g.val
  have hle2 (g h : T) : (basicObj b (g.val * h.val)).toChart.U.1 ≤ b.toChart.U.1 :=
    H.X.basicOpen_le (g.val * h.val)
  let : ∀ g : T, Module b.toChart.base.R ((basicObj b g.val).toChart.forms M k) :=
    fun g ↦ Module.compHom _ (chartRes (hle1 g))
  let : ∀ g h : T, Module b.toChart.base.R ((basicObj b (g.val * h.val)).toChart.forms M k) :=
    fun g h ↦ Module.compHom _ (chartRes (hle2 g h))
  have : ∀ g : T, IsLocalizedModule.Away g.val (formsChartLinearMap M (hle1 g) k) :=
    fun g ↦ isLocalizedModule_formsChartMap M hM b.toChart g.val (basicObj b g.val).toChart rfl k
  have : ∀ g h : T, IsLocalizedModule.Away (g.val * h.val) (formsChartLinearMap M (hle2 g h) k) :=
    fun g h ↦ isLocalizedModule_formsChartMap M hM b.toChart (g.val * h.val)
      (basicObj b (g.val * h.val)).toChart rfl k
  let resL (g h : T) : (basicObj b g.val).toChart.forms M k →ₗ[b.toChart.base.R]
      (basicObj b (g.val * h.val)).toChart.forms M k :=
    { toFun := formsChartMap M (hleL g h) k
      map_add' := map_add _
      map_smul' := fun r s ↦ by
        show formsChartMap M (hleL g h) k (chartRes (hle1 g) r • s) =
          chartRes (hle2 g h) r • formsChartMap M (hleL g h) k s
        rw [formsChartMap_smul M (hleL g h) k]
        exact congrArg (· • _) (ConcreteCategory.congr_hom
          (H.X.presheaf.map_comp (homOfLE (hle1 g)).op (homOfLE (hleL g h)).op) r).symm }
  let resR (g h : T) : (basicObj b h.val).toChart.forms M k →ₗ[b.toChart.base.R]
      (basicObj b (g.val * h.val)).toChart.forms M k :=
    { toFun := formsChartMap M (hleR g h) k
      map_add' := map_add _
      map_smul' := fun r s ↦ by
        show formsChartMap M (hleR g h) k (chartRes (hle1 h) r • s) =
          chartRes (hle2 g h) r • formsChartMap M (hleR g h) k s
        rw [formsChartMap_smul M (hleR g h) k]
        exact congrArg (· • _) (ConcreteCategory.congr_hom
          (H.X.presheaf.map_comp (homOfLE (hle1 h)).op (homOfLE (hleR g h)).op) r).symm }
  let xg (g : T) : (basicObj b g.val).toChart.forms M k := x (basicHom b g.val) g.2
  let ψ (g : T) : b.toChart.base.R →ₗ[b.toChart.base.R] (basicObj b g.val).toChart.forms M k :=
    { toFun := fun r ↦ chartRes (hle1 g) r • xg g
      map_add' := fun r₁ r₂ ↦ by rw [map_add, add_smul]
      map_smul' := fun r₁ r₂ ↦ by
        show chartRes (hle1 g) (r₁ * r₂) • xg g = chartRes (hle1 g) r₁ • (chartRes (hle1 g) r₂ • xg g)
        rw [map_mul, mul_smul] }
  obtain ⟨Φ, hΦ, _⟩ := glue_linearMap_of_isLocalized hT
    (fun g ↦ (basicObj b g.val).toChart.forms M k)
    (fun g ↦ formsChartLinearMap M (hle1 g) k)
    (fun g h ↦ (basicObj b (g.val * h.val)).toChart.forms M k)
    (fun g h ↦ formsChartLinearMap M (hle2 g h) k)
    resL resR
    (fun g h s ↦ formsChartMap_comp M (hleL g h) (hle1 g) k s)
    (fun g h s ↦ formsChartMap_comp M (hleR g h) (hle1 h) k s)
    ψ
    (fun g h r ↦ by
      have hcompat : formsChartMap M (hleL g h) k (xg g) =
          formsChartMap M (hleR g h) k (xg h) :=
        hx (⟨⟨hleL g h⟩⟩ : basicObj b (g.val * h.val) ⟶ basicObj b g.val)
          (⟨⟨hleR g h⟩⟩ : basicObj b (g.val * h.val) ⟶ basicObj b h.val) g.2 h.2 rfl
      show formsChartMap M (hleL g h) k (chartRes (hle1 g) r • xg g) =
        formsChartMap M (hleR g h) k (chartRes (hle1 h) r • xg h)
      rw [formsChartMap_smul M (hleL g h) k, formsChartMap_smul M (hleR g h) k, hcompat]
      have h1 := (ConcreteCategory.congr_hom
        (H.X.presheaf.map_comp (homOfLE (hle1 g)).op (homOfLE (hleL g h)).op) r).symm
      have h2 := (ConcreteCategory.congr_hom
        (H.X.presheaf.map_comp (homOfLE (hle1 h)).op (homOfLE (hleR g h)).op) r).symm
      exact congrArg (· • _) (h1.trans h2.symm))
  let t : b.toChart.forms M k := Φ 1
  refine ⟨t, fun a f hf ↦ ?_, fun t' ht' ↦ ?_⟩
  · let xf : a.toChart.forms M k := x f hf
    let res : b.toChart.base.R →+* a.toChart.base.R := chartRes f.down.down
    have hspan_a : Ideal.span (Set.range fun g : T ↦ res g.val) = ⊤ := by
      have hmap : Ideal.map res (Ideal.span (Set.range (Subtype.val : T → b.toChart.base.R))) = ⊤ := by
        rw [hT_range, Ideal.map_top]
      rwa [Ideal.map_span, ← Set.range_comp] at hmap
    change formsChartMap M f.down.down k t = xf
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (fun g : T ↦ res g.val) hspan_a fun g ↦ ?_
    let ag := basicObj a (res g.val)
    have hle_a : ag.toChart.U.1 ≤ a.toChart.U.1 := H.X.basicOpen_le (res g.val)
    have hle_bg : ag.toChart.U.1 ≤ (basicObj b g.val).toChart.U.1 := by
      change H.X.basicOpen ((H.X.presheaf.map (homOfLE f.down.down).op).hom (toSec g.val)) ≤
        H.X.basicOpen (toSec g.val)
      rw [Scheme.basicOpen_res]; exact inf_le_right
    let : Module a.toChart.base.R (ag.toChart.forms M k) := Module.compHom _ (chartRes hle_a)
    have hloc_ag : IsLocalizedModule.Away (res g.val) (formsChartLinearMap M hle_a k) :=
      isLocalizedModule_formsChartMap M hM a.toChart (res g.val) ag.toChart rfl k
    have hz : formsChartLinearMap M hle_a k (formsChartMap M f.down.down k t - xf) = 0 := by
      show formsChartMap M hle_a k (formsChartMap M f.down.down k t - xf) = 0
      rw [map_sub, formsChartMap_comp M hle_a f.down.down k t]
      have hΦg : formsChartMap M (hle1 g) k t = xg g :=
        (hΦ g 1).trans (by show chartRes (hle1 g) 1 • xg g = xg g; rw [map_one, one_smul])
      have hcompat : formsChartMap M hle_a k xf =
          formsChartMap M hle_bg k (xg g) :=
        hx (⟨⟨hle_a⟩⟩ : ag ⟶ a) (⟨⟨hle_bg⟩⟩ : ag ⟶ basicObj b g.val) hf g.2 rfl
      rw [hcompat, ← hΦg, formsChartMap_comp M hle_bg (hle1 g) k t, sub_self]
    obtain ⟨⟨r, n, hn⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (res g.val))
        (formsChartLinearMap M hle_a k)).mp hz
    dsimp only at hn
    exact ⟨n, by rwa [hn]⟩
  · let t'₀ : b.toChart.forms M k := t'
    change t'₀ = t
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (Subtype.val : T → b.toChart.base.R) hT_range fun g ↦ ?_
    have hz : formsChartLinearMap M (hle1 g) k (t'₀ - t) = 0 := by
      rw [map_sub]
      have h1 : formsChartLinearMap M (hle1 g) k t'₀ = xg g :=
        ht' (basicHom b g.val) g.2
      have h2 : formsChartLinearMap M (hle1 g) k t = xg g :=
        (hΦ g 1).trans (by show chartRes (hle1 g) 1 • xg g = xg g; rw [map_one, one_smul])
      rw [h1, h2, sub_self]
    obtain ⟨⟨r, n, hn⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val)
        (formsChartLinearMap M (hle1 g) k)).mp hz
    dsimp only at hn
    exact ⟨n, by rwa [hn]⟩

end TwistedDeRhamHelpers

/-- Paper: GB Corollary 6.2.4, p. 32. The ordinary covariant differential
glues and squares to zero for a quasi-coherent integrable connection on smooth X. -/
theorem twistedDeRham_exists [Smooth H.f] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (conn : ZariskiConnection M) (hi : Integrable conn) : Nonempty (TwistedDeRham conn) := by
  let J := (chartToOpens H).inducedTopology (Opens.grothendieckTopology H.X.carrier)
  let E := chartSheafEquiv H
  let F : ℕ → Sheaf J AddCommGrpCat.{u} := fun k ↦
    ⟨formsPresheaf M k, formsPresheaf_isSheaf M hM k⟩
  let dF : ∀ k, F k ⟶ F (k + 1) := fun k ↦
    ⟨{ app := fun c ↦ AddCommGrpCat.ofHom (chartDiff conn c.unop.toChart k)
       naturality := fun {b a} f ↦ by
         ext x
         exact (chartDiff_natural hM conn f.unop.down.down k x).symm }⟩
  have hdF_comp : ∀ k, dF k ≫ dF (k + 1) = 0 := fun k ↦ by
    ext c x
    exact chartDiff_comp_self_eq_zero hM conn hi c.unop.toChart k x
  let C : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ :=
    CochainComplex.of (fun k ↦ E.functor.obj (F k)) (fun k ↦ E.functor.map (dF k))
      (fun k ↦ by rw [← E.functor.map_comp, hdF_comp k, chartSheafEquiv_map_zero])
  let secEquiv (c : Chart H) (k : ℕ) : (C.X k).obj.obj (op c.U.1) ≃+ c.forms M k :=
    { toFun := ((E.unitIso.inv.app (F k)).hom.app (op ⟨c⟩)).hom
      invFun := ((E.unitIso.hom.app (F k)).hom.app (op ⟨c⟩)).hom
      map_add' := map_add _
      left_inv := fun y ↦ by
        have h : (E.unitIso.inv.app (F k) ≫ E.unitIso.hom.app (F k)) = 𝟙 _ :=
          E.unitIso.inv_hom_id_app (F k)
        exact ConcreteCategory.congr_hom
          (congrArg (fun u : E.inverse.obj (E.functor.obj (F k)) ⟶ E.inverse.obj (E.functor.obj (F k)) ↦
            u.hom.app (op ⟨c⟩)) h) y
      right_inv := fun y ↦ by
        have h : (E.unitIso.hom.app (F k) ≫ E.unitIso.inv.app (F k)) = 𝟙 _ :=
          E.unitIso.hom_inv_id_app (F k)
        exact ConcreteCategory.congr_hom
          (congrArg (fun u : F k ⟶ F k ↦ u.hom.app (op ⟨c⟩)) h) y }
  refine ⟨{
    complex := C
    sections := secEquiv
    laws := {
      restrict := fun {a b} h _ k m t ↦ by
        let f : (⟨a⟩ : ChartSite H) ⟶ ⟨b⟩ := ⟨⟨h⟩⟩
        have hnat := ((E.unitIso.inv.app (F k)).hom.naturality f.op)
        have h1 := ConcreteCategory.congr_hom hnat
          (((E.unitIso.hom.app (F k)).hom.app (op ⟨b⟩)) (b.monomial M m t))
        have hinv : ((E.unitIso.inv.app (F k)).hom.app (op ⟨b⟩))
            (((E.unitIso.hom.app (F k)).hom.app (op ⟨b⟩)) (b.monomial M m t)) =
            b.monomial M m t :=
          (secEquiv b k).apply_symm_apply (b.monomial M m t)
        have hstep : secEquiv a k ((C.X k).obj.map (homOfLE h).op
            ((secEquiv b k).symm (b.monomial M m t))) =
            formsChartMap M h k (b.monomial M m t) :=
          h1.trans (congrArg (formsChartMap M h k) hinv)
        exact hstep.trans (formsChartMap_monomial M h k m t)
      differential := fun c k t ↦ by
        let w : c.sections M ⊗[c.base.R] Ω[c.base.R⁄c.A] →+ c.forms M (k + 1) :=
          (toChartForms M c (k + 1)).toAddMonoidHom.comp
            (TensorProduct.map LinearMap.id
              ((Crystalline.leftWedge k).flip
                (exteriorPower.ιMulti c.base.R k
                  (fun i ↦ KaehlerDifferential.D c.A c.base.R (t i))))).toAddMonoidHom
        refine ⟨w, fun m b ↦ ?_, fun m ↦ ?_⟩
        · dsimp only [w, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
            AddEquiv.coe_toAddMonoidHom]
          rw [TensorProduct.map_tmul, LinearMap.id_apply, leftWedge_flip_D]
          rfl
        · have hdC : C.d k (k + 1) = E.functor.map (dF k) :=
            CochainComplex.of_d (fun n ↦ E.functor.obj (F n)) (fun n ↦ E.functor.map (dF n)) k
          have hnat := E.unitIso.inv.naturality (dF k)
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun u : E.inverse.obj (E.functor.obj (F k)) ⟶ F (k + 1) ↦
              u.hom.app (op ⟨c⟩)) hnat)
            (((E.unitIso.hom.app (F k)).hom.app (op ⟨c⟩)) (c.monomial M m t))
          have hinv : ((E.unitIso.inv.app (F k)).hom.app (op ⟨c⟩))
              (((E.unitIso.hom.app (F k)).hom.app (op ⟨c⟩)) (c.monomial M m t)) =
              c.monomial M m t :=
            (secEquiv c k).apply_symm_apply (c.monomial M m t)
          have hstep : secEquiv c (k + 1)
              ((C.d k (k + 1)).hom.app (op c.U.1) ((secEquiv c k).symm (c.monomial M m t))) =
              chartDiff conn c k (c.monomial M m t) := by
            rw [hdC]
            exact h1.trans (congrArg (chartDiff conn c k) hinv)
          exact hstep.trans (chartDiff_monomial conn c k m t) } }⟩

/-- Paper: GB Proposition 6.1.6, p. 31. A smooth X is its own ambient scheme. -/
@[expose] def selfEmbedding (H : Situation.{u}) [Smooth H.f] : Embedding H where
  Y := H.X
  j := 𝟙 H.X
  g := H.f
  over := Category.id_comp _

/-- Paper: GB Proposition 6.1.6, p. 31. Identification of the evaluation
of a crystal on smooth X with the given module with connection. The maps
on sections commute with restriction, scalars and the first-order connection.
The augmentation of the first factorial level identifies that level with X. -/
structure Association.Data [Smooth H.f] (F : Crystal H) (M : H.X.Modules) where
  value (c : EmbeddedChart (selfEmbedding H)) :
    ((coefficients H).obj F).obj (op (c.level 0)) ≃+ M.val.obj (op c.U.1)

/-- Paper: GB Proposition 6.1.6, p. 32. Evaluation is natural, respects scalars, and identifies the first-order connection. -/
structure Association.Laws [Smooth H.f] (F : Crystal H) (M : H.X.Modules) (conn : ZariskiConnection M) (data : Association.Data F M) : Prop where
  scalar (c : EmbeddedChart (selfEmbedding H)) (b : (c.P.fiber 0).B) (m) :
    data.value c ((show (rings H).obj (op (c.level 0)) from b) • m) =
      (show H.X.ringCatSheaf.obj.obj (op c.U.1) from (c.P.fiber 0).augmentation b) • data.value c m
  restrict {a b : EmbeddedChart (selfEmbedding H)} (f : a.level 0 ⟶ b.level 0) (m) :
    data.value a (((coefficients H).obj F).map f.op m) =
      M.val.map (homOfLE f.openLE).op (data.value b m)
  connection (c : EmbeddedChart (selfEmbedding H)) :
    let T := c.P.fiber 0
    let L := fixedCrystal F c.toChart
    ∃ e : L.value T ⊗[T.B] T.Omega →+ c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R,
      (∀ m b, e (m ⊗ₜ[T.B] T.d b) = (show c.sections M from data.value c m) ⊗ₜ[c.base.R]
        KaehlerDifferential.D c.A c.base.R (T.augmentation b)) ∧
      ∀ m, e (L.connection T m) = conn.nabla c.toChart (data.value c m)

/-- Paper: GB Proposition 6.1.6, p. 32. An identification of the crystalline evaluation with the given module and its connection. -/
structure Association [Smooth H.f] (F : Crystal H) (M : H.X.Modules)
    (conn : ZariskiConnection M) extends Association.Data F M where
  laws : Association.Laws F M conn toData

section SelfEmbeddingHelpers

private def ScalarMod {R S : Type*} [CommRing R] [CommRing S] (_ : R →+* S) (M : Type*) := M

private instance instScalarModAddCommGroup {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Type*) [AddCommGroup M] : AddCommGroup (ScalarMod f M) :=
  inferInstanceAs (AddCommGroup M)

private instance instScalarModModule {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Type*) [AddCommGroup M] [Module S M] : Module R (ScalarMod f M) :=
  Module.compHom M f

private theorem cris_d_span {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) : Submodule.span X.B (Set.range X.d) = ⊤ := by
  let W := Submodule.span X.B (Set.range X.d)
  let Q := X.Omega ⧸ W
  have h := X.d_universal (0 : DividedPowerDerivation A X.B (algebraMap A X.B) Q)
  have hz : W.mkQ = (0 : X.Omega →ₗ[X.B] Q) := h.unique
    (fun b ↦ (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_range_self b)))
    (fun _ ↦ rfl)
  apply top_unique
  intro z _
  exact (Submodule.Quotient.mk_eq_zero W).mp (DFunLike.congr_fun hz z)

private theorem selfEmbedding_pi_bijective [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) :
    Function.Bijective c.P.π := by
  let fst := Spec.map (CommRingCat.ofHom c.P.π.toRingHom)
  let amb : Spec (CommRingCat.of c.P.P) ⟶ H.X := c.ambient
  have hU : IsAffineOpen c.U.1 := c.U.2
  have hw : fst ≫ amb = hU.fromSpec := by
    exact c.square.w.trans (Category.comp_id _)
  let inv := c.square.lift (𝟙 (Spec (CommRingCat.of c.P.P))) amb
    (show 𝟙 _ ≫ amb = amb ≫ 𝟙 H.X by rw [Category.id_comp, Category.comp_id])
  have hinv_fst : inv ≫ fst = 𝟙 (Spec (CommRingCat.of c.P.P)) := c.square.lift_fst _ _ _
  have hinv_snd : inv ≫ hU.fromSpec = amb := c.square.lift_snd _ _ _
  have hfst_inv : fst ≫ inv = 𝟙 (Spec (CommRingCat.of c.base.R)) := by
    apply c.square.hom_ext
    · rw [Category.assoc, hinv_fst, Category.comp_id, Category.id_comp]
    · exact (Category.assoc fst inv hU.fromSpec).trans
        ((congrArg (fst ≫ ·) hinv_snd).trans (hw.trans (Category.id_comp hU.fromSpec).symm))
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom c.P.π.toRingHom).op) := ⟨⟨inv, hfst_inv, hinv_fst⟩⟩
  have : IsIso (CommRingCat.ofHom c.P.π.toRingHom).op :=
    isIso_of_reflects_iso (CommRingCat.ofHom c.P.π.toRingHom).op Scheme.Spec
  have : IsIso (CommRingCat.ofHom c.P.π.toRingHom) := isIso_of_op _
  exact (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom c.P.π.toRingHom)).mp inferInstance

private theorem selfEmbedding_envelope_ideal_eq_bot [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) : c.P.envelope.object.ideal = ⊥ := by
  have hker : RingHom.ker c.P.π.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (selfEmbedding_pi_bijective c).1
  change (compatibleEnvelopeIdeal c.A (algebraMap c.A c.P.P) (RingHom.ker c.P.π.toRingHom)).carrier = ⊥
  rw [compatibleEnvelopeIdeal_eq_span, hker, eq_bot_iff, Ideal.span_le]
  rintro y ⟨k, x, hk, hx, rfl⟩
  have hx0 : x = 0 := Ideal.mem_bot.mp hx
  rw [hx0, map_zero, DividedPowers.dpow_eval_zero _ hk.ne']
  exact Submodule.zero_mem ⊥

private theorem selfEmbedding_fiber_ideal_eq_bot [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : (c.P.fiber r).B.ideal = ⊥ := by
  exact (congrArg (Ideal.map _) (selfEmbedding_envelope_ideal_eq_bot c)).trans Ideal.map_bot

private theorem selfEmbedding_aug_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    Function.Bijective (c.P.fiber r).augmentation := by
  refine ⟨?_, (c.P.fiber r).surjective⟩
  exact (RingHom.injective_iff_ker_eq_bot _).mpr
    ((c.P.fiber r).ker_eq.trans (selfEmbedding_fiber_ideal_eq_bot c r))

private def selfEmbedding_augEquiv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : (c.P.fiber r).B ≃ₐ[c.A] c.base.R :=
  AlgEquiv.ofBijective (c.P.fiber r).augmentation (selfEmbedding_aug_bijective c r)

private def selfEmbedding_augRingEquiv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : (c.P.fiber r).B ≃+* c.base.R :=
  (selfEmbedding_augEquiv c r).toRingEquiv

private instance instAugRingEquivInvPair [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_augRingEquiv c r).toRingHom
      (selfEmbedding_augRingEquiv c r).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_augRingEquiv c r)

private instance instAugRingEquivInvPairSymm [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_augRingEquiv c r).symm.toRingHom
      (selfEmbedding_augRingEquiv c r).toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_augRingEquiv c r).symm

private theorem selfEmbedding_aug_parameterMap [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (p : c.P.P) :
    (c.P.fiber r).augmentation (c.P.parameterMap r p) = c.P.π p :=
  DFunLike.congr_fun
    (Cris.presentation_augmentation c.base c.P.π c.P.surjective
      ⟨(r + 1).factorial, Nat.factorial_pos _⟩ ⟨r + 1, Nat.zero_lt_succ _⟩).choose_spec.1 p

private theorem selfEmbedding_aug_ringStep [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (b : (c.P.fiber (r + 1)).B) :
    (c.P.fiber r).augmentation (c.P.ringStep r b) = (c.P.fiber (r + 1)).augmentation b := by
  obtain ⟨f, hf⟩ := c.P.exists_fiberArrow r
  rw [← hf]
  exact DFunLike.congr_fun f.over b

private theorem selfEmbedding_ringStep_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : Function.Bijective (c.P.ringStep r) := by
  have h1 := selfEmbedding_aug_bijective c r
  have h2 := selfEmbedding_aug_bijective c (r + 1)
  refine ⟨fun x y hxy ↦ h2.1 ?_, fun y ↦ ?_⟩
  · rw [← selfEmbedding_aug_ringStep c r x, ← selfEmbedding_aug_ringStep c r y]
    exact congrArg (c.P.fiber r).augmentation hxy
  · obtain ⟨x, hx⟩ := h2.2 ((c.P.fiber r).augmentation y)
    exact ⟨x, h1.1 ((selfEmbedding_aug_ringStep c r x).trans hx)⟩

private def selfEmbedding_ringStepEquiv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : (c.P.fiber (r + 1)).B ≃+* (c.P.fiber r).B :=
  RingEquiv.ofBijective (c.P.ringStep r) (selfEmbedding_ringStep_bijective c r)

private instance instRingStepEquivInvPair [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_ringStepEquiv c r).toRingHom
      (selfEmbedding_ringStepEquiv c r).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_ringStepEquiv c r)

private instance instRingStepEquivInvPairSymm [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_ringStepEquiv c r).symm.toRingHom
      (selfEmbedding_ringStepEquiv c r).toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_ringStepEquiv c r).symm

private theorem selfEmbedding_scalarProjection_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    Function.Bijective (c.P.scalarProjection r) := by
  constructor
  · intro x y hxy
    let a := c.P.completionEquiv x
    let b := c.P.completionEquiv y
    have hcomp : ∀ n, c.P.filtration.step n (a.val (n + 1)) = a.val n :=
      TauCeti.mem_ringTowerLimit.mp a.property
    have hcompb : ∀ n, c.P.filtration.step n (b.val (n + 1)) = b.val n :=
      TauCeti.mem_ringTowerLimit.mp b.property
    have hstep_inj : ∀ k, Function.Injective (c.P.filtration.step (k + 1)) :=
      fun k ↦ (selfEmbedding_ringStep_bijective c k).1
    have hdown : ∀ k, a.val (k + 1) = b.val (k + 1) → a.val 1 = b.val 1 := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        apply ih
        rw [← hcomp (k + 1), ← hcompb (k + 1), hk]
    have h1 : a.val 1 = b.val 1 := hdown r hxy
    have hpos : ∀ m, a.val (m + 1) = b.val (m + 1) := by
      intro m
      induction m with
      | zero => exact h1
      | succ m ih =>
        apply hstep_inj m
        rw [hcomp (m + 1), hcompb (m + 1), ih]
    have hall : a = b := by
      apply Subtype.ext
      funext n
      cases n with
      | zero =>
        have htop : c.P.filtration.level 0 = ⊤ := by
          show ((Nat.factorial 0 : c.P.envelope.object) •
            c.P.envelope.object.dividedPowers.pdFiltration 0) = ⊤
          rw [Nat.factorial_zero, Nat.cast_one, one_smul, DividedPowers.pdFiltration_zero]
        obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (a.val 0)
        obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (b.val 0)
        rw [← hu, ← hv, Ideal.Quotient.eq, htop]
        exact Submodule.mem_top
      | succ m => exact hpos m
    exact c.P.completionEquiv.injective hall
  · intro y
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨c.P.completionEquiv.symm (c.P.filtration.of d), ?_⟩
    change (c.P.completionEquiv (c.P.completionEquiv.symm (c.P.filtration.of d))).val (r + 1) = y
    rw [c.P.completionEquiv.apply_symm_apply]
    exact hd

private def selfEmbedding_scalarProjEquiv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : c.P.CompletedRing ≃+* (c.P.fiber r).B :=
  RingEquiv.ofBijective (c.P.scalarProjection r) (selfEmbedding_scalarProjection_bijective c r)

private instance instScalarProjEquivInvPair [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_scalarProjEquiv c r).toRingHom
      (selfEmbedding_scalarProjEquiv c r).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_scalarProjEquiv c r)

private instance instScalarProjEquivInvPairSymm [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    RingHomInvPair (selfEmbedding_scalarProjEquiv c r).symm.toRingHom
      (selfEmbedding_scalarProjEquiv c r).toRingHom :=
  RingHomInvPair.of_ringEquiv (selfEmbedding_scalarProjEquiv c r).symm

private def selfEmbedding_omegaDerivation [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    DividedPowerDerivation c.A (c.P.fiber r).B (algebraMap c.A (c.P.fiber r).B)
      (ScalarMod (c.P.fiber r).augmentation.toRingHom (KaehlerDifferential c.A c.base.R)) :=
  let T := c.P.fiber r
  { toFun := fun b ↦ KaehlerDifferential.D c.A c.base.R (T.augmentation b)
    map_add' := fun x y ↦ by
      show KaehlerDifferential.D c.A c.base.R (T.augmentation (x + y)) =
        KaehlerDifferential.D c.A c.base.R (T.augmentation x) +
          KaehlerDifferential.D c.A c.base.R (T.augmentation y)
      rw [map_add, map_add]
    map_smul' := fun n x ↦ by
      show KaehlerDifferential.D c.A c.base.R (T.augmentation (n • x)) =
        n • KaehlerDifferential.D c.A c.base.R (T.augmentation x)
      rw [map_zsmul, map_zsmul]
    map_one_eq_zero' := by
      show KaehlerDifferential.D c.A c.base.R (T.augmentation 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := fun x y ↦ by
      show KaehlerDifferential.D c.A c.base.R (T.augmentation (x * y)) =
        T.augmentation x • KaehlerDifferential.D c.A c.base.R (T.augmentation y) +
        T.augmentation y • KaehlerDifferential.D c.A c.base.R (T.augmentation x)
      rw [map_mul, Derivation.leibniz]
    map_ringHom' := fun a ↦ by
      show KaehlerDifferential.D c.A c.base.R (T.augmentation (algebraMap c.A T.B a)) = 0
      rw [T.augmentation.commutes, (KaehlerDifferential.D c.A c.base.R).map_algebraMap]
    map_dpow' := fun n hn x hx ↦ by
      have hx0 : x = 0 := Ideal.mem_bot.mp (selfEmbedding_fiber_ideal_eq_bot c r ▸ hx)
      rw [hx0, T.B.dividedPowers.dpow_eval_zero hn.ne']
      show KaehlerDifferential.D c.A c.base.R (T.augmentation 0) =
        T.augmentation (T.B.dividedPowers.dpow (n - 1) 0) •
          KaehlerDifferential.D c.A c.base.R (T.augmentation 0)
      rw [map_zero, map_zero, smul_zero] }

private def selfEmbedding_omegaEquiv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) :
    (c.P.fiber r).Omega ≃ₛₗ[(selfEmbedding_augRingEquiv c r).toRingHom]
      KaehlerDifferential c.A c.base.R :=
  let T := c.P.fiber r
  let aug := selfEmbedding_augEquiv c r
  let ΩR := KaehlerDifferential c.A c.base.R
  let Dfwd := selfEmbedding_omegaDerivation c r
  let fwdL := (T.d_universal Dfwd).exists.choose
  let hfwd : ∀ b, fwdL (T.d b) = KaehlerDifferential.D c.A c.base.R (T.augmentation b) :=
    (T.d_universal Dfwd).exists.choose_spec
  letI : Module c.base.R (ScalarMod aug.symm.toRingHom T.Omega) :=
    instScalarModModule aug.symm.toRingHom T.Omega
  letI : Module c.A (ScalarMod aug.symm.toRingHom T.Omega) :=
    Module.compHom T.Omega (aug.symm.toRingHom.comp (algebraMap c.A c.base.R))
  haveI : IsScalarTower c.A c.base.R (ScalarMod aug.symm.toRingHom T.Omega) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let Dbwd : Derivation c.A c.base.R (ScalarMod aug.symm.toRingHom T.Omega) :=
    { toFun := fun x ↦ T.d (aug.symm x)
      map_add' := fun x y ↦ by
        show T.d (aug.symm (x + y)) = T.d (aug.symm x) + T.d (aug.symm y)
        rw [map_add, DividedPowerDerivation.map_add]
      map_smul' := fun a x ↦ by
        show T.d (aug.symm (a • x)) = aug.symm (algebraMap c.A c.base.R a) • T.d (aug.symm x)
        rw [Algebra.smul_def, map_mul, DividedPowerDerivation.leibniz]
        have ha : aug.symm (algebraMap c.A c.base.R a) = algebraMap c.A T.B a := aug.symm.commutes a
        rw [ha, T.d.map_ringHom a, smul_zero, add_zero]
      map_one_eq_zero' := by
        show T.d (aug.symm 1) = 0
        rw [map_one]
        exact T.d.toDerivation.map_one_eq_zero
      leibniz' := fun x y ↦ by
        show T.d (aug.symm (x * y)) =
          aug.symm x • T.d (aug.symm y) + aug.symm y • T.d (aug.symm x)
        rw [map_mul, DividedPowerDerivation.leibniz] }
  let bwdL := Dbwd.liftKaehlerDifferential
  have hbwd : ∀ x, bwdL (KaehlerDifferential.D c.A c.base.R x) = T.d (aug.symm x) :=
    fun x ↦ Derivation.liftKaehlerDifferential_comp_D Dbwd x
  let fwd : T.Omega →ₛₗ[(selfEmbedding_augRingEquiv c r).toRingHom] ΩR :=
    { toFun := fwdL
      map_add' := fwdL.map_add
      map_smul' := fwdL.map_smul }
  let bwd : ΩR →ₛₗ[(selfEmbedding_augRingEquiv c r).symm.toRingHom] T.Omega :=
    { toFun := bwdL
      map_add' := bwdL.map_add
      map_smul' := bwdL.map_smul }
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smulₛₗ
    left_inv := fun ω ↦ by
      have hid : (bwd.comp fwd : T.Omega →ₗ[T.B] T.Omega) = LinearMap.id := by
        apply LinearMap.ext_on_range (cris_d_span T)
        intro b
        show bwdL (fwdL (T.d b)) = T.d b
        rw [hfwd b, hbwd]
        exact congrArg T.d (aug.symm_apply_apply b)
      exact DFunLike.congr_fun hid ω
    right_inv := fun η ↦ by
      have hid : (fwd.comp bwd : ΩR →ₗ[c.base.R] ΩR) = LinearMap.id := by
        apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation c.A c.base.R)
        intro x
        show fwdL (bwdL (KaehlerDifferential.D c.A c.base.R x)) = KaehlerDifferential.D c.A c.base.R x
        rw [hbwd x, hfwd]
        exact congrArg (KaehlerDifferential.D c.A c.base.R) (aug.apply_symm_apply x)
      exact DFunLike.congr_fun hid η }

private theorem selfEmbedding_omegaEquiv_d [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (b : (c.P.fiber r).B) :
    selfEmbedding_omegaEquiv c r ((c.P.fiber r).d b) =
      KaehlerDifferential.D c.A c.base.R ((c.P.fiber r).augmentation b) :=
  ((c.P.fiber r).d_universal (selfEmbedding_omegaDerivation c r)).exists.choose_spec b

private theorem selfEmbedding_omegaEquiv_symm_D [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (x : c.base.R) :
    (selfEmbedding_omegaEquiv c r).symm (KaehlerDifferential.D c.A c.base.R x) =
      (c.P.fiber r).d ((selfEmbedding_augEquiv c r).symm x) := by
  apply (selfEmbedding_omegaEquiv c r).injective
  rw [LinearEquiv.apply_symm_apply, selfEmbedding_omegaEquiv_d]
  exact congrArg (KaehlerDifferential.D c.A c.base.R)
    ((selfEmbedding_augEquiv c r).apply_symm_apply x).symm

private theorem selfEmbedding_overY [Smooth H.f] {a b : EmbeddedChart (selfEmbedding H)} {r : ℕ}
    (f : a.level r ⟶ b.level r) :
    Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r := by
  let fr : (b.P.fiber r).B →+* (a.P.fiber r).B := f.ring
  have htoAmb (c : EmbeddedChart (selfEmbedding H)) :
      Spec.map (CommRingCat.ofHom (c.P.fiber r).augmentation.toRingHom) ≫ c.toAmbient r =
        c.U.2.fromSpec := by
    have hU : IsAffineOpen c.U.1 := c.U.2
    let pmap : CommRingCat.of c.P.P ⟶ CommRingCat.of (c.P.fiber r).B :=
      CommRingCat.ofHom (c.P.parameterMap r)
    let aug : CommRingCat.of (c.P.fiber r).B ⟶ CommRingCat.of c.base.R :=
      CommRingCat.ofHom (c.P.fiber r).augmentation.toRingHom
    have hcomp : pmap ≫ aug = CommRingCat.ofHom c.P.π.toRingHom := by
      ext p
      exact selfEmbedding_aug_parameterMap c r p
    have h1 : Spec.map aug ≫ Spec.map pmap = Spec.map (CommRingCat.ofHom c.P.π.toRingHom) := by
      rw [← Spec.map_comp, hcomp]
    exact (Category.assoc (Spec.map aug) (Spec.map pmap) c.ambient).symm.trans
      ((congrArg (· ≫ c.ambient) h1).trans (c.square.w.trans (Category.comp_id _)))
  have hiso : IsIso (CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (selfEmbedding_aug_bijective a r)
  have : IsIso (Spec.map (CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom)) := inferInstance
  apply (cancel_epi (Spec.map (CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom))).mp
  let aAug : CommRingCat.of (a.P.fiber r).B ⟶ Γ(H.X, a.U.1) :=
    CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom
  let bAug : CommRingCat.of (b.P.fiber r).B ⟶ Γ(H.X, b.U.1) :=
    CommRingCat.ofHom (b.P.fiber r).augmentation.toRingHom
  have hopen : a.U.1 ≤ b.U.1 := f.openLE
  have hring : CommRingCat.ofHom fr ≫ aAug = bAug ≫ H.X.presheaf.map (homOfLE hopen).op := by
    ext x
    exact f.aug_comm x
  have hspec : Spec.map aAug ≫ Spec.map (CommRingCat.ofHom fr) =
      Spec.map (H.X.presheaf.map (homOfLE hopen).op) ≫ Spec.map bAug := by
    rw [← Spec.map_comp, hring, Spec.map_comp]
  have haU : IsAffineOpen a.U.1 := a.U.2
  have hbU : IsAffineOpen b.U.1 := b.U.2
  exact (Category.assoc (Spec.map aAug) (Spec.map (CommRingCat.ofHom fr)) (b.toAmbient r)).symm.trans
    ((congrArg (· ≫ b.toAmbient r) hspec).trans
      ((Category.assoc _ (Spec.map bAug) (b.toAmbient r)).trans
        ((congrArg (Spec.map (H.X.presheaf.map (homOfLE hopen).op) ≫ ·) (htoAmb b)).trans
          ((hbU.map_fromSpec haU (homOfLE hopen).op).trans (htoAmb a).symm))))

private def selfEmbedding_levelStepHom [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : c.level r ⟶ c.level (r + 1) where
  baseLE := le_rfl
  openLE := le_rfl
  ring := c.P.ringStep r
  pd := by
    obtain ⟨f, hf⟩ := c.P.exists_fiberArrow r
    exact hf ▸ f.pd
  base_comm := fun a ↦ by
    obtain ⟨f, hf⟩ := c.P.exists_fiberArrow r
    have h1 : c.P.ringStep r (algebraMap c.A (c.P.fiber (r + 1)).B a) =
        algebraMap c.A (c.P.fiber r).B a := by
      rw [← hf]
      exact f.hom.commutes a
    have hid : H.S.scheme.presheaf.map (homOfLE (le_refl c.V.1)).op a = a :=
      ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_id (op c.V.1)) a
    exact h1.trans (congrArg (algebraMap c.A (c.P.fiber r).B) hid.symm)
  aug_comm := fun b ↦ by
    have hid : H.X.presheaf.map (homOfLE (le_refl c.U.1)).op ((c.P.fiber (r + 1)).augmentation b) =
        (c.P.fiber (r + 1)).augmentation b :=
      ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) _
    exact (selfEmbedding_aug_ringStep c r b).trans hid.symm

private def selfEmbedding_levelStepInv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) : c.level (r + 1) ⟶ c.level r where
  baseLE := le_rfl
  openLE := le_rfl
  ring := (selfEmbedding_ringStepEquiv c r).symm.toRingHom
  pd := by
    refine DividedPowers.IsDPMorphism.on_span _ _
      ((selfEmbedding_fiber_ideal_eq_bot c r).trans Ideal.span_empty.symm) ?_ ?_
    · intro x hx; exact (Set.notMem_empty x hx).elim
    · intro n x hx; exact (Set.notMem_empty x hx).elim
  base_comm := fun a ↦ by
    have hid : H.S.scheme.presheaf.map (homOfLE (le_refl c.V.1)).op a = a :=
      ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_id (op c.V.1)) a
    apply (selfEmbedding_ringStep_bijective c r).1
    have h1 : c.P.ringStep r ((selfEmbedding_ringStepEquiv c r).symm (algebraMap c.A (c.P.fiber r).B a)) =
        algebraMap c.A (c.P.fiber r).B a :=
      (selfEmbedding_ringStepEquiv c r).apply_symm_apply _
    have h2 : c.P.ringStep r (algebraMap c.A (c.P.fiber (r + 1)).B
        (H.S.scheme.presheaf.map (homOfLE (le_refl c.V.1)).op a)) =
        algebraMap c.A (c.P.fiber r).B a := by
      rw [hid]
      obtain ⟨f, hf⟩ := c.P.exists_fiberArrow r
      rw [← hf]
      exact f.hom.commutes a
    exact h1.trans h2.symm
  aug_comm := fun b ↦ by
    have hid : H.X.presheaf.map (homOfLE (le_refl c.U.1)).op ((c.P.fiber r).augmentation b) =
        (c.P.fiber r).augmentation b :=
      ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) _
    have h1 := selfEmbedding_aug_ringStep c r ((selfEmbedding_ringStepEquiv c r).symm b)
    have h2 : c.P.ringStep r ((selfEmbedding_ringStepEquiv c r).symm b) = b :=
      (selfEmbedding_ringStepEquiv c r).apply_symm_apply b
    rw [h2] at h1
    exact h1.symm.trans hid.symm

private theorem selfEmbedding_moduleSystem_step_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : c.P.ModuleSystem) (r : ℕ) :
    Function.Bijective (M.step r) := by
  constructor
  · intro x y hxy
    have h0 : M.step r (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [M.kernel r] at h0
    have hker : RingHom.ker (c.P.ringStep r) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp (selfEmbedding_ringStep_bijective c r).1
    rw [hker, Submodule.bot_smul] at h0
    exact sub_eq_zero.mp ((Submodule.mem_bot _).mp h0)
  · intro y
    obtain ⟨m, hm⟩ := M.proj_surjective r y
    exact ⟨M.proj (r + 1) m, (M.compat r m).trans hm⟩

private theorem selfEmbedding_moduleSystem_proj_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : c.P.ModuleSystem) (r : ℕ) :
    Function.Bijective (M.proj r) := by
  refine ⟨?_, M.proj_surjective r⟩
  intro x y hxy
  apply M.separated
  have hdown : ∀ k, M.proj k x = M.proj k y → M.proj 0 x = M.proj 0 y := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      apply ih
      rw [← M.compat k x, ← M.compat k y, hk]
  have h0 : M.proj 0 x = M.proj 0 y := hdown r hxy
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply (selfEmbedding_moduleSystem_step_bijective c M n).1
    rw [M.compat n x, M.compat n y, ih]

private theorem selfEmbedding_formStep_bijective [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : c.P.ModuleSystem) (r : ℕ) :
    Function.Bijective (M.formStep r) := by
  let re := selfEmbedding_ringStepEquiv c r
  let stepL : M.level (r + 1) →ₛₗ[re.toRingHom] M.level r :=
    { toFun := M.step r
      map_add' := (M.step r).map_add
      map_smul' := (M.step r).map_smulₛₗ }
  let eM : M.level (r + 1) ≃ₛₗ[re.toRingHom] M.level r :=
    LinearEquiv.ofBijective stepL (selfEmbedding_moduleSystem_step_bijective c M r)
  let eΩ_fwd : (c.P.fiber (r + 1)).Omega ≃ₛₗ[re.toRingHom] (c.P.fiber r).Omega :=
    let e1 := selfEmbedding_omegaEquiv c (r + 1)
    let e2 := selfEmbedding_omegaEquiv c r
    { toFun := fun ω ↦ e2.symm (e1 ω)
      invFun := fun ω ↦ e1.symm (e2 ω)
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun b ω ↦ by
        show e2.symm (e1 (b • ω)) = c.P.ringStep r b • e2.symm (e1 ω)
        rw [map_smulₛₗ]
        have haug : (selfEmbedding_augRingEquiv c (r + 1)).toRingHom b =
            (selfEmbedding_augRingEquiv c r).toRingHom (c.P.ringStep r b) :=
          (selfEmbedding_aug_ringStep c r b).symm
        rw [haug]
        apply e2.injective
        rw [LinearEquiv.apply_symm_apply, map_smulₛₗ, LinearEquiv.apply_symm_apply]
      left_inv := fun ω ↦ by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun ω ↦ by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] }
  have heΩ_d : ∀ b, eΩ_fwd ((c.P.fiber (r + 1)).d b) = (c.P.fiber r).d (c.P.ringStep r b) := by
    intro b
    apply (selfEmbedding_omegaEquiv c r).injective
    show (selfEmbedding_omegaEquiv c r) ((selfEmbedding_omegaEquiv c r).symm
      (selfEmbedding_omegaEquiv c (r + 1) ((c.P.fiber (r + 1)).d b))) = _
    rw [LinearEquiv.apply_symm_apply, selfEmbedding_omegaEquiv_d, selfEmbedding_omegaEquiv_d,
      selfEmbedding_aug_ringStep c r b]
  let fwd := tensorSemilinearAddHom stepL eΩ_fwd.toLinearMap
  let bwd := tensorSemilinearAddHom eM.symm.toLinearMap eΩ_fwd.symm.toLinearMap
  have hfwd_eq : M.formStep r = fwd := by
    apply tensor_addHom_ext_of_span (c.P.fiber (r + 1)).d (cris_d_span (c.P.fiber (r + 1)))
    intro m b
    rw [M.formStep_tmul_d r m b, tensorSemilinearAddHom_tmul]
    exact congrArg (M.step r m ⊗ₜ[(c.P.fiber r).B] ·) (heΩ_d b).symm
  rw [hfwd_eq]
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun z ↦ ?_, fun z ↦ ?_⟩
  · induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m ω =>
      rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
      exact congrArg₂ (TensorProduct.tmul _) (eM.symm_apply_apply m) (eΩ_fwd.symm_apply_apply ω)
  · induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m ω =>
      rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
      exact congrArg₂ (TensorProduct.tmul _) (eM.apply_symm_apply m) (eΩ_fwd.apply_symm_apply ω)

private def assocValue [Smooth H.f] {F : Crystal H} {M : H.X.Modules} {conn : ZariskiConnection M}
    (a : Association F M conn) (c : EmbeddedChart (selfEmbedding H)) :
    (fixedCrystal F c.toChart).value (c.P.fiber 0) ≃+ c.sections M :=
  a.value c

private theorem assocValue_scalar [Smooth H.f] {F : Crystal H} {M : H.X.Modules}
    {conn : ZariskiConnection M} (a : Association F M conn)
    (c : EmbeddedChart (selfEmbedding H)) (b : (c.P.fiber 0).B) (m) :
    assocValue a c (b • m) = (c.P.fiber 0).augmentation b • assocValue a c m :=
  a.laws.scalar c b m

private def selfEmbedding_compAug [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) :
    c.P.CompletedRing →+* c.base.R :=
  (c.P.fiber 0).augmentation.toRingHom.comp (c.P.scalarProjection 0)

private theorem selfEmbedding_ringStep_scalarProjection [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (a : c.P.CompletedRing) :
    c.P.ringStep r (c.P.scalarProjection (r + 1) a) = c.P.scalarProjection r a := by
  rw [c.P.scalarProjection_apply (r + 1) a, c.P.scalarProjection_apply r a]
  exact c.P.filtration.compat (c.P.completionEquiv a) (Nat.le_succ (r + 1))

private theorem selfEmbedding_aug_scalarProjection [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (a : c.P.CompletedRing) :
    (c.P.fiber r).augmentation (c.P.scalarProjection r a) = selfEmbedding_compAug c a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← selfEmbedding_aug_ringStep c r (c.P.scalarProjection (r + 1) a),
      selfEmbedding_ringStep_scalarProjection c r a, ih]

private theorem selfEmbedding_compAug_toCompletion [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (p : c.P.P) :
    selfEmbedding_compAug c (c.P.toCompletion p) = c.P.π p := by
  show (c.P.fiber 0).augmentation (c.P.scalarProjection 0 (c.P.toCompletion p)) = c.P.π p
  rw [c.P.scalarProjection_toCompletion 0 p, selfEmbedding_aug_parameterMap c 0 p]

private def SelfCompMod [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) :=
  c.sections M

private instance instSelfCompModAddCommGroup [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) : AddCommGroup (SelfCompMod c M) :=
  inferInstanceAs (AddCommGroup (c.sections M))

private instance instSelfCompModModuleA [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) : Module c.A (SelfCompMod c M) :=
  Module.compHom (c.sections M) (algebraMap c.A c.base.R)

private instance instSelfCompModModuleComp [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) :
    Module c.P.CompletedRing (SelfCompMod c M) :=
  Module.compHom (c.sections M) (selfEmbedding_compAug c)

private def toCompMod [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) :
    c.sections M ≃+ SelfCompMod c M :=
  AddEquiv.refl _

private def SelfLevelMod [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) (_ : ℕ)
    (M : H.X.Modules) :=
  c.sections M

private instance instSelfLevelModAddCommGroup [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (M : H.X.Modules) :
    AddCommGroup (SelfLevelMod c r M) :=
  inferInstanceAs (AddCommGroup (c.sections M))

private instance instSelfLevelModModule [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (r : ℕ) (M : H.X.Modules) :
    Module (c.P.fiber r).B (SelfLevelMod c r M) :=
  Module.compHom (c.sections M) (c.P.fiber r).augmentation.toRingHom

private def toLevelMod [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) (r : ℕ)
    (M : H.X.Modules) : c.sections M ≃+ SelfLevelMod c r M :=
  AddEquiv.refl _

private def selfEmbedding_moduleSystem [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) : c.P.ModuleSystem where
  limit := ModuleCat.of c.A (SelfCompMod c M)
  scalars := inferInstanceAs (Module c.P.CompletedRing (SelfCompMod c M))
  base_smul a m := by
    change toCompMod c M (algebraMap c.A c.base.R a • (toCompMod c M).symm m) =
      toCompMod c M (selfEmbedding_compAug c (c.P.toCompletion (algebraMap c.A c.P.P a)) •
        (toCompMod c M).symm m)
    rw [selfEmbedding_compAug_toCompletion c (algebraMap c.A c.P.P a), c.P.π.commutes a]
  level r := ModuleCat.of (c.P.fiber r).B (SelfLevelMod c r M)
  proj r :=
    { toFun := fun m ↦ toLevelMod c r M ((toCompMod c M).symm m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a m ↦ by
        change toLevelMod c r M (selfEmbedding_compAug c a • (toCompMod c M).symm m) =
          toLevelMod c r M ((c.P.fiber r).augmentation (c.P.scalarProjection r a) •
            (toCompMod c M).symm m)
        rw [selfEmbedding_aug_scalarProjection c r a] }
  proj_surjective _ := Function.surjective_id
  step r :=
    { toFun := fun m ↦ toLevelMod c r M ((toLevelMod c (r + 1) M).symm m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b m ↦ by
        change toLevelMod c r M ((c.P.fiber (r + 1)).augmentation b •
            (toLevelMod c (r + 1) M).symm m) =
          toLevelMod c r M ((c.P.fiber r).augmentation (c.P.ringStep r b) •
            (toLevelMod c (r + 1) M).symm m)
        rw [selfEmbedding_aug_ringStep c r b] }
  compat _ _ := rfl
  kernel r m := by
    have hker : RingHom.ker (c.P.ringStep r) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot (c.P.ringStep r)).mp (selfEmbedding_ringStep_bijective c r).1
    rw [hker, Submodule.bot_smul, Submodule.mem_bot]
    rfl
  lift x hx := ⟨toCompMod c M ((toLevelMod c 0 M).symm (x 0)), fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => exact ih.trans (hx r).symm⟩
  separated _ _ h := h 0

private def selfEmbedding_transport [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (r : ℕ) :
    c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R →+
      SelfLevelMod c r M ⊗[(c.P.fiber r).B] (c.P.fiber r).Omega :=
  let aug := selfEmbedding_augRingEquiv c r
  let id_inv : c.sections M →ₛₗ[aug.symm.toRingHom] SelfLevelMod c r M :=
    { toFun := fun m ↦ toLevelMod c r M m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun x m ↦ by
        change toLevelMod c r M (x • m) = toLevelMod c r M (aug (aug.symm x) • m)
        rw [aug.apply_symm_apply x] }
  tensorSemilinearAddHom id_inv (selfEmbedding_omegaEquiv c r).symm.toLinearMap

private def selfEmbedding_transport_inv [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (r : ℕ) :
    SelfLevelMod c r M ⊗[(c.P.fiber r).B] (c.P.fiber r).Omega →+
      c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R :=
  let aug := selfEmbedding_augRingEquiv c r
  let id_fwd : SelfLevelMod c r M →ₛₗ[aug.toRingHom] c.sections M :=
    { toFun := fun m ↦ (toLevelMod c r M).symm m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  tensorSemilinearAddHom id_fwd (selfEmbedding_omegaEquiv c r).toLinearMap

private theorem selfEmbedding_transport_tmul_D [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (r : ℕ) (m : c.sections M) (x : c.base.R) :
    selfEmbedding_transport c M r (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x) =
      toLevelMod c r M m ⊗ₜ[(c.P.fiber r).B]
        (c.P.fiber r).d ((selfEmbedding_augRingEquiv c r).symm x) := by
  exact (tensorSemilinearAddHom_tmul _ _ m _).trans
    (congrArg (toLevelMod c r M m ⊗ₜ[(c.P.fiber r).B] ·)
      (selfEmbedding_omegaEquiv_symm_D c r x))

private theorem selfEmbedding_transport_inv_tmul_d [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) (r : ℕ)
    (m : SelfLevelMod c r M) (b : (c.P.fiber r).B) :
    selfEmbedding_transport_inv c M r (m ⊗ₜ[(c.P.fiber r).B] (c.P.fiber r).d b) =
      (toLevelMod c r M).symm m ⊗ₜ[c.base.R]
        KaehlerDifferential.D c.A c.base.R ((c.P.fiber r).augmentation b) := by
  exact (tensorSemilinearAddHom_tmul _ _ m _).trans
    (congrArg ((toLevelMod c r M).symm m ⊗ₜ[c.base.R] ·) (selfEmbedding_omegaEquiv_d c r b))

private theorem selfEmbedding_transport_left_inv [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (r : ℕ) (z : c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R) :
    selfEmbedding_transport_inv c M r (selfEmbedding_transport c M r z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m ω =>
    exact (congrArg (selfEmbedding_transport_inv c M r) (tensorSemilinearAddHom_tmul _ _ m ω)).trans
      ((tensorSemilinearAddHom_tmul _ _ _ _).trans
        (congrArg (m ⊗ₜ[c.base.R] ·) ((selfEmbedding_omegaEquiv c r).apply_symm_apply ω)))

private theorem selfEmbedding_transport_right_inv [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) (r : ℕ)
    (z : SelfLevelMod c r M ⊗[(c.P.fiber r).B] (c.P.fiber r).Omega) :
    selfEmbedding_transport c M r (selfEmbedding_transport_inv c M r z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m ω =>
    exact (congrArg (selfEmbedding_transport c M r) (tensorSemilinearAddHom_tmul _ _ m ω)).trans
      ((tensorSemilinearAddHom_tmul _ _ _ _).trans
        (congrArg (m ⊗ₜ[(c.P.fiber r).B] ·) ((selfEmbedding_omegaEquiv c r).symm_apply_apply ω)))

private theorem selfEmbedding_transport_smul [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (r : ℕ) (b : (c.P.fiber r).B)
    (z : c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R) :
    selfEmbedding_transport c M r ((c.P.fiber r).augmentation b • z) =
      b • selfEmbedding_transport c M r z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul m ω =>
    rw [TensorProduct.smul_tmul', selfEmbedding_transport, tensorSemilinearAddHom_tmul,
      tensorSemilinearAddHom_tmul, TensorProduct.smul_tmul']
    rfl

private def selfEmbedding_connection [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (M : H.X.Modules) (conn : ZariskiConnection M) :
    Masullo.Connection (selfEmbedding_moduleSystem c M) where
  eval r :=
    ((selfEmbedding_transport c M r).comp (conn.nabla c.toChart).toAddMonoidHom).comp
      (toCompMod c M).symm.toAddMonoidHom
  compat r m := by
    let MS := selfEmbedding_moduleSystem c M
    have hcomp : (MS.formStep r).comp (selfEmbedding_transport c M (r + 1)) =
        selfEmbedding_transport c M r := by
      apply tensor_addHom_ext_of_span (KaehlerDifferential.D c.A c.base.R)
        (KaehlerDifferential.span_range_derivation c.A c.base.R)
      intro n x
      show MS.formStep r (selfEmbedding_transport c M (r + 1)
          (n ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x)) =
        selfEmbedding_transport c M r (n ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x)
      rw [selfEmbedding_transport_tmul_D, selfEmbedding_transport_tmul_D]
      have hf := MS.formStep_tmul_d r (toLevelMod c (r + 1) M n)
        ((selfEmbedding_augRingEquiv c (r + 1)).symm x)
      refine hf.trans ?_
      refine congrArg (toLevelMod c r M n ⊗ₜ[(c.P.fiber r).B] ·) ?_
      refine congrArg (c.P.fiber r).d ?_
      apply (selfEmbedding_augRingEquiv c r).injective
      show (c.P.fiber r).augmentation (c.P.ringStep r ((selfEmbedding_augRingEquiv c (r + 1)).symm x)) =
        (selfEmbedding_augRingEquiv c r) ((selfEmbedding_augRingEquiv c r).symm x)
      rw [selfEmbedding_aug_ringStep c r, (selfEmbedding_augRingEquiv c r).apply_symm_apply]
      exact (selfEmbedding_augRingEquiv c (r + 1)).apply_symm_apply x
    exact DFunLike.congr_fun hcomp (conn.nabla c.toChart ((toCompMod c M).symm m))
  continuous r := ⟨r, fun m hm ↦ by
    have hm0 : (toCompMod c M).symm m = 0 := hm
    show selfEmbedding_transport c M r (conn.nabla c.toChart ((toCompMod c M).symm m)) = 0
    rw [hm0, map_zero, map_zero]⟩
  leibniz r a m := by
    show selfEmbedding_transport c M r
      (conn.nabla c.toChart (selfEmbedding_compAug c a • (toCompMod c M).symm m)) = _
    rw [← selfEmbedding_aug_scalarProjection c r a, (conn.nabla c.toChart).leibniz, map_add,
      selfEmbedding_transport_tmul_D, selfEmbedding_transport_smul, add_comm]
    congr 1
    exact congrArg (toLevelMod c r M ((toCompMod c M).symm m) ⊗ₜ[(c.P.fiber r).B] ·)
      (congrArg (c.P.fiber r).d
        ((selfEmbedding_augRingEquiv c r).symm_apply_apply (c.P.scalarProjection r a)))

private theorem selfEmbedding_connection_cartesian [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (M : H.X.Modules) (conn : ZariskiConnection M) :
    (selfEmbedding_connection c M conn).IsCartesian := by
  intro r
  refine ⟨{ toAddMonoidHom :=
              ((selfEmbedding_transport c M r).comp (conn.nabla c.toChart).toAddMonoidHom).comp
                (toLevelMod c r M).symm.toAddMonoidHom
            leibniz' := fun b m ↦ by
              show selfEmbedding_transport c M r
                (conn.nabla c.toChart ((c.P.fiber r).augmentation b • (toLevelMod c r M).symm m)) = _
              rw [(conn.nabla c.toChart).leibniz, map_add, selfEmbedding_transport_tmul_D,
                selfEmbedding_transport_smul]
              congr 1
              exact congrArg (m ⊗ₜ[(c.P.fiber r).B] ·)
                (congrArg (c.P.fiber r).d ((selfEmbedding_augRingEquiv c r).symm_apply_apply b)) },
    fun _ ↦ rfl⟩

private theorem selfEmbedding_frame_etale_base [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame) :
    letI := (MvPolynomial.aeval (R := c.A) (fun j ↦ c.P.π (q.coord j))).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin q.dim) c.A) c.base.R := by
  let : Algebra (MvPolynomial (Fin q.dim) c.A) c.P.P :=
    (MvPolynomial.aeval (R := c.A) q.coord).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin q.dim) c.A) c.P.P := q.etale
  let : Algebra (MvPolynomial (Fin q.dim) c.A) c.base.R :=
    (MvPolynomial.aeval (R := c.A) (fun j ↦ c.P.π (q.coord j))).toRingHom.toAlgebra
  let eπ : c.P.P ≃ₐ[c.A] c.base.R := AlgEquiv.ofBijective c.P.π (selfEmbedding_pi_bijective c)
  have hcomm : eπ.toRingHom.comp (MvPolynomial.aeval (R := c.A) q.coord).toRingHom =
      (MvPolynomial.aeval (R := c.A) (fun j ↦ c.P.π (q.coord j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show c.P.π (MvPolynomial.aeval (R := c.A) q.coord (MvPolynomial.C a)) =
        MvPolynomial.aeval (R := c.A) (fun j ↦ c.P.π (q.coord j)) (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, c.P.π.commutes a]
    · intro j
      show c.P.π (MvPolynomial.aeval (R := c.A) q.coord (MvPolynomial.X j)) =
        MvPolynomial.aeval (R := c.A) (fun j ↦ c.P.π (q.coord j)) (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  let e' : c.P.P ≃ₐ[MvPolynomial (Fin q.dim) c.A] c.base.R :=
    AlgEquiv.ofCommutes eπ.toRingEquiv (fun p ↦ RingHom.congr_fun hcomm p)
  exact Algebra.Etale.of_equiv e'

private theorem selfEmbedding_connection_component_eq [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame) (M : H.X.Modules)
    (conn : ZariskiConnection M)
    {θ : Fin q.dim → (c.sections M →+ c.sections M)}
    (hθ : InCoordinates conn c.toChart (fun j ↦ c.P.π (q.coord j)) θ) (j : Fin q.dim)
    (m : (selfEmbedding_moduleSystem c M).limit) :
    (toCompMod c M).symm ((selfEmbedding_connection c M conn).component q j m) =
      θ j ((toCompMod c M).symm m) := by
  have ht := selfEmbedding_frame_etale_base c q
  let θL : Fin q.dim → (selfEmbedding_moduleSystem c M).limit →ₗ[c.A]
      (selfEmbedding_moduleSystem c M).limit := fun i ↦
    { toFun := fun x ↦ toCompMod c M (θ i ((toCompMod c M).symm x))
      map_add' := fun x y ↦ congrArg (toCompMod c M) (map_add (θ i) _ _)
      map_smul' := fun a x ↦ by
        apply (toCompMod c M).symm.injective
        show θ i (algebraMap c.A c.base.R a • (toCompMod c M).symm x) =
          algebraMap c.A c.base.R a • θ i ((toCompMod c M).symm x)
        rw [inCoordinates_eq conn c.toChart _ ht hθ i, inCoordinates_eq conn c.toChart _ ht hθ i,
          (conn.nabla c.toChart).leibniz, (KaehlerDifferential.D c.A c.base.R).map_algebraMap,
          TensorProduct.tmul_zero, add_zero, map_smul, map_smul] }
  have huniq : (selfEmbedding_connection c M conn).component q = θL :=
    ((selfEmbedding_connection c M conn).existsUnique_components q).unique
      ((selfEmbedding_connection c M conn).existsUnique_components q).exists.choose_spec
      ⟨fun i r ↦ ⟨r, fun x hx ↦ by
        have hx0 : (toCompMod c M).symm x = 0 := hx
        change toLevelMod c r M (θ i ((toCompMod c M).symm x)) = 0
        rw [hx0, map_zero, map_zero]⟩,
       fun r x ↦ by
         show selfEmbedding_transport c M r (conn.nabla c.toChart ((toCompMod c M).symm x)) = _
         rw [hθ ((toCompMod c M).symm x), map_sum]
         refine Finset.sum_congr rfl fun i _ ↦ ?_
         rw [selfEmbedding_transport_tmul_D]
         refine congrArg (toLevelMod c r M (θ i ((toCompMod c M).symm x)) ⊗ₜ[(c.P.fiber r).B] ·) ?_
         refine congrArg (c.P.fiber r).d ?_
         apply (selfEmbedding_augRingEquiv c r).injective
         rw [(selfEmbedding_augRingEquiv c r).apply_symm_apply]
         exact (selfEmbedding_aug_parameterMap c r (q.coord i)).symm⟩
  exact congrArg (toCompMod c M).symm (DFunLike.congr_fun (congrFun huniq j) m)

private def selfEmbedding_globalMIC [Smooth H.f] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn) (hi : Integrable conn) :
    GlobalMIC (selfEmbedding H) where
  mic c q :=
    { system := selfEmbedding_moduleSystem c M
      connection := selfEmbedding_connection c M conn
      cartesian := selfEmbedding_connection_cartesian c M conn
      integrable := by
        rw [(selfEmbedding_connection c M conn).isIntegrable_iff_commute q]
        have ht := selfEmbedding_frame_etale_base c q
        obtain ⟨θ, hθ, hcomm⟩ := hi c.toChart q.dim (fun j ↦ c.P.π (q.coord j)) ht
        intro i j m
        apply (toCompMod c M).symm.injective
        rw [selfEmbedding_connection_component_eq c q M conn hθ i,
          selfEmbedding_connection_component_eq c q M conn hθ j,
          selfEmbedding_connection_component_eq c q M conn hθ j,
          selfEmbedding_connection_component_eq c q M conn hθ i]
        exact hcomm i j ((toCompMod c M).symm m)
      quasiNilpotent := by
        refine ⟨selfEmbedding_connection_cartesian c M conn, fun m r j ↦ ?_⟩
        have ht := selfEmbedding_frame_etale_base c q
        obtain ⟨θ, hθ, hnil⟩ := hqn c.toChart q.dim (fun j ↦ c.P.π (q.coord j)) ht
        obtain ⟨k₀, hk₀⟩ := hnil ⟨r + 1, Nat.succ_pos r⟩ j ((toCompMod c M).symm m)
        refine ⟨k₀, fun k hk ↦ ?_⟩
        have hiter : ∀ n (x : (selfEmbedding_moduleSystem c M).limit),
            (toCompMod c M).symm (((selfEmbedding_connection c M conn).component q j)^[n] x) =
            (θ j)^[n] ((toCompMod c M).symm x) := by
          intro n
          induction n with
          | zero => intro x; rfl
          | succ n ih =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              selfEmbedding_connection_component_eq c q M conn hθ j, ih x]
        obtain ⟨y, hy⟩ := hk₀ k hk
        refine ⟨toLevelMod c r M y, ?_⟩
        exact congrArg (toLevelMod c r M) ((hiter k m).trans hy) }
  res {a b} _ _ r f _ :=
    { toFun := fun m ↦ toLevelMod a r M (M.val.map (homOfLE f.openLE).op ((toLevelMod b r M).symm m))
      map_add' := fun x y ↦ congrArg (toLevelMod a r M) (map_add _ _ _)
      map_smul' := fun x m ↦ by
        apply (toLevelMod a r M).symm.injective
        have haug : (a.P.fiber r).augmentation (f.ring x) =
            H.X.presheaf.map (homOfLE f.openLE).op ((b.P.fiber r).augmentation x) := f.aug_comm x
        show M.val.map (homOfLE f.openLE).op
            ((b.P.fiber r).augmentation x • (toLevelMod b r M).symm m) =
          (a.P.fiber r).augmentation (f.ring x) •
            (show a.sections M from M.val.map (homOfLE f.openLE).op ((toLevelMod b r M).symm m))
        rw [haug]
        exact M.map_smul (homOfLE f.openLE) ((b.P.fiber r).augmentation x) ((toLevelMod b r M).symm m) }
  identity a _ r _ m := by
    apply (toLevelMod a r M).symm.injective
    show M.val.map (𝟙 (op a.U.1)) ((toLevelMod a r M).symm m) = (toLevelMod a r M).symm m
    rw [M.val.map_id]; rfl
  compose {a b c} _ _ _ r f g _ _ _ m := by
    apply (toLevelMod a r M).symm.injective
    show M.val.map (homOfLE (f.openLE.trans g.openLE)).op ((toLevelMod c r M).symm m) =
      M.val.map (homOfLE f.openLE).op (M.val.map (homOfLE g.openLE).op ((toLevelMod c r M).symm m))
    exact ConcreteCategory.congr_hom
      (M.val.map_comp (homOfLE g.openLE).op (homOfLE f.openLE).op) ((toLevelMod c r M).symm m)
  baseChange {a b} _ _ r f _ := by
    let : Algebra (b.P.fiber r).B (a.P.fiber r).B := f.ring.toAlgebra
    have : M.IsQuasicoherent := hM
    let hopen : a.U.1 ≤ b.U.1 := f.openLE
    let fR : (b.P.fiber r).B →+* (a.P.fiber r).B := f.ring
    let resR : b.base.R →+* a.base.R := (H.X.presheaf.map (homOfLE hopen).op).hom
    let : Algebra b.base.R a.base.R := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.algebraOfLE H.X hopen
    let eQC : a.base.R ⊗[b.base.R] b.sections M ≃ₗ[a.base.R] a.sections M :=
      Stacks.AlgebraicGeometry.QuasicoherentBaseChange.baseChangeEquiv M a.U.2 b.U.2 hopen
    let ea := selfEmbedding_augRingEquiv a r
    let eb := selfEmbedding_augRingEquiv b r
    have hcomm : ∀ x : (b.P.fiber r).B, ea (fR x) = resR (eb x) := f.aug_comm
    let eaL : (a.P.fiber r).B →ₛₗ[eb.toRingHom] a.base.R :=
      { toFun := fun x ↦ ea x
        map_add' := ea.map_add
        map_smul' := fun x y ↦ by
          change ea (fR x * y) = resR (eb x) * ea y
          rw [ea.map_mul, hcomm x] }
    let idbL : SelfLevelMod b r M →ₛₗ[eb.toRingHom] b.sections M :=
      { toFun := fun m ↦ (toLevelMod b r M).symm m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eaInvL : a.base.R →ₛₗ[eb.symm.toRingHom] (a.P.fiber r).B :=
      { toFun := fun x ↦ ea.symm x
        map_add' := ea.symm.map_add
        map_smul' := fun x y ↦ by
          apply ea.injective
          change ea (ea.symm (resR x * y)) = ea (fR (eb.symm x) * ea.symm y)
          rw [ea.apply_symm_apply, ea.map_mul, hcomm, eb.apply_symm_apply, ea.apply_symm_apply] }
    let idbInvL : b.sections M →ₛₗ[eb.symm.toRingHom] SelfLevelMod b r M :=
      { toFun := fun m ↦ toLevelMod b r M m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun x m ↦ by
          change toLevelMod b r M (x • m) = toLevelMod b r M (eb (eb.symm x) • m)
          rw [eb.apply_symm_apply x] }
    let fwdT := tensorSemilinearAddHom eaL idbL
    let bwdT := tensorSemilinearAddHom eaInvL idbInvL
    let e : (a.P.fiber r).B ⊗[(b.P.fiber r).B] SelfLevelMod b r M ≃ₗ[(a.P.fiber r).B]
        SelfLevelMod a r M :=
      { toFun := fun z ↦ toLevelMod a r M (eQC (fwdT z))
        invFun := fun y ↦ bwdT (eQC.symm ((toLevelMod a r M).symm y))
        map_add' := fun x y ↦ by
          show toLevelMod a r M (eQC (fwdT (x + y))) =
            toLevelMod a r M (eQC (fwdT x)) + toLevelMod a r M (eQC (fwdT y))
          rw [map_add, map_add, map_add]
        map_smul' := fun x z ↦ by
          induction z using TensorProduct.inductionOn with
          | add u v hu hv =>
            rw [smul_add, map_add, map_add, map_add, map_add, map_add, map_add, smul_add]
            exact congrArg₂ HAdd.hAdd hu hv
          | tmul y m =>
            rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply]
            apply (toLevelMod a r M).symm.injective
            show eQC (fwdT ((x * y) ⊗ₜ[(b.P.fiber r).B] m)) =
              ea x • eQC (fwdT (y ⊗ₜ[(b.P.fiber r).B] m))
            rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
            change eQC (ea (x * y) ⊗ₜ[b.base.R] (toLevelMod b r M).symm m) =
              ea x • eQC (ea y ⊗ₜ[b.base.R] (toLevelMod b r M).symm m)
            rw [ea.map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul', eQC.map_smul]
        left_inv := fun z ↦ by
          dsimp only
          rw [(toLevelMod a r M).symm_apply_apply, eQC.symm_apply_apply]
          induction z using TensorProduct.inductionOn with
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | tmul x m =>
            rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
            exact congrArg (· ⊗ₜ[(b.P.fiber r).B] m) (ea.symm_apply_apply x)
        right_inv := fun y ↦ by
          dsimp only
          have hinv : ∀ u : a.base.R ⊗[b.base.R] b.sections M, fwdT (bwdT u) = u := by
            intro u
            induction u using TensorProduct.inductionOn with
            | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
            | tmul x m =>
              rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
              exact congrArg (· ⊗ₜ[b.base.R] m) (ea.apply_symm_apply x)
          rw [hinv, eQC.apply_symm_apply, (toLevelMod a r M).apply_symm_apply] }
    refine ⟨e, fun m ↦ ?_⟩
    apply (toLevelMod a r M).symm.injective
    show eQC (ea 1 ⊗ₜ[b.base.R] (toLevelMod b r M).symm m) =
      M.val.map (homOfLE hopen).op ((toLevelMod b r M).symm m)
    rw [ea.map_one]
    exact Stacks.AlgebraicGeometry.QuasicoherentBaseChange.baseChangeEquiv_one_tmul M a.U.2 b.U.2 hopen
      ((toLevelMod b r M).symm m)
  reduction _ _ _ _ _ _ _ _ := rfl
  horizontal {a b} _ _ r f _ := by
    have hU : a.U.1 ≤ b.U.1 := f.openLE
    have hV : a.V.1 ≤ b.V.1 := f.baseLE
    obtain ⟨e, he_gen, he_conn⟩ := conn.laws.restrict hU hV
    let t := (selfEmbedding_transport a M r).comp (e.comp (selfEmbedding_transport_inv b M r))
    refine ⟨t, fun m z ↦ ?_, fun m m' hm' ↦ ?_⟩
    · let m0 : SelfLevelMod b r M := m
      have haug : (a.P.fiber r).augmentation (f.ring z) =
          H.X.presheaf.map (homOfLE hU).op ((b.P.fiber r).augmentation z) := f.aug_comm z
      show selfEmbedding_transport a M r (e (selfEmbedding_transport_inv b M r
        (m0 ⊗ₜ[(b.P.fiber r).B] (b.P.fiber r).d z))) = _
      rw [selfEmbedding_transport_inv_tmul_d, he_gen, ← haug,
        selfEmbedding_transport_tmul_D]
      exact congrArg (_ ⊗ₜ[(a.P.fiber r).B] ·)
        (congrArg (a.P.fiber r).d ((selfEmbedding_augRingEquiv a r).symm_apply_apply (f.ring z)))
    · let m0 : SelfCompMod b M := m
      let m0' : SelfCompMod a M := m'
      have hm'' : M.val.map (homOfLE hU).op ((toCompMod b M).symm m0) =
          (toCompMod a M).symm m0' := congrArg (toLevelMod a r M).symm hm'
      show selfEmbedding_transport a M r (e (selfEmbedding_transport_inv b M r
        (selfEmbedding_transport b M r (conn.nabla b.toChart ((toCompMod b M).symm m0))))) =
        selfEmbedding_transport a M r (conn.nabla a.toChart ((toCompMod a M).symm m0'))
      rw [selfEmbedding_transport_left_inv, he_conn]
      exact congrArg (fun x ↦ selfEmbedding_transport a M r (conn.nabla a.toChart x)) hm''

private theorem selfEmbedding_hom_ext [Smooth H.f] {a b : EmbeddedChart (selfEmbedding H)}
    (f g : a.level 0 ⟶ b.level 0) : f = g := by
  apply Masullo.GlobalCris.Hom.ext
  ext x
  apply (selfEmbedding_aug_bijective a 0).1
  exact (f.aug_comm x).trans (g.aug_comm x).symm

private theorem selfEmbedding_openLE [Smooth H.f] {a b : EmbeddedChart (selfEmbedding H)} {r s : ℕ}
    (f : a.level r ⟶ b.level s) : a.U.1 ≤ b.U.1 := f.openLE

private def selfEmbedding_levelHom [Smooth H.f] (a b : EmbeddedChart (selfEmbedding H))
    (hV : a.V.1 ≤ b.V.1) (hU : a.U.1 ≤ b.U.1) : a.level 0 ⟶ b.level 0 :=
  let ea := selfEmbedding_augRingEquiv a 0
  let eb := selfEmbedding_augRingEquiv b 0
  let ringMap : (b.P.fiber 0).B →+* (a.P.fiber 0).B :=
    ea.symm.toRingHom.comp ((H.X.presheaf.map (homOfLE hU).op).hom.comp eb.toRingHom)
  { baseLE := hV
    openLE := hU
    ring := ringMap
    pd := by
      have hpd : (b.P.fiber 0).B.dividedPowers.IsDPMorphism (a.P.fiber 0).B.dividedPowers ringMap := by
        rw [DividedPowers.isDPMorphism_iff]
        refine ⟨by rw [selfEmbedding_fiber_ideal_eq_bot b 0, Ideal.map_bot]; exact bot_le,
          fun n hn x hx ↦ ?_⟩
        rw [selfEmbedding_fiber_ideal_eq_bot b 0, Ideal.mem_bot] at hx
        subst hx
        rw [map_zero, DividedPowers.dpow_eval_zero _ hn, DividedPowers.dpow_eval_zero _ hn, map_zero]
      exact hpd
    base_comm := fun s ↦ by
      let s' : Γ(H.S.scheme, b.V.1) := s
      apply ea.injective
      have hL : ea (ringMap (algebraMap b.A (b.P.fiber 0).B s')) =
          (H.X.presheaf.map (homOfLE hU).op).hom ((H.f.appLE b.V.1 b.U.1 b.over).hom s') := by
        have h1 : (b.P.fiber 0).augmentation (algebraMap b.A (b.P.fiber 0).B s') =
            (H.f.appLE b.V.1 b.U.1 b.over).hom s' := (b.P.fiber 0).augmentation.commutes s'
        exact (ea.apply_symm_apply _).trans
          (congrArg (H.X.presheaf.map (homOfLE hU).op).hom h1)
      have hR : (a.P.fiber 0).augmentation (algebraMap a.A (a.P.fiber 0).B
            ((H.S.scheme.presheaf.map (homOfLE hV).op).hom s')) =
          (H.f.appLE a.V.1 a.U.1 a.over).hom ((H.S.scheme.presheaf.map (homOfLE hV).op).hom s') :=
        (a.P.fiber 0).augmentation.commutes _
      have h1 := ConcreteCategory.congr_hom (H.f.appLE_map b.over (homOfLE hU).op) s'
      have h2 := ConcreteCategory.congr_hom (H.f.map_appLE a.over (homOfLE hV).op) s'
      exact hL.trans ((h1.trans h2.symm).trans hR.symm)
    aug_comm := fun x ↦ by
      let x' : (b.P.fiber 0).B := x
      exact ea.apply_symm_apply ((H.X.presheaf.map (homOfLE hU).op).hom (eb x')) }

private def selfEmbedding_basicChart [Smooth H.f] (c : EmbeddedChart (selfEmbedding H))
    (g : Γ(H.X, c.U.1)) : EmbeddedChart (selfEmbedding H) :=
  have hU : IsAffineOpen (H.X.basicOpen g) := c.U.2.basicOpen g
  let U : H.X.affineOpens := ⟨H.X.basicOpen g, hU⟩
  let over : U.1 ≤ H.f ⁻¹ᵁ c.V.1 := (H.X.basicOpen_le g).trans c.over
  let ch : Chart H := ⟨c.V, U, over⟩
  have hsm : Algebra.Smooth ch.A ch.base.R := H.f.smooth_appLE c.V.2 hU over
  let P : CrystalPresentation ch.base :=
    { P := ch.base.R
      ring := inferInstance
      algebra := ch.base.alg
      smooth := hsm
      π := AlgHom.id ch.A ch.base.R
      surjective := Function.surjective_id }
  { toChart := ch
    P := P
    ambient := hU.fromSpec
    ambientOpen := IsAffineOpen.isOpenImmersion_fromSpec hU
    overBase := (AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 hU over).symm
    square := by
      have hid : CommRingCat.ofHom P.π.toRingHom = 𝟙 (CommRingCat.of ch.base.R) := rfl
      have hfst : Spec.map (CommRingCat.ofHom P.π.toRingHom) = 𝟙 (Spec (CommRingCat.of ch.base.R)) := by
        rw [hid, Spec.map_id]
      have : IsIso (Spec.map (CommRingCat.ofHom P.π.toRingHom)) := by rw [hfst]; infer_instance
      have : IsIso (selfEmbedding H).j := inferInstanceAs (IsIso (𝟙 H.X))
      exact IsPullback.of_horiz_isIso ⟨by
        rw [hfst]
        exact (Category.id_comp hU.fromSpec).trans (Category.comp_id hU.fromSpec).symm⟩
    finiteType := inferInstance }

private theorem selfEmbedding_basicChart_frame_mul [Smooth H.f]
    (c : EmbeddedChart (selfEmbedding H)) (g h : Γ(H.X, c.U.1))
    (q : (selfEmbedding_basicChart c g).P.Frame) :
    Nonempty (selfEmbedding_basicChart c (g * h)).P.Frame := by
  let cg := selfEmbedding_basicChart c g
  let cgh := selfEmbedding_basicChart c (g * h)
  have hle : cgh.U.1 ≤ cg.U.1 := by
    change H.X.basicOpen (g * h) ≤ H.X.basicOpen g
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  let res : cg.P.P →+* cgh.P.P := (H.X.presheaf.map (homOfLE hle).op).hom
  let hres : cg.P.P := (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g)).op).hom h
  have hbo : cgh.U.1 = H.X.basicOpen hres := by
    change H.X.basicOpen (g * h) = H.X.basicOpen hres
    rw [Scheme.basicOpen_res, Scheme.basicOpen_mul]
  let : Algebra cg.P.P cgh.P.P := res.toAlgebra
  have hloc : IsLocalization.Away hres cgh.P.P :=
    cg.U.2.isLocalization_of_eq_basicOpen hres (homOfLE hle) hbo
  have : Algebra.Etale cg.P.P cgh.P.P := Algebra.Etale.of_isLocalizationAway hres
  let : Algebra cg.A cgh.P.P := cgh.P.algebra
  let : Algebra (MvPolynomial (Fin q.dim) cg.A) cg.P.P := (MvPolynomial.aeval (R := cg.A) q.coord).toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin q.dim) cg.A) cg.P.P := q.etale
  let t : Fin q.dim → cgh.P.P := fun i ↦ res (q.coord i)
  let : Algebra (MvPolynomial (Fin q.dim) cg.A) cgh.P.P := (MvPolynomial.aeval (R := cg.A) t).toAlgebra
  have htower : IsScalarTower (MvPolynomial (Fin q.dim) cg.A) cg.P.P cgh.P.P :=
    IsScalarTower.of_algebraMap_eq fun p ↦ by
      have hcomm : res.comp (MvPolynomial.aeval (R := cg.A) q.coord).toRingHom =
          (MvPolynomial.aeval (R := cg.A) t).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          have hL : (res.comp (MvPolynomial.aeval (R := cg.A) q.coord).toRingHom) (MvPolynomial.C a) =
              res (algebraMap cg.A cg.P.P a) :=
            congrArg res (MvPolynomial.aeval_C (R := cg.A) q.coord a)
          have hR : (MvPolynomial.aeval (R := cg.A) t).toRingHom (MvPolynomial.C a) =
              algebraMap cg.A cgh.P.P a :=
            MvPolynomial.aeval_C (R := cg.A) t a
          exact hL.trans ((ConcreteCategory.congr_hom
            (H.f.appLE_map cg.over (homOfLE hle).op) a).trans hR.symm)
        · intro i
          exact (congrArg res (MvPolynomial.aeval_X (R := cg.A) q.coord i)).trans
            (MvPolynomial.aeval_X (R := cg.A) t i).symm
      exact (RingHom.congr_fun hcomm p).symm
  exact ⟨⟨q.dim, t, Algebra.Etale.comp (MvPolynomial (Fin q.dim) cg.A) cg.P.P cgh.P.P⟩⟩

private def levelRes {E : Embedding H} (F : Crystal H) {a b : EmbeddedChart E} {r s : ℕ}
    (f : a.level r ⟶ b.level s) :
    (fixedCrystal F b.toChart).value (b.P.fiber s) →ₛₗ[(show (b.P.fiber s).B →+* (a.P.fiber r).B from f.ring)]
      (fixedCrystal F a.toChart).value (a.P.fiber r) where
  toFun m := ((coefficients H).obj F).map f.op m
  map_add' := map_add _
  map_smul' x m := ((coefficients H).obj F).map_smul f.op x m

private def selfEmbedding_crystalMod [Smooth H.f] (F : Crystal H)
    (c : EmbeddedChart (selfEmbedding H)) :=
  ScalarMod (selfEmbedding_augRingEquiv c 0).symm.toRingHom ((fixedCrystal F c.toChart).value (c.P.fiber 0))

private instance instSelfCrystalModAddCommGroup [Smooth H.f] (F : Crystal H)
    (c : EmbeddedChart (selfEmbedding H)) : AddCommGroup (selfEmbedding_crystalMod F c) :=
  inferInstanceAs (AddCommGroup ((fixedCrystal F c.toChart).value (c.P.fiber 0)))

private instance instSelfCrystalModModule [Smooth H.f] (F : Crystal H)
    (c : EmbeddedChart (selfEmbedding H)) : Module Γ(H.X, c.U.1) (selfEmbedding_crystalMod F c) :=
  inferInstanceAs (Module c.base.R
    (ScalarMod (selfEmbedding_augRingEquiv c 0).symm.toRingHom ((fixedCrystal F c.toChart).value (c.P.fiber 0))))

private def toCrystalMod [Smooth H.f] (F : Crystal H) (c : EmbeddedChart (selfEmbedding H)) :
    (fixedCrystal F c.toChart).value (c.P.fiber 0) ≃+ selfEmbedding_crystalMod F c :=
  AddEquiv.refl _

private def selfEmbedding_crystalRes [Smooth H.f] (F : Crystal H)
    {a b : EmbeddedChart (selfEmbedding H)} (f : a.level 0 ⟶ b.level 0) :
    letI : Module Γ(H.X, b.U.1) (selfEmbedding_crystalMod F a) :=
      Module.compHom (selfEmbedding_crystalMod F a)
        (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op).hom
    selfEmbedding_crystalMod F b →ₗ[Γ(H.X, b.U.1)] selfEmbedding_crystalMod F a :=
  letI : Module Γ(H.X, b.U.1) (selfEmbedding_crystalMod F a) :=
    Module.compHom (selfEmbedding_crystalMod F a)
      (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op).hom
  { toFun := fun m ↦ toCrystalMod F a (levelRes F f ((toCrystalMod F b).symm m))
    map_add' := fun x y ↦ by
      show toCrystalMod F a (levelRes F f ((toCrystalMod F b).symm (x + y))) =
        toCrystalMod F a (levelRes F f ((toCrystalMod F b).symm x)) +
          toCrystalMod F a (levelRes F f ((toCrystalMod F b).symm y))
      rw [map_add, map_add, map_add]
    map_smul' := fun r m ↦ by
      apply (toCrystalMod F a).symm.injective
      show levelRes F f ((selfEmbedding_augRingEquiv b 0).symm r • (toCrystalMod F b).symm m) =
        (selfEmbedding_augRingEquiv a 0).symm (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op r) •
          levelRes F f ((toCrystalMod F b).symm m)
      rw [(levelRes F f).map_smulₛₗ]
      refine congrArg (· • levelRes F f ((toCrystalMod F b).symm m)) ?_
      apply (selfEmbedding_augRingEquiv a 0).injective
      have haug : (selfEmbedding_augRingEquiv a 0) (f.ring ((selfEmbedding_augRingEquiv b 0).symm r)) =
          H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op
            ((selfEmbedding_augRingEquiv b 0) ((selfEmbedding_augRingEquiv b 0).symm r)) :=
        f.aug_comm _
      exact haug.trans ((congrArg (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op)
        ((selfEmbedding_augRingEquiv b 0).apply_symm_apply r)).trans
          ((selfEmbedding_augRingEquiv a 0).apply_symm_apply _).symm) }

private theorem selfEmbedding_crystal_isLocalized [Smooth H.f] (F : Crystal H)
    (c : EmbeddedChart (selfEmbedding H)) (g : Γ(H.X, c.U.1)) :
    let cg := selfEmbedding_basicChart c g
    let f : cg.level 0 ⟶ c.level 0 := selfEmbedding_levelHom cg c le_rfl (H.X.basicOpen_le g)
    let : Module Γ(H.X, c.U.1) (selfEmbedding_crystalMod F cg) :=
      Module.compHom (selfEmbedding_crystalMod F cg)
        (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op).hom
    IsLocalizedModule.Away g (selfEmbedding_crystalRes F f) := by
  intro cg f _
  let hle : cg.U.1 ≤ c.U.1 := selfEmbedding_openLE f
  let : Algebra Γ(H.X, c.U.1) Γ(H.X, cg.U.1) := (H.X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower Γ(H.X, c.U.1) Γ(H.X, cg.U.1) (selfEmbedding_crystalMod F cg) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hloc : IsLocalization.Away g Γ(H.X, cg.U.1) := c.U.2.isLocalization_basicOpen g
  change IsLocalizedModule (Submonoid.powers g) (selfEmbedding_crystalRes F f)
  rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers g) Γ(H.X, cg.U.1)]
  have hcart : CartesianAt ((coefficients H).obj F) f := (coefficients_isCrystal F).2 f
  let fR : (c.P.fiber 0).B →+* (cg.P.fiber 0).B := f.ring
  have hbc := isBaseChange_of_isIso_extendRestrict fR
    ((fixedCrystal F c.toChart).value (c.P.fiber 0)) ((fixedCrystal F cg.toChart).value (cg.P.fiber 0))
    (((coefficients H).obj F).map f.op) hcart
  let : Algebra (c.P.fiber 0).B (cg.P.fiber 0).B := fR.toAlgebra
  let : Module (c.P.fiber 0).B ((fixedCrystal F cg.toChart).value (cg.P.fiber 0)) :=
    Module.compHom _ fR
  have : IsScalarTower (c.P.fiber 0).B (cg.P.fiber 0).B
      ((fixedCrystal F cg.toChart).value (cg.P.fiber 0)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eB : (cg.P.fiber 0).B ⊗[(c.P.fiber 0).B] (fixedCrystal F c.toChart).value (c.P.fiber 0) ≃ₗ[(cg.P.fiber 0).B]
      (fixedCrystal F cg.toChart).value (cg.P.fiber 0) := hbc.equiv
  let ea : (cg.P.fiber 0).B ≃+* Γ(H.X, cg.U.1) := selfEmbedding_augRingEquiv cg 0
  let eb : (c.P.fiber 0).B ≃+* Γ(H.X, c.U.1) := selfEmbedding_augRingEquiv c 0
  let resR : Γ(H.X, c.U.1) →+* Γ(H.X, cg.U.1) := (H.X.presheaf.map (homOfLE hle).op).hom
  have hcomm : ∀ x : (c.P.fiber 0).B, ea (fR x) = resR (eb x) := f.aug_comm
  let eaInvL : Γ(H.X, cg.U.1) →ₛₗ[eb.symm.toRingHom] (cg.P.fiber 0).B :=
    { toFun := fun x ↦ ea.symm x
      map_add' := ea.symm.map_add
      map_smul' := fun x y ↦ by
        apply ea.injective
        change ea (ea.symm (resR x * y)) = ea (fR (eb.symm x) * ea.symm y)
        rw [ea.apply_symm_apply, ea.map_mul, hcomm, eb.apply_symm_apply, ea.apply_symm_apply] }
  let idcInvL : selfEmbedding_crystalMod F c →ₛₗ[eb.symm.toRingHom]
      (fixedCrystal F c.toChart).value (c.P.fiber 0) :=
    { toFun := fun m ↦ (toCrystalMod F c).symm m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eaL : (cg.P.fiber 0).B →ₛₗ[eb.toRingHom] Γ(H.X, cg.U.1) :=
    { toFun := fun x ↦ ea x
      map_add' := ea.map_add
      map_smul' := fun x y ↦ by
        change ea (fR x * y) = resR (eb x) * ea y
        rw [ea.map_mul, hcomm x] }
  let idcL : (fixedCrystal F c.toChart).value (c.P.fiber 0) →ₛₗ[eb.toRingHom]
      selfEmbedding_crystalMod F c :=
    { toFun := fun m ↦ toCrystalMod F c m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun x m ↦ by
        apply (toCrystalMod F c).symm.injective
        show x • m = eb.symm (eb x) • m
        rw [eb.symm_apply_apply x] }
  let fwdT := tensorSemilinearAddHom eaInvL idcInvL
  let bwdT := tensorSemilinearAddHom eaL idcL
  let e : Γ(H.X, cg.U.1) ⊗[Γ(H.X, c.U.1)] selfEmbedding_crystalMod F c ≃ₗ[Γ(H.X, cg.U.1)]
      selfEmbedding_crystalMod F cg :=
    { toFun := fun z ↦ toCrystalMod F cg (eB (fwdT z))
      invFun := fun y ↦ bwdT (eB.symm ((toCrystalMod F cg).symm y))
      map_add' := fun x y ↦ by
        show toCrystalMod F cg (eB (fwdT (x + y))) =
          toCrystalMod F cg (eB (fwdT x)) + toCrystalMod F cg (eB (fwdT y))
        rw [map_add, map_add, map_add]
      map_smul' := fun r z ↦ by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv =>
          rw [smul_add, map_add, map_add, map_add, map_add, map_add, map_add, smul_add]
          exact congrArg₂ HAdd.hAdd hu hv
        | tmul x m =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply]
          apply (toCrystalMod F cg).symm.injective
          show eB (fwdT ((r * x) ⊗ₜ[Γ(H.X, c.U.1)] m)) =
            ea.symm r • eB (fwdT (x ⊗ₜ[Γ(H.X, c.U.1)] m))
          rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
          change eB (ea.symm (r * x) ⊗ₜ[(c.P.fiber 0).B] (toCrystalMod F c).symm m) =
            ea.symm r • eB (ea.symm x ⊗ₜ[(c.P.fiber 0).B] (toCrystalMod F c).symm m)
          rw [ea.symm.map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul', eB.map_smul]
      left_inv := fun z ↦ by
        dsimp only
        rw [(toCrystalMod F cg).symm_apply_apply, eB.symm_apply_apply]
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | tmul x m =>
          rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
          exact congrArg (· ⊗ₜ[Γ(H.X, c.U.1)] m) (ea.apply_symm_apply x)
      right_inv := fun y ↦ by
        dsimp only
        have hinv : ∀ u : (cg.P.fiber 0).B ⊗[(c.P.fiber 0).B] (fixedCrystal F c.toChart).value (c.P.fiber 0),
            fwdT (bwdT u) = u := by
          intro u
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          | tmul x m =>
            rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
            exact congrArg (· ⊗ₜ[(c.P.fiber 0).B] m) (ea.symm_apply_apply x)
        rw [hinv, eB.apply_symm_apply, (toCrystalMod F cg).apply_symm_apply] }
  refine IsBaseChange.of_equiv e fun m ↦ ?_
  apply (toCrystalMod F cg).symm.injective
  show eB (ea.symm 1 ⊗ₜ[(c.P.fiber 0).B] (toCrystalMod F c).symm m) =
    levelRes F f ((toCrystalMod F c).symm m)
  rw [ea.symm.map_one, hbc.equiv_tmul, one_smul]
  rfl

end SelfEmbeddingHelpers

/-- Paper: GB Proposition 6.1.6, p. 32. A quasi-nilpotent integrable
connection on smooth X comes from a crystal with the indicated evaluation. -/
theorem associatedCrystal_exists [Smooth H.f] (M : H.X.Modules) (hM : M.IsQuasicoherent)
    (conn : ZariskiConnection M) (hqn : QuasiNilpotent M conn)
    (hi : Integrable conn) :
    ∃ F : Crystal H, Nonempty (Association F M conn) := by
  have : M.IsQuasicoherent := hM
  let G : GlobalMIC (selfEmbedding H) := selfEmbedding_globalMIC M hM conn hqn hi
  obtain ⟨E, v, hv_conn, hv_res, _, _⟩ := globalmic (selfEmbedding H)
  let F : Crystal H := E.inverse.obj G
  let η : E.functor.obj F ≅ G := E.counitIso.app G
  let resM {U V : H.X.Opens} (h : U ≤ V) : Γ(M, V) →+ Γ(M, U) :=
    (M.presheaf.map (homOfLE h).op).hom
  have resM_comp : ∀ {U V W : H.X.Opens} (h1 : U ≤ V) (h2 : V ≤ W) (x : Γ(M, W)),
      resM h1 (resM h2 x) = resM (h1.trans h2) x := fun h1 h2 x ↦ by
    change M.presheaf.map (homOfLE h1).op (M.presheaf.map (homOfLE h2).op x) =
      M.presheaf.map (homOfLE (h1.trans h2)).op x
    rw [← Functor.map_comp_apply]; rfl
  have resM_smul : ∀ {U V : H.X.Opens} (h : U ≤ V) (r : Γ(H.X, V)) (x : Γ(M, V)),
      resM h (r • x) = (H.X.presheaf.map (homOfLE h).op r) • resM h x := fun h r x ↦
    M.map_smul (homOfLE h) r x
  let framedVal : ∀ (a : EmbeddedChart (selfEmbedding H)) (_ : a.P.Frame),
      (fixedCrystal F a.toChart).value (a.P.fiber 0) ≃ₗ[(a.P.fiber 0).B] SelfLevelMod a 0 M :=
    fun a q ↦
      { toFun := fun m ↦ ((η.hom.app a q).app 0) ((v F a q 0).symm m)
        invFun := fun y ↦ v F a q 0 (((η.inv.app a q).app 0) y)
        map_add' := fun x y ↦
          (congrArg ((η.hom.app a q).app 0) (map_add (v F a q 0).symm x y)).trans
            (map_add ((η.hom.app a q).app 0) _ _)
        map_smul' := fun b x ↦
          (congrArg ((η.hom.app a q).app 0) (map_smul (v F a q 0).symm b x)).trans
            (map_smul ((η.hom.app a q).app 0) b _)
        left_inv := fun m ↦ by
          dsimp only
          have hcomp : ((η.inv.app a q).app 0) (((η.hom.app a q).app 0) ((v F a q 0).symm m)) =
              (v F a q 0).symm m :=
            congrArg (fun u : _ ⟶ _ ↦ ((u.app a q).app 0) ((v F a q 0).symm m)) η.hom_inv_id
          rw [hcomp, (v F a q 0).apply_symm_apply]
        right_inv := fun y ↦ by
          dsimp only
          rw [(v F a q 0).symm_apply_apply]
          exact congrArg (fun u : _ ⟶ _ ↦ ((u.app a q).app 0) y) η.inv_hom_id }
  let framedSec (a : EmbeddedChart (selfEmbedding H)) (q : a.P.Frame) :
      (fixedCrystal F a.toChart).value (a.P.fiber 0) ≃+ Γ(M, a.U.1) :=
    (framedVal a q).toAddEquiv.trans (toLevelMod a 0 M).symm
  have framedSec_restrict : ∀ {a b : EmbeddedChart (selfEmbedding H)}
      (qa : a.P.Frame) (qb : b.P.Frame) (f : a.level 0 ⟶ b.level 0) (m),
      framedSec a qa (levelRes F f m) = resM (selfEmbedding_openLE f) (framedSec b qb m) := by
    intro a b qa qb f m
    have h1 : (v F a qa 0).symm (levelRes F f m) =
        (E.functor.obj F).res qa qb 0 f (selfEmbedding_overY f) ((v F b qb 0).symm m) := by
      apply (v F a qa 0).injective
      rw [(v F a qa 0).apply_symm_apply, hv_res F a b qa qb 0 f (selfEmbedding_overY f)]
      exact congrArg (levelRes F f) ((v F b qb 0).apply_symm_apply m).symm
    have h2 : framedVal a qa (levelRes F f m) =
        G.res qa qb 0 f (selfEmbedding_overY f) (framedVal b qb m) := by
      show ((η.hom.app a qa).app 0) ((v F a qa 0).symm (levelRes F f m)) = _
      rw [h1]
      exact η.hom.natural qa qb 0 f (selfEmbedding_overY f) ((v F b qb 0).symm m)
    exact congrArg (toLevelMod a 0 M).symm h2
  have framedSec_inv_restrict : ∀ {a b : EmbeddedChart (selfEmbedding H)}
      (qa : a.P.Frame) (qb : b.P.Frame) (f : a.level 0 ⟶ b.level 0) (y : Γ(M, b.U.1)),
      (framedSec a qa).symm (resM (selfEmbedding_openLE f) y) = levelRes F f ((framedSec b qb).symm y) := by
    intro a b qa qb f y
    apply (framedSec a qa).injective
    rw [(framedSec a qa).apply_symm_apply, framedSec_restrict qa qb f,
      (framedSec b qb).apply_symm_apply]
  have framedVal_connection : ∀ (a : EmbeddedChart (selfEmbedding H)) (q : a.P.Frame)
      (m : (fixedCrystal F a.toChart).value (a.P.fiber 0)),
      selfEmbedding_transport_inv a M 0
        (((framedVal a q).toLinearMap.rTensor (a.P.fiber 0).Omega)
          ((fixedCrystal F a.toChart).connection (a.P.fiber 0) m)) =
      conn.nabla a.toChart (framedSec a q m) := by
    intro a q m
    obtain ⟨x, hx⟩ := ((E.functor.obj F).mic a q).system.proj_surjective 0 ((v F a q 0).symm m)
    have hvm : v F a q 0 (((E.functor.obj F).mic a q).system.proj 0 x) = m := by
      rw [hx, (v F a q 0).apply_symm_apply]
    have hconn := hv_conn F a q 0 x
    rw [hvm] at hconn
    rw [← hconn]
    have hcomp : ((framedVal a q).toLinearMap.rTensor (a.P.fiber 0).Omega)
        (((v F a q 0).toLinearMap.rTensor (a.P.fiber 0).Omega)
          (((E.functor.obj F).mic a q).connection.eval 0 x)) =
        (((η.hom.app a q).app 0).rTensor (a.P.fiber 0).Omega)
          (((E.functor.obj F).mic a q).connection.eval 0 x) := by
      rw [← LinearMap.rTensor_comp_apply]
      refine congrArg
        (fun L : ((E.functor.obj F).mic a q).system.level 0 →ₗ[(a.P.fiber 0).B] SelfLevelMod a 0 M ↦
          L.rTensor (a.P.fiber 0).Omega (((E.functor.obj F).mic a q).connection.eval 0 x)) ?_
      ext z
      show ((η.hom.app a q).app 0) ((v F a q 0).symm (v F a q 0 z)) = ((η.hom.app a q).app 0) z
      rw [(v F a q 0).symm_apply_apply]
    rw [hcomp, (η.hom.app a q).horizontal 0 x]
    have hproj : (toCompMod a M).symm ((η.hom.app a q).hom x) = framedSec a q m := by
      have hcomm := (η.hom.app a q).commutes 0 x
      have hcomm' := congrArg (toLevelMod a 0 M).symm hcomm
      exact hcomm'.symm.trans (congrArg (fun u ↦ (toLevelMod a 0 M).symm (((η.hom.app a q).app 0) u)) hx)
    exact (selfEmbedding_transport_left_inv a M 0 _).trans
      (congrArg (conn.nabla a.toChart) hproj)
  have framedSec_smul : ∀ (a : EmbeddedChart (selfEmbedding H)) (q : a.P.Frame)
      (r : Γ(H.X, a.U.1)) (m : (fixedCrystal F a.toChart).value (a.P.fiber 0)),
      framedSec a q ((selfEmbedding_augRingEquiv a 0).symm r • m) = r • framedSec a q m := by
    intro a q r m
    let ea : (a.P.fiber 0).B ≃+* Γ(H.X, a.U.1) := selfEmbedding_augRingEquiv a 0
    have h1 := congrArg (toLevelMod a 0 M).symm ((framedVal a q).map_smul (ea.symm r) m)
    exact h1.trans (congrArg (· • framedSec a q m) (ea.apply_symm_apply r))
  have framedSec_symm_smul : ∀ (a : EmbeddedChart (selfEmbedding H)) (q : a.P.Frame)
      (r : Γ(H.X, a.U.1)) (y : Γ(M, a.U.1)),
      (framedSec a q).symm (r • y) = (selfEmbedding_augRingEquiv a 0).symm r • (framedSec a q).symm y := by
    intro a q r y
    apply (framedSec a q).injective
    rw [(framedSec a q).apply_symm_apply, framedSec_smul a q r, (framedSec a q).apply_symm_apply]
  have hvalue_exists : ∀ c : EmbeddedChart (selfEmbedding H),
      ∃ e : selfEmbedding_crystalMod F c ≃ₗ[Γ(H.X, c.U.1)] Γ(M, c.U.1),
        ∀ (a : EmbeddedChart (selfEmbedding H)) (q : a.P.Frame) (f : a.level 0 ⟶ c.level 0) (m),
          resM (selfEmbedding_openLE f) (e m) = framedSec a q (levelRes F f ((toCrystalMod F c).symm m)) := by
    intro c
    obtain ⟨s0, hs0, hcov0⟩ := smooth_exists_etale_basicOpen_cover c.toChart
    let s : Set Γ(H.X, c.U.1) := s0
    have hs : Ideal.span s = ⊤ := hs0
    have hfr : ∀ g : s, Nonempty (selfEmbedding_basicChart c g.val).P.Frame := fun g ↦ by
      obtain ⟨d, t, ht⟩ := hcov0 g.val g.2
      exact ⟨⟨d, t, ht⟩⟩
    let qg (g : s) : (selfEmbedding_basicChart c g.val).P.Frame := Classical.choice (hfr g)
    have hfr2 : ∀ g h : s, Nonempty (selfEmbedding_basicChart c (g.val * h.val)).P.Frame :=
      fun g h ↦ selfEmbedding_basicChart_frame_mul c g.val h.val (qg g)
    let qgh (g h : s) : (selfEmbedding_basicChart c (g.val * h.val)).P.Frame :=
      Classical.choice (hfr2 g h)
    let f1 (g : s) : (selfEmbedding_basicChart c g.val).level 0 ⟶ c.level 0 :=
      selfEmbedding_levelHom _ c le_rfl (H.X.basicOpen_le g.val)
    let f2 (g h : s) : (selfEmbedding_basicChart c (g.val * h.val)).level 0 ⟶ c.level 0 :=
      selfEmbedding_levelHom _ c le_rfl (H.X.basicOpen_le (g.val * h.val))
    have hleL (g h : s) : H.X.basicOpen (g.val * h.val) ≤ H.X.basicOpen g.val := by
      rw [Scheme.basicOpen_mul]; exact inf_le_left
    have hleR (g h : s) : H.X.basicOpen (g.val * h.val) ≤ H.X.basicOpen h.val := by
      rw [Scheme.basicOpen_mul]; exact inf_le_right
    let fL (g h : s) : (selfEmbedding_basicChart c (g.val * h.val)).level 0 ⟶
        (selfEmbedding_basicChart c g.val).level 0 :=
      selfEmbedding_levelHom _ _ le_rfl (hleL g h)
    let fR (g h : s) : (selfEmbedding_basicChart c (g.val * h.val)).level 0 ⟶
        (selfEmbedding_basicChart c h.val).level 0 :=
      selfEmbedding_levelHom _ _ le_rfl (hleR g h)
    let : ∀ g : s, Module Γ(H.X, c.U.1) Γ(M, H.X.basicOpen g.val) :=
      fun g ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M (H.X.basicOpen_le g.val)
    let : ∀ g h : s, Module Γ(H.X, c.U.1) Γ(M, H.X.basicOpen (g.val * h.val)) :=
      fun g h ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M (H.X.basicOpen_le (g.val * h.val))
    have : ∀ g : s, IsLocalizedModule.Away g.val
        (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val)) :=
      fun g ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M c.U.2 g.val rfl _
    have : ∀ g h : s, IsLocalizedModule.Away (g.val * h.val)
        (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le (g.val * h.val))) :=
      fun g h ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M c.U.2 (g.val * h.val) rfl _
    let resML (g h : s) : Γ(M, H.X.basicOpen g.val) →ₗ[Γ(H.X, c.U.1)]
        Γ(M, H.X.basicOpen (g.val * h.val)) :=
      { toFun := fun y ↦ resM (hleL g h) y
        map_add' := fun x y ↦ map_add (resM (hleL g h)) x y
        map_smul' := fun r y ↦ by
          show resM (hleL g h) (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g.val)).op r • y) =
            H.X.presheaf.map (homOfLE (H.X.basicOpen_le (g.val * h.val))).op r • resM (hleL g h) y
          rw [resM_smul (hleL g h)]
          exact congrArg (· • _) (ConcreteCategory.congr_hom
            (H.X.presheaf.map_comp (homOfLE (H.X.basicOpen_le g.val)).op (homOfLE (hleL g h)).op) r).symm }
    let resMR (g h : s) : Γ(M, H.X.basicOpen h.val) →ₗ[Γ(H.X, c.U.1)]
        Γ(M, H.X.basicOpen (g.val * h.val)) :=
      { toFun := fun y ↦ resM (hleR g h) y
        map_add' := fun x y ↦ map_add (resM (hleR g h)) x y
        map_smul' := fun r y ↦ by
          show resM (hleR g h) (H.X.presheaf.map (homOfLE (H.X.basicOpen_le h.val)).op r • y) =
            H.X.presheaf.map (homOfLE (H.X.basicOpen_le (g.val * h.val))).op r • resM (hleR g h) y
          rw [resM_smul (hleR g h)]
          exact congrArg (· • _) (ConcreteCategory.congr_hom
            (H.X.presheaf.map_comp (homOfLE (H.X.basicOpen_le h.val)).op (homOfLE (hleR g h)).op) r).symm }
    let ψF (g : s) : selfEmbedding_crystalMod F c →ₗ[Γ(H.X, c.U.1)]
        Γ(M, H.X.basicOpen g.val) :=
      { toFun := fun m ↦ framedSec (selfEmbedding_basicChart c g.val) (qg g)
          (levelRes F (f1 g) ((toCrystalMod F c).symm m))
        map_add' := fun x y ↦ by
          show framedSec (selfEmbedding_basicChart c g.val) (qg g)
              (levelRes F (f1 g) ((toCrystalMod F c).symm (x + y))) =
            framedSec (selfEmbedding_basicChart c g.val) (qg g)
              (levelRes F (f1 g) ((toCrystalMod F c).symm x)) +
            framedSec (selfEmbedding_basicChart c g.val) (qg g)
              (levelRes F (f1 g) ((toCrystalMod F c).symm y))
          rw [map_add, map_add, map_add]
        map_smul' := fun r m ↦ by
          let cg := selfEmbedding_basicChart c g.val
          let rg : Γ(H.X, cg.U.1) := H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op r
          have hsm : levelRes F (f1 g) ((selfEmbedding_augRingEquiv c 0).symm r • (toCrystalMod F c).symm m) =
              (selfEmbedding_augRingEquiv cg 0).symm rg • levelRes F (f1 g) ((toCrystalMod F c).symm m) := by
            rw [(levelRes F (f1 g)).map_smulₛₗ]
            refine congrArg (· • _) ?_
            apply (selfEmbedding_augRingEquiv cg 0).injective
            have haug : (selfEmbedding_augRingEquiv cg 0)
                ((f1 g).ring ((selfEmbedding_augRingEquiv c 0).symm r)) =
                H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op
                  ((selfEmbedding_augRingEquiv c 0) ((selfEmbedding_augRingEquiv c 0).symm r)) :=
              (f1 g).aug_comm _
            exact haug.trans ((congrArg (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op)
              ((selfEmbedding_augRingEquiv c 0).apply_symm_apply r)).trans
                ((selfEmbedding_augRingEquiv cg 0).apply_symm_apply rg).symm)
          show framedSec cg (qg g)
              (levelRes F (f1 g) ((selfEmbedding_augRingEquiv c 0).symm r • (toCrystalMod F c).symm m)) =
            rg • framedSec cg (qg g) (levelRes F (f1 g) ((toCrystalMod F c).symm m))
          rw [hsm, framedSec_smul cg (qg g) rg] }
    obtain ⟨Φ, hΦ, _⟩ := glue_linearMap_of_isLocalized hs
      (fun g ↦ Γ(M, H.X.basicOpen g.val))
      (fun g ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val))
      (fun g h ↦ Γ(M, H.X.basicOpen (g.val * h.val)))
      (fun g h ↦ Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le (g.val * h.val)))
      resML resMR
      (fun g h x ↦ resM_comp (hleL g h) (H.X.basicOpen_le g.val) x)
      (fun g h x ↦ resM_comp (hleR g h) (H.X.basicOpen_le h.val) x)
      ψF
      (fun g h x ↦ by
        have hcompL : fL g h ≫ f1 g = f2 g h := selfEmbedding_hom_ext _ _
        have hcompR : fR g h ≫ f1 h = f2 g h := selfEmbedding_hom_ext _ _
        have hL : resML g h (ψF g x) =
            framedSec _ (qgh g h) (levelRes F (f2 g h) ((toCrystalMod F c).symm x)) := by
          refine (framedSec_restrict (qgh g h) (qg g) (fL g h) _).symm.trans ?_
          have hcm := (((coefficients H).obj F).map_comp_apply (f1 g).op (fL g h).op
            ((toCrystalMod F c).symm x)).symm
          exact congrArg (framedSec _ (qgh g h))
            (hcm.trans (congrArg (fun u : _ ⟶ _ ↦ levelRes F u ((toCrystalMod F c).symm x)) hcompL))
        have hR : resMR g h (ψF h x) =
            framedSec _ (qgh g h) (levelRes F (f2 g h) ((toCrystalMod F c).symm x)) := by
          refine (framedSec_restrict (qgh g h) (qg h) (fR g h) _).symm.trans ?_
          have hcm := (((coefficients H).obj F).map_comp_apply (f1 h).op (fR g h).op
            ((toCrystalMod F c).symm x)).symm
          exact congrArg (framedSec _ (qgh g h))
            (hcm.trans (congrArg (fun u : _ ⟶ _ ↦ levelRes F u ((toCrystalMod F c).symm x)) hcompR))
        exact hL.trans hR.symm)
    let : ∀ g : s, Module Γ(H.X, c.U.1) (selfEmbedding_crystalMod F (selfEmbedding_basicChart c g.val)) :=
      fun g ↦ Module.compHom (selfEmbedding_crystalMod F (selfEmbedding_basicChart c g.val))
        (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op).hom
    let : ∀ g h : s, Module Γ(H.X, c.U.1) (selfEmbedding_crystalMod F (selfEmbedding_basicChart c (g.val * h.val))) :=
      fun g h ↦ Module.compHom (selfEmbedding_crystalMod F (selfEmbedding_basicChart c (g.val * h.val)))
        (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f2 g h))).op).hom
    have : ∀ g : s, IsLocalizedModule.Away g.val (selfEmbedding_crystalRes F (f1 g)) :=
      fun g ↦ selfEmbedding_crystal_isLocalized F c g.val
    have : ∀ g h : s, IsLocalizedModule.Away (g.val * h.val) (selfEmbedding_crystalRes F (f2 g h)) :=
      fun g h ↦ selfEmbedding_crystal_isLocalized F c (g.val * h.val)
    let resFL (g h : s) : selfEmbedding_crystalMod F (selfEmbedding_basicChart c g.val) →ₗ[Γ(H.X, c.U.1)]
        selfEmbedding_crystalMod F (selfEmbedding_basicChart c (g.val * h.val)) :=
      { toFun := fun m ↦ toCrystalMod F _ (levelRes F (fL g h) ((toCrystalMod F _).symm m))
        map_add' := fun x y ↦ by
          show toCrystalMod F _ (levelRes F (fL g h) ((toCrystalMod F _).symm (x + y))) =
            toCrystalMod F _ (levelRes F (fL g h) ((toCrystalMod F _).symm x)) +
              toCrystalMod F _ (levelRes F (fL g h) ((toCrystalMod F _).symm y))
          rw [map_add, map_add, map_add]
        map_smul' := fun r m ↦ by
          let cg := selfEmbedding_basicChart c g.val
          let cgh := selfEmbedding_basicChart c (g.val * h.val)
          apply (toCrystalMod F cgh).symm.injective
          show levelRes F (fL g h)
              ((selfEmbedding_augRingEquiv cg 0).symm
                (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op r) • (toCrystalMod F cg).symm m) =
            (selfEmbedding_augRingEquiv cgh 0).symm
              (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f2 g h))).op r) •
                levelRes F (fL g h) ((toCrystalMod F cg).symm m)
          rw [(levelRes F (fL g h)).map_smulₛₗ]
          refine congrArg (· • levelRes F (fL g h) ((toCrystalMod F cg).symm m)) ?_
          apply (selfEmbedding_augRingEquiv cgh 0).injective
          have haug : (selfEmbedding_augRingEquiv cgh 0)
              ((fL g h).ring ((selfEmbedding_augRingEquiv cg 0).symm
                (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op r))) =
              H.X.presheaf.map (homOfLE (selfEmbedding_openLE (fL g h))).op
                ((selfEmbedding_augRingEquiv cg 0)
                  ((selfEmbedding_augRingEquiv cg 0).symm
                    (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op r))) :=
            (fL g h).aug_comm _
          exact haug.trans ((congrArg (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (fL g h))).op)
            ((selfEmbedding_augRingEquiv cg 0).apply_symm_apply _)).trans
              (((ConcreteCategory.congr_hom
                (H.X.presheaf.map_comp (homOfLE (selfEmbedding_openLE (f1 g))).op
                  (homOfLE (selfEmbedding_openLE (fL g h))).op) r).symm).trans
                  ((selfEmbedding_augRingEquiv cgh 0).apply_symm_apply _).symm)) }
    let resFR (g h : s) : selfEmbedding_crystalMod F (selfEmbedding_basicChart c h.val) →ₗ[Γ(H.X, c.U.1)]
        selfEmbedding_crystalMod F (selfEmbedding_basicChart c (g.val * h.val)) :=
      { toFun := fun m ↦ toCrystalMod F _ (levelRes F (fR g h) ((toCrystalMod F _).symm m))
        map_add' := fun x y ↦ by
          show toCrystalMod F _ (levelRes F (fR g h) ((toCrystalMod F _).symm (x + y))) =
            toCrystalMod F _ (levelRes F (fR g h) ((toCrystalMod F _).symm x)) +
              toCrystalMod F _ (levelRes F (fR g h) ((toCrystalMod F _).symm y))
          rw [map_add, map_add, map_add]
        map_smul' := fun r m ↦ by
          let ch := selfEmbedding_basicChart c h.val
          let cgh := selfEmbedding_basicChart c (g.val * h.val)
          apply (toCrystalMod F cgh).symm.injective
          show levelRes F (fR g h)
              ((selfEmbedding_augRingEquiv ch 0).symm
                (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 h))).op r) • (toCrystalMod F ch).symm m) =
            (selfEmbedding_augRingEquiv cgh 0).symm
              (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f2 g h))).op r) •
                levelRes F (fR g h) ((toCrystalMod F ch).symm m)
          rw [(levelRes F (fR g h)).map_smulₛₗ]
          refine congrArg (· • levelRes F (fR g h) ((toCrystalMod F ch).symm m)) ?_
          apply (selfEmbedding_augRingEquiv cgh 0).injective
          have haug : (selfEmbedding_augRingEquiv cgh 0)
              ((fR g h).ring ((selfEmbedding_augRingEquiv ch 0).symm
                (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 h))).op r))) =
              H.X.presheaf.map (homOfLE (selfEmbedding_openLE (fR g h))).op
                ((selfEmbedding_augRingEquiv ch 0)
                  ((selfEmbedding_augRingEquiv ch 0).symm
                    (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 h))).op r))) :=
            (fR g h).aug_comm _
          exact haug.trans ((congrArg (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (fR g h))).op)
            ((selfEmbedding_augRingEquiv ch 0).apply_symm_apply _)).trans
              (((ConcreteCategory.congr_hom
                (H.X.presheaf.map_comp (homOfLE (selfEmbedding_openLE (f1 h))).op
                  (homOfLE (selfEmbedding_openLE (fR g h))).op) r).symm).trans
                  ((selfEmbedding_augRingEquiv cgh 0).apply_symm_apply _).symm)) }
    let ψM (g : s) : Γ(M, c.U.1) →ₗ[Γ(H.X, c.U.1)]
        selfEmbedding_crystalMod F (selfEmbedding_basicChart c g.val) :=
      { toFun := fun y ↦ toCrystalMod F _ ((framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) y))
        map_add' := fun x y ↦ by
          show toCrystalMod F _ ((framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) (x + y))) =
            toCrystalMod F _ ((framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) x)) +
              toCrystalMod F _ ((framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) y))
          rw [map_add, map_add, map_add]
        map_smul' := fun r y ↦ by
          let cg := selfEmbedding_basicChart c g.val
          apply (toCrystalMod F cg).symm.injective
          show (framedSec cg (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) (r • y)) =
            (selfEmbedding_augRingEquiv cg 0).symm
              (H.X.presheaf.map (homOfLE (selfEmbedding_openLE (f1 g))).op r) •
              (framedSec cg (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) y)
          rw [resM_smul (selfEmbedding_openLE (f1 g)), framedSec_symm_smul cg (qg g)] }
    obtain ⟨Ψ, hΨ, _⟩ := glue_linearMap_of_isLocalized hs
      (fun g ↦ selfEmbedding_crystalMod F (selfEmbedding_basicChart c g.val))
      (fun g ↦ selfEmbedding_crystalRes F (f1 g))
      (fun g h ↦ selfEmbedding_crystalMod F (selfEmbedding_basicChart c (g.val * h.val)))
      (fun g h ↦ selfEmbedding_crystalRes F (f2 g h))
      resFL resFR
      (fun g h x ↦ by
        have hcomp : fL g h ≫ f1 g = f2 g h := selfEmbedding_hom_ext _ _
        exact congrArg (toCrystalMod F _)
          (((((coefficients H).obj F).map_comp_apply (f1 g).op (fL g h).op
            ((toCrystalMod F c).symm x)).symm).trans
            (congrArg (fun u : _ ⟶ _ ↦ levelRes F u ((toCrystalMod F c).symm x)) hcomp)))
      (fun g h x ↦ by
        have hcomp : fR g h ≫ f1 h = f2 g h := selfEmbedding_hom_ext _ _
        exact congrArg (toCrystalMod F _)
          (((((coefficients H).obj F).map_comp_apply (f1 h).op (fR g h).op
            ((toCrystalMod F c).symm x)).symm).trans
            (congrArg (fun u : _ ⟶ _ ↦ levelRes F u ((toCrystalMod F c).symm x)) hcomp)))
      ψM
      (fun g h y ↦ by
        have hL : resFL g h (ψM g y) =
            toCrystalMod F _ ((framedSec _ (qgh g h)).symm (resM (selfEmbedding_openLE (f2 g h)) y)) := by
          apply (toCrystalMod F _).symm.injective
          refine (framedSec_inv_restrict (qgh g h) (qg g) (fL g h) _).symm.trans ?_
          exact congrArg (framedSec _ (qgh g h)).symm
            (resM_comp (selfEmbedding_openLE (fL g h)) (selfEmbedding_openLE (f1 g)) y)
        have hR : resFR g h (ψM h y) =
            toCrystalMod F _ ((framedSec _ (qgh g h)).symm (resM (selfEmbedding_openLE (f2 g h)) y)) := by
          apply (toCrystalMod F _).symm.injective
          refine (framedSec_inv_restrict (qgh g h) (qg h) (fR g h) _).symm.trans ?_
          exact congrArg (framedSec _ (qgh g h)).symm
            (resM_comp (selfEmbedding_openLE (fR g h)) (selfEmbedding_openLE (f1 h)) y)
        exact hL.trans hR.symm)
    have hs_range : Ideal.span (Set.range (Subtype.val : s → Γ(H.X, c.U.1))) = ⊤ := by
      rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    have hleft : ∀ m, Ψ (Φ m) = m := fun m ↦ by
      apply sub_eq_zero.mp
      refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s → Γ(H.X, c.U.1)) hs_range fun g ↦ ?_
      have hz : selfEmbedding_crystalRes F (f1 g) (Ψ (Φ m) - m) = 0 := by
        rw [map_sub, hΨ g (Φ m)]
        apply (toCrystalMod F _).symm.injective
        rw [map_sub, map_zero]
        have hΦg : resM (selfEmbedding_openLE (f1 g)) (Φ m) =
            framedSec _ (qg g) (levelRes F (f1 g) ((toCrystalMod F c).symm m)) := hΦ g m
        show (framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) (Φ m)) -
          levelRes F (f1 g) ((toCrystalMod F c).symm m) = 0
        rw [hΦg, (framedSec _ (qg g)).symm_apply_apply, sub_self]
      obtain ⟨⟨r, n, hn⟩, hr⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val) (selfEmbedding_crystalRes F (f1 g))).mp hz
      dsimp only at hn
      have hr' : r • (Ψ (Φ m) - m) = 0 := hr
      exact ⟨n, by rwa [hn]⟩
    have hright : ∀ y, Φ (Ψ y) = y := fun y ↦ by
      apply sub_eq_zero.mp
      refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s → Γ(H.X, c.U.1)) hs_range fun g ↦ ?_
      have hz : Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val)
          (Φ (Ψ y) - y) = 0 := by
        rw [map_sub, hΦ g (Ψ y)]
        have hΨg : levelRes F (f1 g) ((toCrystalMod F c).symm (Ψ y)) =
            (framedSec _ (qg g)).symm (resM (selfEmbedding_openLE (f1 g)) y) :=
          congrArg (toCrystalMod F _).symm (hΨ g y)
        show framedSec _ (qg g) (levelRes F (f1 g) ((toCrystalMod F c).symm (Ψ y))) -
          resM (selfEmbedding_openLE (f1 g)) y = 0
        rw [hΨg, (framedSec _ (qg g)).apply_symm_apply, sub_self]
      obtain ⟨⟨r, n, hn⟩, hr⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val)
        (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val))).mp hz
      dsimp only at hn
      have hr' : r • (Φ (Ψ y) - y) = 0 := hr
      exact ⟨n, by rwa [hn]⟩
    let e : selfEmbedding_crystalMod F c ≃ₗ[Γ(H.X, c.U.1)] Γ(M, c.U.1) :=
      LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hright) (LinearMap.ext hleft)
    refine ⟨e, fun a q f m ↦ ?_⟩
    let res : Γ(H.X, c.U.1) →+* Γ(H.X, a.U.1) := (H.X.presheaf.map (homOfLE (selfEmbedding_openLE f)).op).hom
    have hspan_a : Ideal.span (Set.range fun g : s ↦ res g.val) = ⊤ := by
      have hmap : Ideal.map res (Ideal.span (Set.range (Subtype.val : s → Γ(H.X, c.U.1)))) = ⊤ := by
        rw [hs_range, Ideal.map_top]
      rwa [Ideal.map_span, ← Set.range_comp] at hmap
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (fun g : s ↦ res g.val) hspan_a fun g ↦ ?_
    let ag := selfEmbedding_basicChart a (res g.val)
    have hbo_le : ag.U.1 ≤ (selfEmbedding_basicChart c g.val).U.1 := by
      change H.X.basicOpen (res g.val) ≤ H.X.basicOpen g.val
      rw [Scheme.basicOpen_res]; exact inf_le_right
    let hfa : ag.level 0 ⟶ a.level 0 := selfEmbedding_levelHom ag a le_rfl (H.X.basicOpen_le (res g.val))
    let hfc : ag.level 0 ⟶ (selfEmbedding_basicChart c g.val).level 0 :=
      selfEmbedding_levelHom ag _ f.baseLE hbo_le
    have hsq : hfa ≫ f = hfc ≫ f1 g := selfEmbedding_hom_ext _ _
    have hres_eq : resM (selfEmbedding_openLE hfa)
        (resM (selfEmbedding_openLE f) (e m) - framedSec a q (levelRes F f ((toCrystalMod F c).symm m))) = 0 := by
      rw [map_sub]
      have h1 : resM (selfEmbedding_openLE hfa) (resM (selfEmbedding_openLE f) (e m)) =
          resM (selfEmbedding_openLE hfc)
            (framedSec _ (qg g) (levelRes F (f1 g) ((toCrystalMod F c).symm m))) := by
        have hΦg : resM (selfEmbedding_openLE (f1 g)) (e m) =
            framedSec _ (qg g) (levelRes F (f1 g) ((toCrystalMod F c).symm m)) := hΦ g m
        rw [← hΦg, resM_comp (selfEmbedding_openLE hfa) (selfEmbedding_openLE f),
          resM_comp (selfEmbedding_openLE hfc) (selfEmbedding_openLE (f1 g))]
      have hfr_ag : Nonempty ag.P.Frame := by
        have hle_ag : ag.U.1 ≤ a.U.1 := H.X.basicOpen_le (res g.val)
        let res_ag : Γ(H.X, a.U.1) →+* ag.P.P := (H.X.presheaf.map (homOfLE hle_ag).op).hom
        let : Algebra Γ(H.X, a.U.1) ag.P.P := res_ag.toAlgebra
        have hloc_ag : IsLocalization.Away (res g.val) ag.P.P :=
          a.U.2.isLocalization_basicOpen (res g.val)
        have : Algebra.Etale Γ(H.X, a.U.1) ag.P.P :=
          Algebra.Etale.of_isLocalizationAway (res g.val)
        let : Algebra a.A Γ(H.X, a.U.1) := a.base.alg
        let : Algebra a.A ag.P.P := ag.P.algebra
        let : Algebra (MvPolynomial (Fin q.dim) a.A) Γ(H.X, a.U.1) :=
          (MvPolynomial.aeval (R := a.A) (fun i ↦ a.P.π (q.coord i))).toRingHom.toAlgebra
        have : Algebra.Etale (MvPolynomial (Fin q.dim) a.A) Γ(H.X, a.U.1) :=
          selfEmbedding_frame_etale_base a q
        let tag : Fin q.dim → ag.P.P := fun i ↦ res_ag (a.P.π (q.coord i))
        let : Algebra (MvPolynomial (Fin q.dim) a.A) ag.P.P := (MvPolynomial.aeval (R := a.A) tag).toAlgebra
        have htower : IsScalarTower (MvPolynomial (Fin q.dim) a.A) Γ(H.X, a.U.1) ag.P.P :=
          IsScalarTower.of_algebraMap_eq fun p ↦ by
            have hcomm : res_ag.comp (MvPolynomial.aeval (R := a.A) (fun i ↦ a.P.π (q.coord i))).toRingHom =
                (MvPolynomial.aeval (R := a.A) tag).toRingHom := by
              apply MvPolynomial.ringHom_ext
              · intro x
                have hL := congrArg res_ag
                  (MvPolynomial.aeval_C (R := a.A) (fun i ↦ a.P.π (q.coord i)) x)
                have hR := MvPolynomial.aeval_C (R := a.A) tag x
                exact hL.trans ((ConcreteCategory.congr_hom
                  (H.f.appLE_map a.over (homOfLE hle_ag).op) x).trans hR.symm)
              · intro i
                exact (congrArg res_ag (MvPolynomial.aeval_X (R := a.A) _ i)).trans
                  (MvPolynomial.aeval_X (R := a.A) tag i).symm
            exact (RingHom.congr_fun hcomm p).symm
        exact ⟨⟨q.dim, tag, Algebra.Etale.comp (MvPolynomial (Fin q.dim) a.A) Γ(H.X, a.U.1) ag.P.P⟩⟩
      obtain ⟨qag⟩ := hfr_ag
      rw [h1, ← framedSec_restrict qag (qg g) hfc, ← framedSec_restrict qag q hfa]
      have hcmp1 : levelRes F hfc (levelRes F (f1 g) ((toCrystalMod F c).symm m)) =
          levelRes F (hfc ≫ f1 g) ((toCrystalMod F c).symm m) :=
        (((coefficients H).obj F).map_comp_apply (f1 g).op hfc.op ((toCrystalMod F c).symm m)).symm
      have hcmp2 : levelRes F hfa (levelRes F f ((toCrystalMod F c).symm m)) =
          levelRes F (hfa ≫ f) ((toCrystalMod F c).symm m) :=
        (((coefficients H).obj F).map_comp_apply f.op hfa.op ((toCrystalMod F c).symm m)).symm
      rw [hcmp1, hcmp2]
      have hsq_eq : levelRes F (hfc ≫ f1 g) ((toCrystalMod F c).symm m) =
          levelRes F (hfa ≫ f) ((toCrystalMod F c).symm m) :=
        congrArg (fun u : _ ⟶ _ ↦ levelRes F u ((toCrystalMod F c).symm m)) hsq.symm
      rw [hsq_eq, sub_self]
    let : Module Γ(H.X, a.U.1) Γ(M, H.X.basicOpen (res g.val)) :=
      Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M (H.X.basicOpen_le (res g.val))
    have hlocM : IsLocalizedModule.Away (res g.val)
        (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le (res g.val))) :=
      Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M a.U.2 (res g.val) rfl _
    obtain ⟨⟨r, n, hn⟩, hr⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (res g.val))
      (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le (res g.val)))).mp hres_eq
    dsimp only at hn
    have hr' : r • (resM (selfEmbedding_openLE f) (e m) -
        framedSec a q (levelRes F f ((toCrystalMod F c).symm m))) = 0 := hr
    exact ⟨n, by rwa [hn]⟩
  choose valEquiv hvalEquiv using hvalue_exists
  refine ⟨F, ⟨{
    value := fun c ↦ (toCrystalMod F c).trans (valEquiv c).toAddEquiv
    laws := {
      scalar := fun c b m ↦ by
        let m' : (fixedCrystal F c.toChart).value (c.P.fiber 0) := m
        let ea : (c.P.fiber 0).B ≃+* Γ(H.X, c.U.1) := selfEmbedding_augRingEquiv c 0
        have hsm : toCrystalMod F c (b • m') = ea b • toCrystalMod F c m' := by
          apply (toCrystalMod F c).symm.injective
          show b • m' = ea.symm (ea b) • m'
          rw [ea.symm_apply_apply b]
        show valEquiv c (toCrystalMod F c (b • m')) =
          (show Γ(H.X, c.U.1) from ea b) • valEquiv c (toCrystalMod F c m')
        rw [hsm, (valEquiv c).map_smul]
      restrict := fun {a b} f m ↦ by
        obtain ⟨s0, hs0, hcov0⟩ := smooth_exists_etale_basicOpen_cover a.toChart
        let s : Set Γ(H.X, a.U.1) := s0
        have hs_range : Ideal.span (Set.range (Subtype.val : s → Γ(H.X, a.U.1))) = ⊤ := by
          rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        let lhs : Γ(M, a.U.1) := valEquiv a (toCrystalMod F a (levelRes F f m))
        let rhs : Γ(M, a.U.1) := resM (selfEmbedding_openLE f) (valEquiv b (toCrystalMod F b m))
        show lhs = rhs
        apply sub_eq_zero.mp
        refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s → Γ(H.X, a.U.1)) hs_range fun g ↦ ?_
        obtain ⟨d, t, ht⟩ := hcov0 g.val g.2
        let ag := selfEmbedding_basicChart a g.val
        let qag : ag.P.Frame := ⟨d, t, ht⟩
        let fa : ag.level 0 ⟶ a.level 0 :=
          selfEmbedding_levelHom ag a le_rfl (H.X.basicOpen_le g.val)
        have hz : resM (selfEmbedding_openLE fa) (lhs - rhs) = 0 := by
          rw [map_sub]
          have h1 : resM (selfEmbedding_openLE fa) lhs =
              framedSec ag qag (levelRes F fa (levelRes F f m)) :=
            hvalEquiv a ag qag fa (toCrystalMod F a (levelRes F f m))
          have h2 : resM (selfEmbedding_openLE fa) rhs =
              framedSec ag qag (levelRes F (fa ≫ f) m) :=
            (resM_comp (selfEmbedding_openLE fa) (selfEmbedding_openLE f) _).trans
              (hvalEquiv b ag qag (fa ≫ f) (toCrystalMod F b m))
          have hcmp : levelRes F fa (levelRes F f m) = levelRes F (fa ≫ f) m :=
            (((coefficients H).obj F).map_comp_apply f.op fa.op m).symm
          rw [h1, h2, hcmp, sub_self]
        let : Module Γ(H.X, a.U.1) Γ(M, H.X.basicOpen g.val) :=
          Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M (H.X.basicOpen_le g.val)
        have hlocM : IsLocalizedModule.Away g.val
            (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val)) :=
          Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M a.U.2 g.val rfl _
        obtain ⟨⟨r, n, hn⟩, hr⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val)
          (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M (H.X.basicOpen_le g.val))).mp hz
        dsimp only at hn
        have hr' : r • (lhs - rhs) = 0 := hr
        exact ⟨n, by rwa [hn]⟩
      connection := fun c ↦ by
        let T := c.P.fiber 0
        let L := fixedCrystal F c.toChart
        let ea := selfEmbedding_augRingEquiv c 0
        let valS : L.value T →ₛₗ[ea.toRingHom] c.sections M :=
          { toFun := fun m ↦ valEquiv c (toCrystalMod F c m)
            map_add' := fun x y ↦ by
              show valEquiv c (toCrystalMod F c (x + y)) =
                valEquiv c (toCrystalMod F c x) + valEquiv c (toCrystalMod F c y)
              rw [map_add, map_add]
            map_smul' := fun b m ↦ by
              let ea' : (c.P.fiber 0).B ≃+* Γ(H.X, c.U.1) := selfEmbedding_augRingEquiv c 0
              have hsm : toCrystalMod F c (b • m) = ea' b • toCrystalMod F c m := by
                apply (toCrystalMod F c).symm.injective
                show b • m = ea'.symm (ea' b) • m
                rw [ea'.symm_apply_apply b]
              show valEquiv c (toCrystalMod F c (b • m)) =
                (show Γ(H.X, c.U.1) from ea' b) • valEquiv c (toCrystalMod F c m)
              rw [hsm, (valEquiv c).map_smul] }
        let e := tensorSemilinearAddHom valS (selfEmbedding_omegaEquiv c 0).toLinearMap
        refine ⟨e, fun m b ↦ ?_, fun m ↦ ?_⟩
        · exact (tensorSemilinearAddHom_tmul valS _ m (T.d b)).trans
            (congrArg ((show c.sections M from valEquiv c (toCrystalMod F c m)) ⊗ₜ[c.base.R] ·)
              (selfEmbedding_omegaEquiv_d c 0 b))
        · obtain ⟨s0, hs0, hcov0⟩ := smooth_exists_etale_basicOpen_cover c.toChart
          have hs_range : Ideal.span (Set.range (Subtype.val : s0 → c.base.R)) = ⊤ := by
            rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
          apply sub_eq_zero.mp
          refine eq_zero_of_smul_pow_eq_zero (Subtype.val : s0 → c.base.R) hs_range fun g ↦ ?_
          obtain ⟨d, t, ht⟩ := hcov0 g.val g.2
          let g' : Γ(H.X, c.U.1) := g.val
          let cg := selfEmbedding_basicChart c g'
          let qg : cg.P.Frame := ⟨d, t, ht⟩
          let fg : cg.level 0 ⟶ c.level 0 :=
            selfEmbedding_levelHom cg c le_rfl (H.X.basicOpen_le g')
          let hle : cg.U.1 ≤ c.U.1 := H.X.basicOpen_le g'
          let : Algebra c.base.R cg.base.R := (H.X.presheaf.map (homOfLE hle).op).hom.toAlgebra
          let : Algebra c.A cg.base.R := cg.base.alg
          have : IsScalarTower c.A c.base.R cg.base.R :=
            IsScalarTower.of_algebraMap_eq fun a ↦
              (ConcreteCategory.congr_hom (H.f.appLE_map c.over (homOfLE hle).op) a).symm
          have hlocR : IsLocalization.Away g.val cg.base.R :=
            c.U.2.isLocalization_basicOpen g'
          let : Module c.base.R (cg.sections M) :=
            Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M hle
          have : IsScalarTower c.base.R cg.base.R (cg.sections M) :=
            Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isScalarTowerOfLE M hle
          let lM : c.sections M →ₗ[c.base.R] cg.sections M :=
            Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M hle
          have hlocM : IsLocalizedModule.Away g.val lM :=
            Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ M c.U.2 g' rfl hle
          have hbcM : IsBaseChange cg.base.R lM :=
            IsLocalizedModule.isBaseChange (Submonoid.powers g.val) cg.base.R lM
          let lΩ : KaehlerDifferential c.A c.base.R →ₗ[c.base.R] KaehlerDifferential c.A cg.base.R :=
            KaehlerDifferential.map c.A c.A c.base.R cg.base.R
          have hlocΩ : IsLocalizedModule.Away g.val lΩ :=
            KaehlerDifferential.isLocalizedModule_map c.A c.base.R cg.base.R
              (Submonoid.powers g.val)
          have hbcΩ : IsBaseChange cg.base.R lΩ :=
            IsLocalizedModule.isBaseChange (Submonoid.powers g.val) cg.base.R lΩ
          have hbcT := isBaseChange_tensor_of_isBaseChange lM hbcM lΩ hbcΩ
          let lT : c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R →ₗ[c.base.R]
              cg.sections M ⊗[cg.base.R] KaehlerDifferential c.A cg.base.R :=
            TensorProduct.lift
              { toFun := fun x ↦
                  { toFun := fun ω ↦ lM x ⊗ₜ[cg.base.R] lΩ ω
                    map_add' := fun w₁ w₂ ↦ by rw [map_add, TensorProduct.tmul_add]
                    map_smul' := fun r w ↦ by
                      rw [map_smul, RingHom.id_apply, ← algebraMap_smul cg.base.R r (lΩ w),
                        TensorProduct.tmul_smul, algebraMap_smul cg.base.R r, TensorProduct.smul_tmul'] }
                map_add' := fun m₁ m₂ ↦ by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
                  map_add, TensorProduct.add_tmul, LinearMap.add_apply]
                map_smul' := fun r x ↦ by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
                  map_smul, RingHom.id_apply, LinearMap.smul_apply, TensorProduct.smul_tmul'] }
          have hlocT : IsLocalizedModule.Away g.val lT :=
            (isLocalizedModule_iff_isBaseChange (Submonoid.powers g.val) cg.base.R lT).mpr hbcT
          obtain ⟨eres, heres_gen, heres_conn⟩ := conn.laws.restrict hle le_rfl
          have hlT_eq : lT.toAddMonoidHom = eres := by
            apply tensor_addHom_ext_of_span (KaehlerDifferential.D c.A c.base.R)
              (KaehlerDifferential.span_range_derivation c.A c.base.R)
            intro x y
            show lM x ⊗ₜ[cg.base.R]
                KaehlerDifferential.map c.A c.A c.base.R cg.base.R (KaehlerDifferential.D c.A c.base.R y) =
              eres (x ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R y)
            rw [KaehlerDifferential.map_D, heres_gen x y]
            rfl
          have : Algebra.FiniteType (cg.level 0).chart.A (cg.level 0).chart.base.R := cg.finiteType
          have : Algebra.FiniteType (c.level 0).chart.A (c.level 0).chart.base.R := c.finiteType
          obtain ⟨τ, hτ⟩ := globalOmegaMap fg
          let fgring : T.B →+* (cg.P.fiber 0).B := fg.ring
          let τ' : T.Omega →ₛₗ[fgring] (cg.P.fiber 0).Omega :=
            { toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smulₛₗ }
          let res' : L.value T →ₛₗ[fgring] (fixedCrystal F cg.toChart).value (cg.P.fiber 0) :=
            levelRes F fg
          have hsqT : lT.toAddMonoidHom.comp e =
              (selfEmbedding_transport_inv cg M 0).comp
                (((framedVal cg qg).toLinearMap.rTensor (cg.P.fiber 0).Omega).toAddMonoidHom.comp
                  (tensorSemilinearAddHom res' τ')) := by
            apply tensor_addHom_ext_of_span T.d (cris_d_span T)
            intro x b
            show lT (e (x ⊗ₜ[T.B] T.d b)) =
              selfEmbedding_transport_inv cg M 0
                (((framedVal cg qg).toLinearMap.rTensor (cg.P.fiber 0).Omega)
                  (tensorSemilinearAddHom res' τ' (x ⊗ₜ[T.B] T.d b)))
            have he1 : e (x ⊗ₜ[T.B] T.d b) =
                (show c.sections M from valEquiv c (toCrystalMod F c x)) ⊗ₜ[c.base.R]
                  KaehlerDifferential.D c.A c.base.R (T.augmentation b) :=
              (tensorSemilinearAddHom_tmul valS _ x (T.d b)).trans
                (congrArg ((show c.sections M from valEquiv c (toCrystalMod F c x)) ⊗ₜ[c.base.R] ·)
                  (selfEmbedding_omegaEquiv_d c 0 b))
            have hτb : τ' (T.d b) = (cg.P.fiber 0).d (fgring b) := hτ b
            rw [he1, tensorSemilinearAddHom_tmul, LinearMap.rTensor_tmul, hτb,
              selfEmbedding_transport_inv_tmul_d]
            show (show cg.sections M from resM hle (valEquiv c (toCrystalMod F c x))) ⊗ₜ[cg.base.R]
                KaehlerDifferential.map c.A c.A c.base.R cg.base.R
                  (KaehlerDifferential.D c.A c.base.R (T.augmentation b)) = _
            rw [KaehlerDifferential.map_D]
            exact congrArg₂ (· ⊗ₜ[cg.base.R] ·)
              (hvalEquiv c cg qg fg (toCrystalMod F c x))
              (congrArg (KaehlerDifferential.D c.A cg.base.R) (fg.aug_comm b).symm)
          have hlT_zero : lT (e (L.connection T m) -
              conn.nabla c.toChart (valEquiv c (toCrystalMod F c m))) = 0 := by
            have h1 : lT (e (L.connection T m)) =
                conn.nabla cg.toChart (framedSec cg qg (levelRes F fg m)) := by
              have hstep : lT (e (L.connection T m)) =
                  selfEmbedding_transport_inv cg M 0
                    (((framedVal cg qg).toLinearMap.rTensor (cg.P.fiber 0).Omega)
                      (tensorSemilinearAddHom res' τ' (L.connection T m))) :=
                DFunLike.congr_fun hsqT (L.connection T m)
              have hnat : tensorSemilinearAddHom res' τ' (L.connection T m) =
                  (fixedCrystal F cg.toChart).connection (cg.P.fiber 0) (levelRes F fg m) :=
                global_connection_natural F fg τ hτ m
              exact hstep.trans ((congrArg (fun z ↦ selfEmbedding_transport_inv cg M 0
                (((framedVal cg qg).toLinearMap.rTensor (cg.P.fiber 0).Omega) z)) hnat).trans
                (framedVal_connection cg qg (levelRes F fg m)))
            have h2 : lT (conn.nabla c.toChart (valEquiv c (toCrystalMod F c m))) =
                conn.nabla cg.toChart (framedSec cg qg (levelRes F fg m)) := by
              let vm : c.sections M := valEquiv c (toCrystalMod F c m)
              have hstep : lT (conn.nabla c.toChart vm) = eres (conn.nabla c.toChart vm) :=
                DFunLike.congr_fun hlT_eq _
              exact hstep.trans ((heres_conn vm).trans (congrArg (conn.nabla cg.toChart)
                (hvalEquiv c cg qg fg (toCrystalMod F c m))))
            exact (map_sub lT _ _).trans ((congrArg₂ Sub.sub h1 h2).trans (sub_self _))
          obtain ⟨⟨r, n, hn⟩, hr⟩ :=
            (IsLocalizedModule.eq_zero_iff (Submonoid.powers g.val) lT).mp hlT_zero
          dsimp only at hn
          have hr' : r • (e (L.connection T m) -
              conn.nabla c.toChart (valEquiv c (toCrystalMod F c m))) = 0 := hr
          exact ⟨n, by rwa [hn]⟩ } }⟩⟩

/-- Paper: GB Proposition 6.1.6, p. 32. On smooth X, two crystals associated
to the same module with connection are isomorphic. -/
theorem associatedCrystal_unique [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F F' : Crystal H} (e : Association F M conn) (e' : Association F' M conn) :
    Nonempty (F ≅ F') := by
  obtain ⟨E, v, hv_conn, hv_res, _, _⟩ := globalmic (selfEmbedding H)
  have mkHom : ∀ {G G' : Crystal H} (a : Association G M conn) (a' : Association G' M conn),
      ∃ φ : E.functor.obj G ⟶ E.functor.obj G',
        ∀ (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame) (x),
          assocValue a' c (v G' c q 0 ((φ.app c q).app 0 x)) = assocValue a c (v G c q 0 x) := by
    intro G G' a a'
    let MG := E.functor.obj G
    let MG' := E.functor.obj G'
    let ψ0 : ∀ (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame),
        (MG.mic c q).system.level 0 ≃ₗ[(c.P.fiber 0).B] (MG'.mic c q).system.level 0 := fun c q ↦
      { toFun := fun x ↦ (v G' c q 0).symm ((assocValue a' c).symm (assocValue a c (v G c q 0 x)))
        invFun := fun x ↦ (v G c q 0).symm ((assocValue a c).symm (assocValue a' c (v G' c q 0 x)))
        map_add' := fun x y ↦ by
          rw [map_add, map_add, map_add, map_add]
        map_smul' := fun b x ↦ by
          rw [RingHom.id_apply]
          apply (v G' c q 0).injective
          apply (assocValue a' c).injective
          rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply,
            (v G c q 0).map_smul, assocValue_scalar a c b, (v G' c q 0).map_smul,
            assocValue_scalar a' c b, (v G' c q 0).apply_symm_apply,
            (assocValue a' c).apply_symm_apply]
        left_inv := fun x ↦ by
          dsimp only
          rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply,
            (assocValue a c).symm_apply_apply, (v G c q 0).symm_apply_apply]
        right_inv := fun x ↦ by
          dsimp only
          rw [(v G c q 0).apply_symm_apply, (assocValue a c).apply_symm_apply,
            (assocValue a' c).symm_apply_apply, (v G' c q 0).symm_apply_apply] }
    have hinv : ∀ (c : EmbeddedChart (selfEmbedding H)) (r : ℕ),
        RingHomInvPair (selfEmbedding_scalarProjEquiv c r).toRingHom
          (selfEmbedding_scalarProjEquiv c r).symm.toRingHom :=
      fun c r ↦ RingHomInvPair.of_ringEquiv (selfEmbedding_scalarProjEquiv c r)
    have hinv' : ∀ (c : EmbeddedChart (selfEmbedding H)) (r : ℕ),
        RingHomInvPair (selfEmbedding_scalarProjEquiv c r).symm.toRingHom
          (selfEmbedding_scalarProjEquiv c r).toRingHom :=
      fun c r ↦ RingHomInvPair.of_ringEquiv (selfEmbedding_scalarProjEquiv c r).symm
    let projEquiv : ∀ (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame) (L : Crystal H) (r : ℕ),
        letI := hinv c r
        letI := hinv' c r
        ((E.functor.obj L).mic c q).system.limit ≃ₛₗ[(selfEmbedding_scalarProjEquiv c r).toRingHom]
          ((E.functor.obj L).mic c q).system.level r := fun c q L r ↦
      haveI := hinv c r
      haveI := hinv' c r
      let pL : ((E.functor.obj L).mic c q).system.limit →ₛₗ[(selfEmbedding_scalarProjEquiv c r).toRingHom]
          ((E.functor.obj L).mic c q).system.level r :=
        { toFun := ((E.functor.obj L).mic c q).system.proj r
          map_add' := (((E.functor.obj L).mic c q).system.proj r).map_add
          map_smul' := (((E.functor.obj L).mic c q).system.proj r).map_smulₛₗ }
      LinearEquiv.ofBijective pL
        (selfEmbedding_moduleSystem_proj_bijective c ((E.functor.obj L).mic c q).system r)
    let ψlim : ∀ (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame),
        (MG.mic c q).system.limit →ₗ[c.P.CompletedRing] (MG'.mic c q).system.limit := fun c q ↦
      let pG := projEquiv c q G 0
      let pG' := projEquiv c q G' 0
      { toFun := fun m ↦ pG'.symm (ψ0 c q (pG m))
        map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun r m ↦ by
          rw [RingHom.id_apply]
          apply pG'.injective
          rw [pG'.apply_symm_apply, pG'.map_smulₛₗ, pG'.apply_symm_apply, pG.map_smulₛₗ, map_smul] }
    let ψr : ∀ (c : EmbeddedChart (selfEmbedding H)) (q : c.P.Frame) (r : ℕ),
        (MG.mic c q).system.level r →ₗ[(c.P.fiber r).B] (MG'.mic c q).system.level r := fun c q r ↦
      let pG := projEquiv c q G r
      let pG' := projEquiv c q G' r
      { toFun := fun x ↦ pG' (ψlim c q (pG.symm x))
        map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun b x ↦ by
          rw [RingHom.id_apply]
          obtain ⟨s, hs⟩ := (selfEmbedding_scalarProjection_bijective c r).2 b
          rw [← hs]
          have h1 : pG.symm ((selfEmbedding_scalarProjEquiv c r).toRingHom s • x) = s • pG.symm x := by
            apply pG.injective
            rw [pG.apply_symm_apply, pG.map_smulₛₗ, pG.apply_symm_apply]
          change pG' (ψlim c q (pG.symm ((selfEmbedding_scalarProjEquiv c r).toRingHom s • x))) = _
          rw [h1, map_smul, pG'.map_smulₛₗ]
          rfl }
    have hψr_comm : ∀ c q r m, ψr c q r ((MG.mic c q).system.proj r m) =
        (MG'.mic c q).system.proj r (ψlim c q m) := by
      intro c q r m
      show (projEquiv c q G' r) (ψlim c q ((projEquiv c q G r).symm ((projEquiv c q G r) m))) = _
      rw [(projEquiv c q G r).symm_apply_apply]
      rfl
    have hψ0_eq : ∀ c q x, ψr c q 0 x = ψ0 c q x := by
      intro c q x
      obtain ⟨m, rfl⟩ := (MG.mic c q).system.proj_surjective 0 x
      rw [hψr_comm c q 0 m]
      exact (projEquiv c q G' 0).apply_symm_apply _
    have hψr_step : ∀ c q r x,
        ψr c q r ((MG.mic c q).system.step r x) = (MG'.mic c q).system.step r (ψr c q (r + 1) x) := by
      intro c q r x
      obtain ⟨m, rfl⟩ := (MG.mic c q).system.proj_surjective (r + 1) x
      rw [(MG.mic c q).system.compat r m, hψr_comm c q r m, hψr_comm c q (r + 1) m,
        (MG'.mic c q).system.compat r]
    have hhoriz : ∀ c q r m,
        (ψr c q r).rTensor (c.P.fiber r).Omega ((MG.mic c q).connection.eval r m) =
          (MG'.mic c q).connection.eval r (ψlim c q m) := by
      intro c q r
      induction r with
      | zero =>
        intro m
        obtain ⟨ea, hea_gen, hea_conn⟩ := a.laws.connection c
        obtain ⟨ea', hea'_gen, hea'_conn⟩ := a'.laws.connection c
        let T := c.P.fiber 0
        let augR := selfEmbedding_augRingEquiv c 0
        let fG : (MG.mic c q).system.level 0 →ₛₗ[augR.toRingHom] c.sections M :=
          { toFun := fun x ↦ assocValue a c (v G c q 0 x)
            map_add' := fun x y ↦ by rw [map_add, map_add]
            map_smul' := fun b x ↦ by
              rw [map_smul]
              exact assocValue_scalar a c b _ }
        let fG' : (MG'.mic c q).system.level 0 →ₛₗ[augR.toRingHom] c.sections M :=
          { toFun := fun x ↦ assocValue a' c (v G' c q 0 x)
            map_add' := fun x y ↦ by rw [map_add, map_add]
            map_smul' := fun b x ↦ by
              rw [map_smul]
              exact assocValue_scalar a' c b _ }
        let fG'_inv : c.sections M →ₛₗ[augR.symm.toRingHom] (MG'.mic c q).system.level 0 :=
          { toFun := fun y ↦ (v G' c q 0).symm ((assocValue a' c).symm y)
            map_add' := fun x y ↦ by rw [map_add, map_add]
            map_smul' := fun r y ↦ by
              apply (v G' c q 0).injective
              apply (assocValue a' c).injective
              rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply, map_smul,
                assocValue_scalar a' c, (v G' c q 0).apply_symm_apply,
                (assocValue a' c).apply_symm_apply]
              exact congrArg (· • y) (augR.apply_symm_apply r).symm }
        let eΩ := selfEmbedding_omegaEquiv c 0
        let ΦG := tensorSemilinearAddHom fG eΩ.toLinearMap
        let ΦG' := tensorSemilinearAddHom fG' eΩ.toLinearMap
        let ΦG'_inv := tensorSemilinearAddHom fG'_inv eΩ.symm.toLinearMap
        have hΦG'_inj : Function.Injective ΦG' := by
          refine Function.LeftInverse.injective (g := ΦG'_inv) fun z ↦ ?_
          induction z using TensorProduct.inductionOn with
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul x ω =>
            rw [tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul]
            exact congrArg₂ (TensorProduct.tmul _)
              (by show (v G' c q 0).symm ((assocValue a' c).symm (assocValue a' c (v G' c q 0 x))) = x
                  rw [(assocValue a' c).symm_apply_apply, (v G' c q 0).symm_apply_apply])
              (eΩ.symm_apply_apply ω)
        have hΦG_eq : ΦG = ea.comp ((v G c q 0).toLinearMap.rTensor T.Omega).toAddMonoidHom := by
          apply tensor_addHom_ext_of_span T.d (cris_d_span T)
          intro x b
          exact (tensorSemilinearAddHom_tmul fG eΩ.toLinearMap x (T.d b)).trans
            ((congrArg (fG x ⊗ₜ[c.base.R] ·) (selfEmbedding_omegaEquiv_d c 0 b)).trans
              (hea_gen (v G c q 0 x) b).symm)
        have hΦG'_eq : ΦG' = ea'.comp ((v G' c q 0).toLinearMap.rTensor T.Omega).toAddMonoidHom := by
          apply tensor_addHom_ext_of_span T.d (cris_d_span T)
          intro x b
          exact (tensorSemilinearAddHom_tmul fG' eΩ.toLinearMap x (T.d b)).trans
            ((congrArg (fG' x ⊗ₜ[c.base.R] ·) (selfEmbedding_omegaEquiv_d c 0 b)).trans
              (hea'_gen (v G' c q 0 x) b).symm)
        have hΦ_comp : ΦG'.comp ((ψr c q 0).rTensor T.Omega).toAddMonoidHom = ΦG := by
          apply tensor_addHom_ext_of_span T.d (cris_d_span T)
          intro x b
          rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul,
            tensorSemilinearAddHom_tmul, tensorSemilinearAddHom_tmul, hψ0_eq c q x]
          refine congrArg (· ⊗ₜ[c.base.R] _) ?_
          show assocValue a' c (v G' c q 0 ((v G' c q 0).symm ((assocValue a' c).symm
            (assocValue a c (v G c q 0 x))))) = assocValue a c (v G c q 0 x)
          rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply]
        apply hΦG'_inj
        have hlhs : ΦG' (((ψr c q 0).rTensor T.Omega) ((MG.mic c q).connection.eval 0 m)) =
            ΦG ((MG.mic c q).connection.eval 0 m) :=
          DFunLike.congr_fun hΦ_comp _
        rw [hlhs, hΦG_eq, hΦG'_eq, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, hv_conn, hv_conn,
          hea_conn, hea'_conn]
        congr 1
        rw [← hψr_comm c q 0 m, hψ0_eq c q]
        show assocValue a c (v G c q 0 ((MG.mic c q).system.proj 0 m)) =
          assocValue a' c (v G' c q 0 ((v G' c q 0).symm ((assocValue a' c).symm
            (assocValue a c (v G c q 0 ((MG.mic c q).system.proj 0 m))))))
        rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply]
      | succ r ih =>
        intro m
        apply (selfEmbedding_formStep_bijective c (MG'.mic c q).system r).1
        rw [(MG'.mic c q).connection.compat r (ψlim c q m)]
        have hstep_comm :
            ((MG'.mic c q).system.formStep r).comp
              ((ψr c q (r + 1)).rTensor (c.P.fiber (r + 1)).Omega).toAddMonoidHom =
            ((ψr c q r).rTensor (c.P.fiber r).Omega).toAddMonoidHom.comp
              ((MG.mic c q).system.formStep r) := by
          apply tensor_addHom_ext_of_span (c.P.fiber (r + 1)).d (cris_d_span (c.P.fiber (r + 1)))
          intro x b
          simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul,
            CrystalPresentation.ModuleSystem.formStep_tmul_d, hψr_step c q r x]
        have h1 : (MG'.mic c q).system.formStep r
            (((ψr c q (r + 1)).rTensor (c.P.fiber (r + 1)).Omega)
              ((MG.mic c q).connection.eval (r + 1) m)) =
            ((ψr c q r).rTensor (c.P.fiber r).Omega)
              ((MG.mic c q).system.formStep r ((MG.mic c q).connection.eval (r + 1) m)) :=
          DFunLike.congr_fun hstep_comm ((MG.mic c q).connection.eval (r + 1) m)
        rw [h1, (MG.mic c q).connection.compat r m]
        exact ih m
    have hnat : ∀ {c₁ c₂ : EmbeddedChart (selfEmbedding H)} (q₁ : c₁.P.Frame) (q₂ : c₂.P.Frame)
        (r : ℕ) (f : c₁.level r ⟶ c₂.level r) (hf) (x),
        ψr c₁ q₁ r (MG.res q₁ q₂ r f hf x) = MG'.res q₁ q₂ r f hf (ψr c₂ q₂ r x) := by
      intro c₁ c₂ q₁ q₂ r
      induction r with
      | zero =>
        intro f hf x
        rw [hψ0_eq c₁ q₁, hψ0_eq c₂ q₂]
        apply (v G' c₁ q₁ 0).injective
        apply (assocValue a' c₁).injective
        have hl : assocValue a' c₁ (v G' c₁ q₁ 0 (ψ0 c₁ q₁ (MG.res q₁ q₂ 0 f hf x))) =
            M.val.map (homOfLE f.openLE).op (assocValue a c₂ (v G c₂ q₂ 0 x)) := by
          show assocValue a' c₁ (v G' c₁ q₁ 0 ((v G' c₁ q₁ 0).symm ((assocValue a' c₁).symm
            (assocValue a c₁ (v G c₁ q₁ 0 (MG.res q₁ q₂ 0 f hf x)))))) = _
          rw [(v G' c₁ q₁ 0).apply_symm_apply, (assocValue a' c₁).apply_symm_apply, hv_res]
          exact a.laws.restrict f (v G c₂ q₂ 0 x)
        have hr : assocValue a' c₁ (v G' c₁ q₁ 0 (MG'.res q₁ q₂ 0 f hf (ψ0 c₂ q₂ x))) =
            M.val.map (homOfLE f.openLE).op (assocValue a c₂ (v G c₂ q₂ 0 x)) := by
          rw [hv_res]
          refine (a'.laws.restrict f _).trans (congrArg (M.val.map (homOfLE f.openLE).op) ?_)
          show assocValue a' c₂ (v G' c₂ q₂ 0 ((v G' c₂ q₂ 0).symm ((assocValue a' c₂).symm
            (assocValue a c₂ (v G c₂ q₂ 0 x))))) = _
          rw [(v G' c₂ q₂ 0).apply_symm_apply, (assocValue a' c₂).apply_symm_apply]
        exact hl.trans hr.symm
      | succ r ih =>
        intro f hf x
        apply (selfEmbedding_moduleSystem_step_bijective c₁ (MG'.mic c₁ q₁).system r).1
        rw [← hψr_step c₁ q₁ r]
        let f' : c₁.level r ⟶ c₂.level r :=
          selfEmbedding_levelStepHom c₁ r ≫ f ≫ selfEmbedding_levelStepInv c₂ r
        have hf' := selfEmbedding_overY f'
        rw [← MG.reduction q₁ q₂ r f' f hf' hf x, ← MG'.reduction q₁ q₂ r f' f hf' hf,
          ih f' hf', hψr_step c₂ q₂ r x]
    let φ : MG ⟶ MG' :=
      { app := fun c q ↦
          { hom := ψlim c q
            app := ψr c q
            commutes := hψr_comm c q
            horizontal := hhoriz c q }
        natural := fun qa qb r f hf x ↦ hnat qa qb r f hf x }
    refine ⟨φ, fun c q x ↦ ?_⟩
    show assocValue a' c (v G' c q 0 (ψr c q 0 x)) = assocValue a c (v G c q 0 x)
    rw [hψ0_eq c q x]
    show assocValue a' c (v G' c q 0 ((v G' c q 0).symm ((assocValue a' c).symm
      (assocValue a c (v G c q 0 x))))) = _
    rw [(v G' c q 0).apply_symm_apply, (assocValue a' c).apply_symm_apply]
  obtain ⟨φ, hφ⟩ := mkHom e e'
  obtain ⟨ψ, hψ⟩ := mkHom e' e
  have hcomp_id : ∀ {G : Crystal H} (a : Association G M conn)
      (g : E.functor.obj G ⟶ E.functor.obj G),
      (∀ c q x, assocValue a c (v G c q 0 ((g.app c q).app 0 x)) = assocValue a c (v G c q 0 x)) →
      g = 𝟙 (E.functor.obj G) := by
    intro G a g hg
    apply GlobalMIC.Hom.ext
    funext c q
    apply CrystalMIC.hom_ext_limit
    apply LinearMap.ext
    intro m
    apply (selfEmbedding_moduleSystem_proj_bijective c ((E.functor.obj G).mic c q).system 0).1
    rw [← (g.app c q).commutes 0 m]
    apply (v G c q 0).injective
    apply (assocValue a c).injective
    exact hg c q _
  have hφψ : φ ≫ ψ = 𝟙 (E.functor.obj F) := hcomp_id e (φ ≫ ψ) fun c q x ↦
    (hψ c q _).trans (hφ c q x)
  have hψφ : ψ ≫ φ = 𝟙 (E.functor.obj F') := hcomp_id e' (ψ ≫ φ) fun c q x ↦
    (hφ c q _).trans (hψ c q x)
  exact ⟨E.fullyFaithfulFunctor.preimageIso ⟨φ, ψ, hφψ, hψφ⟩⟩

local notation "upN" => ComplexShape.up ℕ

/-- Sections on an open of X as a functor on abelian sheaves. -/
@[expose] def sectionsOn (X : Scheme.{u}) (U : X.Opens) : TopCat.Sheaf AddCommGrpCat.{u} X.carrier ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)

instance instSectionsOnAdditive (X : Scheme.{u}) (U : X.Opens) :
    (sectionsOn X U).Additive :=
  inferInstanceAs ((sheafToPresheaf _ AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op U)).Additive)

/-- Paper: GB (6.2.1), p. 32. On an embedded chart a finite-level term is
the crystal evaluated at the factorial quotient tensored with its PD forms.
The differential is induced by the first-order connection of that crystal. -/
@[expose] def localComplex {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :=
  ((forget₂ (ModuleCat c.A) AddCommGrpCat).mapHomologicalComplex upN).obj
    ((fixedCrystal F c.toChart).deRhamComplex (c.P.fiber r))

/-- Paper: GB (6.2.1), p. 32. The local generator with coefficient m and
form db₁ ∧ ⋯ ∧ dbₖ. These generators pin the maps of the tensor complexes. -/
@[expose] def localForm {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (r k : ℕ)
    (m : ((coefficients H).obj F).obj (op (c.level r))) (b : Fin k → (c.P.fiber r).B) :
    (localComplex F c r).X k :=
  m ⊗ₜ[(c.P.fiber r).B] (c.P.fiber r).wedge (fun i ↦ (c.P.fiber r).d (b i))

/-- Paper: GB (6.2.1), p. 32. Descent data identifying a tower of complexes
of sheaves with the finite-level tensor complexes. The first equation includes
both change of affine chart and reduction of precision, over the given Y.
The second equation specifies functoriality in crystalline coefficients. -/
structure TensorTower.Data (E : Embedding H) where
  diagram : Crystal H ⥤ (ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ)
  chartIso (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :
    ((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj ((diagram.obj F).obj (op r)) ≅
      localComplex F c r

/-- Paper: GB (6.2.1), p. 32. Restrictions of forms and maps of coefficients act on local tensor generators. -/
structure TensorTower.Laws (E : Embedding H) (data : TensorTower.Data E) : Prop where
  restrict_form (F : Crystal H) (a b : EmbeddedChart E) {r s : ℕ} (h : r ≤ s)
      (f : a.level r ⟶ b.level s)
      (overY : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r)
      (k : ℕ) (m : ((coefficients H).obj F).obj (op (b.level s))) (z : Fin k → (b.P.fiber s).B) :
    let D := data.diagram.obj F
    let x := (data.chartIso F b s).inv.f k (localForm F b s k m z)
    (data.chartIso F a r).hom.f k (((D.obj (op r)).X k).obj.map (homOfLE f.openLE).op
      (((D.map (homOfLE h).op).f k).hom.app (op b.U.1) x)) =
      localForm F a r k (((coefficients H).obj F).map f.op m) (f.ring ∘ z)
  map_form {F G : Crystal H} (v : F ⟶ G) (c : EmbeddedChart E) (r k : ℕ)
      (m : ((coefficients H).obj F).obj (op (c.level r))) (z : Fin k → (c.P.fiber r).B) :
    let x := (data.chartIso F c r).inv.f k (localForm F c r k m z)
    (data.chartIso G c r).hom.f k (((((data.diagram.map v).app (op r)).f k).hom.app (op c.U.1)) x) =
      localForm G c r k (((coefficients H).map v).app (op (c.level r)) m) z

/-- Paper: GB (6.2.1), p. 32. The finite tensor complexes with their crystalline restriction and coefficient maps. -/
structure TensorTower (E : Embedding H) extends TensorTower.Data E where
  laws : TensorTower.Laws E toData

section TensorTowerHelpers

private theorem isAff {X : Scheme.{u}} (U : X.affineOpens) : IsAffineOpen U.1 := U.2

private def levelRing {E : Embedding H} {a b : EmbeddedChart E} {r s : ℕ}
    (f : a.level r ⟶ b.level s) : (b.P.fiber s).B →+* (a.P.fiber r).B :=
  f.ring

private def towerCrystalRes {E : Embedding H} (F : Crystal H) {a b : EmbeddedChart E} {r s : ℕ}
    (f : a.level r ⟶ b.level s) :
    (fixedCrystal F b.toChart).value (b.P.fiber s) →ₛₗ[levelRing f]
      (fixedCrystal F a.toChart).value (a.P.fiber r) where
  toFun m := ((coefficients H).obj F).map f.op m
  map_add' := map_add _
  map_smul' c m := ((coefficients H).obj F).map_smul f.op c m

private def towerOmegaMap {E : Embedding H} {a b : EmbeddedChart E} {r s : ℕ}
    (f : a.level r ⟶ b.level s) :
    (b.P.fiber s).Omega →ₛₗ[levelRing f] (a.P.fiber r).Omega :=
  haveI : Algebra.FiniteType (a.level r).chart.A (a.level r).chart.base.R := a.finiteType
  haveI : Algebra.FiniteType (b.level s).chart.A (b.level s).chart.base.R := b.finiteType
  (globalOmegaMap f).choose

private theorem towerOmegaMap_d {E : Embedding H} {a b : EmbeddedChart E} {r s : ℕ}
    (f : a.level r ⟶ b.level s) (t : (b.P.fiber s).B) :
    towerOmegaMap f ((b.P.fiber s).d t) = (a.P.fiber r).d (levelRing f t) := by
  have : Algebra.FiniteType (a.level r).chart.A (a.level r).chart.base.R := a.finiteType
  have : Algebra.FiniteType (b.level s).chart.A (b.level s).chart.base.R := b.finiteType
  exact (globalOmegaMap f).choose_spec t

private theorem isDPMorphism_cast {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J J' : Ideal S} (h : J = J') (δ : DividedPowers I) (ε : DividedPowers J)
    (f : R →+* S) (hf : δ.IsDPMorphism ε f) : δ.IsDPMorphism (h ▸ ε) f := by
  subst h; exact hf

private def toLocalForm {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (r k : ℕ) :
    ((fixedCrystal F c.toChart).value (c.P.fiber r) ⊗[(c.P.fiber r).B] (c.P.fiber r).forms k) ≃+
      (localComplex F c r).X k :=
  AddEquiv.refl _

private def crisWedgeMultilinear {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (X : Cris S) (k : ℕ) :
    (Fin k → X.Omega) →ₘₗ[X.B] X.forms k :=
  (X.alternatingRelations k).mkQ.compMultilinearMap (PiTensorProduct.tprod X.B)

private def crisFormsEquivExteriorPower {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (X : Cris S) (k : ℕ) :
    X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega :=
  let K := X.alternatingRelations k
  let a : X.Omega [⋀^Fin k]→ₗ[X.B] X.forms k :=
    { toMultilinearMap := crisWedgeMultilinear X k
      map_eq_zero_of_eq' := fun ω i j h hij ↦ (Submodule.Quotient.mk_eq_zero K).mpr
        (Submodule.subset_span ⟨ω, ⟨i, j, hij, h⟩, rfl⟩) }
  let f₀ := PiTensorProduct.lift (exteriorPower.ιMulti X.B k (M := X.Omega)).toMultilinearMap
  have hK : K ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, h⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((PiTensorProduct.lift.tprod ω).trans
      ((exteriorPower.ιMulti X.B k).map_eq_zero_of_eq ω h hij))
  let f : X.forms k →ₗ[X.B] ⋀[X.B]^k X.Omega := K.liftQ f₀ hK
  let g := exteriorPower.alternatingMapLinearEquiv a
  have hf (ω : Fin k → X.Omega) : f (X.wedge ω) = exteriorPower.ιMulti X.B k ω :=
    (K.liftQ_apply f₀ _).trans (PiTensorProduct.lift.tprod ω)
  have hg (ω : Fin k → X.Omega) : g (exteriorPower.ιMulti X.B k ω) = X.wedge ω :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a ω
  have hgf : (g.comp f).comp K.mkQ = K.mkQ := by
    apply PiTensorProduct.ext
    exact MultilinearMap.ext fun ω ↦ (congrArg g (hf ω)).trans (hg ω)
  LinearEquiv.ofLinearMap f g
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext; intro ω
      exact (congrArg f (hg ω)).trans (hf ω))
    (by
      apply LinearMap.ext; intro ω
      obtain ⟨w, rfl⟩ := K.mkQ_surjective ω
      exact DFunLike.congr_fun hgf w)

private theorem crisFormsEquivExteriorPower_wedge {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (X : Cris S) (k : ℕ) (ω : Fin k → X.Omega) :
    crisFormsEquivExteriorPower X k (X.wedge ω) = exteriorPower.ιMulti X.B k ω := by
  show (X.alternatingRelations k).liftQ _ _ ((X.alternatingRelations k).mkQ _) = _
  exact ((X.alternatingRelations k).liftQ_apply _ _).trans (PiTensorProduct.lift.tprod ω)

private def crisExteriorMap {A₁ A₂ : DividedPowerRing.{u}} {S₁ : CrisBase A₁} {S₂ : CrisBase A₂}
    [Algebra.FiniteType A₁ S₁.R] [Algebra.FiniteType A₂ S₂.R]
    {X : Cris S₁} {Y : Cris S₂} {f : X.B →+* Y.B}
    (τ : X.Omega →ₛₗ[f] Y.Omega) (k : ℕ) :
    X.forms k →ₛₗ[f] Y.forms k :=
  ((crisFormsEquivExteriorPower Y k).symm.toLinearMap.comp
    (exteriorPowerSemilinearMap k τ)).comp (crisFormsEquivExteriorPower X k).toLinearMap

private theorem crisExteriorMap_wedge {A₁ A₂ : DividedPowerRing.{u}}
    {S₁ : CrisBase A₁} {S₂ : CrisBase A₂}
    [Algebra.FiniteType A₁ S₁.R] [Algebra.FiniteType A₂ S₂.R]
    {X : Cris S₁} {Y : Cris S₂} {f : X.B →+* Y.B}
    (τ : X.Omega →ₛₗ[f] Y.Omega) (k : ℕ) (ω : Fin k → X.Omega) :
    crisExteriorMap τ k (X.wedge ω) = Y.wedge (fun i ↦ τ (ω i)) := by
  dsimp only [crisExteriorMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [crisFormsEquivExteriorPower_wedge, exteriorPowerSemilinearMap_ιMulti,
    ← crisFormsEquivExteriorPower_wedge, LinearEquiv.symm_apply_apply]

private theorem cris_forms_span {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (X : Cris S) (k : ℕ) :
    Submodule.span X.B (Set.range (fun z : Fin k → X.B ↦ X.wedge (fun i ↦ X.d (z i)))) = ⊤ := by
  let W := Submodule.span X.B (Set.range (fun z : Fin k → X.B ↦ X.wedge (fun i ↦ X.d (z i))))
  have hgen : ∀ ω : Fin k → X.Omega, X.wedge ω ∈ W := by
    have hD : Submodule.span X.B (Set.range X.d) = ⊤ := cris_d_span X
    have hstep : ∀ (n : ℕ) (ω : Fin k → X.Omega),
        (∀ i : Fin k, i.val ≥ n → ∃ b : X.B, ω i = X.d b) → X.wedge ω ∈ W := by
      intro n
      induction n with
      | zero =>
        intro ω hω
        choose b hb using fun i : Fin k ↦ hω i (Nat.zero_le _)
        have heq : ω = fun i ↦ X.d (b i) := funext hb
        rw [heq]
        exact Submodule.subset_span ⟨b, rfl⟩
      | succ m ih =>
        intro ω hω
        by_cases hm : m < k
        · let idx : Fin k := ⟨m, hm⟩
          have hmem : ω idx ∈ Submodule.span X.B (Set.range X.d) := by rw [hD]; trivial
          have hupd : ∀ w : X.Omega, w ∈ Submodule.span X.B (Set.range X.d) →
              X.wedge (Function.update ω idx w) ∈ W := by
            intro w hw
            refine Submodule.span_induction
              (p := fun w _ ↦ X.wedge (Function.update ω idx w) ∈ W)
              ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨b, rfl⟩
              refine ih (Function.update ω idx (X.d b)) fun i hi ↦ ?_
              by_cases hmi : i.val = m
              · have hieq : i = idx := Fin.ext hmi
                subst hieq
                exact ⟨b, Function.update_self _ _ _⟩
              · have hgt : i.val ≥ m + 1 := Nat.lt_of_le_of_ne hi (Ne.symm hmi)
                rw [Function.update_of_ne (fun h ↦ hmi (congrArg Fin.val h))]
                exact hω i hgt
            · show crisWedgeMultilinear X k (Function.update ω idx 0) ∈ W
              rw [MultilinearMap.map_coord_zero _ idx (Function.update_self _ _ _)]
              exact W.zero_mem
            · intro x y _ _ hx hy
              show crisWedgeMultilinear X k (Function.update ω idx (x + y)) ∈ W
              rw [MultilinearMap.map_update_add]
              exact W.add_mem hx hy
            · intro r x _ hx
              show crisWedgeMultilinear X k (Function.update ω idx (r • x)) ∈ W
              rw [MultilinearMap.map_update_smul]
              exact W.smul_mem r hx
          have h := hupd (ω idx) hmem
          rwa [Function.update_eq_self] at h
        · refine ih ω fun i hi ↦ hω i ?_
          omega
    intro ω
    exact hstep k ω fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
  apply top_unique
  intro y _
  obtain ⟨u, rfl⟩ := (X.alternatingRelations k).mkQ_surjective y
  refine PiTensorProduct.induction_on' u ?_ (fun a b ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
  intro r ω
  rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
  show ((X.alternatingRelations k).mkQ (r • PiTensorProduct.tprod X.B ω) : X.forms k) ∈ W
  rw [map_smul]
  exact W.smul_mem r (hgen ω)

/-- Two additive maps from a finite crystalline term agree if they agree on
coefficient multiples of wedges of exact differentials. -/
theorem localComplex_addHom_ext {E : Embedding H} (F : Crystal H)
    (c : EmbeddedChart E) (r k : ℕ) {Q : Type*} [AddCommGroup Q]
    (g₁ g₂ : (localComplex F c r).X k →+ Q)
    (h : ∀ m z, g₁ (localForm F c r k m z) = g₂ (localForm F c r k m z)) : g₁ = g₂ := by
  let h₁ := g₁.comp (toLocalForm F c r k).toAddMonoidHom
  let h₂ := g₂.comp (toLocalForm F c r k).toAddMonoidHom
  have heq : h₁ = h₂ :=
    tensor_addHom_ext_of_span
      (fun z : Fin k → (c.P.fiber r).B ↦ (c.P.fiber r).wedge (fun i ↦ (c.P.fiber r).d (z i)))
      (cris_forms_span (c.P.fiber r) k) fun m z ↦ h m z
  ext x
  exact DFunLike.congr_fun heq ((toLocalForm F c r k).symm x)

namespace BasisComplex

/-- Paper: GB (6.2.3), p. 33. Crystalline de Rham forms with coefficients,
evaluated on an affine thickening. -/
@[expose] def value (F : Crystal H) (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R] :=
  ((forget₂ (ModuleCat c.chart.A) AddCommGrpCat).mapHomologicalComplex upN).obj
    ((fixedCrystal F c.chart).deRhamComplex c.D)

/-- Paper: GB (6.2.1), p. 32. The local generator with coefficient m and
form db₁ ∧ ⋯ ∧ dbₖ. These generators pin the maps of the tensor complexes. -/
@[expose] def form (F : Crystal H) (c : Object H)
    [Algebra.FiniteType c.chart.A c.chart.base.R] (k : ℕ)
    (m : ((coefficients H).obj F).obj (op c)) (b : Fin k → c.D.B) :
    (value F c).X k :=
  m ⊗ₜ[c.D.B] c.D.wedge (fun i ↦ c.D.d (b i))

private def toTensor (F : Crystal H) (c : Object H)
    [Algebra.FiniteType c.chart.A c.chart.base.R] (k : ℕ) :
    ((fixedCrystal F c.chart).value c.D ⊗[c.D.B] c.D.forms k) ≃+
      (value F c).X k :=
  AddEquiv.refl _

/-- Additive maps on a basis term are determined by coefficient-valued exact monomials. -/
theorem addHom_ext (F : Crystal H)
    (c : Object H)
    [Algebra.FiniteType c.chart.A c.chart.base.R] (k : ℕ) {Q : Type*} [AddCommGroup Q]
    (g₁ g₂ : (value F c).X k →+ Q)
    (h : ∀ m z, g₁ (form F c k m z) = g₂ (form F c k m z)) : g₁ = g₂ := by
  let h₁ := g₁.comp (toTensor F c k).toAddMonoidHom
  let h₂ := g₂.comp (toTensor F c k).toAddMonoidHom
  have heq : h₁ = h₂ :=
    tensor_addHom_ext_of_span
      (fun z : Fin k → c.D.B ↦ c.D.wedge (fun i ↦ c.D.d (z i)))
      (cris_forms_span c.D k) fun m z ↦ h m z
  ext x
  exact DFunLike.congr_fun heq ((toTensor F c k).symm x)

/-- A coefficient and an arbitrary tuple of PD one-forms on the thickening. -/
@[expose] def wedge (F : Crystal H) (X : Object H)
    [Algebra.FiniteType X.chart.A X.chart.base.R] (k : ℕ)
    (m : ((coefficients H).obj F).obj (op X)) (ω : Fin k → X.D.Omega) : (value F X).X k :=
  m ⊗ₜ[X.D.B] X.D.wedge ω

theorem wedge_zero (F : Crystal H) (X : Object H)
    [Algebra.FiniteType X.chart.A X.chart.base.R] (k : ℕ) (hk : 0 < k) m :
    wedge F X k m 0 = 0 := by
  have hz : X.D.wedge (0 : Fin k → X.D.Omega) = 0 :=
    (crisWedgeMultilinear X.D k).map_coord_zero ⟨0, hk⟩ rfl
  let m₀ : (fixedCrystal F X.chart).value X.D := m
  change toTensor F X k (m₀ ⊗ₜ[X.D.B] X.D.wedge 0) = 0
  rw [hz, TensorProduct.tmul_zero, map_zero]

/-- A semilinear map of PD differentials induces the corresponding map on
coefficient-valued forms. -/
theorem pullForm (F : Crystal H) {X Y : Object H}
    [Algebra.FiniteType X.chart.A X.chart.base.R] [Algebra.FiniteType Y.chart.A Y.chart.base.R]
    (f : X ⟶ Y) (τ : Y.D.Omega →ₛₗ[f.ring] X.D.Omega) (k : ℕ) :
    ∃ q : (value F Y).X k →+ (value F X).X k, ∀ m ω,
      q (wedge F Y k m ω) =
        wedge F X k (((coefficients H).obj F).map f.op m) (fun i ↦ τ (ω i)) := by
  refine ⟨(toTensor F X k).toAddMonoidHom.comp
    ((tensorSemilinearAddHom (globalCrystalRes F f) (crisExteriorMap τ k)).comp
      (toTensor F Y k).symm.toAddMonoidHom), fun m ω ↦ ?_⟩
  show toTensor F X k (globalCrystalRes F f m ⊗ₜ[X.D.B] crisExteriorMap τ k (Y.D.wedge ω)) = _
  rw [crisExteriorMap_wedge]
  rfl

/-- Restrict the de Rham complex along an arbitrary crystalline arrow. -/
def restrict (F : Crystal H)
    {a b : Object H}
    [Algebra.FiniteType a.chart.A a.chart.base.R] [Algebra.FiniteType b.chart.A b.chart.base.R]
    (f : a ⟶ b) :
    value F b ⟶ value F a :=
  let X := b.D
  let Y := a.D
  let τ := (globalOmegaMap f).choose
  let q (k : ℕ) : (value F b).X k ⟶ (value F a).X k :=
    AddCommGrpCat.ofHom
      ((toTensor F a k).toAddMonoidHom.comp
        ((tensorSemilinearAddHom (globalCrystalRes F f) (crisExteriorMap τ k)).comp
          (toTensor F b k).symm.toAddMonoidHom))
  have hq (k : ℕ) (m : (fixedCrystal F b.chart).value X) (ω : Fin k → X.Omega) :
      q k (toTensor F b k (m ⊗ₜ[X.B] X.wedge ω)) =
        toTensor F a k (globalCrystalRes F f m ⊗ₜ[Y.B] Y.wedge (fun i ↦ τ (ω i))) := by
    show toTensor F a k (globalCrystalRes F f m ⊗ₜ[Y.B] crisExteriorMap τ k (X.wedge ω)) = _
    rw [crisExteriorMap_wedge]
  have hqb (k : ℕ) (m : (fixedCrystal F b.chart).value X) (z : Fin k → X.B) :
      q k (form F b k m z) = form F a k (globalCrystalRes F f m) (f.ring ∘ z) := by
    exact (hq k m (fun i ↦ X.d (z i))).trans
      (congrArg (fun ω ↦ toTensor F a k (globalCrystalRes F f m ⊗ₜ[Y.B] Y.wedge ω))
        (funext fun i ↦ (globalOmegaMap f).choose_spec (z i)))
  CochainComplex.ofHom q (fun k ↦ by
    ext x
    have hcomm : (q (k + 1)).hom.comp ((value F b).d k (k + 1)).hom =
        ((value F a).d k (k + 1)).hom.comp (q k).hom := by
      apply addHom_ext F b k
      intro m z
      let m₀ : (fixedCrystal F b.chart).value X := m
      have hdb : (value F b).d k (k + 1) =
          (forget₂ (ModuleCat b.chart.A) AddCommGrpCat).map
            (X.covariantDifferential ((fixedCrystal F b.chart).connection X) k) :=
        congrArg (forget₂ (ModuleCat b.chart.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
      have hda : (value F a).d k (k + 1) =
          (forget₂ (ModuleCat a.chart.A) AddCommGrpCat).map
            (Y.covariantDifferential ((fixedCrystal F a.chart).connection Y) k) :=
        congrArg (forget₂ (ModuleCat a.chart.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
      show q (k + 1) (((value F b).d k (k + 1)) (form F b k m₀ z)) =
        ((value F a).d k (k + 1)) (q k (form F b k m₀ z))
      rw [hdb, hda, hqb k m₀ z]
      let ω := fun i ↦ X.d (z i)
      let ω' := fun i ↦ Y.d (f.ring (z i))
      let w := (X.exists_wedgeLeft ω).choose
      let w' := (Y.exists_wedgeLeft ω').choose
      have hd := (X.existsUnique_covariantDifferential
        ((fixedCrystal F b.chart).connection X) k).exists.choose_spec m₀ z
      have hd' := (Y.existsUnique_covariantDifferential
        ((fixedCrystal F a.chart).connection Y) k).exists.choose_spec
        (globalCrystalRes F f m₀) (f.ring ∘ z)
      have ht : ∀ v : (fixedCrystal F b.chart).value X ⊗[X.B] X.Omega,
          q (k + 1) (toTensor F b (k + 1) (w.lTensor ((fixedCrystal F b.chart).value X) v)) =
            toTensor F a (k + 1) (w'.lTensor ((fixedCrystal F a.chart).value Y)
              (tensorSemilinearAddHom (globalCrystalRes F f) τ v)) := by
        intro v
        induction v using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          erw [map_add, map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu₁ hu₂
        | tmul n α =>
          erw [LinearMap.lTensor_tmul, (X.exists_wedgeLeft ω).choose_spec α, hq,
            tensorSemilinearAddHom_tmul, LinearMap.lTensor_tmul,
            (Y.exists_wedgeLeft ω').choose_spec (τ α)]
          have hcons : (fun i ↦ τ ((Fin.cons α ω : Fin (k + 1) → X.Omega) i)) =
              Fin.cons (τ α) ω' := by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp only [Fin.cons_zero]
            · simp only [Fin.cons_succ]; exact (globalOmegaMap f).choose_spec (z j)
          exact congrArg (fun u ↦ toTensor F a (k + 1)
            (globalCrystalRes F f n ⊗ₜ[Y.B] Y.wedge u)) hcons
      have hconn := global_connection_natural F f τ (fun z ↦ (globalOmegaMap f).choose_spec z) m₀
      exact (congrArg (q (k + 1)) hd).trans
        ((ht _).trans ((congrArg (fun v ↦ toTensor F a (k + 1)
          (w'.lTensor ((fixedCrystal F a.chart).value Y) v)) hconn).trans hd'.symm))
    exact DFunLike.congr_fun hcomm x)

theorem restrict_form (F : Crystal H)
    {a b : Object H}
    [Algebra.FiniteType a.chart.A a.chart.base.R] [Algebra.FiniteType b.chart.A b.chart.base.R]
    (f : a ⟶ b)
    (k : ℕ) (m : ((coefficients H).obj F).obj (op b)) (z : Fin k → b.D.B) :
    (restrict F f).f k (form F b k m z) =
      form F a k (((coefficients H).obj F).map f.op m) (f.ring ∘ z) := by
  let m₀ : (fixedCrystal F b.chart).value b.D := m
  show toTensor F a k
      (globalCrystalRes F f m₀ ⊗ₜ[a.D.B] crisExteriorMap ((globalOmegaMap f).choose) k
        (b.D.wedge (fun i ↦ b.D.d (z i)))) = _
  rw [crisExteriorMap_wedge]
  exact congrArg (fun ω ↦ toTensor F a k
    (globalCrystalRes F f m₀ ⊗ₜ[a.D.B] a.D.wedge ω))
    (funext fun i ↦ (globalOmegaMap f).choose_spec (z i))

theorem restrict_wedge (F : Crystal H) {X Y : Object H}
    [Algebra.FiniteType X.chart.A X.chart.base.R] [Algebra.FiniteType Y.chart.A Y.chart.base.R]
    (f : X ⟶ Y) (τ : Y.D.Omega →ₛₗ[f.ring] X.D.Omega)
    (hτ : ∀ y, τ (Y.D.d y) = X.D.d (f.ring y)) (k : ℕ) m ω :
    (restrict F f).f k (wedge F Y k m ω) =
      wedge F X k (((coefficients H).obj F).map f.op m) (fun i ↦ τ (ω i)) := by
  obtain ⟨q, hq⟩ := pullForm F f τ k
  have he : ((restrict F f).f k).hom = q := by
    apply addHom_ext F Y k
    intro n z
    refine (restrict_form F f k n z).trans ?_
    exact (hq n (fun i ↦ Y.D.d (z i))).trans
      (congrArg (wedge F X k _) (funext fun i ↦ hτ (z i))) |>.symm
  exact (DFunLike.congr_fun he _).trans (hq m ω)

theorem restrict_id (F : Crystal H)
    (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R] :
    restrict F (𝟙 c) = 𝟙 (value F c) := by
  apply HomologicalComplex.Hom.ext
  funext k
  ext x
  have h : ((restrict F (𝟙 c)).f k).hom =
      ((𝟙 (value F c) : value F c ⟶ value F c).f k).hom := by
    apply addHom_ext F c k
    intro m z
    show (restrict F (𝟙 c)).f k (form F c k m z) = form F c k m z
    refine (restrict_form F (𝟙 c) k m z).trans ?_
    have hm : ((coefficients H).obj F).map (𝟙 c).op m = m := by
      rw [op_id, ((coefficients H).obj F).map_id]; rfl
    rw [hm]; rfl
  exact DFunLike.congr_fun h x

theorem restrict_comp (F : Crystal H)
    {a b c : Object H}
    [Algebra.FiniteType a.chart.A a.chart.base.R] [Algebra.FiniteType b.chart.A b.chart.base.R]
    [Algebra.FiniteType c.chart.A c.chart.base.R]
    (f : a ⟶ b) (g : b ⟶ c) :
    restrict F (f ≫ g) = restrict F g ≫ restrict F f := by
  apply HomologicalComplex.Hom.ext
  funext k
  ext x
  have h : ((restrict F (f ≫ g)).f k).hom =
      ((restrict F g ≫ restrict F f).f k).hom := by
    apply addHom_ext F c k
    intro m z
    show (restrict F (f ≫ g)).f k (form F c k m z) =
      (restrict F f).f k ((restrict F g).f k (form F c k m z))
    rw [restrict_form F (f ≫ g) k m z,
      restrict_form F g k m z,
      restrict_form F f k (((coefficients H).obj F).map g.op m) (g.ring ∘ z)]
    have hm : ((coefficients H).obj F).map (f ≫ g).op m =
        ((coefficients H).obj F).map f.op (((coefficients H).obj F).map g.op m) := by
      rw [op_comp, ((coefficients H).obj F).map_comp_apply]
    rw [hm]; rfl
  exact DFunLike.congr_fun h x

private theorem connection_natural {F G : Crystal H}
    (v : F ⟶ G) (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R]
    (m : (fixedCrystal F c.chart).value c.D) :
    let X := c.D
    let vX : (fixedCrystal F c.chart).value X →ₗ[X.B] (fixedCrystal G c.chart).value X :=
      (((coefficients H).map v).app (op c)).hom
    vX.rTensor X.Omega ((fixedCrystal F c.chart).connection X m) =
      (fixedCrystal G c.chart).connection X (vX m) := by
  intro X vX
  obtain ⟨_, _, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r₀, hr₀, _⟩ := hsec .right
  obtain ⟨ιF, _, hιF, hιFc⟩ :=
    ((fixedCrystal F c.chart).existsUnique_connection X).exists.choose_spec l r₀ hl hr₀
  obtain ⟨ιG, hιGinj, hιG, hιGc⟩ :=
    ((fixedCrystal G c.chart).existsUnique_connection X).exists.choose_spec l r₀ hl hr₀
  let fl : (⟨c.chart, X.firstOrder⟩ : Object H) ⟶ c := c.chart.fixed.map l.op
  let fr : (⟨c.chart, X.firstOrder⟩ : Object H) ⟶ c := c.chart.fixed.map r₀.op
  let v1 : (fixedCrystal F c.chart).value X.firstOrder →ₗ[X.firstOrder.B]
      (fixedCrystal G c.chart).value X.firstOrder :=
    (((coefficients H).map v).app (op ⟨c.chart, X.firstOrder⟩)).hom
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let resF (u : (⟨c.chart, X.firstOrder⟩ : Object H) ⟶ c)
      (n : (fixedCrystal F c.chart).value X) :
      (fixedCrystal F c.chart).value X.firstOrder :=
    ((coefficients H).obj F).map u.op n
  let resG (u : (⟨c.chart, X.firstOrder⟩ : Object H) ⟶ c)
      (n : (fixedCrystal G c.chart).value X) :
      (fixedCrystal G c.chart).value X.firstOrder :=
    ((coefficients H).obj G).map u.op n
  have hnat : ∀ (u : (⟨c.chart, X.firstOrder⟩ : Object H) ⟶ c)
      (n : (fixedCrystal F c.chart).value X),
      v1 (resF u n) = resG u (vX n) := fun u n ↦ by
    have h := ((coefficients H).map v).naturality u.op
    exact congrArg (fun φ ↦ φ n) h
  have hmap : ∀ t : (fixedCrystal F c.chart).value X ⊗[X.B] X.Omega,
      v1 (ιF t) = ιG (vX.rTensor X.Omega t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, map_add, map_add, ht₁, ht₂]
    | tmul n w =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      let wz : X.Omega := Submodule.Quotient.mk z
      show v1 (ιF (n ⊗ₜ[X.B] wz)) = ιG (vX.rTensor X.Omega (n ⊗ₜ[X.B] wz))
      have hF : ιF (n ⊗ₜ[X.B] wz) = q z • resF fr n := hιF n z
      have hG : ιG (vX n ⊗ₜ[X.B] wz) = q z • resG fr (vX n) := hιG (vX n) z
      rw [LinearMap.rTensor_tmul, hF, hG, v1.map_smul]
      exact congrArg (q z • ·) (hnat fr n)
  apply hιGinj
  have h1 : ιF ((fixedCrystal F c.chart).connection X m) =
      resF fl m - resF fr m := hιFc m
  have h2 : ιG ((fixedCrystal G c.chart).connection X (vX m)) =
      resG fl (vX m) - resG fr (vX m) := hιGc (vX m)
  rw [← hmap, h1, map_sub, h2, hnat fl m, hnat fr m]

/-- The chain map induced by a morphism of crystals. -/
def changeCoeff {F G : Crystal H} (v : F ⟶ G)
    (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R] : value F c ⟶ value G c :=
  let X := c.D
  let vX : (fixedCrystal F c.chart).value X →ₗ[X.B]
      (fixedCrystal G c.chart).value X :=
    (((coefficients H).map v).app (op c)).hom
  let q (k : ℕ) : (value F c).X k ⟶ (value G c).X k :=
    AddCommGrpCat.ofHom
      ((toTensor G c k).toAddMonoidHom.comp
        ((vX.rTensor (X.forms k)).toAddMonoidHom.comp (toTensor F c k).symm.toAddMonoidHom))
  CochainComplex.ofHom q (fun k ↦ by
    ext x
    have hcomm : (q (k + 1)).hom.comp ((value F c).d k (k + 1)).hom =
        ((value G c).d k (k + 1)).hom.comp (q k).hom := by
      apply addHom_ext F c k
      intro m z
      let m₀ : (fixedCrystal F c.chart).value X := m
      have hdF : (value F c).d k (k + 1) =
          (forget₂ (ModuleCat c.chart.A) AddCommGrpCat).map
            (X.covariantDifferential ((fixedCrystal F c.chart).connection X) k) :=
        congrArg (forget₂ (ModuleCat c.chart.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
      have hdG : (value G c).d k (k + 1) =
          (forget₂ (ModuleCat c.chart.A) AddCommGrpCat).map
            (X.covariantDifferential ((fixedCrystal G c.chart).connection X) k) :=
        congrArg (forget₂ (ModuleCat c.chart.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
      show q (k + 1) (((value F c).d k (k + 1)) (form F c k m₀ z)) =
        ((value G c).d k (k + 1)) (q k (form F c k m₀ z))
      rw [hdF, hdG]
      have hqm : q k (form F c k m₀ z) = form G c k (vX m₀) z :=
        congrArg (toTensor G c k) (LinearMap.rTensor_tmul _ _ _ _)
      rw [hqm]
      let ω := fun i ↦ X.d (z i)
      let w := (X.exists_wedgeLeft ω).choose
      have hd1 := (X.existsUnique_covariantDifferential
        ((fixedCrystal F c.chart).connection X) k).exists.choose_spec m₀ z
      have hd2 := (X.existsUnique_covariantDifferential
        ((fixedCrystal G c.chart).connection X) k).exists.choose_spec (vX m₀) z
      have ht : ∀ u : (fixedCrystal F c.chart).value X ⊗[X.B] X.Omega,
          q (k + 1) (toTensor F c (k + 1) (w.lTensor ((fixedCrystal F c.chart).value X) u)) =
            toTensor G c (k + 1) (w.lTensor ((fixedCrystal G c.chart).value X)
              (vX.rTensor X.Omega u)) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          erw [map_add, map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu₁ hu₂
        | tmul n α =>
          show toTensor G c (k + 1)
              (vX.rTensor (X.forms (k + 1)) (w.lTensor _ (n ⊗ₜ[X.B] α))) = _
          rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul]
      exact (congrArg (q (k + 1)) hd1).trans
        ((ht _).trans ((congrArg (fun u ↦ toTensor G c (k + 1)
          (w.lTensor ((fixedCrystal G c.chart).value X) u))
            (connection_natural v c m₀)).trans hd2.symm))
    exact DFunLike.congr_fun hcomm x)

theorem changeCoeff_form {F G : Crystal H}
    (v : F ⟶ G) (c : Object H)
    [Algebra.FiniteType c.chart.A c.chart.base.R] (k : ℕ)
    (m : ((coefficients H).obj F).obj (op c)) (z : Fin k → c.D.B) :
    (changeCoeff v c).f k (form F c k m z) =
      form G c k (((coefficients H).map v).app (op c) m) z := by
  let m₀ : (fixedCrystal F c.chart).value c.D := m
  let vX : (fixedCrystal F c.chart).value c.D →ₗ[c.D.B]
      (fixedCrystal G c.chart).value c.D :=
    (((coefficients H).map v).app (op c)).hom
  show toTensor G c k (vX.rTensor (c.D.forms k)
      (m₀ ⊗ₜ[c.D.B] c.D.wedge (fun i ↦ c.D.d (z i)))) = _
  rw [LinearMap.rTensor_tmul]; rfl

theorem changeCoeff_id (F : Crystal H)
    (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R] :
    changeCoeff (𝟙 F) c = 𝟙 (value F c) := by
  apply HomologicalComplex.Hom.ext
  funext k; ext x
  have h : ((changeCoeff (𝟙 F) c).f k).hom =
      ((𝟙 (value F c) : value F c ⟶ value F c).f k).hom := by
    apply addHom_ext F c k
    intro m z
    show (changeCoeff (𝟙 F) c).f k (form F c k m z) = form F c k m z
    refine (changeCoeff_form (𝟙 F) c k m z).trans ?_
    have hm : ((coefficients H).map (𝟙 F)).app (op c) m = m := by
      rw [(coefficients H).map_id]; rfl
    rw [hm]
  exact DFunLike.congr_fun h x

theorem changeCoeff_comp {F G K : Crystal H}
    (v : F ⟶ G) (w : G ⟶ K) (c : Object H) [Algebra.FiniteType c.chart.A c.chart.base.R] :
    changeCoeff (v ≫ w) c =
      changeCoeff v c ≫ changeCoeff w c := by
  apply HomologicalComplex.Hom.ext
  funext k; ext x
  have h : ((changeCoeff (v ≫ w) c).f k).hom =
      ((changeCoeff v c ≫ changeCoeff w c).f k).hom := by
    apply addHom_ext F c k
    intro m z
    show (changeCoeff (v ≫ w) c).f k (form F c k m z) =
      (changeCoeff w c).f k
        ((changeCoeff v c).f k (form F c k m z))
    rw [changeCoeff_form, changeCoeff_form,
      changeCoeff_form]
    have hm : ((coefficients H).map (v ≫ w)).app (op c) m =
        ((coefficients H).map w).app (op c)
          (((coefficients H).map v).app (op c) m) := by
      rw [(coefficients H).map_comp]; rfl
    rw [hm]
  exact DFunLike.congr_fun h x

theorem changeCoeff_natural {F G : Crystal H}
    (v : F ⟶ G) {a b : Object H}
    [Algebra.FiniteType a.chart.A a.chart.base.R] [Algebra.FiniteType b.chart.A b.chart.base.R]
    (f : a ⟶ b) :
    restrict F f ≫ changeCoeff v a =
      changeCoeff v b ≫ restrict G f := by
  apply HomologicalComplex.Hom.ext
  funext k; ext x
  have h : ((restrict F f ≫ changeCoeff v a).f k).hom =
      ((changeCoeff v b ≫ restrict G f).f k).hom := by
    apply addHom_ext F b k
    intro m z
    show (changeCoeff v a).f k
        ((restrict F f).f k (form F b k m z)) =
      (restrict G f).f k
        ((changeCoeff v b).f k (form F b k m z))
    rw [restrict_form F f k m z,
      changeCoeff_form v a k (((coefficients H).obj F).map f.op m) (f.ring ∘ z),
      changeCoeff_form v b k m z,
      restrict_form G f k (((coefficients H).map v).app (op b) m) z]
    have hnat : ((coefficients H).map v).app (op a) (((coefficients H).obj F).map f.op m) =
        ((coefficients H).obj G).map f.op (((coefficients H).map v).app (op b) m) :=
      congrArg (fun φ ↦ φ m) (((coefficients H).map v).naturality f.op)
    rw [hnat]
  exact DFunLike.congr_fun h x

end BasisComplex

section
private local instance finiteTypeLevel {E : Embedding H} (c : EmbeddedChart E) (r : ℕ) :
    Algebra.FiniteType (c.level r).chart.A (c.level r).chart.base.R := c.finiteType

private def globalDeRhamMap {E : Embedding H} (F : Crystal H)
    {a b : EmbeddedChart E} {r s : ℕ} (f : a.level r ⟶ b.level s) :
    localComplex F b s ⟶ localComplex F a r :=
  BasisComplex.restrict F f

private theorem globalDeRhamMap_localForm {E : Embedding H} (F : Crystal H)
    {a b : EmbeddedChart E} {r s : ℕ} (f : a.level r ⟶ b.level s)
    (k : ℕ) (m : ((coefficients H).obj F).obj (op (b.level s))) (z : Fin k → (b.P.fiber s).B) :
    (globalDeRhamMap F f).f k (localForm F b s k m z) =
      localForm F a r k (((coefficients H).obj F).map f.op m) (levelRing f ∘ z) :=
  BasisComplex.restrict_form F f k m z

private theorem globalDeRhamMap_id {E : Embedding H} (F : Crystal H)
    (c : EmbeddedChart E) (r : ℕ) :
    globalDeRhamMap F (𝟙 (c.level r)) = 𝟙 (localComplex F c r) :=
  BasisComplex.restrict_id F (c.level r)

private theorem globalDeRhamMap_comp {E : Embedding H} (F : Crystal H)
    {a b c : EmbeddedChart E} {r s t : ℕ}
    (f : a.level r ⟶ b.level s) (g : b.level s ⟶ c.level t) :
    globalDeRhamMap F (f ≫ g) = globalDeRhamMap F g ≫ globalDeRhamMap F f :=
  BasisComplex.restrict_comp F f g

private def globalCrystalDeRhamMap {E : Embedding H} {F G : Crystal H} (v : F ⟶ G)
    (c : EmbeddedChart E) (r : ℕ) : localComplex F c r ⟶ localComplex G c r :=
  BasisComplex.changeCoeff v (c.level r)

private theorem globalCrystalDeRhamMap_localForm {E : Embedding H} {F G : Crystal H}
    (v : F ⟶ G) (c : EmbeddedChart E) (r k : ℕ)
    (m : ((coefficients H).obj F).obj (op (c.level r))) (z : Fin k → (c.P.fiber r).B) :
    (globalCrystalDeRhamMap v c r).f k (localForm F c r k m z) =
      localForm G c r k (((coefficients H).map v).app (op (c.level r)) m) z :=
  BasisComplex.changeCoeff_form v (c.level r) k m z

private theorem globalCrystalDeRhamMap_id {E : Embedding H} (F : Crystal H)
    (c : EmbeddedChart E) (r : ℕ) :
    globalCrystalDeRhamMap (𝟙 F) c r = 𝟙 (localComplex F c r) :=
  BasisComplex.changeCoeff_id F (c.level r)

private theorem globalCrystalDeRhamMap_comp {E : Embedding H} {F G K : Crystal H}
    (v : F ⟶ G) (w : G ⟶ K) (c : EmbeddedChart E) (r : ℕ) :
    globalCrystalDeRhamMap (v ≫ w) c r =
      globalCrystalDeRhamMap v c r ≫ globalCrystalDeRhamMap w c r :=
  BasisComplex.changeCoeff_comp v w (c.level r)

private theorem globalCrystalDeRhamMap_natural {E : Embedding H} {F G : Crystal H}
    (v : F ⟶ G) {a b : EmbeddedChart E} {r s : ℕ} (f : a.level r ⟶ b.level s) :
    globalDeRhamMap F f ≫ globalCrystalDeRhamMap v a r =
      globalCrystalDeRhamMap v b s ≫ globalDeRhamMap G f :=
  BasisComplex.changeCoeff_natural v f

end

private structure AmbientChart (E : Embedding H) : Type u where
  V : H.S.scheme.affineOpens
  W : E.Y.affineOpens
  over : W.1 ≤ E.g ⁻¹ᵁ V.1

private instance instAmbientChartCat (E : Embedding H) : SmallCategory (AmbientChart E) where
  Hom a b := ULift.{u} (PLift (a.V.1 ≤ b.V.1 ∧ a.W.1 ≤ b.W.1))
  id _ := ⟨⟨⟨le_rfl, le_rfl⟩⟩⟩
  comp f g := ⟨⟨⟨f.down.down.1.trans g.down.down.1, f.down.down.2.trans g.down.down.2⟩⟩⟩

private def ambientToOpens (E : Embedding H) : AmbientChart E ⥤ H.X.Opens where
  obj a := E.j ⁻¹ᵁ a.W.1
  map f := homOfLE (fun _ hx ↦ f.down.down.2 hx)

private instance instAmbientToOpensFaithful (E : Embedding H) : (ambientToOpens E).Faithful where
  map_injective {a b} {f₁ f₂} _ := by
    cases f₁ with | up p₁ => cases p₁; cases f₂ with | up p₂ => cases p₂; rfl

private instance instAmbientToOpensLocallyFull (E : Embedding H) :
    (ambientToOpens E).IsLocallyFull (Opens.grothendieckTopology H.X.carrier) where
  functorPushforward_imageSieve_mem {a b} f := by
    intro x hx
    have hxa : E.j x ∈ a.W.1 := hx
    have hxb : E.j x ∈ b.W.1 := leOfHom f hx
    have hfxa : H.f x ∈ a.V.1 := by
      rw [← E.over]; exact a.over hxa
    have hfxb : H.f x ∈ b.V.1 := by
      rw [← E.over]; exact b.over hxb
    obtain ⟨V', hV'aff, hfxV', hV'le⟩ :=
      exists_isAffineOpen_mem_and_subset (U := a.V.1 ⊓ b.V.1) (x := H.f x) ⟨hfxa, hfxb⟩
    have hxjV' : E.j x ∈ E.g ⁻¹ᵁ V' := by
      show E.g (E.j x) ∈ V'
      have : E.g (E.j x) = H.f x := congrArg (fun φ : H.X ⟶ H.S.scheme ↦ φ x) E.over
      rwa [this]
    obtain ⟨W', hW'aff, hxjW', hW'le⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (a.W.1 ⊓ b.W.1) ⊓ E.g ⁻¹ᵁ V') (x := E.j x)
        ⟨⟨hxa, hxb⟩, hxjV'⟩
    let c : AmbientChart E := ⟨⟨V', hV'aff⟩, ⟨W', hW'aff⟩, hW'le.trans inf_le_right⟩
    let ga : c ⟶ a := ⟨⟨⟨hV'le.trans inf_le_left, (hW'le.trans inf_le_left).trans inf_le_left⟩⟩⟩
    let gb : c ⟶ b := ⟨⟨⟨hV'le.trans inf_le_right, (hW'le.trans inf_le_left).trans inf_le_right⟩⟩⟩
    refine ⟨(ambientToOpens E).obj c, (ambientToOpens E).map ga, ?_, hxjW'⟩
    exact ⟨c, ga, 𝟙 _, ⟨gb, rfl⟩, (Category.id_comp _).symm⟩

private instance instAmbientToOpensCoverDense (E : Embedding H) :
    (ambientToOpens E).IsCoverDense (Opens.grothendieckTopology H.X.carrier) where
  is_cover U := by
    intro x hx
    obtain ⟨O, hOopen, hOeq⟩ := E.j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    have hxjO : E.j x ∈ (⟨O, hOopen⟩ : E.Y.Opens) := by
      have : x ∈ E.j ⁻¹' O := hOeq.symm ▸ hx
      exact this
    obtain ⟨V', hV'aff, hfxV', _⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (⊤ : H.S.scheme.Opens)) (x := H.f x) trivial
    have hxjV' : E.j x ∈ E.g ⁻¹ᵁ V' := by
      show E.g (E.j x) ∈ V'
      have : E.g (E.j x) = H.f x := congrArg (fun φ : H.X ⟶ H.S.scheme ↦ φ x) E.over
      rwa [this]
    obtain ⟨W', hW'aff, hxjW', hW'le⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (⟨O, hOopen⟩ : E.Y.Opens) ⊓ E.g ⁻¹ᵁ V')
        (x := E.j x) ⟨hxjO, hxjV'⟩
    let c : AmbientChart E := ⟨⟨V', hV'aff⟩, ⟨W', hW'aff⟩, hW'le.trans inf_le_right⟩
    have hle : (ambientToOpens E).obj c ≤ U := by
      intro y hy
      have hyO : E.j y ∈ O := (hW'le.trans inf_le_left) hy
      have : y ∈ E.j ⁻¹' O := hyO
      rwa [hOeq] at this
    exact ⟨(ambientToOpens E).obj c, homOfLE hle, ⟨⟨c, 𝟙 _, homOfLE hle, Category.id_comp _⟩⟩, hxjW'⟩

private def ambientSheafEquiv (E : Embedding H) :
    Sheaf ((ambientToOpens E).inducedTopology (Opens.grothendieckTopology H.X.carrier))
      AddCommGrpCat.{u} ≌ TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier :=
  (ambientToOpens E).sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u}

private theorem ambientSheafEquiv_map_zero (E : Embedding H)
    {F G : Sheaf ((ambientToOpens E).inducedTopology (Opens.grothendieckTopology H.X.carrier))
      AddCommGrpCat.{u}} :
    (ambientSheafEquiv E).functor.map (0 : F ⟶ G) = 0 := by
  let Eq := ambientSheafEquiv E
  apply Eq.inverse.map_injective
  have h1 : Eq.inverse.map (Eq.functor.map (0 : F ⟶ G)) =
      Eq.unitIso.inv.app F ≫ (0 : F ⟶ G) ≫ Eq.unitIso.hom.app G := by
    have hnat : (0 : F ⟶ G) ≫ Eq.unitIso.hom.app G =
        Eq.unitIso.hom.app F ≫ Eq.inverse.map (Eq.functor.map (0 : F ⟶ G)) :=
      Eq.unitIso.hom.naturality (0 : F ⟶ G)
    calc Eq.inverse.map (Eq.functor.map (0 : F ⟶ G))
        = Eq.unitIso.inv.app F ≫ Eq.unitIso.hom.app F ≫
            Eq.inverse.map (Eq.functor.map (0 : F ⟶ G)) := by
              rw [Iso.inv_hom_id_app_assoc]
      _ = Eq.unitIso.inv.app F ≫ (0 : F ⟶ G) ≫ Eq.unitIso.hom.app G := by
              rw [← hnat]
  have h2 : Eq.inverse.map (0 : Eq.functor.obj F ⟶ Eq.functor.obj G) = 0 := by
    ext c x; rfl
  rw [h1, h2, Limits.zero_comp, Limits.comp_zero]

private def AmbientChart.toEmbedded {E : Embedding H} (a : AmbientChart E) : EmbeddedChart E :=
  let hV : IsAffineOpen a.V.1 := isAff a.V
  let hW : IsAffineOpen a.W.1 := isAff a.W
  let hU : IsAffineOpen (E.j ⁻¹ᵁ a.W.1) := hW.preimage E.j
  let U : H.X.affineOpens := ⟨E.j ⁻¹ᵁ a.W.1, hU⟩
  have hover : U.1 ≤ H.f ⁻¹ᵁ a.V.1 := by
    intro x hx
    show H.f x ∈ a.V.1
    rw [← E.over]
    exact a.over hx
  let c : Chart H := ⟨a.V, U, hover⟩
  letI : Algebra c.A Γ(E.Y, a.W.1) := (E.g.appLE a.V.1 a.W.1 a.over).hom.toAlgebra
  haveI : Algebra.Smooth c.A Γ(E.Y, a.W.1) := E.g.smooth_appLE hV hW a.over
  let π : Γ(E.Y, a.W.1) →ₐ[c.A] c.base.R :=
    { toRingHom := (E.j.appLE a.W.1 U.1 le_rfl).hom
      commutes' := fun s ↦ by
        show (E.j.appLE a.W.1 U.1 le_rfl).hom ((E.g.appLE a.V.1 a.W.1 a.over).hom s) =
          (H.f.appLE a.V.1 U.1 hover).hom s
        have hcomp : E.g.appLE a.V.1 a.W.1 a.over ≫ E.j.appLE a.W.1 U.1 le_rfl =
            (E.j ≫ E.g).appLE a.V.1 U.1 (by rwa [E.over]) :=
          Scheme.Hom.appLE_comp_appLE E.j E.g a.V.1 a.W.1 U.1 a.over le_rfl
        have hcongr : ∀ (k₁ k₂ : H.X ⟶ H.S.scheme) (_ : k₁ = k₂)
            (h₁ : U.1 ≤ k₁ ⁻¹ᵁ a.V.1) (h₂ : U.1 ≤ k₂ ⁻¹ᵁ a.V.1),
            k₁.appLE a.V.1 U.1 h₁ = k₂.appLE a.V.1 U.1 h₂ := fun _ _ hk _ _ ↦ by subst hk; rfl
        have hcomp2 : (E.j ≫ E.g).appLE a.V.1 U.1 (by rwa [E.over]) =
            H.f.appLE a.V.1 U.1 hover := hcongr (E.j ≫ E.g) H.f E.over _ hover
        exact ConcreteCategory.congr_hom (hcomp.trans hcomp2) s }
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨p, hp⟩ := E.j.app_surjective a.W.1 hW y
    refine ⟨p, ?_⟩
    show (E.j.appLE a.W.1 (E.j ⁻¹ᵁ a.W.1) le_rfl).hom p = y
    have happ : E.j.appLE a.W.1 (E.j ⁻¹ᵁ a.W.1) le_rfl = E.j.app a.W.1 := by
      simp only [Scheme.Hom.appLE, homOfLE_refl, op_id, H.X.presheaf.map_id, Category.comp_id]
    rw [happ]; exact hp
  haveI : Algebra.FiniteType c.A c.base.R := Algebra.FiniteType.of_surjective π hsurj
  haveI : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hpb : IsPullback (Spec.map (E.j.appLE a.W.1 (E.j ⁻¹ᵁ a.W.1) le_rfl))
      hU.fromSpec hW.fromSpec E.j :=
    IsOpenImmersion.isPullback
      (Spec.map (E.j.appLE a.W.1 (E.j ⁻¹ᵁ a.W.1) le_rfl)) hU.fromSpec hW.fromSpec E.j
      (IsAffineOpen.SpecMap_appLE_fromSpec E.j hW hU le_rfl).symm
      (by rw [hW.opensRange_fromSpec, hU.opensRange_fromSpec])
  { toChart := c
    P := ⟨Γ(E.Y, a.W.1), π, hsurj⟩
    ambient := hW.fromSpec
    ambientOpen := inferInstance
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec E.g hV hW a.over).symm
    square := hpb
    finiteType := inferInstance }

private def EmbeddedChart.toAmbientChart {E : Embedding H} (c : EmbeddedChart E) :
    AmbientChart E :=
  let hV : IsAffineOpen c.V.1 := isAff c.V
  let W : E.Y.affineOpens := ⟨c.ambient.opensRange, isAffineOpen_opensRange c.ambient⟩
  have hover : W.1 ≤ E.g ⁻¹ᵁ c.V.1 := by
    rintro _ ⟨p, rfl⟩
    show E.g (c.ambient p) ∈ c.V.1
    have h := congrArg (fun φ : Spec (CommRingCat.of c.P.P) ⟶ H.S.scheme ↦ φ p) c.overBase
    change E.g (c.ambient p) =
      hV.fromSpec ((Spec.map (CommRingCat.ofHom (algebraMap c.A c.P.P))) p) at h
    rw [h]
    have hmem : hV.fromSpec ((Spec.map (CommRingCat.ofHom (algebraMap c.A c.P.P))) p) ∈
        hV.fromSpec.opensRange := ⟨_, rfl⟩
    rwa [hV.opensRange_fromSpec] at hmem
  ⟨c.V, W, hover⟩

private theorem EmbeddedChart.toAmbientChart_U_eq {E : Embedding H} (c : EmbeddedChart E) :
    c.toAmbientChart.toEmbedded.U.1 = c.U.1 := by
  have hU : IsAffineOpen c.U.1 := isAff c.U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let fπ : Spec Γ(H.X, c.U.1) ⟶ Spec (CommRingCat.of c.P.P) :=
    Spec.map (CommRingCat.ofHom c.P.π.toRingHom)
  have hsq : IsPullback fπ hU.fromSpec c.ambient E.j := c.square
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (iU := hU.fromSpec) (iV := c.ambient) hsq ⊤
  have hUrng : hU.fromSpec.opensRange = c.U.1 := hU.opensRange_fromSpec
  have hl : hU.fromSpec ''ᵁ (fπ ⁻¹ᵁ ⊤) = c.U.1 := by
    rw [Scheme.Hom.preimage_top]
    refine Eq.trans ?_ hUrng
    ext x
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩⟩
  have hr : E.j ⁻¹ᵁ (c.ambient ''ᵁ ⊤) = c.toAmbientChart.toEmbedded.U.1 := by
    have htop : c.ambient ''ᵁ ⊤ = c.ambient.opensRange := by
      ext y; exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, trivial, hp⟩⟩
    rw [htop]; rfl
  exact hr.symm.trans (h.symm.trans hl)

private theorem ambient_opensRange_le {E : Embedding H} {a b : AmbientChart E} (f : a ⟶ b) :
    a.toEmbedded.ambient.opensRange ≤ b.toEmbedded.ambient.opensRange := by
  have ha : IsAffineOpen a.W.1 := isAff a.W
  have hb : IsAffineOpen b.W.1 := isAff b.W
  show ha.fromSpec.opensRange ≤ hb.fromSpec.opensRange
  rw [ha.opensRange_fromSpec, hb.opensRange_fromSpec]
  exact f.down.down.2

private def ambientLevelArrow {E : Embedding H} {a b : AmbientChart E} (f : a ⟶ b)
    {r s : ℕ} (h : r ≤ s) : a.toEmbedded.level r ⟶ b.toEmbedded.level s :=
  (existsUnique_levelRestriction a.toEmbedded b.toEmbedded f.down.down.1
    (ambient_opensRange_le f) r s h).exists.choose

private theorem ambientLevelArrow_overY {E : Embedding H} {a b : AmbientChart E} (f : a ⟶ b)
    {r s : ℕ} (h : r ≤ s) :
    Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow f h))) ≫ b.toEmbedded.toAmbient s =
      a.toEmbedded.toAmbient r :=
  (existsUnique_levelRestriction a.toEmbedded b.toEmbedded f.down.down.1
    (ambient_opensRange_le f) r s h).exists.choose_spec

private theorem ambientLevelArrow_unique {E : Embedding H} {a b : AmbientChart E} (f : a ⟶ b)
    {r s : ℕ} (h : r ≤ s) (g : a.toEmbedded.level r ⟶ b.toEmbedded.level s)
    (hg : Spec.map (CommRingCat.ofHom (levelRing g)) ≫ b.toEmbedded.toAmbient s = a.toEmbedded.toAmbient r) :
    g = ambientLevelArrow f h :=
  (existsUnique_levelRestriction a.toEmbedded b.toEmbedded f.down.down.1
    (ambient_opensRange_le f) r s h).unique hg (ambientLevelArrow_overY f h)

private theorem ambientLevelArrow_id {E : Embedding H} (a : AmbientChart E) (r : ℕ) :
    ambientLevelArrow (𝟙 a) (le_refl r) = 𝟙 (a.toEmbedded.level r) :=
  (ambientLevelArrow_unique (𝟙 a) (le_refl r) (𝟙 _) (by
    show Spec.map (𝟙 _) ≫ a.toEmbedded.toAmbient r = a.toEmbedded.toAmbient r
    rw [Spec.map_id, Category.id_comp])).symm

private theorem ambientLevelArrow_comp {E : Embedding H} {a b c : AmbientChart E}
    (f : a ⟶ b) (g : b ⟶ c) {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    ambientLevelArrow (f ≫ g) (hrs.trans hst) =
      ambientLevelArrow f hrs ≫ ambientLevelArrow g hst := by
  symm
  refine ambientLevelArrow_unique (f ≫ g) (hrs.trans hst) _ ?_
  have hcomp : Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow f hrs ≫ ambientLevelArrow g hst))) =
      Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow f hrs))) ≫
        Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow g hst))) := by
    rw [← Spec.map_comp]; rfl
  rw [hcomp, Category.assoc, ambientLevelArrow_overY g hst, ambientLevelArrow_overY f hrs]

private def ambientBasicChart {E : Embedding H} (b : AmbientChart E)
    (s : Γ(H.S.scheme, b.V.1)) (g : Γ(E.Y, b.W.1))
    (hgs : E.Y.basicOpen g ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s) : AmbientChart E :=
  ⟨⟨H.S.scheme.basicOpen s, (isAff b.V).basicOpen s⟩,
   ⟨E.Y.basicOpen g, (isAff b.W).basicOpen g⟩, hgs⟩

private def ambientBasicHom {E : Embedding H} (b : AmbientChart E)
    (s : Γ(H.S.scheme, b.V.1)) (g : Γ(E.Y, b.W.1))
    (hgs : E.Y.basicOpen g ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s) :
    ambientBasicChart b s g hgs ⟶ b :=
  ⟨⟨⟨H.S.scheme.basicOpen_le s, E.Y.basicOpen_le g⟩⟩⟩

private theorem ambientLevelArrow_parameterMap {E : Embedding H} {a b : AmbientChart E}
    (f : a ⟶ b) (r : ℕ) (p : Γ(E.Y, b.W.1)) :
    levelRing (ambientLevelArrow f (le_refl r)) (b.toEmbedded.P.parameterMap r p) =
      a.toEmbedded.P.parameterMap r ((E.Y.presheaf.map (homOfLE f.down.down.2).op).hom p) := by
  have haW : IsAffineOpen a.W.1 := isAff a.W
  have hbW : IsAffineOpen b.W.1 := isAff b.W
  have : IsOpenImmersion hbW.fromSpec := hbW.isOpenImmersion_fromSpec
  let arr := ambientLevelArrow f (le_refl r)
  let paramA : Γ(E.Y, a.W.1) →+* (a.toEmbedded.P.fiber r).B := a.toEmbedded.P.parameterMap r
  let paramB : Γ(E.Y, b.W.1) →+* (b.toEmbedded.P.fiber r).B := b.toEmbedded.P.parameterMap r
  have hover : Spec.map (CommRingCat.ofHom (levelRing arr)) ≫
      Spec.map (CommRingCat.ofHom paramB) ≫ hbW.fromSpec =
      Spec.map (CommRingCat.ofHom paramA) ≫ haW.fromSpec :=
    ambientLevelArrow_overY f (le_refl r)
  have hamb : haW.fromSpec =
      Spec.map (E.Y.presheaf.map (homOfLE f.down.down.2).op) ≫ hbW.fromSpec := by
    have h := (IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 E.Y) hbW haW f.down.down.2).symm
    rw [Category.comp_id] at h
    have hid : (𝟙 E.Y : E.Y ⟶ E.Y).appLE b.W.1 a.W.1 f.down.down.2 =
        E.Y.presheaf.map (homOfLE f.down.down.2).op := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact Category.id_comp _
    rwa [hid] at h
  have h1 : Spec.map (CommRingCat.ofHom ((levelRing arr).comp paramB)) ≫ hbW.fromSpec =
      Spec.map (CommRingCat.ofHom (paramA.comp (E.Y.presheaf.map (homOfLE f.down.down.2).op).hom)) ≫
        hbW.fromSpec := by
    have hl : Spec.map (CommRingCat.ofHom ((levelRing arr).comp paramB)) =
        Spec.map (CommRingCat.ofHom (levelRing arr)) ≫ Spec.map (CommRingCat.ofHom paramB) := by
      rw [← Spec.map_comp]; rfl
    have hr : Spec.map (CommRingCat.ofHom (paramA.comp
        (E.Y.presheaf.map (homOfLE f.down.down.2).op).hom)) =
        Spec.map (CommRingCat.ofHom paramA) ≫
          Spec.map (E.Y.presheaf.map (homOfLE f.down.down.2).op) := by
      rw [← Spec.map_comp]; rfl
    rw [hl, hr, Category.assoc, Category.assoc, ← hamb]
    exact hover
  have h2 := (cancel_mono hbW.fromSpec).mp h1
  have h3 := Spec.fullyFaithful.map_injective h2
  exact ConcreteCategory.congr_hom (Quiver.Hom.op_inj h3) p

private theorem isLocalization_ambientBasic {E : Embedding H} (b : AmbientChart E)
    (s : Γ(H.S.scheme, b.V.1)) (g : Γ(E.Y, b.W.1))
    (hgs : E.Y.basicOpen g ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s) (r : ℕ) :
    let b' := ambientBasicChart b s g hgs
    let f := ambientLevelArrow (ambientBasicHom b s g hgs) (le_refl r)
    letI : Algebra (b.toEmbedded.P.fiber r).B (b'.toEmbedded.P.fiber r).B :=
      (levelRing f).toAlgebra
    IsLocalization.Away (b.toEmbedded.P.parameterMap r g) (b'.toEmbedded.P.fiber r).B ∧
      (b.toEmbedded.P.fiber r).B.ideal.map (levelRing f) = (b'.toEmbedded.P.fiber r).B.ideal := by
  intro b' f
  let be := b.toEmbedded
  let b'e := b'.toEmbedded
  let X := be.P.fiber r
  let X' := b'e.P.fiber r
  let fring : X.B →+* X'.B := levelRing f
  let : Algebra X.B X'.B := fring.toAlgebra
  let u : X.B := be.P.parameterMap r g
  have hbV : IsAffineOpen b.V.1 := isAff b.V
  have hbW : IsAffineOpen b.W.1 := isAff b.W
  have hbU : IsAffineOpen be.U.1 := isAff be.U
  let resS : Γ(H.S.scheme, b.V.1) →+* Γ(H.S.scheme, H.S.scheme.basicOpen s) :=
    (H.S.scheme.presheaf.map (homOfLE (H.S.scheme.basicOpen_le s)).op).hom
  let resY : Γ(E.Y, b.W.1) →+* Γ(E.Y, E.Y.basicOpen g) :=
    (E.Y.presheaf.map (homOfLE (E.Y.basicOpen_le g)).op).hom
  have hleU : b'e.U.1 ≤ be.U.1 := fun _ hx ↦ E.Y.basicOpen_le g hx
  let resX : Γ(H.X, be.U.1) →+* Γ(H.X, b'e.U.1) :=
    (H.X.presheaf.map (homOfLE hleU).op).hom
  let : Algebra Γ(H.S.scheme, b.V.1) Γ(H.S.scheme, H.S.scheme.basicOpen s) :=
    (H.S.scheme.presheaf.map (homOfLE (H.S.scheme.basicOpen_le s)).op).hom.toAlgebra
  let : Algebra Γ(E.Y, b.W.1) Γ(E.Y, E.Y.basicOpen g) :=
    (E.Y.presheaf.map (homOfLE (E.Y.basicOpen_le g)).op).hom.toAlgebra
  let : Algebra Γ(H.X, be.U.1) Γ(H.X, b'e.U.1) := resX.toAlgebra
  have hlocS : IsLocalization.Away s Γ(H.S.scheme, H.S.scheme.basicOpen s) :=
    hbV.isLocalization_basicOpen s
  have hlocY : IsLocalization.Away g Γ(E.Y, E.Y.basicOpen g) :=
    hbW.isLocalization_basicOpen g
  let gX : Γ(H.X, be.U.1) := be.P.π g
  have hU_basic : b'e.U.1 = H.X.basicOpen gX := by
    have h := Scheme.basicOpen_appLE E.j be.U.1 b.W.1 le_rfl g
    show E.j ⁻¹ᵁ E.Y.basicOpen g = H.X.basicOpen (E.j.appLE b.W.1 be.U.1 le_rfl g)
    rw [h]
    exact (inf_eq_right.mpr hleU).symm
  have hlocX : IsLocalization.Away gX Γ(H.X, b'e.U.1) := by
    let : Algebra Γ(H.X, be.U.1) Γ(H.X, H.X.basicOpen gX) :=
      (H.X.presheaf.map (homOfLE (H.X.basicOpen_le gX)).op).hom.toAlgebra
    have h1 : IsLocalization.Away gX Γ(H.X, H.X.basicOpen gX) :=
      hbU.isLocalization_basicOpen gX
    let eU_ring : Γ(H.X, H.X.basicOpen gX) ≃+* Γ(H.X, b'e.U.1) :=
      (H.X.presheaf.mapIso (eqToIso hU_basic).op).commRingCatIsoToRingEquiv
    let eU : Γ(H.X, H.X.basicOpen gX) ≃ₐ[Γ(H.X, be.U.1)] Γ(H.X, b'e.U.1) :=
      AlgEquiv.ofCommutes eU_ring fun x ↦ by
        show (H.X.presheaf.map (eqToHom hU_basic).op).hom
            ((H.X.presheaf.map (homOfLE (H.X.basicOpen_le gX)).op).hom x) =
          resX x
        exact (ConcreteCategory.congr_hom
          (H.X.presheaf.map_comp (homOfLE (H.X.basicOpen_le gX)).op
            (eqToHom hU_basic).op) x).symm
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers gX) eU
  let πB : Γ(E.Y, b.W.1) →+* Γ(H.X, be.U.1) := be.P.π.toRingHom
  let πB' : Γ(E.Y, E.Y.basicOpen g) →+* Γ(H.X, b'e.U.1) := b'e.P.π.toRingHom
  have hπ_comm : ∀ p : Γ(E.Y, b.W.1), πB' (resY p) = resX (πB p) := fun p ↦ by
    have h1 := Scheme.Hom.appLE_map E.j (le_refl be.U.1) (homOfLE hleU).op
    have h2 := Scheme.Hom.map_appLE E.j (le_refl b'e.U.1) (homOfLE (E.Y.basicOpen_le g)).op
    exact ConcreteCategory.congr_hom (h2.trans h1.symm) p
  have hker_le : RingHom.ker b'e.P.π.toRingHom ≤ (RingHom.ker be.P.π.toRingHom).map resY := by
    show RingHom.ker πB' ≤ (RingHom.ker πB).map resY
    intro p' hp'
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers g) p'
    have hp0 : p' * resY (g ^ n) = resY p := hp
    have hres0 : resX (πB p) = 0 := by
      rw [← hπ_comm p, ← hp0, map_mul, RingHom.mem_ker.mp hp', zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers gX) Γ(H.X, b'e.U.1) (πB p)).mp hres0
    have hm0 : (πB g) ^ m * πB p = 0 := hm
    have hmem : g ^ m * p ∈ RingHom.ker πB := by
      rw [RingHom.mem_ker, map_mul, map_pow]
      exact hm0
    have hunit : IsUnit (resY (g ^ (m + n))) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(E.Y, E.Y.basicOpen g)) g).pow (m + n)
    have hmul : resY (g ^ (m + n)) * p' = resY (g ^ m * p) := by
      calc resY (g ^ (m + n)) * p'
          = resY (g ^ m) * (p' * resY (g ^ n)) := by rw [pow_add, map_mul]; ring
        _ = resY (g ^ m) * resY p := by rw [hp0]
        _ = resY (g ^ m * p) := (map_mul _ _ _).symm
    let uY := hunit.unit
    have huY : (uY : Γ(E.Y, E.Y.basicOpen g)) = resY (g ^ (m + n)) := hunit.unit_spec
    have hmem2 : p' = ((uY⁻¹ : (Γ(E.Y, E.Y.basicOpen g))ˣ) : Γ(E.Y, E.Y.basicOpen g)) *
        resY (g ^ m * p) := by
      rw [← hmul, ← mul_assoc, ← huY, Units.inv_mul, one_mul]
    rw [hmem2]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem resY hmem)
  have hidealS : b'e.A.ideal = be.A.ideal.map resS := by
    refine le_antisymm ?_
      (H.S.dividedPowers.naturality (homOfLE (H.S.scheme.basicOpen_le s)).op).ideal_comp
    let M_S : H.S.scheme.Modules := H.S.ideal.toSheafOfModules
    have : M_S.IsQuasicoherent := H.S.isQuasicoherent
    let : Module Γ(H.S.scheme, b.V.1) Γ(M_S, H.S.scheme.basicOpen s) :=
      Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M_S (H.S.scheme.basicOpen_le s)
    let lI := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M_S
      (H.S.scheme.basicOpen_le s)
    have hlocI : IsLocalizedModule.Away s lI :=
      Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ
        M_S hbV s rfl (H.S.scheme.basicOpen_le s)
    intro x hx
    let xS : Γ(H.S.scheme, H.S.scheme.basicOpen s) := x
    let x₀ : Γ(M_S, H.S.scheme.basicOpen s) := ⟨xS, hx⟩
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalizedModule.surj (Submonoid.powers s) lI x₀
    have hval : resS (s ^ n) * xS = resS y.val := congrArg Subtype.val hxy
    have hunit : IsUnit (resS (s ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit
        (S := Γ(H.S.scheme, H.S.scheme.basicOpen s)) s).pow n
    let uS := hunit.unit
    have huS : (uS : Γ(H.S.scheme, H.S.scheme.basicOpen s)) = resS (s ^ n) := hunit.unit_spec
    have hx' : xS = ((uS⁻¹ : (Γ(H.S.scheme, H.S.scheme.basicOpen s))ˣ) :
        Γ(H.S.scheme, H.S.scheme.basicOpen s)) * resS y.val := by
      rw [← hval, ← mul_assoc, ← huS, Units.inv_mul, one_mul]
    show xS ∈ be.A.ideal.map resS
    rw [hx']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem resS y.property)
  let L := Localization.Away u
  let ι : X.B →+* L := algebraMap X.B L
  have hflatL_mod : Module.Flat X.B L := IsLocalization.flat L (Submonoid.powers u)
  have hflatL : ι.Flat := RingHom.flat_algebraMap_iff.mpr hflatL_mod
  let paramB : Γ(E.Y, b.W.1) →+* X.B := be.P.parameterMap r
  have huL : IsUnit ((ι.comp paramB) g) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) u
  let mapP' : Γ(E.Y, E.Y.basicOpen g) →+* L :=
    IsLocalization.Away.lift (S := Γ(E.Y, E.Y.basicOpen g)) g (g := ι.comp paramB) huL
  have hmapP'_resY : mapP'.comp resY = ι.comp paramB := by
    ext p
    exact IsLocalization.Away.lift_eq (S := Γ(E.Y, E.Y.basicOpen g)) g huL p
  have hι_ext := DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
    X.B ι (Or.inr (Or.inr hflatL))
  let δL : DividedPowers (X.B.ideal.map ι) := hι_ext.choose
  have hι_dp : X.B.dividedPowers.IsDPMorphism δL ι := hι_ext.choose_spec
  let L_dp : DividedPowerRing.{u} := .of L (X.B.ideal.map ι) δL
  have hcarriesL : (RingHom.ker b'e.P.π.toRingHom).map mapP' ≤ L_dp.ideal := by
    calc (RingHom.ker b'e.P.π.toRingHom).map mapP'
        ≤ ((RingHom.ker be.P.π.toRingHom).map resY).map mapP' := Ideal.map_mono hker_le
      _ = (RingHom.ker be.P.π.toRingHom).map (mapP'.comp resY) := Ideal.map_map _ _
      _ = (RingHom.ker be.P.π.toRingHom).map (ι.comp (be.P.parameterMap r)) := by
            rw [hmapP'_resY]; rfl
      _ = ((RingHom.ker be.P.π.toRingHom).map (be.P.parameterMap r)).map ι := (Ideal.map_map _ _).symm
      _ ≤ X.B.ideal.map ι := Ideal.map_mono (by
            have := (truncatedCompatibleEnvelope be.A (algebraMap be.A be.P.P)
              (RingHom.ker be.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
              ⟨r + 1, Nat.zero_lt_succ _⟩).carries
            exact this)
  have hbase_comm : (mapP'.comp (algebraMap b'e.A b'e.P.P)).comp resS =
      ι.comp (algebraMap be.A X.B) := by
    ext a
    show mapP' ((E.g.appLE b'.V.1 b'.W.1 b'.over).hom (resS a)) = ι (algebraMap be.A X.B a)
    have h1 : (E.g.appLE b'.V.1 b'.W.1 b'.over).hom (resS a) =
        resY ((E.g.appLE b.V.1 b.W.1 b.over).hom a) := by
      have ha := Scheme.Hom.map_appLE E.g b'.over (homOfLE (H.S.scheme.basicOpen_le s)).op
      have hb := Scheme.Hom.appLE_map E.g b.over (homOfLE (E.Y.basicOpen_le g)).op
      exact ConcreteCategory.congr_hom (ha.trans hb.symm) a
    rw [h1]
    exact (RingHom.congr_fun hmapP'_resY _).trans rfl
  have hcompatL : Crystalline.DividedPowerRing.IsCompatible b'e.A L_dp
      (mapP'.comp (algebraMap b'e.A b'e.P.P)) := by
    obtain ⟨ε, hεA, hεX⟩ := X.compatible
    let Xsum : DividedPowerRing.{u} := .of X.B (X.B.ideal + be.A.ideal.map (algebraMap be.A X.B)) ε
    have hε_ext := DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
      Xsum ι (Or.inr (Or.inr hflatL))
    let εL₀ : DividedPowers ((X.B.ideal + be.A.ideal.map (algebraMap be.A X.B)).map ι) :=
      hε_ext.choose
    have hεL₀_dp : ε.IsDPMorphism εL₀ ι := hε_ext.choose_spec
    let resS_A : be.A →+* b'e.A := resS
    let mapA' : b'e.A →+* L_dp := mapP'.comp (algebraMap b'e.A b'e.P.P)
    have hbase_commA : mapA'.comp resS_A = ι.comp (algebraMap be.A X.B) := hbase_comm
    have hid_eq : (X.B.ideal + be.A.ideal.map (algebraMap be.A X.B)).map ι =
        L_dp.ideal + b'e.A.ideal.map (mapP'.comp (algebraMap b'e.A b'e.P.P)) := by
      have hmap2 : (be.A.ideal.map resS_A).map mapA' = be.A.ideal.map (mapA'.comp resS_A) :=
        Ideal.map_map resS_A mapA'
      have hidealS_A : b'e.A.ideal = be.A.ideal.map resS_A := hidealS
      rw [Ideal.add_eq_sup, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map, ← hbase_commA,
        ← hmap2, ← hidealS_A]
    let εL : DividedPowers (L_dp.ideal + b'e.A.ideal.map (mapP'.comp (algebraMap b'e.A b'e.P.P))) :=
      hid_eq ▸ εL₀
    have hεL_dp : ε.IsDPMorphism εL ι := isDPMorphism_cast hid_eq ε εL₀ ι hεL₀_dp
    refine ⟨εL, ?_, ?_⟩
    · have hresS_dp := H.S.dividedPowers.naturality (homOfLE (H.S.scheme.basicOpen_le s)).op
      have hcomp_dp : be.A.dividedPowers.IsDPMorphism εL (mapA'.comp resS_A) := by
        rw [hbase_commA]
        exact hεL_dp.comp _ hεA
      exact DividedPowers.IsDPMorphism.of_comp be.A.dividedPowers b'e.A.dividedPowers εL
        resS_A mapA' hidealS hresS_dp hcomp_dp
    · exact DividedPowers.IsDPMorphism.of_comp X.B.dividedPowers L_dp.dividedPowers εL
        ι (RingHom.id L) rfl hι_dp
        (by rw [RingHom.id_comp]; exact hεL_dp.comp _ hεX)
  have htruncL : (((r + 1).factorial : ℕ) : L_dp) • L_dp.dividedPowers.pdFiltration (r + 1) = ⊥ := by
    have hmapF : (X.B.dividedPowers.pdFiltration (r + 1)).map ι =
        L_dp.dividedPowers.pdFiltration (r + 1) :=
      hι_dp.map_pdFiltration_eq rfl (r + 1)
    have htruncX : (((r + 1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (r + 1) = ⊥ :=
      truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot be.A (algebraMap be.A be.P.P)
        (RingHom.ker be.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
        ⟨r + 1, Nat.zero_lt_succ _⟩
    rw [← hmapF]
    refine le_antisymm ?_ bot_le
    intro z hz
    rw [Ideal.mem_bot]
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    have hle : (X.B.dividedPowers.pdFiltration (r + 1)).map ι ≤
        Submodule.comap (LinearMap.lsmul L L (((r + 1).factorial : ℕ) : L)) ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      show (((r + 1).factorial : ℕ) : L) * ι y = 0
      rw [← map_natCast ι, ← map_mul]
      have h0 : (((r + 1).factorial : ℕ) : X.B) * y = 0 := by
        have hm : (((r + 1).factorial : ℕ) : X.B) • y ∈
            (((r + 1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (r + 1) :=
          Set.smul_mem_smul_set hy
        rw [htruncX, Ideal.mem_bot] at hm
        exact hm
      rw [h0, map_zero]
    exact hle hw
  let TL' : CompatibleTarget b'e.A (algebraMap b'e.A b'e.P.P) (RingHom.ker b'e.P.π.toRingHom) :=
    ⟨L_dp, mapP', hcarriesL, hcompatL⟩
  obtain ⟨φ, ⟨hφ_map, hφ_dp⟩, _⟩ :=
    truncatedCompatibleEnvelope_existsUnique b'e.A (algebraMap b'e.A b'e.P.P)
      (RingHom.ker b'e.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
      ⟨r + 1, Nat.zero_lt_succ _⟩ TL' htruncL
  have hfu : IsUnit (fring u) := by
    have h1 := ambientLevelArrow_parameterMap (ambientBasicHom b s g hgs) r g
    show IsUnit (fring (be.P.parameterMap r g))
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(E.Y, E.Y.basicOpen g)) g).map
      (b'e.P.parameterMap r)
  let ψ : L →+* X'.B := IsLocalization.Away.lift (S := L) u (g := fring) hfu
  have hψ_ι : ψ.comp ι = fring := by
    ext x; exact IsLocalization.Away.lift_eq (S := L) u hfu x
  have hψ_dp : L_dp.dividedPowers.IsDPMorphism X'.B.dividedPowers ψ :=
    DividedPowers.IsDPMorphism.of_comp X.B.dividedPowers L_dp.dividedPowers X'.B.dividedPowers
      ι ψ rfl hι_dp (by rw [hψ_ι]; exact f.pd)
  have hψ_mapP' : ψ.comp mapP' = b'e.P.parameterMap r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g) (S := Γ(E.Y, E.Y.basicOpen g))
    ext p
    show ψ (mapP' (resY p)) = b'e.P.parameterMap r (resY p)
    have hp1 : mapP' (resY p) = ι (paramB p) := RingHom.congr_fun hmapP'_resY p
    have hp2 : ψ (ι (paramB p)) = fring (paramB p) := RingHom.congr_fun hψ_ι (paramB p)
    rw [hp1, hp2]
    exact ambientLevelArrow_parameterMap (ambientBasicHom b s g hgs) r p
  have hψφ : ψ.comp φ = RingHom.id X'.B := by
    let TX' : CompatibleTarget b'e.A (algebraMap b'e.A b'e.P.P) (RingHom.ker b'e.P.π.toRingHom) :=
      truncatedCompatibleEnvelope b'e.A (algebraMap b'e.A b'e.P.P)
        (RingHom.ker b'e.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
        ⟨r + 1, Nat.zero_lt_succ _⟩
    have htruncX' := truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot b'e.A
      (algebraMap b'e.A b'e.P.P) (RingHom.ker b'e.P.π.toRingHom)
      ⟨(r + 1).factorial, Nat.factorial_pos _⟩ ⟨r + 1, Nat.zero_lt_succ _⟩
    have hu := truncatedCompatibleEnvelope_existsUnique b'e.A (algebraMap b'e.A b'e.P.P)
      (RingHom.ker b'e.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
      ⟨r + 1, Nat.zero_lt_succ _⟩ TX' htruncX'
    exact hu.unique
      ⟨by
        ext p
        exact (congrArg ψ (RingHom.congr_fun hφ_map p)).trans (RingHom.congr_fun hψ_mapP' p),
       hψ_dp.comp _ hφ_dp⟩
      ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id X'.B.dividedPowers).isDPMorphism⟩
  have hφf : φ.comp fring = ι := by
    have hcompatL0 : Crystalline.DividedPowerRing.IsCompatible be.A L_dp
        ((ι.comp (be.P.parameterMap r)).comp (algebraMap be.A be.P.P)) := by
      obtain ⟨ε, hεA, hεX⟩ := X.compatible
      let Xsum : DividedPowerRing.{u} := .of X.B (X.B.ideal + be.A.ideal.map (algebraMap be.A X.B)) ε
      have hε_ext := DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
        Xsum ι (Or.inr (Or.inr hflatL))
      let εL₀ := hε_ext.choose
      have hεL₀_dp : ε.IsDPMorphism εL₀ ι := hε_ext.choose_spec
      have hid_eq : (X.B.ideal + be.A.ideal.map (algebraMap be.A X.B)).map ι =
          L_dp.ideal + be.A.ideal.map ((ι.comp (be.P.parameterMap r)).comp (algebraMap be.A be.P.P)) := by
        rw [Ideal.add_eq_sup, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map]; rfl
      let εL := hid_eq ▸ εL₀
      have hεL_dp : ε.IsDPMorphism εL ι := isDPMorphism_cast hid_eq ε εL₀ ι hεL₀_dp
      exact ⟨εL, hεL_dp.comp _ hεA,
        DividedPowers.IsDPMorphism.of_comp X.B.dividedPowers L_dp.dividedPowers εL
          ι (RingHom.id L) rfl hι_dp
          (by rw [RingHom.id_comp]; exact hεL_dp.comp _ hεX)⟩
    let TL : CompatibleTarget be.A (algebraMap be.A be.P.P) (RingHom.ker be.P.π.toRingHom) :=
      ⟨L_dp, ι.comp (be.P.parameterMap r), by
        rw [← Ideal.map_map]
        exact Ideal.map_mono (truncatedCompatibleEnvelope be.A (algebraMap be.A be.P.P)
          (RingHom.ker be.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
          ⟨r + 1, Nat.zero_lt_succ _⟩).carries,
       hcompatL0⟩
    have hu := truncatedCompatibleEnvelope_existsUnique be.A (algebraMap be.A be.P.P)
      (RingHom.ker be.P.π.toRingHom) ⟨(r + 1).factorial, Nat.factorial_pos _⟩
      ⟨r + 1, Nat.zero_lt_succ _⟩ TL htruncL
    exact hu.unique
      ⟨by
        ext p
        show φ (fring (be.P.parameterMap r p)) = ι (be.P.parameterMap r p)
        have h1 : φ (b'e.P.parameterMap r (resY p)) = mapP' (resY p) :=
          RingHom.congr_fun hφ_map (resY p)
        have h2 : mapP' (resY p) = ι (be.P.parameterMap r p) :=
          RingHom.congr_fun hmapP'_resY p
        rw [ambientLevelArrow_parameterMap (ambientBasicHom b s g hgs) r p]
        exact h1.trans h2,
       hφ_dp.comp _ f.pd⟩
      ⟨rfl, hι_dp⟩
  have hφψ : φ.comp ψ = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers u) (S := L)
    ext x
    exact (congrArg φ (RingHom.congr_fun hψ_ι x)).trans (RingHom.congr_fun hφf x)
  let e_ring : L ≃+* X'.B := RingEquiv.ofRingHom ψ φ hψφ hφψ
  let e : L ≃ₐ[X.B] X'.B := AlgEquiv.ofCommutes e_ring fun x ↦ RingHom.congr_fun hψ_ι x
  have hlocR' : IsLocalization.Away u X'.B :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers u) e
  have hideal : X.B.ideal.map fring = X'.B.ideal := by
    refine le_antisymm f.pd.ideal_comp ?_
    calc X'.B.ideal = X'.B.ideal.map (RingHom.id X'.B) := (Ideal.map_id _).symm
      _ = X'.B.ideal.map (ψ.comp φ) := by rw [← hψφ]; rfl
      _ = (X'.B.ideal.map φ).map ψ := (Ideal.map_map _ _).symm
      _ ≤ L_dp.ideal.map ψ := Ideal.map_mono hφ_dp.ideal_comp
      _ = X.B.ideal.map (ψ.comp ι) := Ideal.map_map _ _
      _ = X.B.ideal.map fring := by rw [hψ_ι]
  exact ⟨hlocR', hideal⟩

namespace BasisComplex

private theorem baseLocalization {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (s : Γ(X,U)) (i : V ≤ U) (e : V = X.basicOpen s) :
    letI := (X.presheaf.map (homOfLE i).op).hom.toAlgebra
    IsLocalization.Away s Γ(X,V) := by
  subst V
  exact hU.isLocalization_basicOpen s

private theorem localizedOmega {T W : Object H}
    [Algebra.FiniteType T.chart.A T.chart.base.R] [Algebra.FiniteType W.chart.A W.chart.base.R]
    (f : W ⟶ T) (s : Γ(H.S.scheme, T.chart.V.1)) (u : T.D.B)
    (hv : W.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) s)
    (hlocR' : letI := f.ring.toAlgebra; IsLocalization.Away u W.D.B)
    (hideal : T.D.B.ideal.map f.ring = W.D.B.ideal) :
    letI : Module T.D.B W.D.Omega := Module.compHom _ f.ring
    let τ := (globalOmegaMap f).choose
    let l : T.D.Omega →ₗ[T.D.B] W.D.Omega :=
      { toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smulₛₗ }
    IsLocalizedModule.Away u l := by
  let X := T.D
  let X' := W.D
  let fring : X.B →+* X'.B := f.ring
  let : Algebra X.B X'.B := fring.toAlgebra
  let : Module X.B X'.Omega := Module.compHom _ fring
  have : IsScalarTower X.B X'.B X'.Omega := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let τ := (globalOmegaMap f).choose
  have hτ : ∀ x : X.B, τ (X.d x) = X'.d (fring x) := (globalOmegaMap f).choose_spec
  let l : X.Omega →ₗ[X.B] X'.Omega :=
    { toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smulₛₗ }
  have hlocR'' : IsLocalization.Away u X'.B := hlocR'
  change IsLocalizedModule (Submonoid.powers u) l
  rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers u) X'.B]
  let resS : Γ(H.S.scheme, T.chart.V.1) →+* Γ(H.S.scheme, W.chart.V.1) :=
    (H.S.scheme.presheaf.map (homOfLE f.baseLE).op).hom
  let : Algebra Γ(H.S.scheme, T.chart.V.1) Γ(H.S.scheme, W.chart.V.1) :=
    (H.S.scheme.presheaf.map (homOfLE f.baseLE).op).hom.toAlgebra
  have hlocS : IsLocalization.Away s Γ(H.S.scheme, W.chart.V.1) :=
    baseLocalization T.chart.V.2 s f.baseLE hv
  let : Algebra T.chart.A X'.B := ((algebraMap W.chart.A X'.B).comp resS).toAlgebra
  have : IsScalarTower T.chart.A X.B X'.B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (f.base_comm a).symm
  have hlocK : IsLocalizedModule.Away u (KaehlerDifferential.map T.chart.A T.chart.A X.B X'.B) :=
    KaehlerDifferential.isLocalizedModule_map T.chart.A X.B X'.B (Submonoid.powers u)
  have hbcK : IsBaseChange X'.B (KaehlerDifferential.map T.chart.A T.chart.A X.B X'.B) :=
    IsLocalizedModule.isBaseChange (Submonoid.powers u) X'.B _
  let eK : X'.B ⊗[X.B] Ω[X.B⁄T.chart.A] ≃ₗ[X'.B] Ω[X'.B⁄T.chart.A] := hbcK.equiv
  let : Module T.chart.A X.Omega := Module.compHom X.Omega (algebraMap T.chart.A X.B)
  have : IsScalarTower T.chart.A X.B X.Omega := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let dXA : Derivation T.chart.A X.B X.Omega :=
    { toFun := X.d
      map_add' := X.d.map_add
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def]
        change X.d (algebraMap T.chart.A X.B a * x) = algebraMap T.chart.A X.B a • X.d x
        rw [Derivation.leibniz, X.d.map_ringHom a, smul_zero, add_zero]
      map_one_eq_zero' := X.d.map_one_eq_zero
      leibniz' := X.d.leibniz }
  let πX : Ω[X.B⁄T.chart.A] →ₗ[X.B] X.Omega := dXA.liftKaehlerDifferential
  have hπX_D (x : X.B) : πX (KaehlerDifferential.D T.chart.A X.B x) = X.d x :=
    dXA.liftKaehlerDifferential_comp_D x
  let linK : Ω[X'.B⁄T.chart.A] →ₗ[X'.B] X'.B ⊗[X.B] X.Omega :=
    (πX.baseChange X'.B).comp eK.symm.toLinearMap
  let : Module T.chart.A (X'.B ⊗[X.B] X.Omega) := Module.compHom _ (algebraMap T.chart.A X'.B)
  have : IsScalarTower T.chart.A X'.B (X'.B ⊗[X.B] X.Omega) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let δ₀ : Derivation T.chart.A X'.B (X'.B ⊗[X.B] X.Omega) :=
    { toFun := fun x' ↦ linK (KaehlerDifferential.D T.chart.A X'.B x')
      map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add]
      map_smul' := fun a x' ↦ by
        show linK (KaehlerDifferential.D T.chart.A X'.B (algebraMap T.chart.A X'.B a * x')) =
          algebraMap T.chart.A X'.B a • linK (KaehlerDifferential.D T.chart.A X'.B x')
        rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, map_smul]
      map_one_eq_zero' := by
        show linK (KaehlerDifferential.D T.chart.A X'.B 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero]
      leibniz' := fun x₁ x₂ ↦ by
        show linK (KaehlerDifferential.D T.chart.A X'.B (x₁ * x₂)) =
          x₁ • linK (KaehlerDifferential.D T.chart.A X'.B x₂) +
            x₂ • linK (KaehlerDifferential.D T.chart.A X'.B x₁)
        rw [Derivation.leibniz, map_add, map_smul, map_smul] }
  have hδ₀_ring (x : X.B) : δ₀ (fring x) = (1 : X'.B) ⊗ₜ[X.B] X.d x := by
    have heK : eK ((1 : X'.B) ⊗ₜ[X.B] KaehlerDifferential.D T.chart.A X.B x) =
        KaehlerDifferential.D T.chart.A X'.B (fring x) := by
      rw [hbcK.equiv_tmul, one_smul]
      exact KaehlerDifferential.map_D T.chart.A T.chart.A X.B X'.B x
    show πX.baseChange X'.B (eK.symm (KaehlerDifferential.D T.chart.A X'.B (fring x))) = _
    rw [← heK, eK.symm_apply_apply, LinearMap.baseChange_tmul, hπX_D]
  have hδ₀_base (a' : W.chart.A) : δ₀ (algebraMap W.chart.A X'.B a') = 0 := by
    let a'₀ : Γ(H.S.scheme, W.chart.V.1) := a'
    let fA' : Γ(H.S.scheme, W.chart.V.1) →+* X'.B := algebraMap W.chart.A X'.B
    let fA : Γ(H.S.scheme, T.chart.V.1) →+* X'.B := algebraMap T.chart.A X'.B
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) a'₀
    have ha0 : a'₀ * resS (s ^ n) = resS a := ha
    have hunitS : IsUnit (resS (s ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit
        (S := Γ(H.S.scheme, W.chart.V.1)) s).pow n
    have hunitX' : IsUnit (fA' (resS (s ^ n))) := hunitS.map fA'
    have hmul : fA' a'₀ * fA' (resS (s ^ n)) = fA a := by
      rw [← map_mul, ha0]; rfl
    have h0 := congrArg δ₀ hmul
    have hfa : δ₀ (fA a) = 0 := Derivation.map_algebraMap δ₀ (a : T.chart.A)
    have hsn : δ₀ (fA' (resS (s ^ n))) = 0 := Derivation.map_algebraMap δ₀ ((s ^ n : Γ(H.S.scheme, T.chart.V.1)) : T.chart.A)
    rw [hfa, Derivation.leibniz, hsn, smul_zero, zero_add] at h0
    let uX' := hunitX'.unit
    have huX' : (uX' : X'.B) = fA' (resS (s ^ n)) := hunitX'.unit_spec
    have h1 := congrArg (((uX'⁻¹ : X'.Bˣ) : X'.B) • ·) h0
    rw [smul_zero, smul_smul, ← huX', Units.inv_mul, one_smul] at h1
    exact h1
  have hδ₀_dpow : ∀ (n : ℕ) (_ : n ≠ 0) (x : X'.B) (_ : x ∈ X'.B.ideal),
      δ₀ (X'.B.dividedPowers.dpow n x) = X'.B.dividedPowers.dpow (n - 1) x • δ₀ x := by
    intro n hn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hn)
    rw [Nat.add_sub_cancel]
    have hx' : x ∈ X.B.ideal.map fring := hideal.symm ▸ hx
    obtain ⟨⟨⟨y, hy⟩, ⟨_, m, rfl⟩⟩, hxy⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) X'.B).mp hx'
    dsimp only at hxy
    let v : X'.B := algebraMap X.B X'.B (u ^ m)
    have hv_unit : IsUnit v := by
      show IsUnit (algebraMap X.B X'.B (u ^ m))
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := X'.B) u).pow m
    have hvx : v * x = fring y := by rw [mul_comm]; exact hxy
    have hdp_f : ∀ j, X'.B.dividedPowers.dpow j (fring y) = fring (X.B.dividedPowers.dpow j y) :=
      fun j ↦ (f.pd.map_dpow hy).symm
    have hdp_k1 : v ^ (k + 1) * X'.B.dividedPowers.dpow (k + 1) x =
        fring (X.B.dividedPowers.dpow (k + 1) y) := by
      rw [← X'.B.dividedPowers.dpow_mul hx, hvx, hdp_f (k + 1)]
    have hdp_k : v ^ k * X'.B.dividedPowers.dpow k x =
        fring (X.B.dividedPowers.dpow k y) := by
      rw [← X'.B.dividedPowers.dpow_mul hx, hvx, hdp_f k]
    have hlhs : δ₀ (v ^ (k + 1) * X'.B.dividedPowers.dpow (k + 1) x) =
        v ^ (k + 1) • δ₀ (X'.B.dividedPowers.dpow (k + 1) x) +
          (X'.B.dividedPowers.dpow (k + 1) x * (((k + 1 : ℕ) : X'.B) * v ^ k)) • δ₀ v := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel,
        ← Nat.cast_smul_eq_nsmul X'.B, smul_smul, smul_smul, mul_assoc]
    have hrhs : δ₀ (fring (X.B.dividedPowers.dpow (k + 1) y)) =
        v ^ (k + 1) • (X'.B.dividedPowers.dpow k x • δ₀ x) +
          (X'.B.dividedPowers.dpow (k + 1) x * (((k + 1 : ℕ) : X'.B) * v ^ k)) • δ₀ v := by
      rw [hδ₀_ring, X.d.map_dpow (k + 1) (Nat.succ_pos k) y hy, Nat.add_sub_cancel]
      have hsm : (1 : X'.B) ⊗ₜ[X.B] (X.B.dividedPowers.dpow k y • X.d y) =
          fring (X.B.dividedPowers.dpow k y) • ((1 : X'.B) ⊗ₜ[X.B] X.d y) := by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul X'.B]; rfl
      rw [hsm, ← hδ₀_ring y, ← hvx, ← hdp_k, Derivation.leibniz, smul_add, smul_smul, smul_smul]
      have hmul_dp : x * X'.B.dividedPowers.dpow k x =
          ((k + 1 : ℕ) : X'.B) * X'.B.dividedPowers.dpow (k + 1) x := by
        have h1 := X'.B.dividedPowers.mul_dpow (m := 1) (n := k) hx
        rw [X'.B.dividedPowers.dpow_one hx, add_comm 1 k, Nat.choose_one_right] at h1
        exact h1
      have hcoeff1 : v ^ k * X'.B.dividedPowers.dpow k x * v =
          v ^ (k + 1) * X'.B.dividedPowers.dpow k x := by rw [pow_succ]; ring
      have hcoeff2 : v ^ k * X'.B.dividedPowers.dpow k x * x =
          X'.B.dividedPowers.dpow (k + 1) x * (((k + 1 : ℕ) : X'.B) * v ^ k) := by
        calc v ^ k * X'.B.dividedPowers.dpow k x * x
            = v ^ k * (x * X'.B.dividedPowers.dpow k x) := by ring
          _ = v ^ k * (((k + 1 : ℕ) : X'.B) * X'.B.dividedPowers.dpow (k + 1) x) := by rw [hmul_dp]
          _ = X'.B.dividedPowers.dpow (k + 1) x * (((k + 1 : ℕ) : X'.B) * v ^ k) := by ring
      rw [hcoeff1, hcoeff2, mul_smul]
    have heq : v ^ (k + 1) • δ₀ (X'.B.dividedPowers.dpow (k + 1) x) =
        v ^ (k + 1) • (X'.B.dividedPowers.dpow k x • δ₀ x) := by
      have h := congrArg δ₀ hdp_k1
      rw [hlhs, hrhs] at h
      exact add_right_cancel h
    let uvk := (hv_unit.pow (k + 1)).unit
    have huvk : (uvk : X'.B) = v ^ (k + 1) := (hv_unit.pow (k + 1)).unit_spec
    have hfin := congrArg (((uvk⁻¹ : X'.Bˣ) : X'.B) • ·) heq
    rw [smul_smul, smul_smul, ← huvk, Units.inv_mul, one_smul, one_smul] at hfin
    exact hfin
  let δInt : Derivation ℤ X'.B (X'.B ⊗[X.B] X.Omega) :=
    letI : Algebra ℤ X'.B := Ring.toIntAlgebra X'.B
    Derivation.mk' δ₀.toAddMonoidHom.toIntLinearMap δ₀.leibniz
  let D' : DividedPowerDerivation W.chart.A X'.B (algebraMap W.chart.A X'.B) (X'.B ⊗[X.B] X.Omega) :=
    { toDerivation := δInt
      map_ringHom' := hδ₀_base
      map_dpow' := fun n hn ↦ hδ₀_dpow n (Nat.ne_of_gt hn) }
  obtain ⟨Ψ, hΨ, _⟩ := X'.d_universal D'
  let Φ : X'.B ⊗[X.B] X.Omega →ₗ[X'.B] X'.Omega :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun x' ↦
          { toFun := fun ω ↦ x' • τ ω
            map_add' := fun ω₁ ω₂ ↦ by rw [map_add, smul_add]
            map_smul' := fun r₁ ω ↦ by
              rw [RingHom.id_apply, τ.map_smulₛₗ, smul_comm]; rfl }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro ω; exact add_smul x₁ x₂ (τ ω)
        map_smul' := fun r₁ x' ↦ by
          apply LinearMap.ext; intro ω
          show (r₁ * x') • τ ω = r₁ • (x' • τ ω)
          rw [mul_smul] }
  have hΦ_tmul (x' : X'.B) (ω : X.Omega) : Φ (x' ⊗ₜ[X.B] ω) = x' • τ ω := rfl
  have hΦΨ : Φ.comp Ψ = LinearMap.id := by
    apply LinearMap.ext_on_range (cris_d_span X')
    intro x'
    obtain ⟨⟨x, ⟨_, m, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers u) x'
    dsimp only at hx
    let v : X'.B := algebraMap X.B X'.B (u ^ m)
    have hv_unit : IsUnit v := by
      show IsUnit (algebraMap X.B X'.B (u ^ m))
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := X'.B) u).pow m
    have hmul : Φ (Ψ (X'.d (x' * v))) = X'.d (x' * v) := by
      rw [hx]
      show Φ (Ψ (X'.d (fring x))) = X'.d (fring x)
      rw [hΨ (fring x)]
      show Φ (δ₀ (fring x)) = X'.d (fring x)
      rw [hδ₀_ring x, hΦ_tmul, one_smul, hτ x]
    have hv_eq : Φ (Ψ (X'.d v)) = X'.d v := by
      show Φ (Ψ (X'.d (fring (u ^ m)))) = X'.d (fring (u ^ m))
      rw [hΨ (fring (u ^ m))]
      show Φ (δ₀ (fring (u ^ m))) = X'.d (fring (u ^ m))
      rw [hδ₀_ring (u ^ m), hΦ_tmul, one_smul, hτ (u ^ m)]
    rw [X'.d.leibniz, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hv_eq] at hmul
    have hsub := add_left_cancel hmul
    let uv := hv_unit.unit
    have huv : (uv : X'.B) = v := hv_unit.unit_spec
    have hfin := congrArg (((uv⁻¹ : X'.Bˣ) : X'.B) • ·) hsub
    rw [smul_smul, smul_smul, ← huv, Units.inv_mul, one_smul, one_smul] at hfin
    exact hfin
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    apply LinearMap.ext; intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, ht₁, ht₂]
    | tmul x' ω =>
      have hmem : ω ∈ Submodule.span X.B (Set.range X.d) := by rw [cris_d_span X]; trivial
      refine Submodule.span_induction
        (p := fun ω _ ↦ (Ψ.comp Φ) (x' ⊗ₜ[X.B] ω) = x' ⊗ₜ[X.B] ω)
        ?_ (by rw [TensorProduct.tmul_zero, map_zero])
        (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by rw [TensorProduct.tmul_add, map_add, hw₁, hw₂])
        (fun c w _ hw ↦ by
          rw [TensorProduct.tmul_smul, ← algebraMap_smul X'.B c,
            map_smul, hw, TensorProduct.smul_tmul', smul_eq_mul]) hmem
      rintro _ ⟨x, rfl⟩
      show Ψ (Φ (x' ⊗ₜ[X.B] X.d x)) = x' ⊗ₜ[X.B] X.d x
      rw [hΦ_tmul, map_smul, hτ x, hΨ (fring x)]
      show x' • δ₀ (fring x) = x' ⊗ₜ[X.B] X.d x
      rw [hδ₀_ring x, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact IsBaseChange.of_equiv (LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ) fun ω ↦ by
    show Φ ((1 : X'.B) ⊗ₜ[X.B] ω) = τ ω
    rw [hΦ_tmul, one_smul]

private def linearMap (F : Crystal H)
    {T W : Object H}
    [Algebra.FiniteType T.chart.A T.chart.base.R] [Algebra.FiniteType W.chart.A W.chart.base.R]
    (arr : W ⟶ T) (k : ℕ)
    [Module T.D.B ((value F W).X k)]
    (hsmul : ∀ (c : T.D.B) (x : (value F W).X k),
      c • x = toTensor F W k
        (arr.ring c • (toTensor F W k).symm x)) :
    letI : Module T.D.B ((value F T).X k) :=
      (toTensor F T k).symm.module _
    (value F T).X k →ₗ[T.D.B]
      (value F W).X k :=
  letI : Module T.D.B ((value F T).X k) :=
    (toTensor F T k).symm.module _
  { toFun := (restrict F arr).f k
    map_add' := map_add _
    map_smul' := fun c x ↦ by
      rw [RingHom.id_apply, hsmul c]
      let g₁ : (value F T).X k →+ (value F W).X k :=
        { toFun := fun y ↦ (restrict F arr).f k
            (toTensor F T k (c • (toTensor F T k).symm y))
          map_add' := fun y₁ y₂ ↦ by rw [map_add, smul_add, map_add, map_add]
          map_zero' := by rw [map_zero, smul_zero, map_zero, map_zero] }
      let g₂ : (value F T).X k →+ (value F W).X k :=
        { toFun := fun y ↦ toTensor F W k
            (arr.ring c • (toTensor F W k).symm ((restrict F arr).f k y))
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, smul_add, map_add]
          map_zero' := by rw [map_zero, map_zero, smul_zero, map_zero] }
      have heq : g₁ = g₂ := by
        apply addHom_ext F T k
        intro m z
        let m₀ : (fixedCrystal F T.chart).value T.D := m
        show (restrict F arr).f k (form F T k (c • m₀) z) =
          toTensor F W k
            (arr.ring c • (toTensor F W k).symm
              ((restrict F arr).f k (form F T k m₀ z)))
        rw [restrict_form F arr k (c • m₀) z, restrict_form F arr k m₀ z]
        let m₁ : (fixedCrystal F W.chart).value W.D :=
          ((coefficients H).obj F).map arr.op m₀
        have hsm : ((coefficients H).obj F).map arr.op (c • m₀) =
            (arr.ring c • m₁ :
              (fixedCrystal F W.chart).value W.D) :=
          ((coefficients H).obj F).map_smul arr.op c m₀
        rw [hsm]
        show toTensor F W k ((arr.ring c • m₁) ⊗ₜ _) =
          toTensor F W k (arr.ring c • (m₁ ⊗ₜ _))
        rw [TensorProduct.smul_tmul']
      exact DFunLike.congr_fun heq x }

private theorem localized (F : Crystal H) {T W : Object H}
    [Algebra.FiniteType T.chart.A T.chart.base.R] [Algebra.FiniteType W.chart.A W.chart.base.R]
    (arr : W ⟶ T) (s : T.chart.A) (u : T.D.B)
    (hv : W.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) s)
    (hlocR' : letI := arr.ring.toAlgebra; IsLocalization.Away u W.D.B)
    (hideal : T.D.B.ideal.map arr.ring = W.D.B.ideal) (k : ℕ) :
    letI : Module T.D.B ((value F T).X k) := (toTensor F T k).symm.module _
    letI : Module W.D.B ((value F W).X k) := (toTensor F W k).symm.module _
    letI : Module T.D.B ((value F W).X k) := Module.compHom _ arr.ring
    IsLocalizedModule.Away u (linearMap F arr k (fun _ _ ↦ rfl)) := by
  let X := T.D
  let X' := W.D
  let fring : X.B →+* X'.B := arr.ring
  let : Algebra X.B X'.B := fring.toAlgebra
  let : Module X.B ((value F T).X k) := (toTensor F T k).symm.module _
  let : Module X'.B ((value F W).X k) := (toTensor F W k).symm.module _
  let : Module X.B ((value F W).X k) := Module.compHom _ fring
  have : IsScalarTower X.B X'.B ((value F W).X k) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hlocR'' : IsLocalization.Away u X'.B := hlocR'
  let : Module X.B ((fixedCrystal F W.chart).value X') := Module.compHom _ fring
  have : IsScalarTower X.B X'.B ((fixedCrystal F W.chart).value X') :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let lM : (fixedCrystal F T.chart).value X →ₗ[X.B]
      (fixedCrystal F W.chart).value X' :=
    { toFun := globalCrystalRes F arr
      map_add' := map_add _
      map_smul' := fun c m ↦ (globalCrystalRes F arr).map_smulₛₗ c m }
  have hbcM : IsBaseChange X'.B lM :=
    isBaseChange_of_isIso_extendRestrict fring
      ((fixedCrystal F T.chart).value X) ((fixedCrystal F W.chart).value X')
      (((coefficients H).obj F).map arr.op) ((coefficients_isCrystal F).2 arr)
  let : Module X.B X'.Omega := Module.compHom _ fring
  have : IsScalarTower X.B X'.B X'.Omega := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let τ := (globalOmegaMap arr).choose
  let lΩ : X.Omega →ₗ[X.B] X'.Omega :=
    { toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smulₛₗ }
  have hlocΩ : IsLocalizedModule.Away u lΩ := localizedOmega arr s u hv hlocR' hideal
  have hbcΩ : IsBaseChange X'.B lΩ := IsLocalizedModule.isBaseChange (Submonoid.powers u) X'.B lΩ
  have hbcExt := isBaseChange_exteriorPower k lΩ hbcΩ
  have hbcT := isBaseChange_tensor_of_isBaseChange lM hbcM _ hbcExt
  change IsLocalizedModule (Submonoid.powers u)
    (linearMap F arr k (fun _ _ ↦ rfl))
  rw [isLocalizedModule_iff_isBaseChange (Submonoid.powers u) X'.B]
  let eB : (value F T).X k ≃ₗ[X.B]
      (fixedCrystal F T.chart).value X ⊗[X.B] (⋀[X.B]^k X.Omega) :=
    { toFun := fun x ↦ (crisFormsEquivExteriorPower X k).toLinearMap.lTensor _
        ((toTensor F T k).symm x)
      invFun := fun x ↦ toTensor F T k
        ((crisFormsEquivExteriorPower X k).symm.toLinearMap.lTensor _ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        exact map_smul _ c ((toTensor F T k).symm x)
      left_inv := fun x ↦ by
        dsimp only
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearEquiv.symm_comp,
          LinearMap.lTensor_id, LinearMap.id_apply]
        rfl
      right_inv := fun x ↦ by
        dsimp only
        rw [AddEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          LinearEquiv.comp_symm, LinearMap.lTensor_id, LinearMap.id_apply] }
  let eA : (fixedCrystal F W.chart).value X' ⊗[X'.B] (⋀[X'.B]^k X'.Omega) ≃ₗ[X'.B]
      (value F W).X k :=
    { toFun := fun x ↦ toTensor F W k
        ((crisFormsEquivExteriorPower X' k).symm.toLinearMap.lTensor _ x)
      invFun := fun x ↦ (crisFormsEquivExteriorPower X' k).toLinearMap.lTensor _
        ((toTensor F W k).symm x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        show toTensor F W k
            ((crisFormsEquivExteriorPower X' k).symm.toLinearMap.lTensor _ (c • x)) =
          toTensor F W k
            (c • (crisFormsEquivExteriorPower X' k).symm.toLinearMap.lTensor _ x)
        rw [map_smul]
      left_inv := fun x ↦ by
        dsimp only
        rw [AddEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          LinearEquiv.comp_symm, LinearMap.lTensor_id, LinearMap.id_apply]
      right_inv := fun x ↦ by
        dsimp only
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearEquiv.symm_comp,
          LinearMap.lTensor_id, LinearMap.id_apply]
        rfl }
  let eL : X'.B ⊗[X.B] ((value F T).X k) ≃ₗ[X'.B]
      X'.B ⊗[X.B] ((fixedCrystal F T.chart).value X ⊗[X.B] (⋀[X.B]^k X.Omega)) :=
    LinearEquiv.baseChange X.B X'.B _ _ eB
  refine IsBaseChange.of_equiv ((eL.trans hbcT.equiv).trans eA) fun x ↦ ?_
  let h₁ : (value F T).X k →+ (value F W).X k :=
    { toFun := fun y ↦ eA (hbcT.equiv (eL ((1 : X'.B) ⊗ₜ[X.B] y)))
      map_add' := fun y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add, map_add]
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero] }
  let h₂ : (value F T).X k →+ (value F W).X k :=
    (linearMap F arr k (fun _ _ ↦ rfl)).toAddMonoidHom
  have heq : h₁ = h₂ := by
    apply addHom_ext F T k
    intro m z
    let m₀ : (fixedCrystal F T.chart).value X := m
    show eA (hbcT.equiv (eL ((1 : X'.B) ⊗ₜ[X.B] form F T k m z))) =
      (restrict F arr).f k (form F T k m z)
    rw [restrict_form]
    have heL : eL ((1 : X'.B) ⊗ₜ[X.B] form F T k m z) =
        (1 : X'.B) ⊗ₜ[X.B] (m₀ ⊗ₜ[X.B] exteriorPower.ιMulti X.B k (fun i ↦ X.d (z i))) := by
      show (1 : X'.B) ⊗ₜ[X.B] (eB (form F T k m z)) = _
      congr 1
      show (crisFormsEquivExteriorPower X k).toLinearMap.lTensor _
          (m₀ ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (z i))) = _
      rw [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, crisFormsEquivExteriorPower_wedge]
    rw [heL, hbcT.equiv_tmul, one_smul]
    show toTensor F W k ((crisFormsEquivExteriorPower X' k).symm.toLinearMap.lTensor _
        (lM m₀ ⊗ₜ[X'.B] exteriorPowerSemilinearMap k _
          (exteriorPower.ιMulti X.B k (fun i ↦ X.d (z i))))) = _
    rw [exteriorPowerSemilinearMap_ιMulti, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
    show toTensor F W k (lM m₀ ⊗ₜ[X'.B] (crisFormsEquivExteriorPower X' k).symm
        (exteriorPower.ιMulti X'.B k (fun i ↦ lΩ (X.d (z i))))) = _
    have heqω : (fun i ↦ lΩ (X.d (z i))) = (fun i ↦ X'.d (fring (z i))) :=
      funext fun i ↦ (globalOmegaMap arr).choose_spec (z i)
    rw [heqω, ← crisFormsEquivExteriorPower_wedge, LinearEquiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun heq x

section
variable [LocallyOfFiniteType H.f]

/-- Finite type on every pair of affine opens over the fixed base. -/
theorem finiteType (T : Object H) : Algebra.FiniteType T.chart.A T.chart.base.R :=
  H.f.finiteType_appLE T.chart.V.2 T.chart.U.2 T.chart.over

attribute [local instance] finiteType

/-- Paper: GB (6.2.3), p. 33. The de Rham complex on affine crystalline
objects, contravariant in the thickening and functorial in the crystal. -/
@[expose] def diagram (H : Situation.{u}) [LocallyOfFiniteType H.f] :
    Crystal H ⥤ (Object H)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ where
  obj F :=
    { obj := fun T ↦ value F T.unop
      map := fun f ↦ restrict F f.unop
      map_id := fun T ↦ restrict_id F T.unop
      map_comp := fun f g ↦ restrict_comp F g.unop f.unop }
  map v :=
    { app := fun T ↦ changeCoeff v T.unop
      naturality := fun _ _ f ↦ changeCoeff_natural v f.unop }
  map_id F := NatTrans.ext (funext fun T ↦ changeCoeff_id F T.unop)
  map_comp v w := NatTrans.ext (funext fun T ↦ changeCoeff_comp v w T.unop)

/-- Paper: GB (6.2.3), p. 33. Restriction of a term of the complex is
semilinear. Over a principal open with unchanged base, every form is a
scalar multiple of the restriction of a form on the original object. -/
theorem principal_sections (F : Crystal H) (k : ℕ) :
    let P := (diagram H).obj F ⋙ HomologicalComplex.eval _ upN k
    ∃ _mod : ∀ T : Object H, Module T.D.B (P.obj (op T)),
      (∀ {W T : Object H} (f : W ⟶ T) (r : T.D.B) x,
        P.map f.op (r • x) = f.ring r • P.map f.op x) ∧
      ∀ {W T : Object H} (f : W ⟶ T) (b : T.D.B), IsRestriction f →
        W.chart.V.1 = T.chart.V.1 → (letI := f.ring.toAlgebra; IsLocalization.Away b W.D.B) →
        ∀ y, ∃ r : W.D.B, ∃ x, y = r • P.map f.op x := by
  intro P
  let mod : ∀ T : Object H, Module T.D.B (P.obj (op T)) := fun T ↦ (toTensor F T k).symm.module _
  refine ⟨mod, ?_, ?_⟩
  · intro W T f a x
    let : Module T.D.B ((value F T).X k) := (toTensor F T k).symm.module _
    let : Module W.D.B ((value F W).X k) := (toTensor F W k).symm.module _
    let : Module T.D.B ((value F W).X k) := Module.compHom _ f.ring
    exact (linearMap F f k (fun _ _ ↦ rfl)).map_smul a x
  · intro W T f b hf hv hl y
    let : Module T.D.B ((value F T).X k) := (toTensor F T k).symm.module _
    let : Module W.D.B ((value F W).X k) := (toTensor F W k).symm.module _
    let : Module T.D.B ((value F W).X k) := Module.compHom _ f.ring
    let l := linearMap F f k (fun _ _ ↦ rfl)
    have : IsLocalizedModule.Away b l := localized F f 1 b
      (by erw [Scheme.basicOpen_one]; exact hv) hl hf.2 k
    obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj l b y
    let := f.ring.toAlgebra
    have : IsLocalization.Away b W.D.B := hl
    have hu : IsUnit (f.ring (b ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := W.D.B) b).pow _
    obtain ⟨v, hv⟩ := hu
    refine ⟨↑v⁻¹, x, ?_⟩
    change y = (↑v⁻¹ : W.D.B) • l x
    erw [← hx]
    change y = (↑v⁻¹ : W.D.B) • f.ring (b ^ n) • (y : (value F W).X k)
    erw [← hv, ← mul_smul, v.inv_mul, one_smul]

/-- Paper: GB (6.2.3), p. 33. Each presheaf of crystalline de Rham forms
is a sheaf, including for restrictions which shrink the base. -/
theorem isSheaf (F : Crystal H) (k : ℕ) :
    Presheaf.IsSheaf (zariski H) ((diagram H).obj F ⋙ HomologicalComplex.eval _ upN k) := by
  let P := (diagram H).obj F ⋙ HomologicalComplex.eval _ upN k
  let : ∀ T : Object H, Module T.D.B (P.obj (op T)) := fun T ↦ (toTensor F T k).symm.module _
  apply isSheaf_of_principal P
  · intro W T f a x
    let : Module T.D.B ((value F T).X k) := (toTensor F T k).symm.module _
    let : Module W.D.B ((value F W).X k) := (toTensor F W k).symm.module _
    let : Module T.D.B ((value F W).X k) := Module.compHom _ f.ring
    exact (linearMap F f k (fun _ _ ↦ rfl)).map_smul a x
  · intro W T f s b hf hv hl
    let : Module T.D.B ((value F T).X k) := (toTensor F T k).symm.module _
    let : Module W.D.B ((value F W).X k) := (toTensor F W k).symm.module _
    let : Module T.D.B ((value F W).X k) := Module.compHom _ f.ring
    let l := linearMap F f k (fun _ _ ↦ rfl)
    have : IsLocalizedModule (.powers b) l := localized F f s b hv hl hf.2 k
    constructor
    · intro y
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (.powers b) l y
      exact ⟨n, x, hx.symm⟩
    · intro x y he
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers b) (f := l) he
      exact ⟨n, hn⟩

end

end BasisComplex

private def localComplexLinearMap {E : Embedding H} (F : Crystal H)
    {a b : AmbientChart E} (f : a ⟶ b) (r k : ℕ)
    [Module (b.toEmbedded.P.fiber r).B ((localComplex F a.toEmbedded r).X k)]
    (hsmul : ∀ (c : (b.toEmbedded.P.fiber r).B) (x : (localComplex F a.toEmbedded r).X k),
      c • x = toLocalForm F a.toEmbedded r k
        (levelRing (ambientLevelArrow f (le_refl r)) c • (toLocalForm F a.toEmbedded r k).symm x)) :
    letI : Module (b.toEmbedded.P.fiber r).B ((localComplex F b.toEmbedded r).X k) :=
      (toLocalForm F b.toEmbedded r k).symm.module _
    (localComplex F b.toEmbedded r).X k →ₗ[(b.toEmbedded.P.fiber r).B]
      (localComplex F a.toEmbedded r).X k :=
  have : Algebra.FiniteType (a.toEmbedded.level r).chart.A (a.toEmbedded.level r).chart.base.R :=
    a.toEmbedded.finiteType
  have : Algebra.FiniteType (b.toEmbedded.level r).chart.A (b.toEmbedded.level r).chart.base.R :=
    b.toEmbedded.finiteType
  letI : Module (b.toEmbedded.level r).D.B ((BasisComplex.value F (a.toEmbedded.level r)).X k) :=
    inferInstanceAs (Module (b.toEmbedded.P.fiber r).B ((localComplex F a.toEmbedded r).X k))
  BasisComplex.linearMap F (ambientLevelArrow f (le_refl r)) k hsmul

private theorem isLocalizedModule_ambientBasic_localComplex {E : Embedding H} (F : Crystal H)
    (b : AmbientChart E) (s : Γ(H.S.scheme, b.V.1)) (g : Γ(E.Y, b.W.1))
    (hgs : E.Y.basicOpen g ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s) (r k : ℕ) :
    let b' := ambientBasicChart b s g hgs
    let arr := ambientLevelArrow (ambientBasicHom b s g hgs) (le_refl r)
    letI : Module (b.toEmbedded.P.fiber r).B ((localComplex F b.toEmbedded r).X k) :=
      (toLocalForm F b.toEmbedded r k).symm.module _
    letI : Module (b'.toEmbedded.P.fiber r).B ((localComplex F b'.toEmbedded r).X k) :=
      (toLocalForm F b'.toEmbedded r k).symm.module _
    letI : Module (b.toEmbedded.P.fiber r).B ((localComplex F b'.toEmbedded r).X k) :=
      Module.compHom _ (levelRing arr)
    IsLocalizedModule.Away (b.toEmbedded.P.parameterMap r g)
      (localComplexLinearMap F (ambientBasicHom b s g hgs) r k (fun _ _ ↦ rfl)) := by
  intro b' arr
  obtain ⟨hl, hi⟩ := isLocalization_ambientBasic b s g hgs r
  have : Algebra.FiniteType (b'.toEmbedded.level r).chart.A (b'.toEmbedded.level r).chart.base.R :=
    b'.toEmbedded.finiteType
  have : Algebra.FiniteType (b.toEmbedded.level r).chart.A (b.toEmbedded.level r).chart.base.R :=
    b.toEmbedded.finiteType
  exact BasisComplex.localized F arr s _ rfl hl hi k

private theorem span_parameterMap_eq_top {E : Embedding H} (b : AmbientChart E) (r : ℕ)
    {ι : Type*} (g : ι → Γ(E.Y, b.W.1))
    (hcov : b.toEmbedded.U.1 ≤ ⨆ i : ι, E.j ⁻¹ᵁ E.Y.basicOpen (g i)) :
    Ideal.span (Set.range fun i : ι ↦ b.toEmbedded.P.parameterMap r (g i)) = ⊤ := by
  let be := b.toEmbedded
  let X := be.P.fiber r
  have hcovX : be.U.1 ≤ ⨆ i : ι, H.X.basicOpen (be.P.π (g i)) := by
    refine hcov.trans (iSup_le fun i ↦ ?_)
    have h1 := Scheme.basicOpen_appLE E.j be.U.1 b.W.1 le_rfl (g i)
    have hle : E.j ⁻¹ᵁ E.Y.basicOpen (g i) ≤ H.X.basicOpen (be.P.π (g i)) := by
      show E.j ⁻¹ᵁ E.Y.basicOpen (g i) ≤ H.X.basicOpen (E.j.appLE b.W.1 be.U.1 le_rfl (g i))
      rw [h1]
      exact le_inf (fun _ hx ↦ E.Y.basicOpen_le (g i) hx) le_rfl
    exact hle.trans (le_iSup (fun j : ι ↦ H.X.basicOpen (be.P.π (g j))) i)
  have hspanR : Ideal.span (Set.range fun i : ι ↦ be.P.π (g i)) = ⊤ := by
    have hle2 : be.U.1 ≤ ⨆ u : Set.range (fun i : ι ↦ (be.P.π (g i) : Γ(H.X, be.U.1))),
        H.X.basicOpen u.val :=
      hcovX.trans (iSup_le fun i ↦
        le_iSup (fun u : Set.range (fun j : ι ↦ (be.P.π (g j) : Γ(H.X, be.U.1))) ↦
          H.X.basicOpen u.val) ⟨be.P.π (g i), ⟨i, rfl⟩⟩)
    exact (be.U.2.self_le_iSup_basicOpen_iff).mp hle2
  let I : Ideal X.B := Ideal.span (Set.range fun i : ι ↦ be.P.parameterMap r (g i))
  have hmem1 : (1 : be.base.R) ∈ Ideal.span (Set.range fun i : ι ↦ be.P.π (g i)) := by
    rw [hspanR]; trivial
  have haug_param : ∀ p : be.P.P, X.augmentation (be.P.parameterMap r p) = be.P.π p := fun p ↦ by
    have h := (Cris.presentation_augmentation be.base be.P.π be.P.surjective
      ⟨(r + 1).factorial, Nat.factorial_pos _⟩ ⟨r + 1, Nat.zero_lt_succ _⟩).choose_spec.1
    exact RingHom.congr_fun h p
  have hex : ∃ u ∈ I, X.augmentation u = 1 := by
    refine Submodule.span_induction
      (p := fun y _ ↦ ∃ u ∈ I, X.augmentation u = y) ?_ ⟨0, I.zero_mem, map_zero _⟩
      (fun y₁ y₂ _ _ ⟨u₁, hu₁, he₁⟩ ⟨u₂, hu₂, he₂⟩ ↦
        ⟨u₁ + u₂, I.add_mem hu₁ hu₂, by rw [map_add, he₁, he₂]⟩)
      (fun c y _ ⟨u, hu, he⟩ ↦ by
        obtain ⟨c', hc'⟩ := X.surjective c
        exact ⟨c' * u, I.mul_mem_left c' hu, by rw [map_mul, hc', he]; rfl⟩) hmem1
    rintro _ ⟨i, rfl⟩
    exact ⟨be.P.parameterMap r (g i), Ideal.subset_span ⟨i, rfl⟩, haug_param (g i)⟩
  obtain ⟨u, huI, hu1⟩ := hex
  have hker : 1 - u ∈ X.B.ideal := by
    rw [← X.ker_eq, RingHom.mem_ker, map_sub, map_one]
    exact sub_eq_zero.mpr hu1.symm
  obtain ⟨m, n, hmn⟩ := X.bounded
  have hpow : (1 - u) ^ max (m : ℕ) (n : ℕ) = 0 :=
    pow_max_eq_zero_of_smul_pdFiltration_eq_bot X.B.dividedPowers m.pos n.pos hmn (1 - u) hker
  rw [Ideal.eq_top_iff_one]
  have h1_mem : ∀ N : ℕ, 1 - (1 - u) ^ N ∈ I := by
    intro N
    induction N with
    | zero => rw [pow_zero, sub_self]; exact I.zero_mem
    | succ k ih =>
      have hdecomp : 1 - (1 - u) ^ (k + 1) = (1 - (1 - u) ^ k) + (1 - u) ^ k * u := by
        rw [pow_succ]; ring
      rw [hdecomp]
      exact I.add_mem ih (I.mul_mem_left _ huI)
  have hfin := h1_mem (max (m : ℕ) (n : ℕ))
  rwa [hpow, sub_zero] at hfin

private def localComplexPresheaf {E : Embedding H} (F : Crystal H) (r k : ℕ) :
    (AmbientChart E)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj a := (localComplex F a.unop.toEmbedded r).X k
  map f := (globalDeRhamMap F (ambientLevelArrow f.unop (le_refl r))).f k
  map_id a := by
    rw [unop_id, ambientLevelArrow_id, globalDeRhamMap_id]; rfl
  map_comp f g := by
    rw [unop_comp, ambientLevelArrow_comp, globalDeRhamMap_comp]; rfl

private theorem localComplexPresheaf_isSheaf {E : Embedding H} (F : Crystal H) (r k : ℕ) :
    Presheaf.IsSheaf
      ((ambientToOpens E).inducedTopology (Opens.grothendieckTopology H.X.carrier))
      (localComplexPresheaf F r k) := by
  let J := (ambientToOpens E).inducedTopology (Opens.grothendieckTopology H.X.carrier)
  let P : (AmbientChart E)ᵒᵖ ⥤ AddCommGrpCat.{u} := localComplexPresheaf F r k
  rw [Presheaf.isSheaf_iff_isSheaf_forget (C := AmbientChart E) J P (forget AddCommGrpCat.{u}),
    isSheaf_iff_isSheaf_of_type]
  intro b S hS x hx
  have hpush : S.functorPushforward (ambientToOpens E) ∈
      Opens.grothendieckTopology H.X.carrier ((ambientToOpens E).obj b) :=
    (Functor.mem_inducedTopology_iff_of_isCoverDense (ambientToOpens E)
      (Opens.grothendieckTopology H.X.carrier) S).mp hS
  let be := b.toEmbedded
  let X := be.P.fiber r
  let : Module X.B ((localComplex F be r).X k) := (toLocalForm F be r k).symm.module _
  let Pair := { p : Γ(H.S.scheme, b.V.1) × Γ(E.Y, b.W.1) //
    ∃ hgs : E.Y.basicOpen p.2 ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen p.1,
      S (ambientBasicHom b p.1 p.2 hgs) }
  have hPair_hgs (p : Pair) : E.Y.basicOpen p.1.2 ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen p.1.1 :=
    p.2.choose
  have hPair_mem (p : Pair) : S (ambientBasicHom b p.1.1 p.1.2 (hPair_hgs p)) :=
    p.2.choose_spec
  have hcov : be.U.1 ≤ ⨆ p : Pair, E.j ⁻¹ᵁ E.Y.basicOpen p.1.2 := by
    intro y hy
    obtain ⟨W₀, _, ⟨a, f, j, hf, _⟩, hyW⟩ := hpush y hy
    have hya : y ∈ E.j ⁻¹ᵁ a.W.1 := leOfHom j hyW
    have hjy_bW : E.j y ∈ b.W.1 := hy
    have hjy_aW : E.j y ∈ a.W.1 := hya
    have hfy_bV : H.f y ∈ b.V.1 := by rw [← E.over]; exact b.over hjy_bW
    have hfy_aV : H.f y ∈ a.V.1 := by rw [← E.over]; exact a.over hjy_aW
    obtain ⟨s, hsle, hys⟩ := b.V.2.exists_basicOpen_le (V := a.V.1) ⟨H.f y, hfy_aV⟩ hfy_bV
    obtain ⟨g₀, hg₀le, hyjg₀⟩ := b.W.2.exists_basicOpen_le (V := a.W.1) ⟨E.j y, hjy_aW⟩ hjy_bW
    let g : Γ(E.Y, b.W.1) := g₀ * (E.g.appLE b.V.1 b.W.1 b.over).hom s
    have hbg : E.Y.basicOpen g = E.Y.basicOpen g₀ ⊓ (b.W.1 ⊓ E.g ⁻¹ᵁ H.S.scheme.basicOpen s) := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE E.g b.W.1 b.V.1 b.over s]
    have hgs : E.Y.basicOpen g ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s := by
      rw [hbg]; exact inf_le_right.trans inf_le_right
    have hga : E.Y.basicOpen g ≤ a.W.1 := by
      rw [hbg]; exact inf_le_left.trans hg₀le
    have hmemS : S (ambientBasicHom b s g hgs) := by
      have hcomp : (⟨⟨⟨hsle, hga⟩⟩⟩ : ambientBasicChart b s g hgs ⟶ a) ≫ f =
          ambientBasicHom b s g hgs := rfl
      rw [← hcomp]
      exact S.downward_closed hf ⟨⟨⟨hsle, hga⟩⟩⟩
    have hyjg : E.j y ∈ E.Y.basicOpen g := by
      rw [hbg]
      refine ⟨hyjg₀, hjy_bW, ?_⟩
      show E.g (E.j y) ∈ H.S.scheme.basicOpen s
      have : E.g (E.j y) = H.f y := congrArg (fun φ : H.X ⟶ H.S.scheme ↦ φ y) E.over
      rwa [this]
    exact le_iSup (fun p : Pair ↦ E.j ⁻¹ᵁ E.Y.basicOpen p.1.2) ⟨(s, g), ⟨hgs, hmemS⟩⟩ hyjg
  have hspan_pair : Ideal.span (Set.range fun p : Pair ↦ be.P.parameterMap r p.1.2) = ⊤ :=
    span_parameterMap_eq_top b r (fun p : Pair ↦ p.1.2) hcov
  let T : Set X.B := Set.range (fun p : Pair ↦ be.P.parameterMap r p.1.2)
  have hT : Ideal.span T = ⊤ := hspan_pair
  have hT_range : Ideal.span (Set.range (Subtype.val : T → X.B)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  let pick (u : T) : Pair := u.2.choose
  have hpick_eq (u : T) : be.P.parameterMap r (pick u).1.2 = u.val := u.2.choose_spec
  let sOf (u : T) : Γ(H.S.scheme, b.V.1) := (pick u).1.1
  let gOf (u : T) : Γ(E.Y, b.W.1) := (pick u).1.2
  have hgsOf (u : T) : E.Y.basicOpen (gOf u) ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen (sOf u) :=
    hPair_hgs (pick u)
  let obj1 (u : T) : AmbientChart E := ambientBasicChart b (sOf u) (gOf u) (hgsOf u)
  let hom1 (u : T) : obj1 u ⟶ b := ambientBasicHom b (sOf u) (gOf u) (hgsOf u)
  have hgs2 (u v : T) :
      E.Y.basicOpen (gOf u * gOf v) ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen (sOf u * sOf v) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul]
    exact le_inf (inf_le_left.trans (hgsOf u)) (inf_le_right.trans (hgsOf v))
  let obj2 (u v : T) : AmbientChart E := ambientBasicChart b (sOf u * sOf v) (gOf u * gOf v) (hgs2 u v)
  let hom2 (u v : T) : obj2 u v ⟶ b := ambientBasicHom b (sOf u * sOf v) (gOf u * gOf v) (hgs2 u v)
  let homL (u v : T) : obj2 u v ⟶ obj1 u :=
    ⟨⟨⟨by show H.S.scheme.basicOpen (sOf u * sOf v) ≤ H.S.scheme.basicOpen (sOf u)
          rw [Scheme.basicOpen_mul]; exact inf_le_left,
       by show E.Y.basicOpen (gOf u * gOf v) ≤ E.Y.basicOpen (gOf u)
          rw [Scheme.basicOpen_mul]; exact inf_le_left⟩⟩⟩
  let homR (u v : T) : obj2 u v ⟶ obj1 v :=
    ⟨⟨⟨by show H.S.scheme.basicOpen (sOf u * sOf v) ≤ H.S.scheme.basicOpen (sOf v)
          rw [Scheme.basicOpen_mul]; exact inf_le_right,
       by show E.Y.basicOpen (gOf u * gOf v) ≤ E.Y.basicOpen (gOf v)
          rw [Scheme.basicOpen_mul]; exact inf_le_right⟩⟩⟩
  let : ∀ u : T, Module ((obj1 u).toEmbedded.P.fiber r).B ((localComplex F (obj1 u).toEmbedded r).X k) :=
    fun u ↦ (toLocalForm F (obj1 u).toEmbedded r k).symm.module _
  let : ∀ u : T, Module X.B ((localComplex F (obj1 u).toEmbedded r).X k) :=
    fun u ↦ Module.compHom _ (levelRing (ambientLevelArrow (hom1 u) (le_refl r)))
  let : ∀ u v : T, Module ((obj2 u v).toEmbedded.P.fiber r).B ((localComplex F (obj2 u v).toEmbedded r).X k) :=
    fun u v ↦ (toLocalForm F (obj2 u v).toEmbedded r k).symm.module _
  let : ∀ u v : T, Module X.B ((localComplex F (obj2 u v).toEmbedded r).X k) :=
    fun u v ↦ Module.compHom _ (levelRing (ambientLevelArrow (hom2 u v) (le_refl r)))
  let f1 (u : T) : (localComplex F be r).X k →ₗ[X.B] (localComplex F (obj1 u).toEmbedded r).X k :=
    localComplexLinearMap F (hom1 u) r k (fun _ _ ↦ rfl)
  let f2 (u v : T) : (localComplex F be r).X k →ₗ[X.B] (localComplex F (obj2 u v).toEmbedded r).X k :=
    localComplexLinearMap F (hom2 u v) r k (fun _ _ ↦ rfl)
  have hloc1 (u : T) : IsLocalizedModule.Away u.val (f1 u) := by
    rw [← hpick_eq u]
    exact isLocalizedModule_ambientBasic_localComplex F b (sOf u) (gOf u) (hgsOf u) r k
  have hloc2 (u v : T) : IsLocalizedModule.Away (u.val * v.val) (f2 u v) := by
    let paramB : Γ(E.Y, b.W.1) →+* X.B := be.P.parameterMap r
    have hmul : be.P.parameterMap r (gOf u * gOf v) = u.val * v.val := by
      show paramB (gOf u * gOf v) = u.val * v.val
      rw [map_mul]
      exact congrArg₂ (· * ·) (hpick_eq u) (hpick_eq v)
    rw [← hmul]
    exact isLocalizedModule_ambientBasic_localComplex F b (sOf u * sOf v) (gOf u * gOf v) (hgs2 u v) r k
  have hsmul_step : ∀ {c₁ c₂ : AmbientChart E} (φ : c₁ ⟶ c₂) (y : (localComplex F c₂.toEmbedded r).X k)
      (c : (c₂.toEmbedded.P.fiber r).B),
      (globalDeRhamMap F (ambientLevelArrow φ (le_refl r))).f k
        (toLocalForm F c₂.toEmbedded r k (c • (toLocalForm F c₂.toEmbedded r k).symm y)) =
        toLocalForm F c₁.toEmbedded r k
          (levelRing (ambientLevelArrow φ (le_refl r)) c •
            (toLocalForm F c₁.toEmbedded r k).symm
              ((globalDeRhamMap F (ambientLevelArrow φ (le_refl r))).f k y)) := by
    intro c₁ c₂ φ y c
    let : Module (c₂.toEmbedded.P.fiber r).B ((localComplex F c₂.toEmbedded r).X k) :=
      (toLocalForm F c₂.toEmbedded r k).symm.module _
    let : Module (c₁.toEmbedded.P.fiber r).B ((localComplex F c₁.toEmbedded r).X k) :=
      (toLocalForm F c₁.toEmbedded r k).symm.module _
    let : Module (c₂.toEmbedded.P.fiber r).B ((localComplex F c₁.toEmbedded r).X k) :=
      Module.compHom _ (levelRing (ambientLevelArrow φ (le_refl r)))
    exact (localComplexLinearMap F φ r k (fun _ _ ↦ rfl)).map_smul c y
  let resL (u v : T) : (localComplex F (obj1 u).toEmbedded r).X k →ₗ[X.B]
      (localComplex F (obj2 u v).toEmbedded r).X k :=
    { toFun := (globalDeRhamMap F (ambientLevelArrow (homL u v) (le_refl r))).f k
      map_add' := map_add _
      map_smul' := fun c y ↦ by
        have hcomp : ambientLevelArrow (hom2 u v) (le_refl r) =
            ambientLevelArrow (homL u v) (le_refl r) ≫ ambientLevelArrow (hom1 u) (le_refl r) :=
          ambientLevelArrow_comp (homL u v) (hom1 u) (le_refl r) (le_refl r)
        exact (hsmul_step (homL u v) y (levelRing (ambientLevelArrow (hom1 u) (le_refl r)) c)).trans
          (by
            show toLocalForm F (obj2 u v).toEmbedded r k
                (levelRing (ambientLevelArrow (homL u v) (le_refl r) ≫
                  ambientLevelArrow (hom1 u) (le_refl r)) c • _) =
              toLocalForm F (obj2 u v).toEmbedded r k
                (levelRing (ambientLevelArrow (hom2 u v) (le_refl r)) c • _)
            rw [hcomp]; rfl) }
  let resR (u v : T) : (localComplex F (obj1 v).toEmbedded r).X k →ₗ[X.B]
      (localComplex F (obj2 u v).toEmbedded r).X k :=
    { toFun := (globalDeRhamMap F (ambientLevelArrow (homR u v) (le_refl r))).f k
      map_add' := map_add _
      map_smul' := fun c y ↦ by
        have hcomp : ambientLevelArrow (hom2 u v) (le_refl r) =
            ambientLevelArrow (homR u v) (le_refl r) ≫ ambientLevelArrow (hom1 v) (le_refl r) :=
          ambientLevelArrow_comp (homR u v) (hom1 v) (le_refl r) (le_refl r)
        exact (hsmul_step (homR u v) y (levelRing (ambientLevelArrow (hom1 v) (le_refl r)) c)).trans
          (by
            show toLocalForm F (obj2 u v).toEmbedded r k
                (levelRing (ambientLevelArrow (homR u v) (le_refl r) ≫
                  ambientLevelArrow (hom1 v) (le_refl r)) c • _) =
              toLocalForm F (obj2 u v).toEmbedded r k
                (levelRing (ambientLevelArrow (hom2 u v) (le_refl r)) c • _)
            rw [hcomp]; rfl) }
  let xu (u : T) : (localComplex F (obj1 u).toEmbedded r).X k :=
    x (hom1 u) (hPair_mem (pick u))
  let ψ (u : T) : X.B →ₗ[X.B] (localComplex F (obj1 u).toEmbedded r).X k :=
    { toFun := fun c ↦ c • xu u
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ (xu u)
      map_smul' := fun c₁ c₂ ↦ by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  obtain ⟨Φ, hΦ, _⟩ := glue_linearMap_of_isLocalized hT
    (fun u ↦ (localComplex F (obj1 u).toEmbedded r).X k) f1
    (fun u v ↦ (localComplex F (obj2 u v).toEmbedded r).X k) f2
    resL resR
    (fun u v y ↦ by
      have hcomp : ambientLevelArrow (hom2 u v) (le_refl r) =
          ambientLevelArrow (homL u v) (le_refl r) ≫ ambientLevelArrow (hom1 u) (le_refl r) :=
        ambientLevelArrow_comp (homL u v) (hom1 u) (le_refl r) (le_refl r)
      have h1 : globalDeRhamMap F (ambientLevelArrow (hom2 u v) (le_refl r)) =
          globalDeRhamMap F (ambientLevelArrow (hom1 u) (le_refl r)) ≫
            globalDeRhamMap F (ambientLevelArrow (homL u v) (le_refl r)) := by
        rw [hcomp, globalDeRhamMap_comp]
      exact (congrArg (fun φ : localComplex F be r ⟶ localComplex F (obj2 u v).toEmbedded r ↦
        φ.f k y) h1).symm)
    (fun u v y ↦ by
      have hcomp : ambientLevelArrow (hom2 u v) (le_refl r) =
          ambientLevelArrow (homR u v) (le_refl r) ≫ ambientLevelArrow (hom1 v) (le_refl r) :=
        ambientLevelArrow_comp (homR u v) (hom1 v) (le_refl r) (le_refl r)
      have h1 : globalDeRhamMap F (ambientLevelArrow (hom2 u v) (le_refl r)) =
          globalDeRhamMap F (ambientLevelArrow (hom1 v) (le_refl r)) ≫
            globalDeRhamMap F (ambientLevelArrow (homR u v) (le_refl r)) := by
        rw [hcomp, globalDeRhamMap_comp]
      exact (congrArg (fun φ : localComplex F be r ⟶ localComplex F (obj2 u v).toEmbedded r ↦
        φ.f k y) h1).symm)
    ψ
    (fun u v c ↦ by
      have hcompat : resL u v (xu u) = resR u v (xu v) :=
        hx (homL u v) (homR u v) (hPair_mem (pick u)) (hPair_mem (pick v)) rfl
      show resL u v (c • xu u) = resR u v (c • xu v)
      rw [map_smul, map_smul, hcompat])
  let t : (localComplex F be r).X k := Φ 1
  refine ⟨t, fun a f hf ↦ ?_, fun t' ht' ↦ ?_⟩
  · let xf : (localComplex F a.toEmbedded r).X k := x f hf
    let : Module (a.toEmbedded.P.fiber r).B ((localComplex F a.toEmbedded r).X k) :=
      (toLocalForm F a.toEmbedded r k).symm.module _
    let arrf := ambientLevelArrow f (le_refl r)
    have hspan_a : Ideal.span (Set.range fun u : T ↦ levelRing arrf u.val) = ⊤ := by
      have hmap : Ideal.map (levelRing arrf) (Ideal.span (Set.range (Subtype.val : T → X.B))) = ⊤ := by
        rw [hT_range, Ideal.map_top]
      rwa [Ideal.map_span, ← Set.range_comp] at hmap
    change (globalDeRhamMap F arrf).f k t = xf
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (fun u : T ↦ levelRing arrf u.val) hspan_a fun u ↦ ?_
    let s' : Γ(H.S.scheme, a.V.1) := (H.S.scheme.presheaf.map (homOfLE f.down.down.1).op).hom (sOf u)
    let g' : Γ(E.Y, a.W.1) := (E.Y.presheaf.map (homOfLE f.down.down.2).op).hom (gOf u)
    have hgs' : E.Y.basicOpen g' ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s' := by
      rw [Scheme.basicOpen_res, Scheme.basicOpen_res]
      refine le_inf (inf_le_left.trans a.over) (inf_le_right.trans (hgsOf u))
    let au := ambientBasicChart a s' g' hgs'
    let hau_a : au ⟶ a := ambientBasicHom a s' g' hgs'
    let hau_u : au ⟶ obj1 u :=
      ⟨⟨⟨by show H.S.scheme.basicOpen s' ≤ H.S.scheme.basicOpen (sOf u)
            rw [Scheme.basicOpen_res]; exact inf_le_right,
         by show E.Y.basicOpen g' ≤ E.Y.basicOpen (gOf u)
            rw [Scheme.basicOpen_res]; exact inf_le_right⟩⟩⟩
    let : Module (au.toEmbedded.P.fiber r).B ((localComplex F au.toEmbedded r).X k) :=
      (toLocalForm F au.toEmbedded r k).symm.module _
    let : Module (a.toEmbedded.P.fiber r).B ((localComplex F au.toEmbedded r).X k) :=
      Module.compHom _ (levelRing (ambientLevelArrow hau_a (le_refl r)))
    have hloc_au : IsLocalizedModule.Away (a.toEmbedded.P.parameterMap r g')
        (localComplexLinearMap F hau_a r k (fun _ _ ↦ rfl)) :=
      isLocalizedModule_ambientBasic_localComplex F a s' g' hgs' r k
    have hparam_eq : a.toEmbedded.P.parameterMap r g' = levelRing arrf u.val := by
      rw [← hpick_eq u]
      exact (ambientLevelArrow_parameterMap f r (gOf u)).symm
    rw [hparam_eq] at hloc_au
    have hz : localComplexLinearMap F hau_a r k (fun _ _ ↦ rfl)
        ((globalDeRhamMap F arrf).f k t - xf) = 0 := by
      show (globalDeRhamMap F (ambientLevelArrow hau_a (le_refl r))).f k
          ((globalDeRhamMap F arrf).f k t - xf) = 0
      rw [map_sub]
      have hΦu : (globalDeRhamMap F (ambientLevelArrow (hom1 u) (le_refl r))).f k t = xu u :=
        (hΦ u 1).trans (by show (1 : X.B) • xu u = xu u; exact one_smul _ _)
      have hcompat : (globalDeRhamMap F (ambientLevelArrow hau_a (le_refl r))).f k xf =
          (globalDeRhamMap F (ambientLevelArrow hau_u (le_refl r))).f k (xu u) :=
        hx hau_a hau_u hf (hPair_mem (pick u)) rfl
      have hcomp1 : ambientLevelArrow (hau_a ≫ f) (le_refl r) =
          ambientLevelArrow hau_a (le_refl r) ≫ arrf :=
        ambientLevelArrow_comp hau_a f (le_refl r) (le_refl r)
      have hcomp2 : ambientLevelArrow (hau_u ≫ hom1 u) (le_refl r) =
          ambientLevelArrow hau_u (le_refl r) ≫ ambientLevelArrow (hom1 u) (le_refl r) :=
        ambientLevelArrow_comp hau_u (hom1 u) (le_refl r) (le_refl r)
      have hsame : ambientLevelArrow hau_a (le_refl r) ≫ arrf =
          ambientLevelArrow hau_u (le_refl r) ≫ ambientLevelArrow (hom1 u) (le_refl r) :=
        hcomp1.symm.trans hcomp2
      have hstep1 : (globalDeRhamMap F (ambientLevelArrow hau_a (le_refl r))).f k
          ((globalDeRhamMap F arrf).f k t) =
          (globalDeRhamMap F (ambientLevelArrow hau_a (le_refl r) ≫ arrf)).f k t := by
        rw [globalDeRhamMap_comp]; rfl
      have hstep2 : (globalDeRhamMap F (ambientLevelArrow hau_u (le_refl r))).f k (xu u) =
          (globalDeRhamMap F (ambientLevelArrow hau_u (le_refl r) ≫
            ambientLevelArrow (hom1 u) (le_refl r))).f k t := by
        rw [← hΦu, globalDeRhamMap_comp]; rfl
      rw [hcompat, hstep1, hstep2, hsame, sub_self]
    obtain ⟨⟨_, n, hn⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (levelRing arrf u.val))
        (localComplexLinearMap F hau_a r k (fun _ _ ↦ rfl))).mp hz
    dsimp only at hn
    exact ⟨n, by rwa [hn]⟩
  · let t'₀ : (localComplex F be r).X k := t'
    change t'₀ = t
    apply sub_eq_zero.mp
    refine eq_zero_of_smul_pow_eq_zero (Subtype.val : T → X.B) hT_range fun u ↦ ?_
    have hz : f1 u (t'₀ - t) = 0 := by
      rw [map_sub]
      have h1 : f1 u t'₀ = xu u := ht' (hom1 u) (hPair_mem (pick u))
      have h2 : f1 u t = xu u := (hΦ u 1).trans (by show (1 : X.B) • xu u = xu u; exact one_smul _ _)
      rw [h1, h2, sub_self]
    obtain ⟨⟨_, n, hn⟩, hr⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers u.val) (f1 u)).mp hz
    dsimp only at hn
    exact ⟨n, by rwa [hn]⟩

section
variable {E : Embedding H}

private theorem locBij {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] (n : ℕ) (r : R) (f : M →ₗ[R] T)
    [IsLocalizedModule.Away r f] : Function.Bijective (fun y : T ↦ r ^ n • y) := by
  apply (Module.End.isUnit_iff (algebraMap R (Module.End R T) (r ^ n))).mp
  rw [map_pow]
  exact (IsLocalizedModule.Away.isUnit_algebraMap f r).pow _

/-- Denominators on the intersection can be separated using Bézout. -/
private theorem difference_of_localizations {R M N P Q : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module R M] [Module R N] [Module R P] [Module R Q]
    {a b : R} (hab : IsCoprime a b)
    (u : M →ₗ[R] N) (v : M →ₗ[R] P) (w : M →ₗ[R] Q)
    [IsLocalizedModule.Away a u] [IsLocalizedModule.Away b v] [IsLocalizedModule.Away (a*b) w]
    (p : N →ₗ[R] Q) (q : P →ₗ[R] Q) (hp : ∀ m, p (u m) = w m) (hq : ∀ m, q (v m) = w m)
    (z : Q) : ∃ x y, p x - q y = z := by
  obtain ⟨n, m, hm⟩ := IsLocalizedModule.Away.surj w (a*b) z
  obtain ⟨x, hx⟩ := (locBij n a u).surjective (u m)
  obtain ⟨y, hy⟩ := (locBij n b v).surjective (v m)
  change a^n • x = u m at hx
  change b^n • y = v m at hy
  obtain ⟨c, d, he⟩ := (show IsCoprime (a^n) (b^n) from hab.pow)
  refine ⟨d • x, -(c • y), (locBij n (a*b) w).injective ?_⟩
  rw [map_neg, sub_neg_eq_add, map_smul, map_smul, hm, mul_pow, smul_add, smul_comm _ d,
    smul_comm (a^n * b^n) c, mul_smul, smul_comm (a^n) (b^n), mul_smul,
    ← map_smul, ← map_smul q, hx, hy, hp, hq, ← mul_smul, ← mul_smul, ← add_smul,
    add_comm, he, one_smul]

private theorem fiber_coprime {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (r : ℕ)
    (g h : P.P) (hc : IsCoprime (P.π g) (P.π h)) :
    IsCoprime (P.parameterMap r g) (P.parameterMap r h) := by
  let T := P.fiber r
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨x, rfl⟩ := T.surjective u
  obtain ⟨y, rfl⟩ := T.surjective v
  let z := x * P.parameterMap r g + y * P.parameterMap r h
  have aug (t : P.P) : T.augmentation (P.parameterMap r t) = P.π t :=
    RingHom.congr_fun (Cris.presentation_augmentation S P.π P.surjective
      ⟨(r + 1).factorial, Nat.factorial_pos _⟩ ⟨r + 1, Nat.zero_lt_succ _⟩).choose_spec.1 t
  have hk : 1 - z ∈ T.B.ideal := by
    rw [← T.ker_eq, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    change 1 = T.augmentation (_ + _)
    rw [map_add, map_mul, map_mul, aug, aug, huv]
  obtain ⟨m, n, hmn⟩ := T.bounded
  have hn : IsNilpotent (1-z) :=
    ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot T.B.dividedPowers m.pos n.pos hmn _ hk⟩
  have hz := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hz
  obtain ⟨w, hw⟩ := hz
  refine ⟨↑w⁻¹ * x, ↑w⁻¹ * y, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact (congrArg ((↑w⁻¹ : T.B) * ·) hw.symm).trans w.inv_mul

private def cut (b : AmbientChart E) (s : Γ(E.Y, b.W.1)) : AmbientChart E :=
  ambientBasicChart b 1 s (by rw [Scheme.basicOpen_one]; exact (E.Y.basicOpen_le s).trans b.over)

private def cutHom (b : AmbientChart E) (s : Γ(E.Y, b.W.1)) : cut b s ⟶ b :=
  ambientBasicHom b 1 s (by rw [Scheme.basicOpen_one]; exact (E.Y.basicOpen_le s).trans b.over)

private theorem cut_eq (b : AmbientChart E) (s : Γ(E.Y, b.W.1)) :
    (cut b s).toEmbedded.U.1 = H.X.basicOpen (U := b.toEmbedded.U.1) (b.toEmbedded.P.π s) := by
  change E.j ⁻¹ᵁ E.Y.basicOpen s =
    H.X.basicOpen (E.j.appLE b.W.1 (E.j ⁻¹ᵁ b.W.1) le_rfl s)
  rw [Scheme.basicOpen_appLE]
  exact (inf_eq_right.mpr (fun _ hx ↦ E.Y.basicOpen_le s hx)).symm

private theorem cut_difference (b : AmbientChart E) (s t : Γ(E.Y, b.W.1))
    (hc : IsCoprime (b.toEmbedded.P.π s) (b.toEmbedded.P.π t))
    (f : cut b (s*t) ⟶ cut b s) (g : cut b (s*t) ⟶ cut b t) (F : Crystal H) (r k : ℕ)
    (z : (localComplex F (cut b (s*t)).toEmbedded r).X k) :
    ∃ x y, (globalDeRhamMap F (ambientLevelArrow f (le_refl r))).f k x -
      (globalDeRhamMap F (ambientLevelArrow g (le_refl r))).f k y = z := by
  let X := b.toEmbedded.P.fiber r
  let M (u : Γ(E.Y, b.W.1)) := (localComplex F (cut b u).toEmbedded r).X k
  let a (u) := ambientLevelArrow (cutHom b u) (le_refl r)
  let : Module X.B ((localComplex F b.toEmbedded r).X k) :=
    (toLocalForm F b.toEmbedded r k).symm.module _
  let : ∀ u, Module ((cut b u).toEmbedded.P.fiber r).B (M u) :=
    fun u ↦ (toLocalForm F (cut b u).toEmbedded r k).symm.module _
  let : ∀ u, Module X.B (M u) := fun u ↦ Module.compHom _ (levelRing (a u))
  let l (u) : (localComplex F b.toEmbedded r).X k →ₗ[X.B] M u :=
    localComplexLinearMap F (cutHom b u) r k (fun _ _ ↦ rfl)
  let p : Γ(E.Y, b.W.1) →+* X.B := b.toEmbedded.P.parameterMap r
  have hl (u : Γ(E.Y, b.W.1)) : IsLocalizedModule.Away (p u) (l u) :=
    isLocalizedModule_ambientBasic_localComplex F b 1 u (by
      rw [Scheme.basicOpen_one]; exact (E.Y.basicOpen_le u).trans b.over) r k
  have : IsLocalizedModule.Away (p s * p t) (l (s*t)) := by rw [← map_mul]; exact hl _
  have hres (u) (d : cut b (s*t) ⟶ cut b u) :
      ∃ q : M u →ₗ[X.B] M (s*t),
        (∀ x, q x = (globalDeRhamMap F (ambientLevelArrow d (le_refl r))).f k x) ∧
          ∀ x, q (l u x) = l (s*t) x := by
    let w := ambientLevelArrow d (le_refl r)
    have hcomp : a (s*t) = w ≫ a u := ambientLevelArrow_comp d (cutHom b u) (le_refl r) (le_refl r)
    let : Module ((cut b u).toEmbedded.P.fiber r).B (M (s*t)) := Module.compHom _ (levelRing w)
    let φ := localComplexLinearMap F d r k (fun _ _ ↦ rfl)
    refine ⟨{ toFun := (globalDeRhamMap F w).f k
              map_add' := map_add _
              map_smul' := ?_ }, fun _ ↦ rfl, ?_⟩
    · intro c y
      refine (φ.map_smul (levelRing (a u) c) y).trans ?_
      change toLocalForm F _ r k (levelRing (w ≫ a u) c • _) =
        toLocalForm F _ r k (levelRing (a (s*t)) c • _)
      rw [hcomp]
      rfl
    · intro x
      have h := congrArg (fun α : localComplex F b.toEmbedded r ⟶ localComplex F
        (cut b (s*t)).toEmbedded r ↦ α.f k x) (globalDeRhamMap_comp F w (a u))
      rw [← hcomp] at h
      exact h.symm
  obtain ⟨p₁, h₁, h₁'⟩ := hres s f
  obtain ⟨p₂, h₂, h₂'⟩ := hres t g
  have hs := hl s
  have ht := hl t
  have hst : IsCoprime (p s) (p t) := fiber_coprime b.toEmbedded.P r s t hc
  obtain ⟨x, y, h⟩ := difference_of_localizations hst (l s) (l t)
    (l (s*t)) p₁ p₂ h₁' h₂' z
  exact ⟨x, y, by rw [← h₁, ← h₂]; exact h⟩

private theorem chartIso_map (D : TensorTower E) (F : Crystal H) (r k : ℕ) {a b : AmbientChart E}
    (f : a ⟶ b) :
    let i := D.chartIso F a.toEmbedded r
    let j := D.chartIso F b.toEmbedded r
    let Y := ((D.diagram.obj F).obj (op r)).X k
    let g := ambientLevelArrow f (le_refl r)
    ∀ x, Y.obj.map (homOfLE g.openLE).op (j.inv.f k x) =
      i.inv.f k ((globalDeRhamMap F g).f k x) := by
  intro i j Y g
  let m := Y.obj.map (homOfLE g.openLE).op
  have he : m.hom.comp (j.inv.f k).hom = (i.inv.f k).hom.comp ((globalDeRhamMap F g).f k).hom := by
    apply localComplex_addHom_ext F b.toEmbedded r k
    intro x z
    have h := D.laws.restrict_form F _ _ (le_refl r) g (ambientLevelArrow_overY f _) k x z
    dsimp only at h
    have id : (homOfLE (le_refl r)).op = 𝟙 (op r) := rfl
    erw [id, (D.diagram.obj F).map_id] at h
    erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change m (j.inv.f k _) = i.inv.f k ((globalDeRhamMap F g).f k _)
    rw [globalDeRhamMap_localForm]
    exact ((ConcreteCategory.bijective_of_isIso (i.hom.f k)).injective
      (h.trans (ConcreteCategory.congr_hom (((HomologicalComplex.eval _ upN k).mapIso i).inv_hom_id) _).symm))
  exact DFunLike.congr_fun he

private theorem tensor_difference (D : TensorTower E) (F : Crystal H) (r k : ℕ)
    (b : AmbientChart E) (s t : Γ(E.Y, b.W.1))
    (hc : IsCoprime (b.toEmbedded.P.π s) (b.toEmbedded.P.π t)) :
    let A := (cut b s).toEmbedded.U.1
    let B := (cut b t).toEmbedded.U.1
    let Y := ((D.diagram.obj F).obj (op r)).X k
    ∀ z : Y.obj.obj (op (A ⊓ B)), ∃ x y,
      Y.obj.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op x -
      Y.obj.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op y = z := by
  intro A B Y
  let c := cut b (s*t)
  have h : c.toEmbedded.U.1 = A ⊓ B := by
    change E.j ⁻¹ᵁ E.Y.basicOpen (s*t) = _
    rw [Scheme.basicOpen_mul]; rfl
  let f : c ⟶ cut b s := ⟨⟨⟨le_rfl, by
    change E.Y.basicOpen (s*t) ≤ E.Y.basicOpen s
    rw [Scheme.basicOpen_mul]; exact inf_le_left⟩⟩⟩
  let g : c ⟶ cut b t := ⟨⟨⟨le_rfl, by
    change E.Y.basicOpen (s*t) ≤ E.Y.basicOpen t
    rw [Scheme.basicOpen_mul]; exact inf_le_right⟩⟩⟩
  suffices ∀ (U : H.X.Opens) (ha : U ≤ A) (hb : U ≤ B), U = c.toEmbedded.U.1 →
      ∀ z : Y.obj.obj (op U), ∃ x y,
        Y.obj.map (homOfLE ha).op x - Y.obj.map (homOfLE hb).op y = z from
    this _ inf_le_left inf_le_right h.symm
  rintro _ ha hb rfl z
  let e := (D.chartIso F c.toEmbedded r).inv.f k
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso e).surjective z
  obtain ⟨x, y, he⟩ := cut_difference b s t hc f g F r k w
  refine ⟨(D.chartIso F (cut b s).toEmbedded r).inv.f k x,
    (D.chartIso F (cut b t).toEmbedded r).inv.f k y, ?_⟩
  exact (congrArg₂ (· - ·) (chartIso_map D F r k f x) (chartIso_map D F r k g y)).trans
    ((map_sub e.hom _ _).symm.trans (congrArg e.hom he))

/-- Paper: GB Lemma 6.2.7, p. 36. The embedded affine opens are stable
under principal restriction. On any two coprime principal opens the
difference of the restrictions of finite-level tensors is surjective. -/
theorem TensorTower.principal_cover (D : TensorTower E) (F : Crystal H) (r k : ℕ)
    (c : EmbeddedChart E) :
    let Y := ((D.diagram.obj F).obj (op r)).X k
    (∀ a : Γ(H.X, c.U.1), ∃ d : EmbeddedChart E, d.U.1 = H.X.basicOpen a) ∧
      ∀ a b : Γ(H.X, c.U.1), IsCoprime a b →
        ∀ z : Y.obj.obj (op (H.X.basicOpen a ⊓ H.X.basicOpen b)), ∃ x y,
          Y.obj.map (homOfLE (inf_le_left : H.X.basicOpen a ⊓ H.X.basicOpen b ≤ _)).op x -
          Y.obj.map (homOfLE (inf_le_right : H.X.basicOpen a ⊓ H.X.basicOpen b ≤ _)).op y = z := by
  intro Y
  let d := c.toAmbientChart
  rw [← c.toAmbientChart_U_eq]
  constructor
  · intro a
    obtain ⟨s, rfl⟩ := d.toEmbedded.P.surjective a
    exact ⟨_, cut_eq d s⟩
  · intro a b
    obtain ⟨s, rfl⟩ := d.toEmbedded.P.surjective a
    obtain ⟨t, rfl⟩ := d.toEmbedded.P.surjective b
    intro hc
    erw [← cut_eq d s, ← cut_eq d t]
    exact tensor_difference D F r k d s t hc

end

end TensorTowerHelpers

/-- Paper: GB (6.2.1), p. 32. The finite-level tensor complexes glue on X,
with their actual restriction, quotient and coefficient maps. -/
theorem tensorTower_exists (E : Embedding H) : Nonempty (TensorTower E) := by
  let J := (ambientToOpens E).inducedTopology (Opens.grothendieckTopology H.X.carrier)
  let Eq := ambientSheafEquiv E
  let Sh (F : Crystal H) (r k : ℕ) : Sheaf J AddCommGrpCat.{u} :=
    ⟨localComplexPresheaf F r k, localComplexPresheaf_isSheaf F r k⟩
  let dSh (F : Crystal H) (r k : ℕ) : Sh F r k ⟶ Sh F r (k + 1) :=
    ⟨{ app := fun a ↦ (localComplex F a.unop.toEmbedded r).d k (k + 1)
       naturality := fun {b a} f ↦
         (globalDeRhamMap F (ambientLevelArrow f.unop (le_refl r))).comm k (k + 1) }⟩
  have hdSh_comp (F : Crystal H) (r k : ℕ) : dSh F r k ≫ dSh F r (k + 1) = 0 := by
    ext a x
    exact congrArg (fun φ : (localComplex F a.unop.toEmbedded r).X k ⟶
        (localComplex F a.unop.toEmbedded r).X (k + 2) ↦ φ x)
      ((localComplex F a.unop.toEmbedded r).d_comp_d k (k + 1) (k + 2))
  let lvlComplex (F : Crystal H) (r : ℕ) :
      CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ :=
    CochainComplex.of (fun k ↦ Eq.functor.obj (Sh F r k)) (fun k ↦ Eq.functor.map (dSh F r k))
      (fun k ↦ by rw [← Eq.functor.map_comp, hdSh_comp F r k, ambientSheafEquiv_map_zero])
  let stepSh (F : Crystal H) {r s : ℕ} (h : r ≤ s) (k : ℕ) : Sh F s k ⟶ Sh F r k :=
    ⟨{ app := fun a ↦ (globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) h)).f k
       naturality := fun {b a} f ↦ by
         have h1 : ambientLevelArrow (f.unop ≫ 𝟙 b.unop) h =
             ambientLevelArrow f.unop (le_refl r) ≫ ambientLevelArrow (𝟙 b.unop) h :=
           ambientLevelArrow_comp f.unop (𝟙 b.unop) (le_refl r) h
         have h2 : ambientLevelArrow (𝟙 a.unop ≫ f.unop) h =
             ambientLevelArrow (𝟙 a.unop) h ≫ ambientLevelArrow f.unop (le_refl s) :=
           ambientLevelArrow_comp (𝟙 a.unop) f.unop h (le_refl s)
         have hsame : ambientLevelArrow f.unop (le_refl r) ≫ ambientLevelArrow (𝟙 b.unop) h =
             ambientLevelArrow (𝟙 a.unop) h ≫ ambientLevelArrow f.unop (le_refl s) := by
           rw [← h1, ← h2, Category.comp_id, Category.id_comp]
         have hcomm : globalDeRhamMap F (ambientLevelArrow f.unop (le_refl s)) ≫
             globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) h) =
             globalDeRhamMap F (ambientLevelArrow (𝟙 b.unop) h) ≫
               globalDeRhamMap F (ambientLevelArrow f.unop (le_refl r)) := by
           rw [← globalDeRhamMap_comp, ← globalDeRhamMap_comp, hsame]
         exact congrArg (fun φ ↦ φ.f k) hcomm }⟩
  have hstepSh_d (F : Crystal H) {r s : ℕ} (h : r ≤ s) (k : ℕ) :
      stepSh F h k ≫ dSh F r k = dSh F s k ≫ stepSh F h (k + 1) := by
    ext a x
    exact congrArg (fun φ ↦ φ x)
      ((globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) h)).comm k (k + 1))
  let lvlMap (F : Crystal H) {r s : ℕ} (h : r ≤ s) : lvlComplex F s ⟶ lvlComplex F r :=
    CochainComplex.ofHom (fun k ↦ Eq.functor.map (stepSh F h k)) fun k ↦ by
      have hds : (lvlComplex F s).d k (k + 1) = Eq.functor.map (dSh F s k) :=
        CochainComplex.of_d (fun n ↦ Eq.functor.obj (Sh F s n))
          (fun n ↦ Eq.functor.map (dSh F s n)) k
      have hdr : (lvlComplex F r).d k (k + 1) = Eq.functor.map (dSh F r k) :=
        CochainComplex.of_d (fun n ↦ Eq.functor.obj (Sh F r n))
          (fun n ↦ Eq.functor.map (dSh F r n)) k
      rw [hds, hdr, ← Eq.functor.map_comp, ← Eq.functor.map_comp, hstepSh_d F h k]
  let crystalSh {F G : Crystal H} (v : F ⟶ G) (r k : ℕ) : Sh F r k ⟶ Sh G r k :=
    ⟨{ app := fun a ↦ (globalCrystalDeRhamMap v a.unop.toEmbedded r).f k
       naturality := fun {b a} f ↦
         congrArg (fun φ ↦ φ.f k)
           (globalCrystalDeRhamMap_natural v (ambientLevelArrow f.unop (le_refl r))) }⟩
  have hcrystalSh_d {F G : Crystal H} (v : F ⟶ G) (r k : ℕ) :
      crystalSh v r k ≫ dSh G r k = dSh F r k ≫ crystalSh v r (k + 1) := by
    ext a x
    exact congrArg (fun φ ↦ φ x)
      ((globalCrystalDeRhamMap v a.unop.toEmbedded r).comm k (k + 1))
  let crystalLvlMap {F G : Crystal H} (v : F ⟶ G) (r : ℕ) :
      lvlComplex F r ⟶ lvlComplex G r :=
    CochainComplex.ofHom (fun k ↦ Eq.functor.map (crystalSh v r k)) fun k ↦ by
      have hdF : (lvlComplex F r).d k (k + 1) = Eq.functor.map (dSh F r k) :=
        CochainComplex.of_d (fun n ↦ Eq.functor.obj (Sh F r n))
          (fun n ↦ Eq.functor.map (dSh F r n)) k
      have hdG : (lvlComplex G r).d k (k + 1) = Eq.functor.map (dSh G r k) :=
        CochainComplex.of_d (fun n ↦ Eq.functor.obj (Sh G r n))
          (fun n ↦ Eq.functor.map (dSh G r n)) k
      rw [hdF, hdG, ← Eq.functor.map_comp, ← Eq.functor.map_comp, hcrystalSh_d v r k]
  let diagObj (F : Crystal H) :
      ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ :=
    { obj := fun r ↦ lvlComplex F r.unop
      map := fun {s r} h ↦ lvlMap F (leOfHom h.unop)
      map_id := fun r ↦ by
        apply HomologicalComplex.Hom.ext; funext k
        show Eq.functor.map (stepSh F (le_refl r.unop) k) = 𝟙 _
        have h1 : stepSh F (le_refl r.unop) k = 𝟙 (Sh F r.unop k) := by
          ext a x
          show (globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) (le_refl r.unop))).f k x = x
          rw [ambientLevelArrow_id, globalDeRhamMap_id]; rfl
        rw [h1, Eq.functor.map_id]
      map_comp := fun {t s r} f g ↦ by
        apply HomologicalComplex.Hom.ext; funext k
        show Eq.functor.map (stepSh F _ k) =
          Eq.functor.map (stepSh F _ k) ≫ Eq.functor.map (stepSh F _ k)
        rw [← Eq.functor.map_comp]
        congr 1
        ext a x
        have hcomp : ambientLevelArrow (𝟙 a.unop) ((leOfHom g.unop).trans (leOfHom f.unop)) =
            ambientLevelArrow (𝟙 a.unop) (leOfHom g.unop) ≫
              ambientLevelArrow (𝟙 a.unop) (leOfHom f.unop) := by
          have := ambientLevelArrow_comp (𝟙 a.unop) (𝟙 a.unop) (leOfHom g.unop) (leOfHom f.unop)
          rwa [Category.id_comp] at this
        show (globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) _)).f k x =
          (globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) _)).f k
            ((globalDeRhamMap F (ambientLevelArrow (𝟙 a.unop) _)).f k x)
        rw [hcomp, globalDeRhamMap_comp]; rfl }
  let diag : Crystal H ⥤ (ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ) :=
    { obj := diagObj
      map := fun {F G} v ↦
        { app := fun r ↦ crystalLvlMap v r.unop
          naturality := fun {s r} h ↦ by
            apply HomologicalComplex.Hom.ext; funext k
            show Eq.functor.map (stepSh F _ k) ≫ Eq.functor.map (crystalSh v r.unop k) =
              Eq.functor.map (crystalSh v s.unop k) ≫ Eq.functor.map (stepSh G _ k)
            rw [← Eq.functor.map_comp, ← Eq.functor.map_comp]
            congr 1
            ext a x
            exact congrArg (fun φ ↦ φ.f k x)
              (globalCrystalDeRhamMap_natural v (ambientLevelArrow (𝟙 a.unop) (leOfHom h.unop))) }
      map_id := fun F ↦ by
        ext r : 2
        apply HomologicalComplex.Hom.ext; funext k
        show Eq.functor.map (crystalSh (𝟙 F) r.unop k) = 𝟙 _
        have h1 : crystalSh (𝟙 F) r.unop k = 𝟙 (Sh F r.unop k) := by
          ext a x
          show (globalCrystalDeRhamMap (𝟙 F) a.unop.toEmbedded r.unop).f k x = x
          rw [globalCrystalDeRhamMap_id]; rfl
        rw [h1, Eq.functor.map_id]
      map_comp := fun {F G K} v w ↦ by
        ext r : 2
        apply HomologicalComplex.Hom.ext; funext k
        show Eq.functor.map (crystalSh (v ≫ w) r.unop k) =
          Eq.functor.map (crystalSh v r.unop k) ≫ Eq.functor.map (crystalSh w r.unop k)
        rw [← Eq.functor.map_comp]
        congr 1
        ext a x
        show (globalCrystalDeRhamMap (v ≫ w) a.unop.toEmbedded r.unop).f k x =
          (globalCrystalDeRhamMap w a.unop.toEmbedded r.unop).f k
            ((globalCrystalDeRhamMap v a.unop.toEmbedded r.unop).f k x)
        rw [globalCrystalDeRhamMap_comp]; rfl }
  -- Iso between an embedded chart c and c.toAmbientChart.toEmbedded
  have hrange_eq (c : EmbeddedChart E) :
      c.toAmbientChart.toEmbedded.ambient.opensRange = c.ambient.opensRange :=
    (isAff c.toAmbientChart.W).opensRange_fromSpec
  let toEmb (c : EmbeddedChart E) (r : ℕ) : c.level r ⟶ c.toAmbientChart.toEmbedded.level r :=
    (existsUnique_levelRestriction c c.toAmbientChart.toEmbedded le_rfl
      (le_of_eq (hrange_eq c).symm) r r (le_refl r)).exists.choose
  have htoEmb (c : EmbeddedChart E) (r : ℕ) :
      Spec.map (CommRingCat.ofHom (levelRing (toEmb c r))) ≫
        c.toAmbientChart.toEmbedded.toAmbient r = c.toAmbient r :=
    (existsUnique_levelRestriction c c.toAmbientChart.toEmbedded le_rfl
      (le_of_eq (hrange_eq c).symm) r r (le_refl r)).exists.choose_spec
  let fromEmb (c : EmbeddedChart E) (r : ℕ) : c.toAmbientChart.toEmbedded.level r ⟶ c.level r :=
    (existsUnique_levelRestriction c.toAmbientChart.toEmbedded c le_rfl
      (le_of_eq (hrange_eq c)) r r (le_refl r)).exists.choose
  have hfromEmb (c : EmbeddedChart E) (r : ℕ) :
      Spec.map (CommRingCat.ofHom (levelRing (fromEmb c r))) ≫ c.toAmbient r =
        c.toAmbientChart.toEmbedded.toAmbient r :=
    (existsUnique_levelRestriction c.toAmbientChart.toEmbedded c le_rfl
      (le_of_eq (hrange_eq c)) r r (le_refl r)).exists.choose_spec
  have hto_from (c : EmbeddedChart E) (r : ℕ) : toEmb c r ≫ fromEmb c r = 𝟙 (c.level r) := by
    have hu := existsUnique_levelRestriction c c le_rfl le_rfl r r (le_refl r)
    refine hu.unique ?_ (by
      show Spec.map (𝟙 (CommRingCat.of (c.P.fiber r).B)) ≫ c.toAmbient r = c.toAmbient r
      rw [Spec.map_id, Category.id_comp])
    have hcomp : Spec.map (CommRingCat.ofHom (levelRing (toEmb c r ≫ fromEmb c r))) =
        Spec.map (CommRingCat.ofHom (levelRing (toEmb c r))) ≫
          Spec.map (CommRingCat.ofHom (levelRing (fromEmb c r))) := by
      rw [← Spec.map_comp]; rfl
    show Spec.map (CommRingCat.ofHom (levelRing (toEmb c r ≫ fromEmb c r))) ≫ c.toAmbient r =
      c.toAmbient r
    rw [hcomp, Category.assoc, hfromEmb, htoEmb]
  have hfrom_to (c : EmbeddedChart E) (r : ℕ) :
      fromEmb c r ≫ toEmb c r = 𝟙 (c.toAmbientChart.toEmbedded.level r) := by
    have hu := existsUnique_levelRestriction c.toAmbientChart.toEmbedded c.toAmbientChart.toEmbedded
      le_rfl le_rfl r r (le_refl r)
    refine hu.unique ?_ (by
      show Spec.map (𝟙 (CommRingCat.of (c.toAmbientChart.toEmbedded.P.fiber r).B)) ≫
          c.toAmbientChart.toEmbedded.toAmbient r = c.toAmbientChart.toEmbedded.toAmbient r
      rw [Spec.map_id, Category.id_comp])
    have hcomp : Spec.map (CommRingCat.ofHom (levelRing (fromEmb c r ≫ toEmb c r))) =
        Spec.map (CommRingCat.ofHom (levelRing (fromEmb c r))) ≫
          Spec.map (CommRingCat.ofHom (levelRing (toEmb c r))) := by
      rw [← Spec.map_comp]; rfl
    show Spec.map (CommRingCat.ofHom (levelRing (fromEmb c r ≫ toEmb c r))) ≫
        c.toAmbientChart.toEmbedded.toAmbient r = c.toAmbientChart.toEmbedded.toAmbient r
    rw [hcomp, Category.assoc, htoEmb, hfromEmb]
  let embIso (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :
      localComplex F c.toAmbientChart.toEmbedded r ≅ localComplex F c r :=
    { hom := globalDeRhamMap F (toEmb c r)
      inv := globalDeRhamMap F (fromEmb c r)
      hom_inv_id := by rw [← globalDeRhamMap_comp, hfrom_to, globalDeRhamMap_id]
      inv_hom_id := by rw [← globalDeRhamMap_comp, hto_from, globalDeRhamMap_id] }
  let unitComplexIso (F : Crystal H) (a : AmbientChart E) (r : ℕ) :
      ((sectionsOn H.X a.toEmbedded.U.1).mapHomologicalComplex upN).obj (lvlComplex F r) ≅
        localComplex F a.toEmbedded r :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦
        { hom := (Eq.unitIso.inv.app (Sh F r k)).hom.app (op a)
          inv := (Eq.unitIso.hom.app (Sh F r k)).hom.app (op a)
          hom_inv_id := by
            have h := Eq.unitIso.inv_hom_id_app (Sh F r k)
            exact congrArg (fun u : Eq.inverse.obj (Eq.functor.obj (Sh F r k)) ⟶
              Eq.inverse.obj (Eq.functor.obj (Sh F r k)) ↦ u.hom.app (op a)) h
          inv_hom_id := by
            have h := Eq.unitIso.hom_inv_id_app (Sh F r k)
            exact congrArg (fun u : Sh F r k ⟶ Sh F r k ↦ u.hom.app (op a)) h })
      (fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        show (Eq.unitIso.inv.app (Sh F r i)).hom.app (op a) ≫
            (localComplex F a.toEmbedded r).d i (i + 1) =
          ((lvlComplex F r).d i (i + 1)).hom.app (op ((ambientToOpens E).obj a)) ≫
            (Eq.unitIso.inv.app (Sh F r (i + 1))).hom.app (op a)
        have hdi : (lvlComplex F r).d i (i + 1) = Eq.functor.map (dSh F r i) :=
          CochainComplex.of_d (fun n ↦ Eq.functor.obj (Sh F r n))
            (fun n ↦ Eq.functor.map (dSh F r n)) i
        rw [hdi]
        have hnat := Eq.unitIso.inv.naturality (dSh F r i)
        exact (congrArg (fun u : Eq.inverse.obj (Eq.functor.obj (Sh F r i)) ⟶ Sh F r (i + 1) ↦
          u.hom.app (op a)) hnat).symm)
  let openEqIso (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :
      ((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj (lvlComplex F r) ≅
        ((sectionsOn H.X c.toAmbientChart.toEmbedded.U.1).mapHomologicalComplex upN).obj
          (lvlComplex F r) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ ((lvlComplex F r).X k).obj.mapIso (eqToIso c.toAmbientChart_U_eq).op)
      (fun i j _ ↦ ((lvlComplex F r).d i j).hom.naturality (eqToHom c.toAmbientChart_U_eq).op)
  let cIso (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :
      ((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj ((diag.obj F).obj (op r)) ≅
        localComplex F c r :=
    (openEqIso F c r).trans ((unitComplexIso F c.toAmbientChart r).trans (embIso F c r))
  refine ⟨{
    diagram := diag
    chartIso := cIso
    laws := {
      restrict_form := fun F a b {r s} h f overY k m z ↦ by
        let a₀ := a.toAmbientChart
        let b₀ := b.toAmbientChart
        let D := diag.obj F
        let x := (cIso F b s).inv.f k (localForm F b s k m z)
        let lhs : (localComplex F a r).X k :=
          (cIso F a r).hom.f k (((D.obj (op r)).X k).obj.map (homOfLE f.openLE).op
            (((D.map (homOfLE h).op).f k).hom.app (op b.U.1) x))
        let rhs : (localComplex F a r).X k :=
          localForm F a r k (((coefficients H).obj F).map f.op m) (f.ring ∘ z)
        have hinj : Function.Injective ((embIso F a r).inv.f k) := by
          intro u₁ u₂ hu
          have h1 := congrArg ((embIso F a r).hom.f k) hu
          have hinv : (embIso F a r).inv.f k ≫ (embIso F a r).hom.f k = 𝟙 _ :=
            congrArg (fun ψ ↦ ψ.f k) (embIso F a r).inv_hom_id
          have hl : (embIso F a r).hom.f k ((embIso F a r).inv.f k u₁) = u₁ :=
            ConcreteCategory.congr_hom hinv u₁
          have hr : (embIso F a r).hom.f k ((embIso F a r).inv.f k u₂) = u₂ :=
            ConcreteCategory.congr_hom hinv u₂
          exact hl.symm.trans (h1.trans hr)
        apply hinj
        let X := a₀.toEmbedded.P.fiber r
        let : Module X.B ((localComplex F a₀.toEmbedded r).X k) :=
          (toLocalForm F a₀.toEmbedded r k).symm.module _
        let Pair := { p : Γ(H.S.scheme, a₀.V.1) × Γ(E.Y, a₀.W.1) //
          H.S.scheme.basicOpen p.1 ≤ b₀.V.1 ∧
            E.Y.basicOpen p.2 ≤ b₀.W.1 ∧
            E.Y.basicOpen p.2 ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen p.1 }
        have hcov : a₀.toEmbedded.U.1 ≤ ⨆ p : Pair, E.j ⁻¹ᵁ E.Y.basicOpen p.1.2 := by
          intro y hy
          have hya : y ∈ a.U.1 := a.toAmbientChart_U_eq ▸ hy
          have hyb : y ∈ b.U.1 := f.openLE hya
          have hyb₀ : y ∈ b₀.toEmbedded.U.1 := b.toAmbientChart_U_eq.symm ▸ hyb
          have hjy_a : E.j y ∈ a₀.W.1 := hy
          have hjy_b : E.j y ∈ b₀.W.1 := hyb₀
          have hfy_a : H.f y ∈ a₀.V.1 := by rw [← E.over]; exact a₀.over hjy_a
          have hfy_b : H.f y ∈ b₀.V.1 := by rw [← E.over]; exact b₀.over hjy_b
          obtain ⟨s₀, hs₀le, hys₀⟩ := (isAff a₀.V).exists_basicOpen_le (V := b₀.V.1) ⟨H.f y, hfy_b⟩ hfy_a
          obtain ⟨g₀, hg₀le, hyjg₀⟩ := (isAff a₀.W).exists_basicOpen_le (V := b₀.W.1) ⟨E.j y, hjy_b⟩ hjy_a
          let g₁ : Γ(E.Y, a₀.W.1) := g₀ * (E.g.appLE a₀.V.1 a₀.W.1 a₀.over).hom s₀
          have hbg : E.Y.basicOpen g₁ =
              E.Y.basicOpen g₀ ⊓ (a₀.W.1 ⊓ E.g ⁻¹ᵁ H.S.scheme.basicOpen s₀) := by
            rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE E.g a₀.W.1 a₀.V.1 a₀.over s₀]
          have hgs : E.Y.basicOpen g₁ ≤ E.g ⁻¹ᵁ H.S.scheme.basicOpen s₀ := by
            rw [hbg]; exact inf_le_right.trans inf_le_right
          have hgb : E.Y.basicOpen g₁ ≤ b₀.W.1 := by
            rw [hbg]; exact inf_le_left.trans hg₀le
          have hyjg₁ : E.j y ∈ E.Y.basicOpen g₁ := by
            rw [hbg]
            refine ⟨hyjg₀, hjy_a, ?_⟩
            show E.g (E.j y) ∈ H.S.scheme.basicOpen s₀
            have : E.g (E.j y) = H.f y := congrArg (fun φ : H.X ⟶ H.S.scheme ↦ φ y) E.over
            rwa [this]
          exact le_iSup (fun p : Pair ↦ E.j ⁻¹ᵁ E.Y.basicOpen p.1.2)
            ⟨(s₀, g₁), hs₀le, hgb, hgs⟩ hyjg₁
        have hspan : Ideal.span (Set.range fun p : Pair ↦ a₀.toEmbedded.P.parameterMap r p.1.2) = ⊤ :=
          span_parameterMap_eq_top a₀ r (fun p : Pair ↦ p.1.2) hcov
        apply sub_eq_zero.mp
        refine eq_zero_of_smul_pow_eq_zero (fun p : Pair ↦ a₀.toEmbedded.P.parameterMap r p.1.2)
          hspan fun p ↦ ?_
        let cp := ambientBasicChart a₀ p.1.1 p.1.2 p.2.2.2
        let pa : cp ⟶ a₀ := ambientBasicHom a₀ p.1.1 p.1.2 p.2.2.2
        let pb : cp ⟶ b₀ := ⟨⟨⟨p.2.1, p.2.2.1⟩⟩⟩
        let : Module (cp.toEmbedded.P.fiber r).B ((localComplex F cp.toEmbedded r).X k) :=
          (toLocalForm F cp.toEmbedded r k).symm.module _
        let : Module X.B ((localComplex F cp.toEmbedded r).X k) :=
          Module.compHom _ (levelRing (ambientLevelArrow pa (le_refl r)))
        have hloc_cp : IsLocalizedModule.Away (a₀.toEmbedded.P.parameterMap r p.1.2)
            (localComplexLinearMap F pa r k (fun _ _ ↦ rfl)) :=
          isLocalizedModule_ambientBasic_localComplex F a₀ p.1.1 p.1.2 p.2.2.2 r k
        have hz : localComplexLinearMap F pa r k (fun _ _ ↦ rfl)
            ((embIso F a r).inv.f k lhs - (embIso F a r).inv.f k rhs) = 0 := by
          show (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
              ((embIso F a r).inv.f k lhs - (embIso F a r).inv.f k rhs) = 0
          rw [map_sub]
          have hlhs_cp : (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
              ((embIso F a r).inv.f k lhs) =
              (globalDeRhamMap F (ambientLevelArrow pb h ≫ fromEmb b s)).f k
                (localForm F b s k m z) := by
            have hinv_a : (embIso F a r).inv.f k ((cIso F a r).hom.f k
                (((D.obj (op r)).X k).obj.map (homOfLE f.openLE).op
                  (((D.map (homOfLE h).op).f k).hom.app (op b.U.1) x))) =
                (unitComplexIso F a₀ r).hom.f k ((openEqIso F a r).hom.f k
                  (((D.obj (op r)).X k).obj.map (homOfLE f.openLE).op
                    (((D.map (homOfLE h).op).f k).hom.app (op b.U.1) x))) := by
              have hcomp : (cIso F a r).hom.f k ≫ (embIso F a r).inv.f k =
                  (openEqIso F a r).hom.f k ≫ (unitComplexIso F a₀ r).hom.f k := by
                show ((openEqIso F a r).hom.f k ≫ (unitComplexIso F a₀ r).hom.f k ≫
                    (embIso F a r).hom.f k) ≫ (embIso F a r).inv.f k = _
                rw [Category.assoc, Category.assoc]
                have hi : (embIso F a r).hom.f k ≫ (embIso F a r).inv.f k = 𝟙 _ :=
                  congrArg (fun ψ ↦ ψ.f k) (embIso F a r).hom_inv_id
                rw [hi, Category.comp_id]
              exact ConcreteCategory.congr_hom hcomp _
            rw [hinv_a]
            have hnat_pa := ((Eq.unitIso.inv.app (Sh F r k)).hom.naturality pa.op)
            have hstep1 : (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
                ((unitComplexIso F a₀ r).hom.f k ((openEqIso F a r).hom.f k
                  (((D.obj (op r)).X k).obj.map (homOfLE f.openLE).op
                    (((D.map (homOfLE h).op).f k).hom.app (op b.U.1) x)))) =
                (Eq.unitIso.inv.app (Sh F r k)).hom.app (op cp)
                  (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pa).op
                    (((lvlComplex F r).X k).obj.map (eqToHom a.toAmbientChart_U_eq).op
                      (((lvlComplex F r).X k).obj.map (homOfLE f.openLE).op
                        (((lvlMap F h).f k).hom.app (op b.U.1) x)))) :=
              (ConcreteCategory.congr_hom hnat_pa _).symm
            rw [hstep1]
            have hopen_cp_b : cp.toEmbedded.U.1 ≤ b.U.1 := by
              rw [← b.toAmbientChart_U_eq]
              exact fun _ hx ↦ pb.down.down.2 hx
            have hmap_fuse : (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pa).op
                (((lvlComplex F r).X k).obj.map (eqToHom a.toAmbientChart_U_eq).op
                  (((lvlComplex F r).X k).obj.map (homOfLE f.openLE).op
                    (((lvlMap F h).f k).hom.app (op b.U.1) x)))) =
                (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pb).op
                  (((lvlMap F h).f k).hom.app (op b₀.toEmbedded.U.1)
                    (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x))) := by
              let x₀ : ((lvlComplex F s).X k).obj.obj (op b.U.1) := x
              let y₀ : ((lvlComplex F r).X k).obj.obj (op b.U.1) :=
                ((lvlMap F h).f k).hom.app (op b.U.1) x₀
              have heq_a : (ambientToOpens E).obj a₀ = a.U.1 := a.toAmbientChart_U_eq
              have heq_b : (ambientToOpens E).obj b₀ = b.U.1 := b.toAmbientChart_U_eq
              have hopen_cp_b' : (ambientToOpens E).obj cp ≤ b.U.1 := hopen_cp_b
              have hnat_lvl1 := ((lvlMap F h).f k).hom.naturality (homOfLE hopen_cp_b').op
              have hnat_lvl3 := ((lvlMap F h).f k).hom.naturality ((ambientToOpens E).map pb).op
              have hopen_ab : a.U.1 ≤ b.U.1 := f.openLE
              have hL_hom : (homOfLE hopen_ab).op ≫ (eqToHom heq_a).op ≫
                  ((ambientToOpens E).map pa).op = (homOfLE hopen_cp_b').op := rfl
              have hR_hom : (eqToHom heq_b).op ≫ ((ambientToOpens E).map pb).op =
                  (homOfLE hopen_cp_b').op := rfl
              have hl : (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pa).op
                  (((lvlComplex F r).X k).obj.map (eqToHom heq_a).op
                    (((lvlComplex F r).X k).obj.map (homOfLE hopen_ab).op y₀))) =
                  (((lvlComplex F r).X k).obj.map (homOfLE hopen_cp_b').op y₀) := by
                have hmc1 := ((lvlComplex F r).X k).obj.map_comp (homOfLE hopen_ab).op
                  ((eqToHom heq_a).op ≫ ((ambientToOpens E).map pa).op)
                have hmc2 := ((lvlComplex F r).X k).obj.map_comp (eqToHom heq_a).op
                  ((ambientToOpens E).map pa).op
                have hmc : ((lvlComplex F r).X k).obj.map (homOfLE hopen_ab).op ≫
                    ((lvlComplex F r).X k).obj.map (eqToHom heq_a).op ≫
                    ((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pa).op =
                    ((lvlComplex F r).X k).obj.map (homOfLE hopen_cp_b').op := by
                  rw [← hmc2, ← hmc1, hL_hom]
                exact ConcreteCategory.congr_hom hmc y₀
              have hr : (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pb).op
                  (((lvlMap F h).f k).hom.app (op ((ambientToOpens E).obj b₀))
                    (((lvlComplex F s).X k).obj.map (eqToHom heq_b).op x₀))) =
                  (((lvlMap F h).f k).hom.app (op ((ambientToOpens E).obj cp))
                    (((lvlComplex F s).X k).obj.map (homOfLE hopen_cp_b').op x₀)) := by
                have h1 := ConcreteCategory.congr_hom hnat_lvl3
                  (((lvlComplex F s).X k).obj.map (eqToHom heq_b).op x₀)
                have hmcR : ((lvlComplex F s).X k).obj.map (eqToHom heq_b).op ≫
                    ((lvlComplex F s).X k).obj.map ((ambientToOpens E).map pb).op =
                    ((lvlComplex F s).X k).obj.map (homOfLE hopen_cp_b').op := by
                  rw [← ((lvlComplex F s).X k).obj.map_comp, hR_hom]
                exact h1.symm.trans (congrArg (((lvlMap F h).f k).hom.app (op ((ambientToOpens E).obj cp)))
                  (ConcreteCategory.congr_hom hmcR x₀))
              have hl2 := ConcreteCategory.congr_hom hnat_lvl1 x₀
              exact hl.trans (hl2.symm.trans hr.symm)
            rw [hmap_fuse]
            have hnat_pb := (Eq.unitIso.inv.app (Sh F r k)).hom.naturality pb.op
            have hnat_step := Eq.unitIso.inv.naturality (stepSh F h k)
            have hstep2 : (Eq.unitIso.inv.app (Sh F r k)).hom.app (op cp)
                (((lvlComplex F r).X k).obj.map ((ambientToOpens E).map pb).op
                  (((lvlMap F h).f k).hom.app (op b₀.toEmbedded.U.1)
                    (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x))) =
                (globalDeRhamMap F (ambientLevelArrow pb (le_refl r))).f k
                  ((globalDeRhamMap F (ambientLevelArrow (𝟙 b₀) h)).f k
                    ((Eq.unitIso.inv.app (Sh F s k)).hom.app (op b₀)
                      (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x))) := by
              have h1 := ConcreteCategory.congr_hom hnat_pb
                (((lvlMap F h).f k).hom.app (op b₀.toEmbedded.U.1)
                  (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x))
              have h2 := ConcreteCategory.congr_hom
                (congrArg (fun u : Eq.inverse.obj (Eq.functor.obj (Sh F s k)) ⟶ Sh F r k ↦
                  u.hom.app (op b₀)) hnat_step)
                (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x)
              exact h1.trans (congrArg ((globalDeRhamMap F (ambientLevelArrow pb (le_refl r))).f k) h2)
            rw [hstep2]
            have hx_eval : (Eq.unitIso.inv.app (Sh F s k)).hom.app (op b₀)
                (((lvlComplex F s).X k).obj.map (eqToHom b.toAmbientChart_U_eq).op x) =
                (embIso F b s).inv.f k (localForm F b s k m z) := by
              have hcancel : (cIso F b s).inv.f k ≫
                  (openEqIso F b s).hom.f k ≫ (unitComplexIso F b₀ s).hom.f k =
                  (embIso F b s).inv.f k := by
                show ((embIso F b s).inv.f k ≫ (unitComplexIso F b₀ s).inv.f k ≫
                    (openEqIso F b s).inv.f k) ≫ (openEqIso F b s).hom.f k ≫
                    (unitComplexIso F b₀ s).hom.f k = _
                rw [Category.assoc, Category.assoc]
                have h1 : (openEqIso F b s).inv.f k ≫ (openEqIso F b s).hom.f k = 𝟙 _ :=
                  congrArg (fun ψ ↦ ψ.f k) (openEqIso F b s).inv_hom_id
                have h2 : (unitComplexIso F b₀ s).inv.f k ≫ (unitComplexIso F b₀ s).hom.f k = 𝟙 _ :=
                  congrArg (fun ψ ↦ ψ.f k) (unitComplexIso F b₀ s).inv_hom_id
                rw [← Category.assoc ((openEqIso F b s).inv.f k), h1, Category.id_comp,
                  h2, Category.comp_id]
              exact ConcreteCategory.congr_hom hcancel (localForm F b s k m z)
            rw [hx_eval]
            have hpb_comp : ambientLevelArrow pb h =
                ambientLevelArrow pb (le_refl r) ≫ ambientLevelArrow (𝟙 b₀) h := by
              have := ambientLevelArrow_comp pb (𝟙 b₀) (le_refl r) h
              rwa [Category.comp_id] at this
            rw [hpb_comp, globalDeRhamMap_comp, globalDeRhamMap_comp]
            simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
            rw [show (embIso F b s).inv = globalDeRhamMap F (fromEmb b s) from rfl]
          have hrhs_cp : (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
              ((embIso F a r).inv.f k rhs) =
              (globalDeRhamMap F (ambientLevelArrow pa (le_refl r) ≫ fromEmb a r ≫ f)).f k
                (localForm F b s k m z) := by
            rw [globalDeRhamMap_comp, globalDeRhamMap_comp]
            show (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
                ((globalDeRhamMap F (fromEmb a r)).f k rhs) =
              (globalDeRhamMap F (ambientLevelArrow pa (le_refl r))).f k
                ((globalDeRhamMap F (fromEmb a r)).f k
                  ((globalDeRhamMap F f).f k (localForm F b s k m z)))
            rw [globalDeRhamMap_localForm]; rfl
          have harr_eq : ambientLevelArrow pb h ≫ fromEmb b s =
              ambientLevelArrow pa (le_refl r) ≫ fromEmb a r ≫ f := by
            have hu := existsUnique_levelRestriction cp.toEmbedded b p.2.1
              (by
                show (isAff cp.W).fromSpec.opensRange ≤ b.ambient.opensRange
                rw [(isAff cp.W).opensRange_fromSpec]
                exact p.2.2.1) r s h
            refine hu.unique ?_ ?_
            · have hc : Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pb h ≫ fromEmb b s))) =
                  Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pb h))) ≫
                    Spec.map (CommRingCat.ofHom (levelRing (fromEmb b s))) := by
                rw [← Spec.map_comp]; rfl
              show Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pb h ≫ fromEmb b s))) ≫
                  b.toAmbient s = cp.toEmbedded.toAmbient r
              rw [hc, Category.assoc, hfromEmb b s, ambientLevelArrow_overY pb h]
            · have hc : Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pa (le_refl r) ≫
                  fromEmb a r ≫ f))) =
                  Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pa (le_refl r)))) ≫
                    Spec.map (CommRingCat.ofHom (levelRing (fromEmb a r))) ≫
                      Spec.map (CommRingCat.ofHom (levelRing f)) := by
                rw [← Spec.map_comp, ← Spec.map_comp]; rfl
              show Spec.map (CommRingCat.ofHom (levelRing (ambientLevelArrow pa (le_refl r) ≫
                  fromEmb a r ≫ f))) ≫ b.toAmbient s = cp.toEmbedded.toAmbient r
              rw [hc, Category.assoc, Category.assoc]
              have hoverY : Spec.map (CommRingCat.ofHom (levelRing f)) ≫ b.toAmbient s =
                  a.toAmbient r := overY
              rw [hoverY, hfromEmb a r, ambientLevelArrow_overY pa (le_refl r)]
          rw [hlhs_cp, hrhs_cp, harr_eq, sub_self]
        obtain ⟨⟨_, n, hn⟩, hr⟩ :=
          (IsLocalizedModule.eq_zero_iff (Submonoid.powers (a₀.toEmbedded.P.parameterMap r p.1.2))
            (localComplexLinearMap F pa r k (fun _ _ ↦ rfl))).mp hz
        dsimp only at hn
        exact ⟨n, by rwa [hn]⟩
      map_form := fun {F G} v c r k m z ↦ by
        let c₀ := c.toAmbientChart
        let x := (cIso F c r).inv.f k (localForm F c r k m z)
        have hnat_open := ((crystalLvlMap v r).f k).hom.naturality (eqToHom c.toAmbientChart_U_eq).op
        have hnat_unit := Eq.unitIso.inv.naturality (crystalSh v r k)
        have hstep1 : (openEqIso G c r).hom.f k (((crystalLvlMap v r).f k).hom.app (op c.U.1) x) =
            ((crystalLvlMap v r).f k).hom.app (op c₀.toEmbedded.U.1) ((openEqIso F c r).hom.f k x) :=
          (ConcreteCategory.congr_hom hnat_open x).symm
        have hstep2 : (unitComplexIso G c₀ r).hom.f k
            (((crystalLvlMap v r).f k).hom.app (op c₀.toEmbedded.U.1)
              ((openEqIso F c r).hom.f k x)) =
            (globalCrystalDeRhamMap v c₀.toEmbedded r).f k
              ((unitComplexIso F c₀ r).hom.f k ((openEqIso F c r).hom.f k x)) :=
          ConcreteCategory.congr_hom
            (congrArg (fun u : Eq.inverse.obj (Eq.functor.obj (Sh F r k)) ⟶ Sh G r k ↦
              u.hom.app (op c₀)) hnat_unit)
            ((openEqIso F c r).hom.f k x)
        have hx_eval : (unitComplexIso F c₀ r).hom.f k ((openEqIso F c r).hom.f k x) =
            (embIso F c r).inv.f k (localForm F c r k m z) := by
          have hcancel : (cIso F c r).inv.f k ≫
              (openEqIso F c r).hom.f k ≫ (unitComplexIso F c₀ r).hom.f k =
              (embIso F c r).inv.f k := by
            show ((embIso F c r).inv.f k ≫ (unitComplexIso F c₀ r).inv.f k ≫
                (openEqIso F c r).inv.f k) ≫ (openEqIso F c r).hom.f k ≫
                (unitComplexIso F c₀ r).hom.f k = _
            rw [Category.assoc, Category.assoc]
            have h1 : (openEqIso F c r).inv.f k ≫ (openEqIso F c r).hom.f k = 𝟙 _ :=
              congrArg (fun ψ ↦ ψ.f k) (openEqIso F c r).inv_hom_id
            have h2 : (unitComplexIso F c₀ r).inv.f k ≫ (unitComplexIso F c₀ r).hom.f k = 𝟙 _ :=
              congrArg (fun ψ ↦ ψ.f k) (unitComplexIso F c₀ r).inv_hom_id
            rw [← Category.assoc ((openEqIso F c r).inv.f k), h1, Category.id_comp,
              h2, Category.comp_id]
          exact ConcreteCategory.congr_hom hcancel (localForm F c r k m z)
        show (embIso G c r).hom.f k ((unitComplexIso G c₀ r).hom.f k ((openEqIso G c r).hom.f k
            (((crystalLvlMap v r).f k).hom.app (op c.U.1) x))) = _
        rw [hstep1, hstep2, hx_eval]
        have hnat_emb := congrArg (fun φ ↦ φ.f k (localForm F c r k m z))
          (globalCrystalDeRhamMap_natural v (fromEmb c r))
        have h1 : (embIso G c r).hom.f k ((globalCrystalDeRhamMap v c₀.toEmbedded r).f k
            ((embIso F c r).inv.f k (localForm F c r k m z))) =
            (embIso G c r).hom.f k ((embIso G c r).inv.f k
              ((globalCrystalDeRhamMap v c r).f k (localForm F c r k m z))) :=
          congrArg ((embIso G c r).hom.f k) hnat_emb
        have h2 : (embIso G c r).hom.f k ((embIso G c r).inv.f k
            ((globalCrystalDeRhamMap v c r).f k (localForm F c r k m z))) =
            (globalCrystalDeRhamMap v c r).f k (localForm F c r k m z) :=
          ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.f k) (embIso G c r).inv_hom_id) _
        exact h1.trans (h2.trans (globalCrystalDeRhamMap_localForm v c r k m z)) } }⟩

/-- Paper: GB (6.2.1), p. 32. The ordinary inverse limit of the finite-level
complexes of abelian sheaves. Limits of complexes are computed degree by degree. -/
@[expose] def completedDeRham {E : Embedding H} (D : TensorTower E) :
    Crystal H ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier) ℕ :=
  D.diagram ⋙ lim

/-- Paper: GB Remark 6.3.6, p. 43. The powers of the base extend on the
smooth ambient scheme by flatness. -/
theorem ambient_extends (E : Embedding H) (V : H.S.scheme.affineOpens) (U : E.Y.affineOpens)
    (h : U.1 ≤ E.g ⁻¹ᵁ V.1) :
    (H.S.dividedPowers.dividedPowers (op V.1)).Extends (E.g.appLE V.1 U.1 h).hom := by
  exact DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
    (H.S.dividedPowers.toDividedPowerRing (op V.1)) (E.g.appLE V.1 U.1 h).hom
    (Or.inr (Or.inr (E.g.smooth_appLE V.2 U.2 h).flat))

/-- Paper: GB Remark 6.3.6, p. 43. The smooth lift as a scheme over the
same PD base, for its ordinary relative de Rham complex. -/
@[expose] def Embedding.ambientSituation (E : Embedding H) : Situation.{u} :=
  ⟨H.S, E.Y, E.g, ambient_extends E⟩

section RegularConnectionHelpers

private theorem etale_derivation_eq_zero {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R)
    (δ : Derivation A R M) (hδ : ∀ i, δ (t i) = 0) :
    ∀ x, δ x = 0 := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  let : Module (MvPolynomial (Fin d) A) M :=
    Module.compHom M (algebraMap (MvPolynomial (Fin d) A) R)
  have : IsScalarTower (MvPolynomial (Fin d) A) R M :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A (MvPolynomial (Fin d) A) M :=
    IsScalarTower.of_algebraMap_smul fun a m ↦ by
      change algebraMap (MvPolynomial (Fin d) A) R (algebraMap A _ a) • m = a • m
      rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have hvan : ∀ p : MvPolynomial (Fin d) A, δ (algebraMap (MvPolynomial (Fin d) A) R p) = 0 := by
    have hcomp : δ.compAlgebraMap (MvPolynomial (Fin d) A) = 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      change δ (MvPolynomial.aeval (R := A) t (MvPolynomial.X i)) = 0
      rw [MvPolynomial.aeval_X]
      exact hδ i
    intro p
    exact DFunLike.congr_fun hcomp p
  let δ' : Derivation (MvPolynomial (Fin d) A) R M :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun p x ↦ by
        show δ (algebraMap (MvPolynomial (Fin d) A) R p * x) =
          algebraMap (MvPolynomial (Fin d) A) R p • δ x
        rw [Derivation.leibniz, hvan p, smul_zero, add_zero]
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  intro x
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (Fin d) A) R) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h0 : KaehlerDifferential.D (MvPolynomial (Fin d) A) R x = 0 := Subsingleton.elim _ _
  have hcomp := Derivation.liftKaehlerDifferential_comp_D δ' x
  rw [h0, map_zero] at hcomp
  exact hcomp.symm

private theorem etaleCoordDeriv_commute {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (i j : Fin d) (x : R) :
    etaleCoordDeriv t ht i (etaleCoordDeriv t ht j x) =
      etaleCoordDeriv t ht j (etaleCoordDeriv t ht i x) := by
  let θi := etaleCoordDeriv t ht i
  let θj := etaleCoordDeriv t ht j
  let δ : Derivation A R R :=
    { toFun := fun r ↦ θi (θj r) - θj (θi r)
      map_add' := fun a b ↦ by
        simp only [map_add]
        abel
      map_smul' := fun a r ↦ by
        simp only [Derivation.map_smul_of_tower, smul_sub, RingHom.id_apply]
      map_one_eq_zero' := by
        show θi (θj 1) - θj (θi 1) = 0
        simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
      leibniz' := fun a b ↦ by
        show θi (θj (a * b)) - θj (θi (a * b)) =
          a • (θi (θj b) - θj (θi b)) + b • (θi (θj a) - θj (θi a))
        simp only [Derivation.leibniz, map_add, smul_eq_mul]
        ring }
  have h0 : δ x = 0 := etale_derivation_eq_zero t ht δ (fun k ↦ by
    show θi (θj (t k)) - θj (θi (t k)) = 0
    rw [etaleCoordDeriv_apply_coord t ht j k, etaleCoordDeriv_apply_coord t ht i k]
    split_ifs <;> simp only [Derivation.map_one_eq_zero, map_zero, sub_self]) x
  exact sub_eq_zero.mp h0

private def RingHomModule {R S : Type*} [CommRing R] [CommRing S] (_ : R →+* S) : Type _ := S

private instance instRingHomModuleAddCommGroup {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    AddCommGroup (RingHomModule f) :=
  inferInstanceAs (AddCommGroup S)

private instance instRingHomModuleModule {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Module R (RingHomModule f) :=
  Module.compHom S f

private instance instRingHomModuleBaseModule {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] (f : R →+* S) : Module A (RingHomModule f) :=
  Module.compHom S (f.comp (algebraMap A R))

private instance instRingHomModuleTower {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] (f : R →+* S) : IsScalarTower A R (RingHomModule f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private theorem etaleCoordDeriv_iterate_dvd {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) (k : ℕ) (x : R) :
    ∃ y : R, ((etaleCoordDeriv t ht j)^[k]) x = k.factorial • y := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  let I : ℕ → Ideal (Polynomial R) := fun r ↦ Ideal.span {Polynomial.X ^ (r + 1)}
  let Q : ℕ → Type _ := fun r ↦ Polynomial R ⧸ I r
  let mk : ∀ r, Polynomial R →+* Q r := fun r ↦ Ideal.Quotient.mk (I r)
  let cR : ∀ r, R →+* Q r := fun r ↦ (mk r).comp Polynomial.C
  let cA : ∀ r, A →+* Q r := fun r ↦ (cR r).comp (algebraMap A R)
  let : Algebra A (Q k) := (cA k).toAlgebra
  let shift : Fin d → Q k := fun i ↦
    mk k (Polynomial.C (t i) + if i = j then Polynomial.X else 0)
  let : Algebra (MvPolynomial (Fin d) A) (Q k) :=
    (MvPolynomial.aeval (R := A) shift).toRingHom.toAlgebra
  let J : Ideal (Q k) := Ideal.span {mk k Polynomial.X}
  have hJ : IsNilpotent J := by
    refine ⟨k + 1, ?_⟩
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, ← map_pow, Ideal.span_singleton_eq_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let g0 : R →+* Q k ⧸ J := (Ideal.Quotient.mk J).comp (cR k)
  have hg0 : ∀ p : MvPolynomial (Fin d) A,
      g0 (algebraMap (MvPolynomial (Fin d) A) R p) = algebraMap (MvPolynomial (Fin d) A) (Q k ⧸ J) p := by
    have heq : g0.comp (MvPolynomial.aeval (R := A) t).toRingHom =
        (Ideal.Quotient.mk J).comp (MvPolynomial.aeval (R := A) shift).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, g0, cR, shift]
        rw [map_add, map_add]
        have hxi : Ideal.Quotient.mk J (mk k (if i = j then Polynomial.X else 0)) = 0 := by
          split_ifs
          · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          · simp only [map_zero]
        rw [hxi, add_zero]
    intro p
    exact DFunLike.congr_fun heq p
  let g : R →ₐ[MvPolynomial (Fin d) A] Q k ⧸ J :=
    { g0 with commutes' := hg0 }
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_lift J hJ g
  let proj : ∀ r, r ≤ k → Q k →+* Q r := fun r hr ↦
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow Polynomial.X (Nat.succ_le_succ hr)))
  let φr : ∀ r, r ≤ k → R →+* Q r := fun r hr ↦ (proj r hr).comp φ.toRingHom
  let step : ∀ r, Q (r + 1) →+* Q r := fun r ↦
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow Polynomial.X (Nat.le_succ (r + 1))))
  have hstep_proj : ∀ r (hr : r + 1 ≤ k) (q : Q k),
      step r (proj (r + 1) hr q) = proj r (Nat.le_of_succ_le hr) q := by
    intro r hr q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  let derivQ : ∀ r, Q (r + 1) →+ Q r := fun r ↦
    QuotientAddGroup.lift (I (r + 1)).toAddSubgroup
      ((mk r).toAddMonoidHom.comp Polynomial.derivative.toAddMonoidHom) (by
        intro p hp
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
        show mk r (Polynomial.derivative p) = 0
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.add_mem _ ?_ ?_)
        · refine Ideal.mem_span_singleton.mpr ⟨Polynomial.C ((r + 1 + 1 : ℕ) : R) * q, ?_⟩
          simp only [Nat.add_sub_cancel]
          ring
        · exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left
            (pow_dvd_pow Polynomial.X (Nat.le_succ (r + 1))) _))
  have hderivQ_mk : ∀ r (p : Polynomial R), derivQ r (mk (r + 1) p) = mk r (Polynomial.derivative p) :=
    fun _ _ ↦ rfl
  have hderivQ_mul : ∀ r (a b : Q (r + 1)),
      derivQ r (a * b) = step r a * derivQ r b + step r b * derivQ r a := by
    intro r a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    show mk r (Polynomial.derivative (p * q)) =
      mk r p * mk r (Polynomial.derivative q) + mk r q * mk r (Polynomial.derivative p)
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
    ring
  have hderiv_comm : ∀ r (hr : r + 1 ≤ k) (y : R),
      derivQ r (φr (r + 1) hr y) = φr r (Nat.le_of_succ_le hr) (etaleCoordDeriv t ht j y) := by
    intro r hr
    let hr' : r ≤ k := Nat.le_of_succ_le hr
    let θj := etaleCoordDeriv t ht j
    have hstep_φ : ∀ y : R, step r (φr (r + 1) hr y) = φr r hr' y :=
      fun y ↦ hstep_proj r hr (φ y)
    have hsmul_φr : ∀ (a : A) (y : R), φr (r + 1) hr (a • y) =
        mk (r + 1) (Polynomial.C (algebraMap A R a)) * φr (r + 1) hr y := by
      intro a y
      rw [Algebra.smul_def, map_mul]
      congr 1
      have ha : algebraMap A R a = algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.C a) :=
        (MvPolynomial.aeval_C t a).symm
      rw [ha]
      change proj (r + 1) hr (φ (algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.C a))) = _
      rw [φ.commutes]
      change proj (r + 1) hr (MvPolynomial.aeval (R := A) shift (MvPolynomial.C a)) = _
      rw [MvPolynomial.aeval_C, ← ha]
      rfl
    let δ : Derivation A R (RingHomModule (φr r hr')) :=
      { toFun := fun y ↦ derivQ r (φr (r + 1) hr y) - φr r hr' (θj y)
        map_add' := fun a b ↦ by
          show (derivQ r (φr (r + 1) hr (a + b)) - φr r hr' (θj (a + b)) : Q r) =
            (derivQ r (φr (r + 1) hr a) - φr r hr' (θj a)) +
              (derivQ r (φr (r + 1) hr b) - φr r hr' (θj b))
          simp only [map_add]
          abel
        map_smul' := fun a y ↦ by
          show (derivQ r (φr (r + 1) hr (a • y)) - φr r hr' (θj (a • y)) : Q r) =
            φr r hr' (algebraMap A R a) * (derivQ r (φr (r + 1) hr y) - φr r hr' (θj y))
          rw [hsmul_φr a y, hderivQ_mul, Derivation.map_smul_of_tower, Algebra.smul_def, map_mul]
          have hc0 : derivQ r (mk (r + 1) (Polynomial.C (algebraMap A R a))) = 0 := by
            rw [hderivQ_mk, Polynomial.derivative_C, map_zero]
          have hstep_c : step r (mk (r + 1) (Polynomial.C (algebraMap A R a))) =
              φr r hr' (algebraMap A R a) := by
            have h1 : φr (r + 1) hr (algebraMap A R a) =
                mk (r + 1) (Polynomial.C (algebraMap A R a)) := by
              simpa only [Algebra.smul_def, mul_one, map_one] using hsmul_φr a 1
            rw [← h1]
            exact hstep_φ (algebraMap A R a)
          rw [hc0, mul_zero, add_zero, hstep_c, mul_sub]
        map_one_eq_zero' := by
          show (derivQ r (φr (r + 1) hr 1) - φr r hr' (θj 1) : Q r) = 0
          rw [map_one, Derivation.map_one_eq_zero, map_zero, sub_zero]
          exact (hderivQ_mk r 1).trans (by rw [Polynomial.derivative_one, map_zero])
        leibniz' := fun a b ↦ by
          show (derivQ r (φr (r + 1) hr (a * b)) - φr r hr' (θj (a * b)) : Q r) =
            φr r hr' a * (derivQ r (φr (r + 1) hr b) - φr r hr' (θj b)) +
            φr r hr' b * (derivQ r (φr (r + 1) hr a) - φr r hr' (θj a))
          rw [map_mul, hderivQ_mul, hstep_φ, hstep_φ, Derivation.leibniz, map_add,
            smul_eq_mul, smul_eq_mul, map_mul, map_mul]
          ring }
    intro y
    have h0 : (δ y : Q r) = 0 := etale_derivation_eq_zero t ht δ (fun i ↦ by
      show (derivQ r (φr (r + 1) hr (t i)) - φr r hr' (θj (t i)) : Q r) = 0
      have hti : φ (t i) = shift i := by
        have h1 : t i = algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.X i) :=
          (MvPolynomial.aeval_X t i).symm
        rw [h1, φ.commutes]
        exact MvPolynomial.aeval_X shift i
      have h1 : φr (r + 1) hr (t i) =
          mk (r + 1) (Polynomial.C (t i) + if i = j then Polynomial.X else 0) := by
        change proj (r + 1) hr (φ (t i)) = _
        rw [hti]
        rfl
      rw [h1, hderivQ_mk, etaleCoordDeriv_apply_coord t ht j i]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte, Polynomial.derivative_add, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_add, map_one, sub_self]
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, add_zero, Polynomial.derivative_C, map_zero, sub_self]) y
    exact sub_eq_zero.mp h0
  have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ k) (hb : b ≤ k) (p : Polynomial R) (y : R),
      mk a p = φr a ha y → mk b p = φr b hb y := by
    rintro a _ rfl _ _ p y h
    exact h
  have hind : ∀ (m r : ℕ) (hmr : m + r ≤ k) (y : R) (p : Polynomial R),
      mk (m + r) p = φr (m + r) hmr y →
      mk r ((Polynomial.derivative^[m]) p) = φr r (Nat.le_trans (Nat.le_add_left r m) hmr)
        (((etaleCoordDeriv t ht j)^[m]) y) := by
    intro m
    induction m with
    | zero =>
      intro r hmr y p hp
      exact hcast (Nat.zero_add r) hmr (Nat.le_trans (Nat.le_add_left r 0) hmr) p y hp
    | succ m ih =>
      intro r hmr y p hp
      have hmr' : (m + r) + 1 ≤ k := by omega
      have hp' : mk ((m + r) + 1) p = φr ((m + r) + 1) hmr' y :=
        hcast (Nat.succ_add m r) hmr hmr' p y hp
      have h1 : mk (m + r) (Polynomial.derivative p) =
          φr (m + r) (Nat.le_of_succ_le hmr') (etaleCoordDeriv t ht j y) := by
        rw [← hderivQ_mk (m + r) p, ← hderiv_comm (m + r) hmr' y]
        exact congrArg (derivQ (m + r)) hp'
      have h2 := ih r (Nat.le_of_succ_le hmr') (etaleCoordDeriv t ht j y) (Polynomial.derivative p) h1
      simpa only [Function.iterate_succ_apply] using h2
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ x)
  have hpk : mk k p = φr k le_rfl x := by
    change mk k p = proj k le_rfl (φ x)
    rw [← hp]
    rfl
  have hfinal := hind k 0 (by omega) x p (hcast (Nat.add_zero k).symm le_rfl (by omega) p x hpk)
  let ev0 : Q 0 →+* R :=
    Ideal.Quotient.lift (I 0) (Polynomial.evalRingHom 0) (by
      intro q hq
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hq
      simp only [hu, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero 0), zero_mul])
  let evk : Q k →+* R := ev0.comp (proj 0 (Nat.zero_le k))
  have hev_φ : ∀ y : R, evk (φ y) = y := by
    let evJ : Q k ⧸ J →+* R :=
      Ideal.Quotient.lift J evk (by
        intro q hq
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hq
        rw [hu, map_mul]
        have hx0 : evk (mk k Polynomial.X) = 0 := by
          show Polynomial.eval 0 Polynomial.X = 0
          exact Polynomial.eval_X
        rw [hx0, zero_mul])
    intro y
    have h1 : evk (φ y) = evJ (Ideal.Quotient.mk J (φ y)) := rfl
    rw [h1]
    have h2 : Ideal.Quotient.mk J (φ y) = g y := DFunLike.congr_fun hφ y
    rw [h2]
    show Polynomial.eval 0 (Polynomial.C y) = y
    exact Polynomial.eval_C
  have hcoeff := congrArg ev0 hfinal
  have hlhs : ev0 (mk 0 ((Polynomial.derivative^[k]) p)) = k.factorial • p.coeff k := by
    show ((Polynomial.derivative^[k]) p).eval 0 = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, Nat.zero_add,
      Nat.descFactorial_self]
  have hrhs : ev0 (φr 0 (Nat.zero_le k) (((etaleCoordDeriv t ht j)^[k]) x)) =
      ((etaleCoordDeriv t ht j)^[k]) x := hev_φ _
  rw [hlhs, hrhs] at hcoeff
  exact ⟨p.coeff k, hcoeff.symm⟩

end RegularConnectionHelpers

/-- Paper: GB Remark 6.1.5, p. 31. On the regular module the canonical
connection takes a scalar to its relative Kähler differential. -/
theorem regularConnection_exists (H : Situation.{u}) [Smooth H.f] :
    let M := SheafOfModules.unit H.X.ringCatSheaf
    ∃ conn : ZariskiConnection M, Integrable conn ∧ QuasiNilpotent M conn ∧
      ∀ (c : Chart H) (t : c.base.R),
        conn.nabla c t = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t := by
  let M : H.X.Modules := SheafOfModules.unit H.X.ringCatSheaf
  let data : ZariskiConnection.Data M :=
    { nabla := fun c ↦ (KaehlerDifferential.D c.A c.base.R).moduleConnection }
  have hlaws : ZariskiConnection.Laws M data :=
    { restrict := fun {a b} h hv ↦ by
        let fS : b.A →+* a.A := (H.S.scheme.presheaf.map (homOfLE hv).op).hom
        let fX : b.base.R →+* a.base.R := (H.X.presheaf.map (homOfLE h).op).hom
        have hcomm : fX.comp (algebraMap b.A b.base.R) = (algebraMap a.A a.base.R).comp fS := by
          ext s
          change H.X.presheaf.map (homOfLE h).op (H.f.appLE b.V.1 b.U.1 b.over s) =
            H.f.appLE a.V.1 a.U.1 a.over (H.S.scheme.presheaf.map (homOfLE hv).op s)
          have h1 := ConcreteCategory.congr_hom
            (H.f.appLE_map b.over (homOfLE h).op) s
          have h2 := ConcreteCategory.congr_hom
            (H.f.map_appLE a.over (homOfLE hv).op) s
          exact h1.trans h2.symm
        let fM : b.sections M →ₛₗ[fX] a.sections M :=
          { toFun := fX
            map_add' := fX.map_add
            map_smul' := fun r m ↦ fX.map_mul r m }
        let fΩ := kaehlerSemilinearMap fS fX hcomm
        refine ⟨tensorSemilinearAddHom fM fΩ, fun m t ↦ ?_, fun m ↦ ?_⟩
        · rw [tensorSemilinearAddHom_tmul, kaehlerSemilinearMap_D]
          rfl
        · let m' : b.base.R := m
          have hb : data.nabla b m =
              (show b.sections M from (1 : b.base.R)) ⊗ₜ[b.base.R]
                KaehlerDifferential.D b.A b.base.R m' :=
            Derivation.moduleConnection_apply _ m'
          have ha : data.nabla a (M.val.map (homOfLE h).op m) =
              (show a.sections M from (1 : a.base.R)) ⊗ₜ[a.base.R]
                KaehlerDifferential.D a.A a.base.R (fX m') :=
            Derivation.moduleConnection_apply _ (fX m')
          rw [hb, ha, tensorSemilinearAddHom_tmul, kaehlerSemilinearMap_D]
          have h1 : fM (show b.sections M from (1 : b.base.R)) = (show a.sections M from (1 : a.base.R)) :=
            map_one fX
          rw [h1] }
  let conn : ZariskiConnection M := ⟨data, hlaws⟩
  refine ⟨conn, ?_, ?_, fun c t ↦ Derivation.moduleConnection_apply _ t⟩
  · intro c d t ht
    refine ⟨fun j ↦ (etaleCoordDeriv t ht j).toAddMonoidHom, fun m ↦ ?_, fun i j m ↦ ?_⟩
    · let m' : c.base.R := m
      have hc : conn.nabla c m =
          (show c.sections M from (1 : c.base.R)) ⊗ₜ[c.base.R]
            KaehlerDifferential.D c.A c.base.R m' :=
        Derivation.moduleConnection_apply _ m'
      rw [hc, etaleKaehler_sum t ht m', TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have h1 : etaleCoordDeriv t ht j m' • (show c.sections M from (1 : c.base.R)) =
          (show c.sections M from etaleCoordDeriv t ht j m') :=
        mul_one (etaleCoordDeriv t ht j m')
      rw [h1]
      rfl
    · exact etaleCoordDeriv_commute t ht i j m
  · intro c d t ht
    refine ⟨fun j ↦ (etaleCoordDeriv t ht j).toAddMonoidHom, fun m ↦ ?_, fun n j m ↦ ?_⟩
    · let m' : c.base.R := m
      have hc : conn.nabla c m =
          (show c.sections M from (1 : c.base.R)) ⊗ₜ[c.base.R]
            KaehlerDifferential.D c.A c.base.R m' :=
        Derivation.moduleConnection_apply _ m'
      rw [hc, etaleKaehler_sum t ht m', TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have h1 : etaleCoordDeriv t ht j m' • (show c.sections M from (1 : c.base.R)) =
          (show c.sections M from etaleCoordDeriv t ht j m') :=
        mul_one (etaleCoordDeriv t ht j m')
      rw [h1]
      rfl
    · refine ⟨(n : ℕ), fun k hk ↦ ?_⟩
      obtain ⟨y, hy⟩ := etaleCoordDeriv_iterate_dvd t ht j k m
      obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
      refine ⟨q • y, ?_⟩
      change ((etaleCoordDeriv t ht j)^[k]) m = (n : ℕ).factorial • (q • y)
      rw [hy, hq, mul_smul]

/-- Paper: GB Remark 6.2.3, p. 32. On a rational base the factorial PD
levels are the ordinary powers, so the bound on affine crystalline
thickenings is ordinary nilpotence of the ideal. -/
theorem rational_factorial_levels {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R}
    (δ : DividedPowers I) (n : ℕ) : (pdSystem δ).level n = I ^ n := by
  have h : (pdSystem δ).level n = (n.factorial : R) • δ.pdFiltration n := rfl
  rw [h, δ.pdFiltration_eq_pow n]
  have hu : IsUnit (n.factorial : R) := by
    have hq : IsUnit ((n.factorial : ℕ) : ℚ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    simpa only [map_natCast] using hq.map (algebraMap ℚ R)
  obtain ⟨u, hu⟩ := hu
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (I ^ n).mul_mem_left _ hy
  · intro x hx
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(u⁻¹ : Rˣ) * x, (I ^ n).mul_mem_left _ hx, ?_⟩
    rw [smul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

section SelfComparison

private def wedgesEquiv {R S V W : Type*} [CommRing R] [CommRing S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    {f : R →+* S} {b : S →+* R} [RingHomInvPair f b] [RingHomInvPair b f]
    (g : V ≃ₛₗ[f] W) (k : ℕ) :
    (⋀[R]^k V) ≃ₛₗ[f] (⋀[S]^k W) := by
  let fwd := exteriorPowerSemilinearMap k g.toLinearMap
  let back := exteriorPowerSemilinearMap k g.symm.toLinearMap
  refine LinearEquiv.ofLinearMap fwd back ?_ ?_
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change fwd (back (exteriorPower.ιMulti S k v)) = exteriorPower.ιMulti S k v
    simp only [fwd, back, exteriorPowerSemilinearMap_ιMulti, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change back (fwd (exteriorPower.ιMulti R k v)) = exteriorPower.ιMulti R k v
    simp only [fwd, back, exteriorPowerSemilinearMap_ιMulti, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]

variable [Smooth H.f] {F : Crystal H} {M : H.X.Modules} {conn : ZariskiConnection M}
  (a : Association F M conn) (c : EmbeddedChart (selfEmbedding H))

private def ordinaryAtZero (a : Association F M conn)
    (c : EmbeddedChart (selfEmbedding H)) (k : ℕ) : (localComplex F c 0).X k ≃+ c.forms M k :=
  let T := c.P.fiber 0
  let m : (fixedCrystal F c.toChart).value T ≃ₛₗ[(selfEmbedding_augRingEquiv c 0).toRingHom]
      c.sections M := { assocValue a c with map_smul' := assocValue_scalar a c }
  let w := (crisFormsEquivExteriorPower T k).trans (wedgesEquiv (selfEmbedding_omegaEquiv c 0) k)
  (toLocalForm F c 0 k).symm.trans (TensorProduct.congr m w).toAddEquiv

private theorem ordinaryAtZero_apply (k : ℕ) (m) (z : Fin k → (c.P.fiber 0).B) :
    ordinaryAtZero a c k (localForm F c 0 k m z) =
      c.monomial M (a.value c m) ((c.P.fiber 0).augmentation ∘ z) := by
  let T := c.P.fiber 0
  change (assocValue a c m) ⊗ₜ[c.base.R] (exteriorPowerSemilinearMap k
    (selfEmbedding_omegaEquiv c 0).toLinearMap (crisFormsEquivExteriorPower T k
      (T.wedge fun i ↦ T.d (z i)))) = _
  rw [crisFormsEquivExteriorPower_wedge, exteriorPowerSemilinearMap_ιMulti]
  exact congrArg (fun v ↦ assocValue a c m ⊗ₜ[c.base.R] exteriorPower.ιMulti c.base.R k v)
    (funext fun i ↦ selfEmbedding_omegaEquiv_d c 0 (z i))

private theorem ordinaryAtZero_d (K : TwistedDeRham conn) (k : ℕ)
    (m) (z : Fin k → (c.P.fiber 0).B) :
    ordinaryAtZero a c (k+1) ((localComplex F c 0).d k (k+1) (localForm F c 0 k m z)) =
      K.sections c.toChart (k+1) ((K.complex.d k (k+1)).hom.app (op c.U.1)
        ((K.sections c.toChart k).symm (ordinaryAtZero a c k (localForm F c 0 k m z)))) := by
  let T := c.P.fiber 0
  let L := fixedCrystal F c.toChart
  let t := T.augmentation ∘ z
  let ω := fun i ↦ T.d (z i)
  let W := (T.exists_wedgeLeft ω).choose
  obtain ⟨u, hu, hc⟩ := a.laws.connection c
  obtain ⟨w, hw, hd⟩ := K.laws.differential c.toChart k t
  rw [ordinaryAtZero_apply]
  refine Eq.trans ?_ (hd (a.value c m)).symm
  have h : ((ordinaryAtZero a c (k+1)).toAddMonoidHom.comp
      ((toLocalForm F c 0 (k+1)).toAddMonoidHom.comp
        (W.lTensor (L.value T)).toAddMonoidHom)) = w.comp u := by
    apply tensor_addHom_ext_of_span T.d (cris_d_span T)
    intro n b
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul,
      AddEquiv.coe_toAddMonoidHom]
    refine Eq.trans ?_ ((congrArg w (hu n b)).trans (hw (a.value c n) (T.augmentation b))).symm
    rw [(T.exists_wedgeLeft ω).choose_spec]
    have eq : Fin.cons (T.d b) ω = (fun i ↦ T.d ((Fin.cons b z : Fin (k+1) → T.B) i)) := by
      funext i
      exact Fin.cases (by simp only [Fin.cons_zero]) (fun j ↦ by simp only [Fin.cons_succ, ω]) i
    have eq' : T.augmentation ∘ (Fin.cons b z : Fin (k+1) → T.B) = Fin.cons (T.augmentation b) t := by
      funext i
      exact Fin.cases (by simp only [Function.comp_apply, Fin.cons_zero])
        (fun j ↦ by simp only [Function.comp_apply, Fin.cons_succ, t]) i
    rw [eq, ← eq']
    exact ordinaryAtZero_apply a c (k+1) n (Fin.cons b z)
  have d : (localComplex F c 0).d k (k+1) =
      (forget₂ (ModuleCat c.A) AddCommGrpCat).map
        (T.covariantDifferential (L.connection T) k) :=
    congrArg (forget₂ (ModuleCat c.A) AddCommGrpCat).map (CochainComplex.of_d _ _ k)
  rw [d]
  refine Eq.trans ?_ (congrArg w (hc m))
  exact (congrArg (ordinaryAtZero a c (k+1))
    ((T.existsUnique_covariantDifferential (L.connection T) k).exists.choose_spec m z)).trans
      (DFunLike.congr_fun h (L.connection T m))

/-- Paper: GB Corollary 6.2.4, p. 32. For the identity embedding the augmentation
at precision one carries the crystalline complex to the given ordinary complex,
sending each exact exterior monomial to the monomial with the same factors. -/
theorem Association.localIso (K : TwistedDeRham conn) :
    ∃ e : localComplex F c 0 ≅ ((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj K.complex,
      ∀ k m z, K.sections c.toChart k (e.hom.f k (localForm F c 0 k m z)) =
        c.monomial M (a.value c m) ((c.P.fiber 0).augmentation ∘ z) := by
  let v (k : ℕ) := (ordinaryAtZero a c k).trans (K.sections c.toChart k).symm
  let Q := ((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj K.complex
  let f (k : ℕ) : (localComplex F c 0).X k ⟶ Q.X k := AddCommGrpCat.ofHom (v k).toAddMonoidHom
  have comm (k : ℕ) : f k ≫ Q.d k (k+1) = (localComplex F c 0).d k (k+1) ≫ f (k+1) := by
    apply AddCommGrpCat.hom_ext
    apply localComplex_addHom_ext
    intro m z
    exact ((K.sections c.toChart (k+1)).toEquiv.eq_symm_apply).mpr
      (ordinaryAtZero_d a c K k m z).symm
  let g := CochainComplex.ofHom f (fun k ↦ (comm k).symm)
  have (k : ℕ) : IsIso (g.f k) := (ConcreteCategory.isIso_iff_bijective _).mpr (v k).bijective
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  exact ⟨asIso g, fun k m z ↦ ((K.sections c.toChart k).apply_symm_apply _).trans
    (ordinaryAtZero_apply a c k m z)⟩

private theorem selfLevelEnd (r : ℕ) (f : c.level r ⟶ c.level r) : f = 𝟙 _ := by
  apply Masullo.GlobalCris.Hom.ext
  ext b
  apply (selfEmbedding_aug_bijective c r).1
  exact (f.aug_comm b).trans (ConcreteCategory.congr_hom (H.X.presheaf.map_id (op c.U.1)) _)

private theorem selfLocalReduction (F : Crystal H) (r : ℕ) (f : c.level 0 ⟶ c.level r) :
    IsIso (globalDeRhamMap F f) := by
  have back (n : ℕ) : Nonempty (c.level n ⟶ c.level 0) := by
    induction n with
    | zero => exact ⟨𝟙 _⟩
    | succ n ih => exact ⟨selfEmbedding_levelStepInv c n ≫ ih.some⟩
  obtain ⟨g⟩ := back r
  exact ⟨⟨globalDeRhamMap F g, by
    rw [← globalDeRhamMap_comp, selfLevelEnd c r (g ≫ f), globalDeRhamMap_id], by
    rw [← globalDeRhamMap_comp, selfLevelEnd c 0 (f ≫ g), globalDeRhamMap_id]⟩⟩

private theorem selfReduction_app (D : TensorTower (selfEmbedding H)) (F : Crystal H) (r k : ℕ) :
    IsIso ((((D.diagram.obj F).map (homOfLE (Nat.zero_le r)).op).f k).hom.app (op c.U.1)) := by
  obtain ⟨f, hf⟩ := (existsUnique_levelRestriction c c le_rfl le_rfl 0 r (Nat.zero_le r)).exists
  let e := HomologicalComplex.Hom.isoApp (D.chartIso F c r) k
  let e₀ := HomologicalComplex.Hom.isoApp (D.chartIso F c 0) k
  let t : (((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj
      ((D.diagram.obj F).obj (op r))).X k ⟶
      (((sectionsOn H.X c.U.1).mapHomologicalComplex upN).obj
        ((D.diagram.obj F).obj (op 0))).X k := (((D.diagram.obj F).map (homOfLE (Nat.zero_le r)).op).f k).hom.app (op c.U.1)
  have ht : e.inv ≫ t ≫ e₀.hom = (globalDeRhamMap F f).f k := by
    apply AddCommGrpCat.hom_ext
    apply localComplex_addHom_ext
    intro m z
    have h := D.laws.restrict_form F c c (Nat.zero_le r) f hf k m z
    let P := ((D.diagram.obj F).obj (op 0)).X k
    have hid := ConcreteCategory.congr_hom (P.obj.map_id (op c.U.1)) (t (e.inv (localForm F c r k m z)))
    exact (congrArg e₀.hom hid.symm).trans (h.trans (globalDeRhamMap_localForm F f k m z).symm)
  have := selfLocalReduction c F r f
  have : IsIso (e.inv ≫ t ≫ e₀.hom) := by rw [ht]; infer_instance
  have : IsIso (t ≫ e₀.hom) := IsIso.of_isIso_comp_left e.inv _
  exact IsIso.of_isIso_comp_right t e₀.hom

/-- Paper: GB Corollary 6.2.4, p. 32. For the identity embedding, reduction
to the first factorial quotient is an isomorphism at every precision. -/
theorem TensorTower.self_reduction (D : TensorTower (selfEmbedding H)) (F : Crystal H) (r : ℕ) :
    IsIso ((D.diagram.obj F).map (homOfLE (Nat.zero_le r)).op) := by
  let t := (D.diagram.obj F).map (homOfLE (Nat.zero_le r)).op
  have (k : ℕ) : IsIso (t.f k) := by
    apply Functor.IsCoverDense.iso_of_restrict_iso (G := ambientToOpens (selfEmbedding H))
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro b
    exact selfReduction_app b.unop.toEmbedded D F r k
  exact HomologicalComplex.Hom.isIso_of_components t

end SelfComparison

section

private theorem precision_pow_zero {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (r p : ℕ) (hp : (p : S.R) = 0) :
    (↑(p ^ (r+1)) : (P.fiber r).B) = 0 := by
  let T := P.fiber r
  have hm : (p : T.B) ∈ T.B.ideal := by
    rw [← T.ker_eq, RingHom.mem_ker, map_natCast]
    exact hp
  have hz : ((r+1).factorial : T.B) • T.B.dividedPowers.pdFiltration (r+1) = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A P.P)
      (RingHom.ker P.π.toRingHom) ⟨(r+1).factorial, Nat.factorial_pos _⟩
      ⟨r+1, Nat.zero_lt_succ _⟩
  rw [Nat.cast_pow, ← T.B.dividedPowers.factorial_mul_dpow_eq_pow hm, ← Ideal.mem_bot, ← hz]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (T.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hm)

private theorem local_pow_zero {E : Embedding H} (D : TensorTower E) (F : Crystal H)
    (c : EmbeddedChart E) (r p k : ℕ) (hp : (p : c.base.R) = 0) :
    (((p ^ (r+1) • 𝟙 ((D.diagram.obj F).obj (op r))).f k).hom.app (op c.U.1)) = 0 := by
  let T := c.P.fiber r
  have hz : (↑(p^(r+1)) : T.B) = 0 := precision_pow_zero c.P r p hp
  let L := (D.diagram.obj F).obj (op r)
  let G := HomologicalComplex.eval _ upN k ⋙ sectionsOn H.X c.U.1
  let e := HomologicalComplex.Hom.isoApp (D.chartIso F c r) k
  change G.map (p^(r+1) • 𝟙 L) = 0
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change p^(r+1) • x = 0
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  rw [map_nsmul, map_zero]
  change p^(r+1) • (show (fixedCrystal F c.toChart).value T ⊗[T.B] T.forms k from e.hom x) = 0
  rw [← Nat.cast_smul_eq_nsmul T.B, hz, zero_smul]

/-- Paper: GB Remark 6.3.6, p. 43. If p vanishes on X, then p to the
power r+1 annihilates the coefficient complex at precision r+1. -/
theorem TensorTower.precision_annihilator {E : Embedding H} (D : TensorTower E)
    (F : Crystal H) (p : ℕ) (hp : ∀ W : E.Y.affineOpens, (p : Γ(H.X, E.j ⁻¹ᵁ W.1)) = 0)
    (r : ℕ) : p ^ (r+1) • 𝟙 ((D.diagram.obj F).obj (op r)) = 0 := by
  apply HomologicalComplex.hom_ext
  intro k
  rw [HomologicalComplex.zero_f]
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := ambientToOpens E)
    (ℱ' := ((D.diagram.obj F).obj (op r)).X k)).symm.injective
  apply NatTrans.ext
  funext c
  exact local_pow_zero D F c.unop.toEmbedded r p k (hp c.unop.W)

end

end Masullo.GlobalCris
