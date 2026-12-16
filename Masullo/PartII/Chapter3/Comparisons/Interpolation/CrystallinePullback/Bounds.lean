module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Adams
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Derived
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentReducedForms
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! The ordinary fibre is bounded at fields by the number of generators
of the original smooth chart. The comparison with forms is made after
Frobenius, then descended using the splitting over fields. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open PrimeComparison.LaurentChart CochainComplex.DerivedExtensionScalars
open CategoryTheory.MonoidalCategory
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

local notation "ι" => ComplexShape.embeddingUpNat
local notation "C(" T "," L ")" => HomologicalComplex.extend (Functor.obj (affineCochains T) L) ι
local notation "bc(" f ")" => CochainComplex.extendScalars f

section Scalar

variable {T U V W : Type u} [CommRing T] [CommRing U] [CommRing V] [CommRing W]

private def tower (f : T →+* U) (g : U →+* V) : bc(RingHom.comp g f) ≅ bc(f) ⋙ bc(g) :=
  (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)).symm

private def square (f : T →+* U) (g : U →+* V) (a : T →+* W) (b : W →+* V)
    (h : b.comp a = g.comp f) : bc(f) ⋙ bc(g) ≅ bc(a) ⋙ bc(b) :=
  (tower f g).symm ≪≫ eqToIso (congrArg (fun t : T →+* V => bc(t)) h.symm) ≪≫ tower a b

private theorem flat_chart (D : CosimplicialObject (CommAlgCat.{u} T))
    (hD : ∀ a, Module.Flat T (D.obj a)) (i : ℤ) : Module.Flat T ((C(T,D)).X i) := by
  let X := (affineCochains T).obj D
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have : Module.Flat T (X.X n) := hD ⦋n⦌
    exact Module.Flat.of_linearEquiv (X.extendXIso ι hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (X.extend ι).X i →ₗ[T] T) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

private theorem lower (f : T →+* U) (K : CochainComplex (ModuleCat.{u} T) ℤ)
    (h : K.IsStrictlyGE 0) : ((bc(f)).obj K).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => (ModuleCat.extendScalars f).map_isZero (K.isZero_of_isStrictlyGE 0 i hi)

private theorem transport [IsNoetherianRing T] (f : T →+* U)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) (hf : ∀ i, Module.Flat T (K.X i))
    {n : ℤ} (hb : PrimeQuotientBound K n) (L : CochainComplex (ModuleCat.{u} U) ℤ)
    (e : (bc(f)).obj K ≅ L) : PrimeQuotientBound L n := by
  intro P
  let M := ModuleCat.of U (U ⧸ P.asIdeal)
  let F := (tensorLeft M).mapHomologicalComplex (.up ℤ)
  have ht := hb.tensor K hf ((ModuleCat.restrictScalars f).obj M)
  rw [CochainComplex.isLE_iff] at ht ⊢
  exact fun i hi => ((tensor_exact_scalar f K M i).mpr (ht i hi)).of_iso (F.mapIso e)

end Scalar

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes} [Fact p.val.Prime]

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "q" => Ideal.Quotient.mk IB
local notation "S" => B ⧸ IB
local notation "k" => S ⧸ pI S
local notation "pc" => completionFunctor (pI S) (Submodule.fg_span_singleton _)
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S))
  (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
local notation "ψ" => Exists.choose (ExistsUnique.exists (dividedPowerResidue_existsUnique p
  (pI S) (crystallineBasePowers p N) (Ideal.mem_span_singleton_self _)))
local notation "r" => Ideal.Quotient.mk (pI S)
local notation "J₀" => IB ⊔ pI B
local notation "π" => Ideal.Quotient.mk (J₀)
local notation "tw" => fibre (RingHom.comp ψ κ) R

variable [IsNoetherianRing (CompletedBase G p)]

private theorem adams_bound (Z : MarkedDiagram N V p) (hZ : Z.IsCechAlexander) :
    PrimeQuotientBound ((bc(r)).obj ((bc(q)).obj (C(B,Z.algebras)))) V.generators.card := by
  obtain ⟨L, f, hf, hL, hu, hl⟩ := cechAlexander_reduced_boundedFlat Z hZ
  obtain ⟨h₀, h⟩ := cechAlexander_reduced_flat Z hZ
  have hb := primeQuotientBound_of_quasiIso (noetherian_purity _) h₀ hL hu h hl f hf
  have hk : (J₀) ≤ RingHom.ker (RingHom.comp r q) := by
    apply sup_le
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let g := Ideal.Quotient.lift (J₀) (RingHom.comp r q) (fun _ hx => hk hx)
  exact transport g _ h hb _ ((square π g q r rfl).app (C(B,Z.algebras)))

variable [δ : DeltaRing p.val (CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I)]
local notation "φ" => DeltaRing.frobenius p.val S

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The ordinary reduction
of the ordinary prismatic chart has no cohomology above the number of
chart generators after tensoring with any field over the residue ring. -/
theorem ordinary_bound (V : Chart G R) (P : Prism p.val S) (hb : P.IsBounded)
    (hP : P.ideal = pI S) (hφ : ∀ b, q (completedFrobenius p N b) = φ (q b))
    (hr : RingHom.comp r φ = RingHom.comp ψ r)
    {U : CommAlgCat.{u} k} {I : Type u} {w : I → U} (L : Family p w)
    (hL : ∀ a, Module.Flat S (L.atDeg a).ring)
    (F : Change p φ U tw) :
    FieldBound ((bc(r)).obj (C(S,L.rings))) V.generators.card := by
  obtain ⟨Z, hZ, g, hg⟩ := adams_reduced V P hb hP hφ L hL F
  let e := (square r ψ φ r hr).app (C(S,L.rings))
  have hq : QuasiIso (e.hom ≫ g) := (quasiIso_iff_comp_left _ _).mpr hg
  have ht (i) : Module.Flat k (((bc(r)).obj (C(S,L.rings))).X i) :=
    scalar_flat r _ (flat_chart L.rings hL i)
  have hp : (p.val : k) = 0 := (map_natCast r p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  apply FieldBound.of_frobenius p.val hp ψ
    (crystallineBase_residue_apply p (crystallineBasePowers p N)) ht
  have hz := cechAlexander_flat_completedBase Z hZ
  apply (primeQuotientBound_iff_of_quasiIso (noetherian_purity _)
    (lower ψ _ (lower r _ inferInstance)) (lower r _ (lower q _ inferInstance))
    (fun i => scalar_flat ψ _ (ht i))
    (fun i => scalar_flat r _ (scalar_flat q _ (flat_chart Z.algebras hz i)))
    _ hq _).mpr
  exact adams_bound Z hZ

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived Frobenius
comparison on ordinary cochains is invertible after p-completion. -/
theorem frobenius_comparison (V : Chart G R) (P : Prism p.val S) (hb : P.IsBounded)
    (hP : P.ideal = pI S) (hφ : ∀ b, q (completedFrobenius p N b) = φ (q b))
    (hr : RingHom.comp r φ = RingHom.comp ψ r)
    {U : CommAlgCat.{u} k} {I : Type u} {w : I → U} (L : Family p w)
    (hL : ∀ a, Module.Flat S (L.atDeg a).ring) (F : Change p φ U tw) :
    IsIso ((pc).map ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app
      (C(S,L.rings)))) :=
  completed_scalar (p.val : S) (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N))
    φ (map_natCast _ _) _ (flat_chart L.rings hL) (ordinary_bound V P hb hP hφ hr L hL F)

end Masullo.ADIV.Interpolation.CrystallinePullback
