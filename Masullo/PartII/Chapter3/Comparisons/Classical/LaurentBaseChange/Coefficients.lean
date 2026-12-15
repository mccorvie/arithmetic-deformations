module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Composition
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import StacksFrontier.RingTheory.RegularLocalRing.GlobalDimension
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Ideal.Maps
import StacksFrontier.Homology.KFlat.Bifunctor

/-!
# Testing a complex of flat modules on the closed fibre

For the cone of a flat resolution, acyclicity with arbitrary coefficients
on the closed fibre suffices. Use the ideal filtration to treat nilpotent
thickenings and apply this twice, to the kernel and cokernel of p on the
Cartier quotient. No exactness of tensoring by the target is required.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u
variable {S : Type u} [CommRing S] (K : CochainComplex (ModuleCat.{u} S) ℤ)

section Coefficients

private def coeff : ModuleCat.{u} S ⥤ CochainComplex (ModuleCat.{u} S) ℤ where
  obj M := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K
  map f := (NatTrans.mapHomologicalComplex ((curriedTensor _).map f) (.up ℤ)).app K
  map_id M := by
    rw [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [Functor.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

private instance coeff_zero : (coeff K).PreservesZeroMorphisms where
  map_zero M N := by
    ext i : 1
    exact (tensorRight (K.X i)).map_zero M N

private theorem coeff_shortExact (hK : ∀ i, Module.Flat S (K.X i))
    {T : ShortComplex (ModuleCat.{u} S)} (ht : T.ShortExact) :
    (T.map (coeff K)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have := hK i
  exact ht.map_of_exact (tensorRight (K.X i))

private theorem coeff_smul {M : ModuleCat.{u} S} (r : S) :
    (coeff K).map (r • 𝟙 M) = r • 𝟙 ((coeff K).obj M) := by
  ext i : 1
  change (tensorRight (K.X i)).map (r • 𝟙 M) = r • 𝟙 _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

private theorem of_power (hK : ∀ i, Module.Flat S (K.X i)) (I : Ideal S)
    (h : ∀ M : ModuleCat.{u} S, I ≤ Module.annihilator S M → ((coeff K).obj M).Acyclic)
    (n : ℕ) (M : ModuleCat.{u} S) (hm : I ^ n ≤ Module.annihilator S M) :
    ((coeff K).obj M).Acyclic := by
  induction n generalizing M with
  | zero => exact h M ((by simp : I ≤ I ^ 0).trans hm)
  | succ n ih =>
    let P := I • (⊤ : Submodule S M)
    have hP : I ^ n ≤ Module.annihilator S P := by
      change I ^ n ≤ P.annihilator
      rw [Submodule.le_annihilator_iff]
      rwa [← Submodule.annihilator_top, Submodule.le_annihilator_iff, pow_succ, mul_smul] at hm
    have hQ : I ≤ Module.annihilator S (M ⧸ P) := by
      intro r hr
      apply Module.mem_annihilator.mpr
      intro y
      obtain ⟨x, rfl⟩ := P.mkQ_surjective y
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    let T := ShortComplex.mk (ModuleCat.ofHom P.subtype) (ModuleCat.ofHom P.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero P).mpr x.property))
    have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _
      (LinearMap.exact_subtype_mkQ P) P.subtype_injective P.mkQ_surjective
    exact (coeff_shortExact K hK ht).acyclic_X₂ (ih _ hP) (h _ hQ)

private theorem acyclic_zero {X : CochainComplex (ModuleCat.{u} S) ℤ} (h : X.Acyclic) :
    IsZero (Q.obj X) := by
  have hz : QuasiIso (0 : X ⟶ X) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (h i).isZero_homology.isIso (h i).isZero_homology _
  have : IsIso (Q.map (0 : X ⟶ X)) := (isIso_Q_map_iff_quasiIso _ _).mpr hz
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (Q.map (0 : X ⟶ X)), Category.comp_id,
    comp_zero, Q.map_zero]

private theorem coeff_iso (hK : ∀ i, Module.Flat S (K.X i))
    (M : ModuleCat.{u} S) (r : S)
    (hk : ((coeff K).obj (ModuleCat.of S (LinearMap.ker (r • LinearMap.id : M →ₗ[S] M)))).Acyclic)
    (hc : ((coeff K).obj (ModuleCat.of S (M ⧸ LinearMap.range (r • LinearMap.id : M →ₗ[S] M)))).Acyclic) :
    QuasiIso (r • 𝟙 ((coeff K).obj M)) := by
  let f : M →ₗ[S] M := r • LinearMap.id
  let T := ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype)
    (ModuleCat.ofHom f.rangeRestrict) (ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext x.property))
  have ht : T.ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ (fun x => ?_)
      (LinearMap.ker f).subtype_injective ?_
    change f.rangeRestrict x = 0 ↔ x ∈ Set.range (LinearMap.ker f).subtype
    · constructor
      · exact fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext y.property
    · rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩
  let P := LinearMap.range f
  let U := ShortComplex.mk (ModuleCat.ofHom P.subtype) (ModuleCat.ofHom P.mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero P).mpr x.property))
  have hu : U.ShortExact := ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ P) P.subtype_injective P.mkQ_surjective
  have h₁ : IsIso (Q.map ((coeff K).map T.g)) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
      (triangleOfSES_distinguished (coeff_shortExact K hK ht))).mp (acyclic_zero hk)
  have h₂ : IsIso (Q.map ((coeff K).map U.f)) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      (triangleOfSES_distinguished (coeff_shortExact K hK hu))).mp (acyclic_zero hc)
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  have he : r • 𝟙 M = T.g ≫ U.f := rfl
  rw [← coeff_smul, he, Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem coeff_quot_step (hK : ∀ i, Module.Flat S (K.X i)) (D : Ideal S) (r : S)
    (hr : IsSMulRegular (S ⧸ D) r)
    (h : ((coeff K).obj (ModuleCat.of S (S ⧸ D))).Acyclic) :
    ((coeff K).obj (ModuleCat.of S (S ⧸ (D ⊔ Ideal.span {r})))).Acyclic := by
  let I := D ⊔ Ideal.span {r}
  let π := (Ideal.Quotient.factorₐ S (show D ≤ I from le_sup_left)).toLinearMap
  have hz (x : S ⧸ D) : π (r • x) = 0 := by
    rw [map_smul, Algebra.smul_def]
    have he : algebraMap S (S ⧸ I) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((show Ideal.span {r} ≤ I from le_sup_right)
        (Ideal.mem_span_singleton_self r))
    rw [he, zero_mul]
  have hx : Function.Exact (fun x : S ⧸ D => r • x) π := by
    intro x
    constructor
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      intro ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp
        (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := a) |>.mp ha)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hc
      refine ⟨Ideal.Quotient.mk D c, ?_⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, map_mul]
      rfl
    · rintro ⟨y, rfl⟩
      exact hz y
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk D a, rfl⟩
  let T := ShortComplex.mk (r • 𝟙 (ModuleCat.of S (S ⧸ D))) (ModuleCat.ofHom π)
    (ModuleCat.hom_ext (LinearMap.ext hz))
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hx hr hs
  apply (coeff_shortExact K hK ht).acyclic_X₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (h i).isZero_homology.isIso (h i).isZero_homology _

/-- Reducing a termwise flat acyclic complex by a regular element followed
by a second regular element preserves acyclicity. The first ideal may vanish. -/
theorem acyclic_tensor_quotient (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic)
    (D : Ideal S) (hd : D = ⊥ ∨ ∃ d, IsLeftRegular d ∧ D = Ideal.span {d})
    (r : S) (hr : IsSMulRegular (S ⧸ D) r) :
    ((tensorLeft (ModuleCat.of S (S ⧸ (D ⊔ Ideal.span {r})))).mapHomologicalComplex
      (.up ℤ) |>.obj K).Acyclic := by
  have hb : ((coeff K).obj (ModuleCat.of S (S ⧸ (⊥ : Ideal S)))).Acyclic := by
    have : Module.Flat S (S ⧸ (⊥ : Ideal S)) :=
      Module.Flat.of_linearEquiv (AlgEquiv.quotientBot S S).toLinearEquiv
    exact fun i => (ha i).map (tensorLeft (ModuleCat.of S (S ⧸ (⊥ : Ideal S))))
  apply coeff_quot_step K hK D r hr
  rcases hd with rfl | ⟨d, h, rfl⟩
  · exact hb
  · have hd' := ((AlgEquiv.quotientBot S S).toLinearEquiv.isSMulRegular_congr d).mpr
      h.isSMulRegular
    have hx := coeff_quot_step K hK ⊥ d hd' hb
    rw [show (⊥ : Ideal S) ⊔ Ideal.span {d} = Ideal.span {d} from bot_sup_eq _] at hx
    exact hx

section Regular

private theorem coeff_projectiveDimension (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic)
    {A : Type u} [CommRing A] [Algebra S A] [Module.Flat S A]
    (M : ModuleCat.{u} A) (n : ℕ) (hm : HasProjectiveDimensionLE M n) :
    ((coeff K).obj ((ModuleCat.restrictScalars (algebraMap S A)).obj M)).Acyclic := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hm
    have : Module.Flat A M := by infer_instance
    let U := ModuleCat.restrictScalars (algebraMap S A)
    let : Module S M := Module.compHom M (algebraMap S A)
    let : IsScalarTower S A M := IsScalarTower.of_compHom S A M
    have : Module.Flat S (U.obj M) := Module.Flat.trans S A M
    exact fun i => (ha i).map (tensorLeft (U.obj M))
  | succ n ih =>
    let f := Projective.π M
    let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have ht : T.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel f)
    let U := ModuleCat.restrictScalars (algebraMap S A)
    have h₁ := ih T.X₁ ((ht.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hm)
    have h₂ := ih T.X₂ (by change HasProjectiveDimensionLE (Projective.over M) n; infer_instance)
    apply (coeff_shortExact K hK (ht.map_of_exact U)).acyclic_X₃
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (h₁ i).isZero_homology.isIso (h₂ i).isZero_homology _

open LocalizedModule TensorProduct

private theorem tensor_exact_local {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module S X] [Module S Y] [Module S Z]
    (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z) (M : Type u) [AddCommGroup M] [Module S M]
    (h : ∀ P : Ideal S, ∀ _ : P.IsMaximal,
      Function.Exact (f.lTensor (LocalizedModule P.primeCompl M))
        (g.lTensor (LocalizedModule P.primeCompl M))) :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  let t (P : Ideal S) [P.IsMaximal] := mkLinearMap P.primeCompl M
  simp_rw [← AlgebraTensorModule.coe_lTensor (A := S)]
  refine exact_of_isLocalized_maximal _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _
    (fun P => AlgebraTensorModule.rTensor S _ (t P)) _ _ fun P hP => ?_
  simpa only [IsLocalizedModule.map_lTensor, AlgebraTensorModule.coe_lTensor] using h P hP

private theorem tensor_exactAt_iff (M : ModuleCat.{u} S) (i : ℤ) :
    ((coeff K).obj M).ExactAt i ↔
    Function.Exact ((K.sc i).f.hom.lTensor M) ((K.sc i).g.hom.lTensor M) := by
  rw [exactAt_iff, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

/-- Over a regular ring an acyclic complex of flat modules remains
acyclic after tensoring with any module. Localizing avoids imposing
a global finite bound on the Krull dimension. -/
theorem acyclic_tensor_of_regular [IsRegularRing S]
    (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic) (M : ModuleCat.{u} S) :
    ((tensorLeft M).mapHomologicalComplex (.up ℤ) |>.obj K).Acyclic := by
  intro i
  apply (tensor_exactAt_iff K M i).mpr
  apply tensor_exact_local
  intro P hP
  let A := Localization.AtPrime P
  let V := ModuleCat.of A (LocalizedModule P.primeCompl M)
  have : Module.Flat S A := IsLocalization.flat A P.primeCompl
  have h := ((Stacks.RegularLocalRing.GlobalDimension.solution (R := A)).out 3 2).mp
    (inferInstance : IsRegularLocalRing A)
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff V).mp
    (ne_top_of_le_ne_top h (le_iSup (fun X : ModuleCat.{u} A => projectiveDimension X) V))
  let W := ModuleCat.of S (LocalizedModule P.primeCompl M)
  let U := ModuleCat.restrictScalars (algebraMap S A)
  let a : (U.obj V) ≃ₗ[S] W :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => algebraMap_smul A r (show LocalizedModule P.primeCompl M from x) }
  apply (tensor_exactAt_iff K W i).mp
  exact (coeff_projectiveDimension K hK ha V n hn i).of_iso ((coeff K).mapIso a.toModuleIso)

end Regular

section Bounds

/-- A common upper bound for ordinary cohomology with cyclic
coefficients given by the prime quotients of the ring. -/
@[expose] def PrimeQuotientBound (n : ℤ) : Prop :=
  ∀ P : PrimeSpectrum S, CochainComplex.IsLE (((tensorLeft (ModuleCat.of S (S ⧸ P.asIdeal))).mapHomologicalComplex
    (.up ℤ)).obj K) n

private theorem finite_bound [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    {n : ℤ} (h : PrimeQuotientBound K n) (i : ℤ) (hi : n < i)
    (N : Type u) [AddCommGroup N] [Module S N] [hf : Module.Finite S N] :
    ((coeff K).obj (ModuleCat.of S N)).ExactAt i := by
  induction hf using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S with
  | subsingleton N =>
    have : Subsingleton (((coeff K).obj (ModuleCat.of S N)).sc i).X₂ :=
      ModuleCat.isZero_iff_subsingleton.mp ((tensorRight (K.X i)).map_isZero
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of S N)))
    rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
    exact fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  | quotient N p f =>
    exact (((CochainComplex.isLE_iff _ n).mp (h p)) i hi).of_iso
      ((coeff K).mapIso f.symm.toModuleIso)
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    let T := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun x => hfg.apply_apply_eq_zero x))
    have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hfg hf hg
    exact (coeff_shortExact K hK ht).exactAt_X₂ i h₁ h₃

private theorem tensor_from_finite {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module S X] [Module S Y] [Module S Z]
    [Module.Flat S Z] (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z) (M : ModuleCat.{u} S)
    (h : ∀ N : Submodule S M, Module.Finite S N → Function.Exact (f.lTensor N) (g.lTensor N)) :
    ∀ y, g.lTensor M y = 0 → ∃ x, f.lTensor M x = y := by
  intro y hy
  obtain ⟨N, hn, hN⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {y} (Set.finite_singleton _)
  obtain ⟨z, rfl⟩ := hN (Set.mem_singleton y)
  have comm {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module S A] [Module S B]
      (u : A →ₗ[S] B) (a : TensorProduct S N A) :
      N.subtype.rTensor B (u.lTensor N a) = u.lTensor M (N.subtype.rTensor A a) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have hz : g.lTensor N z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.subtype_injective
    rw [comm, hy, map_zero]
  obtain ⟨x, rfl⟩ := (h N hn z).mp hz
  exact ⟨N.subtype.rTensor X x, (comm f x).symm⟩

/-- A uniform upper bound for the prime quotients suffices for arbitrary
module coefficients. Each cocycle is defined over a finite submodule. -/
theorem PrimeQuotientBound.tensor [IsNoetherianRing S] {n : ℤ} (h : PrimeQuotientBound K n)
    (hK : ∀ i, Module.Flat S (K.X i)) (M : ModuleCat.{u} S) :
    CochainComplex.IsLE (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K) n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  have : Module.Flat S (K.sc i).X₃ := hK _
  rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
  exact tensor_from_finite (K.sc i).f.hom (K.sc i).g.hom M fun N hn =>
    (tensor_exactAt_iff K (ModuleCat.of S N) i).mp (finite_bound K hK h i hi N)

/-- A termwise flat acyclic complex with a uniform upper bound after
tensoring remains acyclic after tensoring. Dimension shift against a
free presentation moves every fixed degree into the vanishing range. -/
theorem acyclic_tensor_of_bound (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic)
    (n : ℤ) (h : ∀ M : ModuleCat.{u} S,
      CochainComplex.IsLE (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K) n) (M : ModuleCat.{u} S) :
    (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  suffices H : ∀ (a : ℕ) (V : ModuleCat.{u} S) (i : ℤ), n < i + a →
      ((coeff K).obj V).ExactAt i by
    intro i
    exact H (n + 1 - i).toNat M i (by omega)
  intro a
  induction a with
  | zero =>
    intro V i hi
    exact (CochainComplex.isLE_iff _ n).mp (h V) i (by omega)
  | succ a ih =>
    intro V i hi
    let f := Projective.π V
    let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have ht : T.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel f)
    have h₂ : ((coeff K).obj T.X₂).ExactAt i := (ha i).map (tensorLeft (Projective.over V))
    refine (coeff_shortExact K hK ht).exactAt_X₃ i (h₂.isZero_homology.epi _) ?_
    intro j hj
    change i + 1 = j at hj
    exact (ih T.X₁ j (by omega)).isZero_homology.mono _

end Bounds

end Coefficients

section Cartier

variable {Z : Type u} [CommRing Z] (q : S →+* Z) (e : Z) (r : S)

local notation "U" => ModuleCat.restrictScalars q
local notation "V" => (Functor.obj U (ModuleCat.of Z Z) : ModuleCat S)
local notation "J" => Ideal.span {(e : Z)}
local notation "W" => (Functor.obj U (ModuleCat.of Z (Z ⧸ J)) : ModuleCat S)
local notation "μ" => CategoryTheory.Functor.map U (e • 𝟙 (ModuleCat.of Z Z))
local notation "π" => CategoryTheory.Functor.map U (ModuleCat.ofHom (Submodule.mkQ J))
local notation "F" => LinearMap.range (r • LinearMap.id : W →ₗ[S] W)
local notation "P" => LinearMap.ker (r • LinearMap.id : W →ₗ[S] W)

private theorem cartier_shortExact (he : IsRegular e) :
    ∃ w : μ ≫ π = 0, (ShortComplex.mk μ π w).ShortExact := by
  have h (x : Z) : Ideal.Quotient.mk (J) (e * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
  let T := ShortComplex.mk (e • 𝟙 (ModuleCat.of Z Z)) (ModuleCat.ofHom (J).mkQ)
    (ModuleCat.hom_ext (LinearMap.ext h))
  have hx : Function.Exact (fun x : Z => e * x) (Ideal.Quotient.mk (J)) := by
    intro x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_def, Set.mem_range]
    exact exists_congr fun _ => eq_comm
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hx he.left
    (Ideal.Quotient.mk_surjective (I := J))
  exact ⟨(T.map (U)).zero, ht.map_of_exact (U)⟩

private theorem cartier_annihilator {I : Ideal S} (n : ℕ)
    (hi : I ^ n ≤ (Ideal.span {q r, e}).comap q) :
    I ^ n ≤ Module.annihilator S (P) ∧ I ^ n ≤ Module.annihilator S (W ⧸ F) := by
  have mul (x : S) (hx : x ∈ I ^ n) :
      ∃ a : Z ⧸ J, ∀ y : W, (x • y : W) = a * (show Z ⧸ J from (r • y : W)) := by
    have hy : q x ∈ Ideal.span {q r, e} := hi hx
    rw [Ideal.span_insert] at hy
    obtain ⟨_, hu, _, hv, h⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨Ideal.Quotient.mk _ a, fun y => ?_⟩
    change Ideal.Quotient.mk (J) (q x) * (show Z ⧸ J from y) =
      _ * (Ideal.Quotient.mk (J) (q r) * (show Z ⧸ J from y))
    rw [← h, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero,
      mul_comm _ (Ideal.Quotient.mk _ a), mul_assoc]
  constructor
  · intro x hx
    obtain ⟨a, ha⟩ := mul x hx
    refine Module.mem_annihilator.mpr fun y => Subtype.ext ?_
    change x • (y.val : W) = 0
    have hy : r • (y.val : W) = 0 := y.property
    rw [ha, hy]
    exact mul_zero a
  · intro x hx
    obtain ⟨a, ha⟩ := mul x hx
    apply Module.mem_annihilator.mpr
    intro y
    obtain ⟨y, rfl⟩ := (F).mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨a * (show Z ⧸ J from y), ?_⟩
    rw [ha]
    exact mul_left_comm (Ideal.Quotient.mk (J) (q r)) a (show Z ⧸ J from y)

private theorem cartier_iso (hK : ∀ i, Module.Flat S (K.X i)) (I : Ideal S)
    (h : ∀ M : ModuleCat.{u} S, I ≤ Module.annihilator S M → ((coeff K).obj M).Acyclic)
    (n : ℕ) (hi : I ^ n ≤ (Ideal.span {q r, e}).comap q) (he : IsRegular e) :
    QuasiIso (r • 𝟙 (mappingCone ((coeff K).map μ))) := by
  obtain ⟨hk, hc⟩ := cartier_annihilator q e r n hi
  have hp := coeff_iso K hK W r (of_power K hK I h n _ hk) (of_power K hK I h n _ hc)
  obtain ⟨w, hw⟩ := cartier_shortExact q e he
  let T := (ShortComplex.mk _ _ w).map (coeff K)
  let a := mappingCone.descShortComplex T
  have ha : QuasiIso a := mappingCone.quasiIso_descShortComplex (coeff_shortExact K hK hw)
  apply (quasiIso_iff_comp_right _ a).mp
  have eq : (r • 𝟙 _) ≫ a = a ≫ (r • 𝟙 _) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  erw [eq]
  exact (quasiIso_iff_comp_left a _).mpr hp

end Cartier

section Change

open Pretriangulated CochainComplex.DerivedExtensionScalars

variable {Z : Type u} [CommRing Z] (q : S →+* Z) (e : Z) (r : S)

local notation "U" => ModuleCat.restrictScalars q
local notation "E" => ModuleCat.extendScalars q
local notation "Us" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "Es" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "μ" => CategoryTheory.Functor.map U (e • 𝟙 (ModuleCat.of Z Z))

private theorem coeff_mul [(ModuleCat.extendScalars.{u,u,u} q).Additive] :
    (coeff K).map μ = (Us).map (e • 𝟙 ((Es).obj K)) := by
  rfl

private theorem restrict_scalar (X : CochainComplex (ModuleCat.{u} Z) ℤ) :
    (Us).map (q r • 𝟙 X) = r • 𝟙 ((Us).obj X) := by
  ext i : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem cone_scalar [(ModuleCat.extendScalars.{u,u,u} q).Additive]
    (hK : ∀ i, Module.Flat S (K.X i)) (I : Ideal S)
    (h : ∀ M : ModuleCat.{u} S, I ≤ Module.annihilator S M → ((coeff K).obj M).Acyclic)
    (n : ℕ) (hi : I ^ n ≤ (Ideal.span {q r, e}).comap q) (he : IsRegular e) :
    QuasiIso (q r • 𝟙 (mappingCone (e • 𝟙 ((Es).obj K)))) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  rw [restrict_scalar]
  have hq := cartier_iso K q e r hK I h n hi he
  rw [coeff_mul] at hq
  let a := mappingCone.mapHomologicalComplexIso (e • 𝟙 ((Es).obj K)) (U)
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk a a ?_)).mpr hq
  change a.hom ≫ (r • 𝟙 _) = (r • 𝟙 _) ≫ a.hom
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem koszul_of_cone_iso {X Y C : CochainComplex (ModuleCat.{u} Z) ℤ}
    (f : X ⟶ Y) (a : C ≅ mappingCone f) (t : Z)
    (ht : QuasiIso (t • 𝟙 (mappingCone (e • 𝟙 C)))) :
    KoszulAcyclic e t (Q.map f) := by
  let b := Q.mapIso a
  let T := Q.mapTriangle.obj (mappingCone.triangle f)
  let G := Q.mapTriangle.obj (mappingCone.triangle (e • 𝟙 C))
  refine ⟨Q.obj C, T.mor₂ ≫ b.inv, b.hom ≫ T.mor₃, ?_,
    Q.obj (mappingCone (e • 𝟙 C)), G.mor₂, G.mor₃, ?_, ?_⟩
  · refine isomorphic_distinguished _ (mappingCone_triangle_distinguished f) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) b ?_ ?_ ?_)
    · simp
    · change (T.mor₂ ≫ b.inv) ≫ b.hom = 𝟙 _ ≫ T.mor₂
      erw [Category.assoc, b.inv_hom_id, Category.comp_id, Category.id_comp]
    · change (b.hom ≫ T.mor₃) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = b.hom ≫ T.mor₃
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [← Q.map_id C, ← Functor.map_smul]
    exact mappingCone_triangle_distinguished _
  · rw [← Q.map_id, ← Functor.map_smul]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr ht

/-- A sufficient closed-fibre test for a map between complexes of flat
modules. The ideal on the source can be any ideal a power of which maps
into the two-generator ideal on the target. The map of rings may have
infinite Tor dimension. -/
theorem koszul_extendScalars_of_closed {X Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (f : X ⟶ Y) (hK : ∀ i, Module.Flat S ((mappingCone f).X i))
    (I : Ideal S)
    (h : ∀ M : ModuleCat.{u} S, I ≤ Module.annihilator S M →
      ((tensorLeft M).mapHomologicalComplex (.up ℤ) |>.obj (mappingCone f)).Acyclic)
    (n : ℕ) (hi : I ^ n ≤ (Ideal.span {q r, e}).comap q) (he : IsRegular e) :
    KoszulAcyclic e (q r) ((extensionOfScalarsComplexGeneral.{u,0,u} q).map f) := by
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  exact koszul_of_cone_iso e ((Es).map f) (mappingCone.mapHomologicalComplexIso f (E)) _
    (cone_scalar (mappingCone f) q e r hK I h n hi he)

end Change

end Masullo.ADIV.PrimeComparison.LaurentChart
