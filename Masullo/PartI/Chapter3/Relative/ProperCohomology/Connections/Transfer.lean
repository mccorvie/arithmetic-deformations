module

public import Masullo.PartI.Chapter3.CompletedCrystals.QConnections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-! Complete, Part I, Chapter 3.

ADII v1, Corollary 9.3.2, pp. 27–28 (TeX 1888–1924).
Pass commuting base operators to cohomology. They are additive and obey the twisted
Leibniz rule, so in general they are not endomorphisms in the category of modules
over the completed base. We restrict them to cycles and descend along the quotient
by boundaries. The formulas on representatives also give naturality. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory HomologicalComplex
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}

namespace QConnection

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module Ah(R) M] [Module Ah(R) N]

section Scalars

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S

private theorem continuous_scalar_unique (f g : Sh →ₐ[S] Ah(R)) : f = g := by
  have hI : (Ih).map (algebraMap S (S ⊗[ℤ] R)) =
      Ideal.span {algebraMap S (S ⊗[ℤ] R) h} :=
    (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  have : IsAdicComplete ((Ih).map (algebraMap S Ah(R))) Ah(R) := by
    rw [IsScalarTower.algebraMap_eq S (S ⊗[ℤ] R) Ah(R), ← Ideal.map_map, hI]
    rw [IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  apply AdicCompletion.algHom_ext_of_isHausdorff Ih (Submodule.fg_span_singleton _)
    ((Ih).map (algebraMap S Ah(R))) f g
  · exact fun x => (f.commutes x).trans (g.commutes x).symm
  · intro x hx
    change f (algebraMap S Sh x) ∈ _
    rw [AlgHom.commutes]
    exact Ideal.mem_map_of_mem _ hx

/-- Paper: ADII §9.4, p. 28. The operators of any connection are linear over the
completed scalars. The scalar map can be any extension of the polynomial action. -/
theorem D_smul_completed (C : QConnection F M) (i : Fin d)
    (ι : Sh →ₐ[S] Ah(R)) (s : Sh) (v : M) :
    C.D i (ι s • v) = ι s • C.D i v := by
  have hγ : F.lift.shift i (ι s) = ι s :=
    AlgHom.congr_fun (continuous_scalar_unique ((F.lift.shift i).comp ι) ι) s
  have hD : F.lift.partialOp i (ι s) = 0 := by
    apply F.lift.ht_regular i
    beta_reduce
    rw [F.lift.partial_difference, hγ, sub_self, mul_zero]
  rw [C.leibniz, hD, hγ, zero_smul, zero_add]

end Scalars

/-- Paper: ADII §9.4, p. 28. Evaluation of the dilation attached to a base operator. -/
theorem dilation_apply (C : QConnection F M) (i : Fin d) (v : M) :
    C.dilation i v = v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v := rfl

/-- Restrict a connection along an injection whose image is stable in every direction. -/
def ofInjective (C : QConnection F M) (f : N →ₗ[Ah(R)] M) (hf : Function.Injective f)
    (stable : ∀ i x, ∃ y, f y = C.D i (f x)) : QConnection F N := by
  let D : Fin d → N →+ N := fun i =>
    { toFun := fun x => (stable i x).choose
      map_zero' := hf (by rw [(stable i 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y => hf (by
        rw [(stable i (x + y)).choose_spec, map_add, map_add, map_add,
          (stable i x).choose_spec, (stable i y).choose_spec]) }
  have hD (i : Fin d) (x : N) : f (D i x) = C.D i (f x) := (stable i x).choose_spec
  exact
    { D := D
      comm := fun i j x => hf (by rw [hD, hD, hD, hD, C.comm])
      leibniz := fun i r x => hf (by
        rw [hD, map_smul, C.leibniz, map_add, map_smul, map_smul, hD]) }

/-- The inclusion intertwines the restricted and original operators. -/
theorem ofInjective_D (C : QConnection F M) (f : N →ₗ[Ah(R)] M) (hf : Function.Injective f)
    (stable : ∀ i x, ∃ y, f y = C.D i (f x)) (i : Fin d) (x : N) :
    f ((C.ofInjective f hf stable).D i x) = C.D i (f x) :=
  (stable i x).choose_spec

/-- Descend a connection along a surjection whose kernel is stable in every direction. -/
def ofSurjective (C : QConnection F M) (p : M →ₗ[Ah(R)] N) (hp : Function.Surjective p)
    (stable : ∀ i x, p x = 0 → p (C.D i x) = 0) : QConnection F N := by
  let D : Fin d → N →+ N := fun i => p.toAddMonoidHom.liftOfSurjective hp
    ⟨p.toAddMonoidHom.comp (C.D i), fun {x} hx => stable i x hx⟩
  have hD (i : Fin d) (x : M) : D i (p x) = p (C.D i x) :=
    p.toAddMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp)
      ⟨p.toAddMonoidHom.comp (C.D i), fun {y} hy => stable i y hy⟩ x
  refine ⟨D, fun i j y => ?_, fun i r y => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    rw [hD, hD, hD, hD, C.comm]
  · obtain ⟨x, rfl⟩ := hp y
    rw [← map_smul, hD, C.leibniz, map_add, map_smul, map_smul, hD]

/-- The descended operators act by differentiation of representatives. -/
theorem ofSurjective_D (C : QConnection F M) (p : M →ₗ[Ah(R)] N) (hp : Function.Surjective p)
    (stable : ∀ i x, p x = 0 → p (C.D i x) = 0) (i : Fin d) (x : M) :
    (C.ofSurjective p hp stable).D i (p x) = p (C.D i x) :=
  p.toAddMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp)
    ⟨p.toAddMonoidHom.comp (C.D i), fun {y} hy => stable i y hy⟩ x

section Isomorphism

variable {U V : ModuleCat.{0} Ah(R)}

private theorem isoStable (C : QConnection F U) (a : U ≅ V) (i : Fin d)
    (x : U) (hx : a.hom x = 0) : a.hom (C.D i x) = 0 := by
  have h : x = 0 :=
    (ModuleCat.mono_iff_injective a.hom).mp inferInstance (hx.trans (map_zero a.hom.hom).symm)
  rw [h, map_zero, map_zero]

/-- Transport the operators along a specified module isomorphism. -/
def ofIso (C : QConnection F U) (a : U ≅ V) : QConnection F V :=
  C.ofSurjective a.hom.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance) (C.isoStable a)

/-- The isomorphism used for transport is horizontal. -/
theorem ofIso_D (C : QConnection F U) (a : U ≅ V) (i : Fin d) (x : U) :
    (C.ofIso a).D i (a.hom x) = a.hom (C.D i x) :=
  C.ofSurjective_D a.hom.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    (C.isoStable a) i x

end Isomorphism

end QConnection

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Commuting additive operators on each term
with the base Leibniz rule, compatible with the differential. -/
structure ComplexQConnection (F : ZFrame d R) {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} Ah(R)) c) where
  /-- The twisted Leibniz law and commutation in the base directions in each degree. -/
  term : ∀ n, QConnection F (K.X n)
  /-- The differentials commute with each base operator. -/
  comm_d : ∀ m n i x, K.d m n ((term m).D i x) = (term n).D i (K.d m n x)

namespace ComplexQConnection

variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{0} Ah(R)) c}
    (C : ComplexQConnection F K)

section Cycles

private theorem stableCycles (n : ι) (i : Fin d) (z : K.cycles n) :
    ∃ w, K.iCycles n w = (C.term n).D i (K.iCycles n z) := by
  have hz : K.d n (c.next n) (K.iCycles n z) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d n (c.next n)) z
  have hw : (C.term n).D i (K.iCycles n z) ∈ (K.sc n).g.hom.ker := by
    change K.d n (c.next n) ((C.term n).D i (K.iCycles n z)) = 0
    rw [C.comm_d, hz, map_zero]
  exact ⟨(K.sc n).moduleCatCyclesIso.inv ⟨_, hw⟩,
    ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles ⟨_, hw⟩⟩

end Cycles

/-- The connection on cocycles, obtained by restriction in degree `n`. -/
def cycles (n : ι) : QConnection F (K.cycles n) :=
  (C.term n).ofInjective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance) (C.stableCycles n)

/-- The underlying cochain of the differentiated cocycle. -/
theorem iCycles_D (n : ι) (i : Fin d) (z : K.cycles n) :
    K.iCycles n ((C.cycles n).D i z) = (C.term n).D i (K.iCycles n z) :=
  (C.term n).ofInjective_D (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance) (C.stableCycles n) i z

section Boundaries

private theorem boundary_iff (n : ι) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ x, K.d (c.prev n) n x = K.iCycles n z := by
  rw [← ((ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance).eq_iff,
    map_zero, ← ModuleCat.comp_apply, K.homology_π_ι, ModuleCat.comp_apply]
  exact (K.sc n).moduleCat_pOpcycles_eq_zero_iff _

private theorem stableBoundaries (n : ι) (i : Fin d) (z : K.cycles n)
    (hz : K.homologyπ n z = 0) : K.homologyπ n ((C.cycles n).D i z) = 0 := by
  obtain ⟨x, hx⟩ := (boundary_iff n z).mp hz
  refine (boundary_iff n _).mpr ⟨(C.term _).D i x, ?_⟩
  rw [C.comm_d, hx, C.iCycles_D]

end Boundaries

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The connection induced by the cochain
operators on the actual cohomology module in degree `n`. -/
def homology (n : ι) : QConnection F (K.homology n) :=
  (C.cycles n).ofSurjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) (C.stableBoundaries n)

/-- For a class represented by a cocycle `z`, its derivative is represented by the
derivative of `z`. -/
theorem homology_D (n : ι) (i : Fin d) (z : K.cycles n) :
    (C.homology n).D i (K.homologyπ n z) = K.homologyπ n ((C.cycles n).D i z) :=
  (C.cycles n).ofSurjective_D (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) (C.stableBoundaries n) i z

/-- A cochain map intertwining the operators induces a horizontal map on cohomology. -/
theorem homologyMap_D (C' : ComplexQConnection F L) (f : K ⟶ L)
    (hf : ∀ n i x, f.f n ((C.term n).D i x) = (C'.term n).D i (f.f n x))
    (n : ι) (i : Fin d) (x : K.homology n) :
    homologyMap f n ((C.homology n).D i x) = (C'.homology n).D i (homologyMap f n x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x
  have hπ (w : K.cycles n) :
      homologyMap f n (K.homologyπ n w) = L.homologyπ n (cyclesMap f n w) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f n) w
  have hι (w : K.cycles n) : L.iCycles n (cyclesMap f n w) = f.f n (K.iCycles n w) :=
    ConcreteCategory.congr_hom (cyclesMap_i f n) w
  rw [C.homology_D, hπ, hπ, C'.homology_D]
  apply congrArg (L.homologyπ n)
  apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  rw [hι, C.iCycles_D, hf, C'.iCycles_D, hι]

section Dilations

private theorem dilation_comm_d (m n : ι) (i : Fin d) (x : K.X m) :
    K.d m n ((C.term m).dilation i x) = (C.term n).dilation i (K.d m n x) := by
  rw [QConnection.dilation_apply, map_add, map_smul, C.comm_d, QConnection.dilation_apply]

/-- Dilation on cycles is the restriction of dilation on cochains. -/
theorem iCycles_dilation (n : ι) (i : Fin d) (z : K.cycles n) :
    K.iCycles n ((C.cycles n).dilation i z) = (C.term n).dilation i (K.iCycles n z) := by
  rw [QConnection.dilation_apply, map_add, map_smul, C.iCycles_D, QConnection.dilation_apply]

/-- Dilation on cohomology is induced by dilation of cocycles. -/
theorem homology_dilation (n : ι) (i : Fin d) (z : K.cycles n) :
    (C.homology n).dilation i (K.homologyπ n z) = K.homologyπ n ((C.cycles n).dilation i z) := by
  rw [QConnection.dilation_apply, C.homology_D, QConnection.dilation_apply, map_add, map_smul]

/-- A termwise bijective dilation induces a bijection on cohomology, with no
finiteness requirement on the cohomology module. -/
theorem homology_dilation_bijective (n : ι) (i : Fin d)
    (hb : ∀ m, Function.Bijective ((C.term m).dilation i)) :
    Function.Bijective ((C.homology n).dilation i) := by
  have hπ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z, rfl⟩ := hπ x
    rw [C.homology_dilation, boundary_iff, C.iCycles_dilation] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨v, rfl⟩ := (hb (c.prev n)).surjective y
    rw [C.dilation_comm_d] at hy
    exact (boundary_iff n z).mpr ⟨v, (hb n).injective hy⟩
  · intro x
    obtain ⟨z, rfl⟩ := hπ x
    obtain ⟨v, hv⟩ := (hb n).surjective (K.iCycles n z)
    have hv' : v ∈ (K.sc n).g.hom.ker := by
      change K.d n (c.next n) v = 0
      apply (hb (c.next n)).injective
      rw [← C.dilation_comm_d, hv, map_zero]
      exact ConcreteCategory.congr_hom (K.iCycles_d n (c.next n)) z
    let w := (K.sc n).moduleCatCyclesIso.inv ⟨v, hv'⟩
    have hw : K.iCycles n w = v :=
      ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles ⟨v, hv'⟩
    refine ⟨K.homologyπ n w, ?_⟩
    rw [C.homology_dilation]
    apply congrArg (K.homologyπ n)
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    rw [C.iCycles_dilation, hw, hv]

end Dilations

/-! ### Extension by zero, in particular from nonnegative to integer degrees -/

section Extend

variable {ι' : Type*} {c' : ComplexShape ι'} (a : c.Embedding c')

section Helpers

private def extendTerm : ∀ j : Option ι,
    QConnection F (HomologicalComplex.extend.X (C := ModuleCat.{0} Ah(R)) K j)
  | some j => C.term j
  | none =>
    have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.extend.isZero_X K rfl)
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem extendTerm_comm (m n : Option ι) (i : Fin d)
    (x : HomologicalComplex.extend.X (C := ModuleCat.{0} Ah(R)) K m) :
    HomologicalComplex.extend.d K m n ((C.extendTerm m).D i x) =
      (C.extendTerm n).D i (HomologicalComplex.extend.d K m n x) := by
  cases m with
  | none => exact (map_zero ((C.extendTerm n).D i)).symm
  | some m =>
    cases n with
    | none => exact (map_zero ((C.extendTerm none).D i)).symm
    | some n => exact C.comm_d m n i x

private theorem extendTerm_D {m : Option ι} {n : ι} (hm : m = some n)
    (i : Fin d) (x : HomologicalComplex.extend.X (C := ModuleCat.{0} Ah(R)) K m) :
    (HomologicalComplex.extend.XIso K hm).hom ((C.extendTerm m).D i x) =
      (C.term n).D i ((HomologicalComplex.extend.XIso K hm).hom x) := by
  subst m
  rfl

end Helpers

/-- Extend the operators by zero along an embedding of complex shapes. -/
def extend : ComplexQConnection F (K.extend a) where
  term n := C.extendTerm (a.r n)
  comm_d m n := C.extendTerm_comm (a.r m) (a.r n)

/-- Extension by zero keeps the given operators in the original degrees. -/
theorem extend_D {m : ι} {n : ι'} (hm : a.f m = n) (i : Fin d) (x : (K.extend a).X n) :
    (K.extendXIso a hm).hom (((C.extend a).term n).D i x) =
      (C.term m).D i ((K.extendXIso a hm).hom x) :=
  C.extendTerm_D (a.r_eq_some hm) i x

/-- The standard cohomology comparison for extension by zero respects differentiation. -/
theorem extendHomologyIso_D {m : ι} {n : ι'} (hm : a.f m = n) (i : Fin d)
    (x : (K.extend a).homology n) :
    (K.extendHomologyIso a hm).hom (((C.extend a).homology n).D i x) =
      (C.homology m).D i ((K.extendHomologyIso a hm).hom x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((K.extend a).homologyπ n)).mp inferInstance x
  have hπ (w : (K.extend a).cycles n) :
      (K.extendHomologyIso a hm).hom ((K.extend a).homologyπ n w) =
        K.homologyπ m ((K.extendCyclesIso a hm).hom w) :=
    ConcreteCategory.congr_hom (K.homologyπ_extendHomologyIso_hom a hm) w
  have hι (w : (K.extend a).cycles n) :
      K.iCycles m ((K.extendCyclesIso a hm).hom w) =
        (K.extendXIso a hm).hom ((K.extend a).iCycles n w) :=
    ConcreteCategory.congr_hom (K.extendCyclesIso_hom_iCycles a hm) w
  rw [(C.extend a).homology_D, hπ, hπ, C.homology_D]
  apply congrArg (K.homologyπ m)
  apply (ModuleCat.mono_iff_injective (K.iCycles m)).mp inferInstance
  rw [hι, (C.extend a).iCycles_D, C.extend_D, C.iCycles_D, hι]

end Extend

end ComplexQConnection

end Masullo.ADII.Scholze
