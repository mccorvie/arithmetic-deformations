module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.Fibre
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

The completed alternating complex in power descent is over the local
base V. Specializing it along V → k gives the same complex as taking
the fibre over Habiro. This uses only surjectivity of S → Habiro modulo
the primitive divisor and preserves the specified representatives.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolColimit

open CategoryTheory AlgebraicTopology PowerDescent
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

section Scalar

variable {R H k : Type} [CommRing R] [CommRing H] [CommRing k]
    [Algebra R H] [Algebra R k] [Algebra H k] [IsScalarTower R H k]
    (B : Type) [CommRing B] [Algebra R B] [Algebra H B] [IsScalarTower R H B]

private theorem compatible (t : R) (ht : algebraMap R k t = 0)
    (hs : ∀ b : H, ∃ (a : R) (u : H), b = algebraMap R H a + algebraMap R H t * u)
    (b : H) :
    (1 : k) ⊗ₜ[R] (algebraMap H B b) =
      algebraMap k (k ⊗[R] B) (algebraMap H k b) := by
  obtain ⟨a, u, rfl⟩ := hs b
  let ι : B →ₐ[R] k ⊗[R] B := Algebra.TensorProduct.includeRight
  change ι _ = _
  rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply R H B,
    ← IsScalarTower.algebraMap_apply R H B, map_add ι, map_mul ι, ι.commutes, ι.commutes,
    IsScalarTower.algebraMap_apply R k (k ⊗[R] B) a,
    IsScalarTower.algebraMap_apply R k (k ⊗[R] B) t, map_add (algebraMap H k),
    map_mul (algebraMap H k), ← IsScalarTower.algebraMap_apply R H k,
    ← IsScalarTower.algebraMap_apply R H k, ht, map_zero, zero_mul, add_zero, zero_mul, add_zero]

private theorem scalarEquiv (t : R) (ht : algebraMap R k t = 0)
    (hs : ∀ b : H, ∃ (a : R) (u : H), b = algebraMap R H a + algebraMap R H t * u) :
    ∃ e : k ⊗[H] B ≃ₗ[k] k ⊗[R] B, ∀ x : B, e (1 ⊗ₜ[H] x) = 1 ⊗ₜ[R] x := by
  let a : B →ₐ[H] k ⊗[R] B :=
    { toRingHom := (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B).toRingHom
      commutes' := compatible B t ht hs }
  let b := (Algebra.TensorProduct.includeRight : B →ₐ[H] k ⊗[H] B).toLinearMap.restrictScalars R
  let f := AlgHom.liftEquiv H k B _ a
  let g := b.liftBaseChange k
  have hf (x : k) (y : B) : f (x ⊗ₜ[H] y) = x ⊗ₜ[R] y := by
    change x • ((1 : k) ⊗ₜ[R] y) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hg (x : k) (y : B) : g (x ⊗ₜ[R] y) = x ⊗ₜ[H] y := by
    change x • ((1 : k) ⊗ₜ[H] y) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hl : Function.LeftInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [hf, hg]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  have hr : Function.RightInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [hg, hf]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨LinearEquiv.ofBijective f.toLinearMap ⟨hl.injective, hr.surjective⟩, hf 1⟩

end Scalar

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "L[" U "," ν "]" => (Masullo.System.limit (ToricPresentation.GνSystem U ν))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "F[" ν "," A "]" => (Masullo.ADII.Hab.stages (enlargedData ν) A)
local notation "G[" f "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℕ))
local notation "Alt[" R "]" => (alternatingCofaceMapComplex (ModuleCat R))

section Cyclotomic

variable {m : ℕ} [NeZero m]

private theorem lift_scalar (hm : 1 < m) (b : Habiro) :
    ∃ (a : S) (u : Habiro), b = algebraMap S Habiro a + algebraMap S Habiro (cycl m) * u := by
  have hs := (quotient_bijective_of_isCyclOrQInt hm (isCyclOrQInt_cycl m) (s := 1) le_rfl).2
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hy
  obtain ⟨u, hu⟩ := hy
  exact ⟨a, u, by rw [← hu, add_sub_cancel]⟩

/-- The two scalar extensions on a completed envelope agree, including on
the one-tensor of every element of the original completion. -/
theorem completedTermIso (ν : Enlargement) (hm : 1 < m)
    {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R) :
    ∃ e : (ModuleCat.extendScalars (zetaHom m)).obj
        (ModuleCat.of Habiro (U.enlargedEnvelope ν)) ≅
      (ModuleCat.extendScalars (NormalCone.residue m)).obj
        (ModuleCat.of V[m] (V[m] ⊗[S] L[U,ν])),
      ∀ x : U.enlargedEnvelope ν,
        e.hom ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x) =
          (1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] ((1 : V[m]) ⊗ₜ[S] (show L[U,ν] from x)) := by
  let _ := (zetaHom m).toAlgebra
  let _ := (evalZeta m).toAlgebra
  let _ := (NormalCone.residue m).toAlgebra
  let _ := (U.toGνLimit ν).toAlgebra
  have : IsScalarTower S Habiro k[m] := IsScalarTower.of_algebraMap_eq fun a =>
    (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) a).symm
  have : IsScalarTower S V[m] k[m] := IsScalarTower.of_algebraMap_eq fun a =>
    (NormalCone.residue_algebraMap m a).symm
  have : IsScalarTower S Habiro L[U,ν] := IsScalarTower.of_algebraMap_eq fun a =>
    (habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ a).symm
  have ht : algebraMap S k[m] (cycl m) = 0 := by
    rw [IsScalarTower.algebraMap_apply S Habiro]
    exact RingHom.mem_ker.mp (by rw [zetaHom_ker hm]; exact Ideal.mem_span_singleton_self _ :
      algebraMap S Habiro (cycl m) ∈ RingHom.ker (zetaHom m))
  obtain ⟨e, he⟩ := scalarEquiv L[U,ν] (cycl m) ht (lift_scalar hm)
  let d := (TensorProduct.AlgebraTensorModule.cancelBaseChange S V[m] k[m] k[m] L[U,ν]).symm
  exact ⟨(e.trans d).toModuleIso, fun x => congrArg d (he x)⟩

end Cyclotomic

section Complex

private theorem alt_apply {R : Type} [CommRing R]
    (X : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : X.obj ⦋n⦌) :
    ((Alt[R].obj X).d n (n+1)).hom x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (X.δ i).hom x := by
  have hd : (Alt[R].obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem alt_comm {R T : Type} [CommRing R] [CommRing T]
    (X : CosimplicialObject (ModuleCat.{0} R)) (Y : CosimplicialObject (ModuleCat.{0} T))
    (ι : ∀ n : ℕ, X.obj ⦋n⦌ →+ Y.obj ⦋n⦌)
    (hι : ∀ n (i : Fin (n+2)) x, (Y.δ i).hom (ι n x) = ι (n+1) ((X.δ i).hom x))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    ((Alt[T].obj Y).d n (n+1)).hom (ι n x) = ι (n+1) (((Alt[R].obj X).d n (n+1)).hom x) := by
  rw [alt_apply, alt_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hι]

private theorem extend_comm {R T k : Type} [CommRing R] [CommRing T] [CommRing k]
    (f : R →+* k) (g : T →+* k)
    {M N : ModuleCat.{0} R} {P Q : ModuleCat.{0} T} (d : M ⟶ N) (d' : P ⟶ Q)
    (a : (ModuleCat.extendScalars f).obj M ⟶ (ModuleCat.extendScalars g).obj P)
    (b : (ModuleCat.extendScalars f).obj N ⟶ (ModuleCat.extendScalars g).obj Q)
    (u : M → P) (v : N → Q)
    (ha : ∀ x, a ((1 : k) ⊗ₜ[R,f] x) = (1 : k) ⊗ₜ[T,g] u x)
    (hb : ∀ x, b ((1 : k) ⊗ₜ[R,f] x) = (1 : k) ⊗ₜ[T,g] v x)
    (h : ∀ x, d'.hom (u x) = v (d.hom x)) :
    a ≫ (ModuleCat.extendScalars g).map d' = (ModuleCat.extendScalars f).map d ≫ b := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (congrArg ((ModuleCat.extendScalars g).map d') (ha x)).trans
    ((congrArg (fun z : Q => (1 : k) ⊗ₜ[T,g] z) (h x)).trans (hb (d.hom x)).symm)

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj) {m : ℕ} [NeZero m]

local notation "U[" n "]" => ToricPresentation.blocks (stage A W) n

/-- Specialization of the completed alternating complex used in
`PowerDescent.completedDescent`, at the chosen residue map. -/
@[expose] def localFibre (m : ℕ) [NeZero m] : CochainComplex (ModuleCat.{0} k[m]) ℕ :=
  G[NormalCone.residue m].obj (Alt[V[m]].obj (PowerDescent.completed ν A W m))

/-- The reduction of a completed cochain in the iterated tensor product. -/
@[expose] def localReduce (m : ℕ) [NeZero m] (n : ℕ) (x : L[U[n],ν]) :
    (localFibre ν A W m).X n :=
  (1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] ((1 : V[m]) ⊗ₜ[S] x)

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. The two ways
to specialize the completed alternating complex agree on every lift. -/
theorem completedFibreIso (hm : 1 < m) :
    ∃ e : (fibre m).obj (F[ν,A].obj W) ≅ localFibre ν A W m,
      ∀ (n : ℕ) (x : L[U[n],ν]),
        (e.hom.f n) (reduce m (F[ν,A].obj W) n x) = localReduce ν A W m n x := by
  let X : CosimplicialObject (ModuleCat.{0} Habiro) :=
    F[ν,A].obj W ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)
  let Y := PowerDescent.completed ν A W m
  let ι (n : ℕ) : X.obj ⦋n⦌ →+ Y.obj ⦋n⦌ :=
    (Algebra.TensorProduct.includeRight :
      L[U[n],ν] →ₐ[S] V[m] ⊗[S] L[U[n],ν]).toAddMonoidHom
  have hι (n : ℕ) (i : Fin (n+2)) (x : X.obj ⦋n⦌) :
      (Y.δ i).hom (ι n x) = ι (n+1) ((X.δ i).hom x) :=
    completedBlock_tmul ν (stage A W) (SimplexCategory.δ i) 1 x
  choose e he using fun n => completedTermIso ν hm U[n]
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, he⟩
  intro i j hij
  obtain rfl : i + 1 = j := hij
  exact extend_comm (zetaHom m) (NormalCone.residue m)
    ((Alt[Habiro].obj X).d i (i+1)) ((Alt[V[m]].obj Y).d i (i+1))
    (e i).hom (e (i+1)).hom (ι i) (ι (i+1)) (he i) (he (i+1)) (alt_comm X Y ι hι i)

end Complex

end Masullo.ADII.Hab.SymbolColimit
