module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Composition
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Integral
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Monoidal

/-! Complete, Theorem I.3.5.6.1, p. 110. Change between frames with
the same coordinates in different orders. The mixed tests and finite
logarithms can both be transported without changing the lattice. -/

noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory QObj
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))

variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} {G : ZFrame e R}

/-- The new coordinates are the old ones, each occurring exactly once. -/
public structure FramePermutation (F : ZFrame d R) (G : ZFrame e R) where
  perm : Fin e ≃ Fin d
  coord : ∀ j, G.lift.t j = F.lift.t (perm j)

namespace FramePermutation

variable (u : FramePermutation F G)

/-- Reverse the coordinate assignment. -/
@[expose] public def symm : FramePermutation G F where
  perm := u.perm.symm
  coord i := by rw [u.coord, Equiv.apply_symm_apply]

private theorem shift (j : Fin e) : G.lift.shift j = F.lift.shift (u.perm j) := by
  apply (G.lift.exists_shift j).unique ⟨G.lift.shift_t j, G.lift.shift_mod_h j⟩
  refine ⟨fun k => ?_, F.lift.shift_mod_h _⟩
  simp only [u.coord, F.lift.shift_t, u.perm.injective.eq_iff]

private theorem partial_eq (j : Fin e) :
    G.lift.partialOp j = F.lift.partialOp (u.perm j) := by
  apply LinearMap.ext
  intro a
  apply G.lift.ht_regular j
  beta_reduce
  rw [G.lift.partial_difference, u.shift, u.coord, F.lift.partial_difference]

/-- Reindex the commuting operators. -/
@[expose] public def transport : QObj F ⥤ QObj G where
  obj X := {
    M := X.M
    finite := X.finite
    projective := X.projective
    conn := {
      D := fun j => X.conn.D (u.perm j)
      comm := fun i j => X.conn.comm _ _
      leibniz := fun i a v => by rw [u.partial_eq, u.shift, X.conn.leibniz] }
    qn := fun v j => X.qn v (u.perm j) }
  map f := ⟨f.f, fun i => f.horizontal (u.perm i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit of reordering followed by inverse reordering. -/
@[expose] public def roundTrip : 𝟭 (QObj F) ≅ u.transport ⋙ u.symm.transport :=
  NatIso.ofComponents (fun X => isoMk (LinearEquiv.refl _ _) (fun i v => by
    change X.conn.D i v = X.conn.D (u.perm (u.perm.symm i)) v
    rw [Equiv.apply_symm_apply])) (fun _ => rfl)

/-- An equivalence with inverse transport by the inverse permutation. -/
@[expose] public def equivalence : QObj F ≌ QObj G where
  functor := u.transport
  inverse := u.symm.transport
  unitIso := u.roundTrip
  counitIso := u.symm.roundTrip.symm
  functor_unitIso_comp _ := rfl

private theorem tensor (X Y : QObj F) (j : Fin e) (z : X.M ⊗[Ah(R)] Y.M) :
    tensorD (u.transport.obj X).conn (u.transport.obj Y).conn j z =
      tensorD X.conn Y.conn (u.perm j) z := by
  induction z using TensorProduct.inductionOn with
  | tmul v w => erw [tensorD_tmul, tensorD_tmul, u.coord]; rfl
  | add x y hx hy => erw [map_add, map_add, hx, hy]; rfl

private def core : u.transport.CoreMonoidal where
  εIso := isoMk (LinearEquiv.refl _ _) fun j v => DFunLike.congr_fun (u.partial_eq j) v
  μIso X Y := isoMk (LinearEquiv.refl _ _) (u.tensor X Y)
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

@[implicit_reducible] private def braided : u.transport.Braided where
  toMonoidal := u.core.toMonoidal
  braided _ _ := rfl

private theorem prec_operators (m : ℕ) (j : Fin e) (b : Bm(R, m)) :
    precJackson G m j b = precJackson F m (u.perm j) b ∧
    precShift G m j b = precShift F m (u.perm j) b := by
  obtain ⟨n, a', ha⟩ := IsLocalization.Away.surj ((Nat.factorial (m + 1) : ℕ) : Am(R, m)) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  let k := (Nat.factorial (m + 1)) ^ n
  have hb : k • b = precMap R m a := by
    rw [nsmul_eq_mul, mul_comm, precMap, RingHom.comp_apply, ← ha, map_natCast,
      Nat.cast_pow]
  have hu : IsUnit (k : Bm(R, m)) := by
    rw [Nat.cast_pow]
    apply IsUnit.pow
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
        : IsUnit (algebraMap Am(R, m) Bm(R, m) ((Nat.factorial (m + 1) : ℕ) : Am(R, m))))
  constructor
  · apply hu.mul_left_cancel
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, hb,
      precJackson_precMap, precJackson_precMap, u.partial_eq]
  · apply DFunLike.congr_fun
    exact (exists_precShift G m j).unique (precShift_precMap G m j)
      (fun a => by rw [precShift_precMap, u.shift])

private theorem prec_D (m : ℕ) (X : QObj F) (j : Fin e) :
    (precBaseChange G m (u.transport.obj X)).D j =
      (precBaseChange F m X).D (u.perm j) := by
  apply AddMonoidHom.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul b v =>
    erw [precBaseChange_tmul, precBaseChange_tmul, (u.prec_operators m j b).1,
      (u.prec_operators m j b).2]
    rfl
  | add x y hx hy => erw [map_add, map_add, hx, hy]

private theorem log_eq (m : ℕ) (X : QObj F) (j : Fin e) :
    logOp G m j ((precBaseChange G m (u.transport.obj X)).D j) =
      logOp F m (u.perm j) ((precBaseChange F m X).D (u.perm j)) := by
  erw [u.prec_D, logOp, logOp, u.coord]
  rfl

private theorem jacobian (m : ℕ) (j : Fin e) (i : Fin d) :
    precPartial G m j (precMap R m (F.lift.t i)) = if i = u.perm j then 1 else 0 := by
  obtain ⟨k, rfl⟩ := u.perm.surjective i
  rw [← u.coord, (precPartial_spec G m j).2]
  simp only [u.perm.injective.eq_iff]

private theorem log : IsLogFrameChange F G u.transport (fun _ => LinearEquiv.refl _ _)
    (fun _ _ => LinearEquiv.refl _ _) := by
  refine ⟨?_, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro m X j w
    simp only [u.log_eq, u.jacobian, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · intro m X v
    exact (sub_self (precOf (M := X.M) m v)).symm ▸ (Submodule.zero_mem _)
  · intro m X v
    exact (congrArg (fun b : Bt(R, m) => b ⊗ₜ[Ah(R)] v) ((map_one (precNext R m)).trans
      (map_one (precWiden R m)).symm))

include u in
private theorem endpoints {p : ℕ} [Fact p.Prime] {T : PDTest p} {a b : Ah(R) →+* T.B} :
    Endpoints T F G a b ↔ Endpoints T F F a b := by
  constructor
  · intro c
    refine ⟨c.first, c.second, c.agree, c.x, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := u.perm.surjective i
    rw [← u.coord]
    exact c.y j
  · intro c
    exact ⟨c.first, c.second, c.agree, c.x, fun j => by rw [u.coord]; exact c.y _⟩

private theorem mixed :
    MixedTransport F G u.transport (fun _ _ => LinearEquiv.refl _ _) := by
  intro p hp
  obtain ⟨e, he, hd⟩ := mixedTransport_identity F p
  refine ⟨fun T a b c => e T a b (u.endpoints.mp c), ?_, ?_⟩
  · intro T a b c X
    obtain ⟨hr, hl, hf⟩ := he T a b (u.endpoints.mp c) X
    refine ⟨?_, fun i c' => hl i (u.endpoints.mp c'), fun U f h hJ c' =>
      hf U f h hJ (u.endpoints.mp c')⟩
    intro j c' v
    have hD : (u.transport.obj X).conn.dilation j v = X.conn.dilation (u.perm j) v := by
      rw [QConnection.dilation, QConnection.dilation, u.coord]
      rfl
    rw [hD]
    revert c'
    rw [u.shift]
    exact fun c' => hr _ (u.endpoints.mp c') v
  · intro m hm
    obtain ⟨T, a, b, c, g, k, hg⟩ := hd m hm
    exact ⟨T, a, b, u.endpoints.mpr c, g, k, hg⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The canonical change
for reordered parameters preserves the integral modules at every prime. -/
public def canonical : CanonicalFrameChange F G where
  equiv := u.equivalence
  braided := u.braided
  sLinear := fun _ _ => rfl
  fiberIso := fun _ => LinearEquiv.refl _ _
  chainRule := u.log.chainRule
  fiberIso_natural := u.log.fiberIso_natural
  precIso := fun _ _ => LinearEquiv.refl _ _
  isLog := u.log
  prec_monoidal := by
    intro m
    refine ⟨rfl, ?_⟩
    intro X Y v w
    exact (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).eq_symm_apply.mpr
      rfl
  mixed := u.mixed


/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The two ordered polynomial
frames (X₀, X₁) and (X₁, X₀) are distinct. The canonical change and its
inverse permute the operators on every object. -/
public theorem swapped_plane :
    let A := MvPolynomial (Fin 2) ℤ
    let F := ZFrame.polynomial 2
    ∃ (G : ZFrame 2 A) (u : FramePermutation F G),
      G ≠ F ∧ G.x (MvPolynomial.X 0) = MvPolynomial.X 1 ∧
      G.x (MvPolynomial.X 1) = MvPolynomial.X 0 ∧
      (∀ X : QObj F, (u.transport.obj X).conn.D 0 = X.conn.D 1) ∧
      (∀ Y : QObj G, (u.symm.transport.obj Y).conn.D 1 = Y.conn.D 0) ∧
      Nonempty (CanonicalFrameChange F G) ∧ Nonempty (CanonicalFrameChange G F) := by
  intro A F
  let σ := Equiv.swap (0 : Fin 2) 1
  let f := MvPolynomial.renameEquiv ℤ σ
  let G : ZFrame 2 A := ⟨f.toAlgHom, RingHom.Etale.of_bijective f.bijective⟩
  have hx (i : Fin 2) : G.x (MvPolynomial.X i) = MvPolynomial.X (σ i) :=
    MvPolynomial.rename_X σ i
  let u : FramePermutation F G := ⟨σ, fun i => by
    rw [EtaleFrame.t, EtaleFrame.t, ZFrame.lift_g_X, ZFrame.lift_g_X, hx]
    rfl⟩
  have h₀ : G.x (MvPolynomial.X 0) = MvPolynomial.X 1 := (hx 0).trans
    (congrArg MvPolynomial.X (Equiv.swap_apply_left _ _))
  refine ⟨G, u, ?_, h₀, (hx 1).trans (congrArg MvPolynomial.X (Equiv.swap_apply_right _ _)),
    fun X => congrArg X.conn.D (Equiv.swap_apply_left _ _),
    fun Y => congrArg Y.conn.D (Equiv.swap_apply_right _ _),
    ⟨u.canonical⟩, ⟨u.symm.canonical⟩⟩
  intro he
  rw [he] at h₀
  exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_injective h₀)


variable {k l : ℕ} {H : ZFrame k R} {K : ZFrame l R}

/-- Integral comparison of any direct and iterated reorderings.
The same vector works for all precisions, including at small primes. -/
public theorem integral (v : FramePermutation G H) (w : FramePermutation F H)
    (X : QObj F) (m : ℕ)
    (x : (v.canonical.equiv.functor.obj (u.canonical.equiv.functor.obj X)).M) :
    ∃ y : (w.canonical.equiv.functor.obj X).M, w.canonical.precIso m X (precOf m y) =
      u.canonical.precIso m X (v.canonical.precIso m (u.canonical.equiv.functor.obj X)
        (precOf m x)) :=
  ⟨x, rfl⟩

/-- The composition isomorphism for three reordered frames. -/
public def comparison (v : FramePermutation G H) (w : FramePermutation F H) :
    u.canonical.equiv.functor ⋙ v.canonical.equiv.functor ≅ w.canonical.equiv.functor :=
  (CanonicalFrameChange.existsUnique_comp_iso _ _ _ (u.integral v w)).exists.choose

private theorem comparison_apply (v : FramePermutation G H) (w : FramePermutation F H)
    (m : ℕ) (X : QObj F)
    (x : (v.canonical.equiv.functor.obj (u.canonical.equiv.functor.obj X)).M) :
    w.canonical.precIso m X (precOf m (((u.comparison v w).hom.app X).f x)) =
      u.canonical.precIso m X (v.canonical.precIso m (u.canonical.equiv.functor.obj X)
        (precOf m x)) :=
  (CanonicalFrameChange.existsUnique_comp_iso _ _ _ (u.integral v w)).exists.choose_spec m X x

/-- The comparison respects unit and tensor maps. -/
public theorem comparison_monoidal (v : FramePermutation G H) (w : FramePermutation F H) :
    letI := u.canonical.braided
    letI := v.canonical.braided
    letI := w.canonical.braided
    NatTrans.IsMonoidal (u.comparison v w).hom :=
  CanonicalFrameChange.comp_isMonoidal _ _ _ _ (u.comparison_apply v w)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Coherence of the six
canonical changes between four reorderings of a coordinate system. -/
public theorem associativity (v : FramePermutation G H) (w : FramePermutation H K)
    (s : FramePermutation F H) (t : FramePermutation G K) (r : FramePermutation F K)
    (X : QObj F) :
    (w.canonical.equiv.functor.map ((u.comparison v s).hom.app X) ≫
      (s.comparison w r).hom.app X :
      w.canonical.equiv.functor.obj (v.canonical.equiv.functor.obj
        (u.canonical.equiv.functor.obj X)) ⟶ r.canonical.equiv.functor.obj X) =
    ((v.comparison w t).hom.app (u.canonical.equiv.functor.obj X) ≫
      (u.comparison t r).hom.app X) := by
  apply hom_ext
  refine LinearMap.ext fun x => (r.canonical.equiv.functor.obj X).precOf_ext fun m => ?_
  apply (r.canonical.precIso m X).injective
  rw [comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply, comparison_apply,
    comparison_apply, CanonicalFrameChange.precIso_map_precOf, comparison_apply]
  exact CanonicalFrameChange.comp_precIso u.canonical v.canonical s.canonical X
    ((u.comparison v s).hom.app X).f (fun n => u.comparison_apply v s n X) m _

end FramePermutation
end Masullo.ADII.Scholze
