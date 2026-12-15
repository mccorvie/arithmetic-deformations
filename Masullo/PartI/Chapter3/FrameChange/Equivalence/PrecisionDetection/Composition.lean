module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 28, 31–32, and Complete I.3.5.6.1, pp. 110, 114–115.
The open comparisons determine the composition uniquely, including the integral
special fibre, naturality and the four-frame associativity equation. -/

public section
noncomputable section

namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))

variable {R : Type} [CommRing R] {d : ℕ}

namespace IsLogFrameChange

open QObj

variable {d' : ℕ} {F : ZFrame d R} {G : ZFrame d' R} {Φ : QObj F ⥤ QObj G}
  {b : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}
  {e : ∀ (m : ℕ) (X : QObj F),
    precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] precTensor R m X.M}

section Reduction

private theorem log_one {M : Type} [AddCommGroup M] [Module Bm(R, 1) M]
    (i : Fin d) (D : M →+ M) : logOp F 1 i D = D := by
  have h1 := precInv_mul R 1 1 Nat.one_pos (one_dvd _)
  rw [Nat.cast_one, one_mul] at h1
  simp only [logOp, hDivLam, lamDivH, Finset.sum_range_one, pow_zero, zero_add,
    one_mul, h1, Ring.inverse_one, one_smul, iterHom]
  rfl

private theorem partial_one (G : ZFrame d' R) (j : Fin d') (a : Ah(R)) :
    precPartial G 1 j (precMap R 1 a) = precMap R 1 (G.lift.partialOp j a) := by
  have h1 := (logOp_unit G 1 j).symm.trans (log_one (F := G) j _)
  exact (DFunLike.congr_fun h1 _).trans (precJackson_precMap G 1 j a)

private theorem precOf_sum (X : QObj F) (m : ℕ) (g : Fin d → X.M) :
    precOf m (∑ i, g i) = ∑ i, precOf m (g i) :=
  TensorProduct.tmul_sum _ _ _

private theorem precTensorMap_smul (m : ℕ) {X Y : QObj F} (s : S) (u : X ⟶ Y) :
    precTensorMap m (smulHom s u).f =
      precMap R m (algebraMap S Ah(R) s) • precTensorMap m u.f := by
  apply precTensor_linear_ext
  intro v
  rw [precTensorMap_precOf, LinearMap.smul_apply, precTensorMap_precOf]
  exact precOf_smul m _ _

end Reduction

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A logarithmic comparison at order one
agrees exactly with the localization of the special-fibre identification. -/
theorem precIso_one (hlog : IsLogFrameChange F G Φ b e) (X : QObj F) (v : (Φ.obj X).M) :
    e 1 X (precOf 1 v) = precOf 1 (b X v) := by
  have h0 : precH R 1 = 0 := by
    apply (precMap_eq_zero_iff F 1 _).mpr
    rw [pow_one]
    exact Ideal.mem_span_singleton_self _
  have he := hlog.2.2.1 1 X v
  rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.bot_smul, Submodule.mem_bot,
    sub_eq_zero] at he
  exact he

/-- Paper: Complete Theorem I.3.5.6.1, p. 110–32. The ordinary chain rule at order
one gives the integral special-fibre chain rule of `CanonicalFrameChange`. -/
theorem chainRule (hlog : IsLogFrameChange F G Φ b e) (X : QObj F) (j : Fin d')
    (v : (Φ.obj X).M) :
    b X ((Φ.obj X).conn.D j v) - ∑ i : Fin d, G.lift.partialOp j (F.lift.t i) • X.conn.D i (b X v) ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M) := by
  rw [← pow_one (hIdeal(Ah(R))), ← precOf_eq_iff, precOf_sum]
  have he := hlog.1 1 X j (precOf 1 v)
  simp only [log_one, precBaseChange_precOf, hlog.precIso_one, partial_one] at he
  simp only [precOf_smul]
  exact he

/-- Paper: Complete Theorem I.3.5.6.1, p. 110–32. Naturality on the special fibre
is forced by naturality of the logarithmic comparisons. -/
theorem fiberIso_natural (hlog : IsLogFrameChange F G Φ b e) {X Y : QObj F}
    (u : X ⟶ Y) (v : (Φ.obj X).M) :
    b Y ((Φ.map u).f v) - u.f (b X v) ∈ (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) Y.M) := by
  rw [← pow_one (hIdeal(Ah(R))), ← precOf_eq_iff]
  have he := hlog.2.1 1 u (precOf 1 v)
  rwa [precTensorMap_precOf, hlog.precIso_one, hlog.precIso_one, precTensorMap_precOf] at he

/-- Paper: Complete Theorem I.3.5.6.1, p. 110–32. The logarithmic comparisons
force the functor to commute with scaling horizontal maps by `ℤ[q]`. -/
theorem sLinear (hlog : IsLogFrameChange F G Φ b e) {X Y : QObj F} (s : S) (u : X ⟶ Y) :
    Φ.map (smulHom s u) = smulHom s (Φ.map u) := by
  apply hom_ext_of_prec
  intro m
  apply LinearMap.ext
  intro w
  apply (e m Y).injective
  rw [hlog.2.1, precTensorMap_smul, precTensorMap_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, hlog.2.1]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The logarithmic comparisons already
imply faithfulness, before choosing a quasi-inverse. -/
theorem faithful (hlog : IsLogFrameChange F G Φ b e) : Φ.Faithful where
  map_injective {X Y} u v huv := by
    apply hom_ext_of_prec
    intro m
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := (e m X).surjective x
    rw [← hlog.2.1, ← hlog.2.1, huv]

end IsLogFrameChange

namespace CanonicalFrameChange

open QObj

variable {d' d'' : ℕ} {F : ZFrame d R} {G : ZFrame d' R} {H : ZFrame d'' R}

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Naturality of the logarithmic comparison
evaluated on an integral generator. -/
theorem precIso_map_precOf (P : CanonicalFrameChange F G) (m : ℕ)
    {X Y : QObj F} (u : X ⟶ Y) (v : (P.equiv.functor.obj X).M) :
    P.precIso m Y (precOf m ((P.equiv.functor.map u).f v)) =
      precTensorMap m u.f (P.precIso m X (precOf m v)) := by
  rw [← precTensorMap_precOf]
  exact P.isLog.2.1 m u _

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. At precision one the comparison on
generators is exactly the localization of the special-fibre identification. -/
theorem precIso_one (P : CanonicalFrameChange F G) (X : QObj F)
    (v : (P.equiv.functor.obj X).M) :
    P.precIso 1 X (precOf 1 v) = precOf 1 (P.fiberIso X v) :=
  P.isLog.precIso_one X v

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The open composition identity extends from
integral generators to arbitrary tensors. -/
theorem comp_precIso (X : QObj F)
    (u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu : ∀ m v, T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    (m : ℕ) (w : precTensor R m (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    T.precIso m X (precTensorMap m u w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) w) := by
  have e : (T.precIso m X).toLinearMap ∘ₗ precTensorMap m u =
      (P.precIso m X).toLinearMap ∘ₗ (Q.precIso m (P.equiv.functor.obj X)).toLinearMap := by
    apply precTensor_linear_ext
    intro v
    rw [LinearMap.comp_apply, precTensorMap_precOf]
    exact hu m v
  exact LinearMap.congr_fun e w

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The open identity already gives the
composition on the integral special fibre, even though `2` is inverted. -/
theorem comp_fiberIso (X : QObj F)
    (u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu : ∀ m v, T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    T.fiberIso X (u v) - P.fiberIso X (Q.fiberIso (P.equiv.functor.obj X) v) ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M) := by
  have e := hu 1 v
  rw [precIso_one, precIso_one, precIso_one, precOf_eq_iff, pow_one] at e
  exact e

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The composition is determined even as an
underlying linear map by its values at the open precisions. -/
theorem comp_unique (X : QObj F)
    (u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu : ∀ m v, T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    (u' : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu' : ∀ m v, T.precIso m X (precOf m (u' v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) : u = u' := by
  refine LinearMap.ext fun v => (T.equiv.functor.obj X).precOf_ext fun m => ?_
  exact (T.precIso m X).injective ((hu m v).trans (hu' m v).symm)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Objectwise comparison maps with the open
composition identity are automatically natural. -/
theorem comp_naturality (c : ∀ X, Q.equiv.functor.obj (P.equiv.functor.obj X) ⟶ T.equiv.functor.obj X)
    (hc : ∀ (m : ℕ) (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
      T.precIso m X (precOf m ((c X).f v)) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    {X Y : QObj F} (f : X ⟶ Y) :
    Q.equiv.functor.map (P.equiv.functor.map f) ≫ c Y = c X ≫ T.equiv.functor.map f := by
  apply hom_ext
  refine LinearMap.ext fun v => (T.equiv.functor.obj Y).precOf_ext fun m => ?_
  apply (T.precIso m Y).injective
  rw [comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply, hc, precIso_map_precOf,
    P.isLog.2.1, precIso_map_precOf, hc]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. For any comparisons satisfying the
open identity on generators, the four-frame pentagon holds integrally. -/
theorem comp_pentagon
    (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
    (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
      (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor)
    (hc : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (m : ℕ) (X : QObj F₁)
        (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
      (Φ F₁ F₃).precIso m X (precOf m (((c F₁ F₂ F₃).hom.app X).f v)) =
        (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) (precOf m v)))
    {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
    (F₄ : ZFrame d₄ R) (X : QObj F₁) :
    ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
      (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
        (Φ F₁ F₄).equiv.functor.obj X) =
      ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
        (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
          (Φ F₁ F₄).equiv.functor.obj X) := by
  apply hom_ext
  refine LinearMap.ext fun v => ((Φ F₁ F₄).equiv.functor.obj X).precOf_ext fun m => ?_
  apply ((Φ F₁ F₄).precIso m X).injective
  rw [comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply, hc, hc,
    precIso_map_precOf, hc]
  exact (comp_precIso (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) X ((c F₁ F₂ F₃).hom.app X).f
    (fun n => hc F₁ F₂ F₃ n X) m _)

end CanonicalFrameChange

end Masullo.ADII.Scholze
