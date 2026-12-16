module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.UniversalMap

/-! Complete I.3.5.7, p. 112. Intersect the closed Frobenius preimage
with the inverse image of the distinguished ideal of the target. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {p : ℕ} [Fact p.Prime] {T U : PDTest p}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem test_ideal_map (f : T.B →+* U.B) (hq : f T.q = U.q) :
    Ideal.map f (I(T)) = I(U) := by
  rw [Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one,hq]

theorem closed_inf (f : T.B →+* U.B) (hq : f T.q = U.q) :
    (⨅ n : ℕ, T.J ⊓ U.J.comap f ⊔ I(T) ^ n) = T.J ⊓ U.J.comap f := by
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  apply le_inf
  · conv_rhs => rw [← T.closed]
    exact iInf_mono fun _ => sup_le_sup inf_le_left le_rfl
  · intro x hx
    rw [Ideal.mem_comap, ← U.closed]
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ((Ideal.mem_iInf.mp hx) n)
    have he : f b ∈ I(U) ^ n := by
      rw [← test_ideal_map f hq,← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb
    rw [map_add]
    exact Ideal.add_mem _ (Ideal.mem_sup_left ha.2) (Ideal.mem_sup_right he)

theorem gamma_map (f : T.B →+* U.B) (hf : IsDeltaMap p f) (hq : f T.q = U.q)
    {x : T.B} (hx : x ∈ T.J) :
    QCrys.gamma p U.q (f x) = f (QCrys.gamma p T.q x) := by
  apply QCrys.gamma_eq_of_mul_eq U.regular
  have h := congrArg f (QCrys.pAnalog_mul_gamma (T.pre hx))
  rw [map_mul, QCrys.map_qInteger, hq, map_add, hf.map_delta, hf.map_frobenius] at h
  exact h

/-- The largest subideal of T.J sent into U.J. -/
@[expose] def restricted (f : T.B →+* U.B) (hf : IsDeltaMap p f) (hq : f T.q = U.q) :
    PDTest p :=
  { T with
    J := T.J ⊓ U.J.comap f
    base := ⟨T.base,show f (T.q-1) ∈ U.J by rw [map_sub,map_one,hq]; exact U.base⟩
    closed := closed_inf f hq
    pre := inf_le_left.trans T.pre
    gamma := fun x hx => ⟨T.gamma _ hx.1, show f (QCrys.gamma p T.q x) ∈ U.J by
      rw [← gamma_map f hf hq hx.1]; exact U.gamma _ hx.2⟩ }

theorem preimage_map (f : T.B →+* U.B) (hf : IsDeltaMap p f) (hq : f T.q = U.q)
    {z : T.B} (hz : z ∈ T.J) : f z ∈ QCrys.frobeniusPreimageIdeal p U.q := by
  obtain ⟨a,ha⟩ := QCrys.mem_frobeniusPreimageIdeal.mp (T.pre hz)
  refine QCrys.mem_frobeniusPreimageIdeal.mpr ⟨f a,?_⟩
  rw [← hf.map_frobenius,ha,map_mul,QCrys.map_qInteger,hq]

theorem divisionBound_retract (f : T.B →+* U.B) (g : U.B →+* T.B)
    (hf : f T.q = U.q) (hg : g.comp f = RingHom.id _)
    (hu : DivisionBound (I(U)) (QCrys.qInteger U.q p)) :
    DivisionBound (I(T)) (QCrys.qInteger T.q p) := by
  obtain ⟨k,hk⟩ := hu
  refine ⟨k,fun n x hx => ?_⟩
  have h := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow, test_ideal_map f hf, map_mul, QCrys.map_qInteger, hf] at h
  have hgq : g U.q = T.q := hf ▸ RingHom.congr_fun hg T.q
  have h' := Ideal.mem_map_of_mem g (hk n _ h)
  rw [Ideal.map_pow, test_ideal_map g hgq, ← RingHom.comp_apply, hg, RingHom.id_apply] at h'
  exact h'

end Masullo.ADII.Scholze.TaylorCrystal.Relative
