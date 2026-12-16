module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Families
public import TauCeti.RingTheory.DeltaRing.Basic

/-! Scalar change of marked residue points. For the Adams pullback and
the coefficient Frobenius the map on residue algebras is a pushout. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct

universe u

open DeltaRing

/-- A scalar map of prisms, together with the universal map of residue
algebras. The last condition characterizes extension of residue points. -/
structure Change (p : Nat.Primes) [Fact p.val.Prime] {T S : Type u}
    [CommRing T] [CommRing S] [DeltaRing p.val T] [DeltaRing p.val S] (b : T →+* S)
    {H : Ideal T} {K : Ideal S} (R : CommAlgCat.{u} (T ⧸ H)) (Y : CommAlgCat.{u} (S ⧸ K)) where
  delta : IsDeltaMap p.val b
  ideal : H.map b = K
  u : R →+* Y
  coeff (t : T) : u (algebraMap (T ⧸ H) R (Ideal.Quotient.mk H t)) =
    algebraMap (S ⧸ K) Y (Ideal.Quotient.mk K (b t))
  extend (D : Type u) [CommRing D] (c : S ⧸ K →+* D) (m : R →+* D)
      (hm : ∀ t : T, m (algebraMap (T ⧸ H) R (Ideal.Quotient.mk H t)) =
        c (Ideal.Quotient.mk K (b t))) :
    ∃! f : Y →+* D, (∀ a, f (algebraMap (S ⧸ K) Y a) = c a) ∧ ∀ r, f (u r) = m r

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S} {I : Type u} {v : I → R}

namespace Change

/-- A pushout of residue algebras supplies the universal extension of points. -/
theorem of_tensor (hd : IsDeltaMap p.val b) (hi : H.map b = K)
    (ρ : T ⧸ H →+* S ⧸ K)
    (hρ : ∀ x, ρ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x))
    (R : CommAlgCat.{u} (T ⧸ H)) (Y : CommAlgCat.{u} (S ⧸ K))
    (e : letI := ρ.toAlgebra
         Y ≃ₐ[S ⧸ K] ((S ⧸ K) ⊗[T ⧸ H] R)) : Nonempty (Change p b R Y) := by
  let := ρ.toAlgebra
  let i := (Algebra.TensorProduct.includeRight (R := T ⧸ H) (A := S ⧸ K) (B := R))
  let u := e.symm.toRingHom.comp i.toRingHom
  refine ⟨⟨hd, hi, u, ?_, ?_⟩⟩
  · intro t
    rw [← hρ]
    exact (congrArg e.symm (i.commutes _)).trans (e.symm.commutes _)
  intro D _ c m hm
  let := c.toAlgebra
  let := (c.comp ρ).toAlgebra
  let : IsScalarTower (T ⧸ H) (S ⧸ K) D := IsScalarTower.of_algebraMap_eq' rfl
  have hc₀ (x) : m (algebraMap (T ⧸ H) R x) = algebraMap (T ⧸ H) D x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hm a).trans (congrArg c (hρ a).symm)
  let m' : R →ₐ[T ⧸ H] D := { m with commutes' := hc₀ }
  let f := AlgHom.liftEquiv (T ⧸ H) (S ⧸ K) R D m'
  have hf (x : R) : f (i x) = m x :=
    (AlgHom.liftEquiv_tmul m' 1 x).trans (one_smul _ _)
  refine ⟨(f.comp e.toAlgHom).toRingHom, ⟨fun x => (f.comp e.toAlgHom).commutes x,
    fun x => (congrArg f (e.apply_symm_apply (i x))).trans (hf x)⟩, ?_⟩
  rintro g ⟨hc, hg⟩
  let g' : Y →ₐ[S ⧸ K] D := { g with commutes' := hc }
  have he : g'.comp e.symm.toAlgHom = f :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext fun x => (hg x).trans (hf x).symm)
  exact RingHom.ext fun y => (congrArg g' (e.symm_apply_apply y).symm).trans
    (DFunLike.congr_fun he (e y))

variable (F : Change p b R Y)

/-- Maps between marked objects over a change of coefficients. -/
@[expose] def Over {C : CommAlgCat.{u} T} {D : CommAlgCat.{u} S}
    (X : RelativeMark p R C) (Z : RelativeMark p Y D) (f : C →+* D) : Prop :=
  (∀ t, f (algebraMap T C t) = algebraMap S D (b t)) ∧
  (∀ x, f (X.delta.delta x) = Z.delta.delta (f x)) ∧
  ∀ r x, X.mark r = Ideal.Quotient.mk _ x → Z.mark (F.u r) = Ideal.Quotient.mk _ (f x)

variable {F}

/-- Postcomposition with a marked map over the target preserves compatibility. -/
theorem Over.post {C : CommAlgCat.{u} T} {D E : CommAlgCat.{u} S}
    {X : RelativeMark p R C} {Z : RelativeMark p Y D} {W : RelativeMark p Y E}
    {f : C →+* D} {g : D ⟶ E} (hf : F.Over X Z f) (hg : Respects Z W g) :
    F.Over X W (g.hom.toRingHom.comp f) :=
  ⟨fun t => (congrArg g.hom (hf.1 t)).trans (g.hom.commutes _),
    fun x => (congrArg g.hom (hf.2.1 x)).trans (hg.1 _),
    fun r x hx => hg.2 _ _ (hf.2.2 r x hx)⟩

/-- Precomposition with a marked map over the source preserves compatibility. -/
theorem Over.pre {C C' : CommAlgCat.{u} T} {D : CommAlgCat.{u} S}
    {X : RelativeMark p R C} {X' : RelativeMark p R C'} {Z : RelativeMark p Y D}
    {f : C →+* D} {g : C' ⟶ C} (hf : F.Over X Z f) (hg : Respects X' X g) :
    F.Over X' Z (f.comp g.hom.toRingHom) :=
  ⟨fun t => (congrArg f (g.hom.commutes _)).trans (hf.1 t),
    fun x => (congrArg f (hg.1 x)).trans (hf.2.1 _),
    fun r x hx => hf.2.2 _ _ (hg.2 r x hx)⟩

variable (F)

/-- Restriction of the coefficient algebra and point to the original prism
turns the representing property into a lifting property over the scalar map. -/
theorem transfer (M : Model p v) {D : CommAlgCat.{u} S} (Z : RelativeMark p Y D)
    (t : I → D) (ht : ∀ i, Ideal.Quotient.mk _ (t i) = Z.mark (F.u (v i))) :
    ∃! f : M.ring →+* D, F.Over M.point Z f ∧ ∀ i, f (M.x i) = t i := by
  let c := (algebraMap S D).comp b
  let := c.toAlgebra
  let D' := CommAlgCat.of T D
  have hk : K.map (algebraMap S D) = H.map c := by rw [← F.ideal, Ideal.map_map]
  let e := Ideal.quotEquivOfEq hk
  let Z' : RelativeMark p R D' :=
    { delta := Z.delta
      prism := Z.prism
      bounded := Z.bounded
      ideal_eq := Z.ideal_eq.trans hk
      delta_base := fun a => (Z.delta_base (b a)).trans (congrArg (algebraMap S D) (F.delta.map_delta a).symm)
      mark := e.toRingHom.comp (Z.mark.comp F.u)
      over_base := fun a => by
        dsimp only [RingHom.comp_apply]
        rw [F.coeff, Z.over_base]
        rfl }
  have ht' (i) : Ideal.Quotient.mk _ (t i) = Z'.mark (v i) := congrArg e (ht i)
  obtain ⟨f, ⟨hf, hfx⟩, hu⟩ := M.universal D' Z' t ht'
  refine ⟨f.hom.toRingHom, ⟨⟨f.hom.commutes, hf.1,
    fun r x hx => e.injective (hf.2 r x hx)⟩, hfx⟩, ?_⟩
  rintro g ⟨⟨hg, hδ, hm⟩, hgx⟩
  let g' : M.ring ⟶ D' := CommAlgCat.ofHom { g with commutes' := hg }
  have he : g' = f := hu g' ⟨⟨hδ, fun r x hx => congrArg e (hm r x hx)⟩, hgx⟩
  exact congrArg (fun k : M.ring ⟶ D' => k.hom.toRingHom) he

private theorem image_le {C : CommAlgCat.{u} T} {D : CommAlgCat.{u} S}
    (i : C →+* D) (hi : ∀ t, i (algebraMap T C t) = algebraMap S D (b t))
    (he : H.map b = K) : H.map (algebraMap T C) ≤ (K.map (algebraMap S D)).comap i := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
    show i.comp (algebraMap T C) = (algebraMap S D).comp b from RingHom.ext hi,
    ← Ideal.map_map, he]

/-- The canonical point on a base changed algebra, induced by its map from
the original model. -/
theorem point {C : CommAlgCat.{u} T} (X : RelativeMark p R C) (D : CommAlgCat.{u} S)
    [d : DeltaRing p.val D] (P : Prism p.val D) (hP : P.IsBounded)
    (hI : P.ideal = K.map (algebraMap S D)) (hD : IsDeltaMap p.val (algebraMap S D))
    (i : C →+* D) (hi : ∀ t, i (algebraMap T C t) = algebraMap S D (b t))
    (hδ : ∀ x, i (X.delta.delta x) = d.delta (i x)) :
    ∃ Z : RelativeMark p Y D, Z.delta = d ∧ F.Over X Z i := by
  let L := K.map (algebraMap S D)
  let j := Ideal.quotientMap L i (image_le (C := C) (D := D) i hi F.ideal)
  let c := Ideal.quotientMap L (algebraMap S D) Ideal.le_comap_map
  let m := j.comp X.mark
  have hm (t) : m (algebraMap (T ⧸ H) R (Ideal.Quotient.mk H t)) =
      c (Ideal.Quotient.mk K (b t)) := by
    dsimp only [m, RingHom.comp_apply]
    rw [X.over_base]
    exact congrArg (Ideal.Quotient.mk L) (hi t)
  obtain ⟨f, ⟨hc, hf⟩, _⟩ := F.extend _ c m hm
  let Z : RelativeMark p Y D :=
    ⟨d, P, hP, hI, fun x => (hD.map_delta x).symm, f, fun a => hc _⟩
  refine ⟨Z, rfl, hi, hδ, fun r x hx => ?_⟩
  exact (hf r).trans (congrArg j hx)

/-- An S-algebra map preserves the extended point if it agrees on the
original point. -/
theorem descend {C : CommAlgCat.{u} T} {D E : CommAlgCat.{u} S}
    {X : RelativeMark p R C} {Z : RelativeMark p Y D} {W : RelativeMark p Y E}
    {i : C →+* D} (hi : F.Over X Z i) (f : D ⟶ E)
    (hd : ∀ x, f.hom (Z.delta.delta x) = W.delta.delta (f.hom x))
    (hf : F.Over X W (f.hom.toRingHom.comp i)) : Respects Z W f := by
  let L := K.map (algebraMap S E)
  let c := Ideal.quotientMap L (algebraMap S E) Ideal.le_comap_map
  have hk : K.map (algebraMap S D) ≤ L.comap f.hom.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    exact (Ideal.map_map _ _).trans_le
      (congrArg (fun g => K.map g) f.hom.comp_algebraMap).le
  let j := Ideal.quotientMap L f.hom.toRingHom hk
  have hc (a) : W.mark (algebraMap (S ⧸ K) Y a) = c a := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact W.over_base s
  have hm (t) : (W.mark.comp F.u) (algebraMap (T ⧸ H) R (Ideal.Quotient.mk H t)) =
      c (Ideal.Quotient.mk K (b t)) := by rw [RingHom.comp_apply, F.coeff, hc]
  have h : W.mark = j.comp Z.mark := by
    apply (F.extend _ c _ hm).unique ⟨hc, fun _ => rfl⟩
    constructor
    · intro a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [RingHom.comp_apply, Z.over_base]
      exact congrArg (Ideal.Quotient.mk L) (f.hom.commutes s)
    · intro r
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.mark r)
      exact (congrArg j (hi.2.2 r x hx.symm)).trans (hf.2.2 r x hx.symm).symm
  exact ⟨hd, fun r x hx => (RingHom.congr_fun h r).trans (congrArg j hx)⟩

end Change
end Masullo.ADIV.Interpolation.CrystallinePullback
