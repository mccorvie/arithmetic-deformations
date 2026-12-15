module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeComparison
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeBockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete I.3.1.3.1, p. 76. Transport of the natural comparison
to the original envelope at prime powers. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.Original

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat


local notation "N" => (ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

/-- At a prime power the comparison on raw nerve models is natural even
before passing to the derived category. -/
def prime_fibre_iso (ν : Enlargement) {m : ℕ} [NeZero m] (hm : IsPrimePow m) :
    N ⋙ G[m] ≅ NaturalEta.nerve ν ⋙ G[m] := by
  let u := Functor.whiskerRight (extended ν) G[m]
  have hu (A : SmoothZ) : IsIso (u.app A) := prime_fibre ν A hm
  have : IsIso u := NatIso.isIso_of_isIso_app u
  exact asIso u

private theorem lift_square {R : Type} [CommRing R] (t : R)
    {X Y Z T : CochainComplex (ModuleCat.{0} R) ℤ}
    (x : ∀ i, IsSMulRegular (X.X i) t) (y : ∀ i, IsSMulRegular (Y.X i) t)
    (z : ∀ i, IsSMulRegular (Z.X i) t) (w : ∀ i, IsSMulRegular (T.X i) t)
    (f : X ⟶ Y) (g : Z ⟶ T) (u : X ⟶ Z) (v : Y ⟶ T)
    (hf : f ≫ v = u ≫ g)
    (p : decalage t Z z ⟶ decalage t T w)
    (hp : ∀ i (a : decalageCycles t Z i),
       ((p.f i).hom a : decalageCycles t T i).val = (g.f i).hom a.val) :
    NaturalEta.lift t x y f ≫ NaturalEta.lift t y w v =
      NaturalEta.lift t x z u ≫ p := by
  ext i a
  apply Subtype.ext
  change (((NaturalEta.lift t y w v).f i).hom
    (((NaturalEta.lift t x y f).f i).hom a) : decalageCycles t T i).val =
    ((p.f i).hom (((NaturalEta.lift t x z u).f i).hom a) : decalageCycles t T i).val
  refine (NaturalEta.lift_val t y w v i _).trans (Eq.trans ?_ (hp i _).symm)
  refine (congrArg (v.f i).hom (NaturalEta.lift_val t x y f i a)).trans ?_
  refine Eq.trans ?_ (congrArg (g.f i).hom (NaturalEta.lift_val t x z u i a)).symm
  exact congrArg (fun q : X ⟶ T => (q.f i).hom a.val) hf

private theorem restrict_cycles {R : Type} [CommRing R] {s t a : R} (h : t = s * a)
    {X : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ} (x : decalageCycles t X i) :
    ∃ y : decalageCycles s X i, y.val = x.val := by
  obtain ⟨z, hz⟩ := (mem_decalageCycles_iff t X i _).mp x.property
  refine ⟨⟨x.val, (mem_decalageCycles_iff s X i _).mpr ⟨a • z, ?_⟩⟩, rfl⟩
  rw [← mul_smul, ← h, hz]

private theorem of_iso {k : Type} [CommRing k] {X Y : CochainComplex (ModuleCat.{0} k) ℤ}
    (a : X ⟶ Y) (h : IsIso a) : QuasiIso a := by infer_instance


private theorem across {C : Type*} [Category* C]
    {X Y V W A B : C} (f : X ⟶ Y) (g : V ⟶ W) (u : X ⟶ V) (v : Y ⟶ W)
    (i : A ≅ V) (j : B ≅ W) (p : A ⟶ B)
    (h : f ≫ v = u ≫ g) (e : p ≫ j.hom = i.hom ≫ g) :
    f ≫ (v ≫ j.inv) = (u ≫ i.inv) ≫ p := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e, Iso.inv_hom_id_assoc, h]

local notation "reg[" A "," hm "," hc "]" =>
  (habiro_nerve_regular A (IsPrimePow.one_lt hm) hc)

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. The specialized original décalage
maps naturally by quasi-isomorphisms to a nonnegative model K. This model
computes each choice of completed derived fibre and compares with the
ordinary de Rham functor on smooth rings and after étale descent. -/
theorem prime_natural {m : ℕ} [NeZero m] (hm : IsPrimePow m)
    {c : S} (hc : IsCyclOrQInt m c) :
    let k := CyclotomicField m ℚ
    let t := t[c]
    let G := G[m]
    ∃ (K D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (φ : ∀ A, G.obj (decalage t E[A] reg[A,hm,hc]) ⟶ (K.obj A).extend upN)
      (ω : ∀ A, D.obj A ≅ deRhamComplexOver k A) (l : K ⟶ W) (r : D ⟶ W),
      (∀ A, QuasiIso (φ A)) ∧
      (∀ (A : SmoothZ) C L, IsCyclotomicCompletion (derivedTotal habiroData A) C →
        IsLEta t C L → Nonempty (DerivedCategory.Q.obj ((K.obj A).extend upN) ≅
          derivedBaseChange (zetaHom m) L)) ∧
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        G.map (NaturalEta.lift t reg[A,hm,hc] reg[B,hm,hc] ((N).map f)) ≫ φ B =
          φ A ≫ extendMap (K.map f) upN ∧
        ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
          v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
            (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
            g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) ∧
      (∃ a : S, c = cycl m * a ∧ evalZeta m a ≠ 0 ∧
        ∀ A : SmoothZ,
          let t₀ := t[cycl m]
          let Z := bockstein t₀ E[A] reg[A,hm,Or.inl rfl]
          ∃ (γ : (W.obj A).extend upN ≅ G.obj Z)
            (β : (deRhamComplexOver k A).extend upN ≅ G.obj Z),
            extendMap (r.app A) upN ≫ γ.hom = extendMap (ω A).hom upN ≫ β.hom ∧
            let π := φ A ≫ extendMap (l.app A) upN ≫ γ.hom
            ∀ (n : ℕ) (x : decalageCycles t E[A] n),
              ∃ y : decalageCycles t₀ E[A] n, y.val = x.val ∧
                π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
                  (evalZeta m a ^ n) ⊗ₜ[Habiro,zetaHom m]
                    (Submodule.Quotient.mk (p := bocksteinRel t₀ E[A] n) y)) ∧
      ∀ Y : Descent.smoothSchemes.FullSubcategory,
        Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y D) := by
  intro k t G
  have hc' : c = qInt m ∨ 1 < m ∧ c = cycl m :=
    hc.elim (fun h => Or.inr ⟨hm.one_lt, h⟩) Or.inl
  obtain ⟨reg, K, D, W, κ, ω, l, r, -, h₂, h₃, h₄, h₅⟩ := rational_natural .ord m hc'
  let b (A : SmoothZ) := NaturalEta.lift t reg[A,hm,hc] (reg A) ((extended .ord).app A)
  let φ (A : SmoothZ) := G.map (b A) ≫ (κ A).inv
  have q (A : SmoothZ) : QuasiIso (φ A) := by
    have : QuasiIso (G.map (b A)) := prime_eta .ord A hm hc
    unfold φ
    infer_instance
  refine ⟨K, D, W, φ, ω, l, r, q, ?_, ?_, h₃, ?_, h₅⟩
  · intro A C L hC hL
    obtain ⟨e⟩ := habiro_rational_natural_derived A hm.one_lt hc C L hC hL
    have h : IsIso (DerivedCategory.Q.map (φ A)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (q A)
    exact ⟨(asIso (DerivedCategory.Q.map (φ A))).symm ≪≫ e⟩
  · intro A B f
    obtain ⟨u, hu, hκ, hv⟩ := h₂ f
    refine ⟨?_, hv⟩
    apply across _ (G.map u) (G.map (b A)) (G.map (b B)) (κ A) (κ B) _ _ hκ
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (lift_square t reg[A,hm,hc] reg[B,hm,hc] (reg A) (reg B)
      ((N).map f) (nerveArrow .ord f) ((extended .ord).app A) ((extended .ord).app B)
      ((extended .ord).naturality f) u hu)

  · obtain ⟨a, ha, ha', hγ⟩ := h₄ hm.one_lt
    refine ⟨a, ha, ha', ?_⟩
    intro A
    obtain ⟨γ, hr, hπ⟩ := hγ A
    let u := (extended .ord).app A
    have hu : QuasiIso (G.map u) := of_iso _ (prime_fibre .ord A hm)
    let e := bocksteinIsoOfQuasiIso t[cycl m] reg[A,hm,Or.inl rfl]
      (nerve_regular .ord A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt) u hu
    refine ⟨γ ≪≫ e.symm, (beta_normalization .ord A hm.one_lt).choose ≪≫ e.symm, ?_, ?_⟩
    · simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hr]
    · intro π n x
      have hta : t = t[cycl m] * t[a] := by
        change t[c] = _
        rw [ha, map_mul]
      obtain ⟨y, hy⟩ := restrict_cycles hta x
      refine ⟨y, hy, ?_⟩
      obtain ⟨z, hz, ez⟩ := hπ n (((b A).f n).hom x)
      have hzy : z.val = u.f n y.val := by
        rw [hy]
        exact hz.trans (NaturalEta.lift_val t reg[A,hm,hc] (reg A) u n x)
      have he := bocksteinIsoOfQuasiIso_hom_tmul t[cycl m] reg[A,hm,Or.inl rfl]
        (nerve_regular .ord A hm.one_lt (Or.inl rfl)) (zetaHom m) (zetaHom_flat_factor hm.one_lt)
        u hu n (evalZeta m a ^ n) y z hzy
      have eq := congrArg (e.inv.f n).hom (ez.trans he.symm)
      have can := HomologicalComplex.congr_hom e.hom_inv_id (n : ℤ)
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at can
      refine Eq.trans ?_ (ConcreteCategory.congr_hom can _)
      exact eq

end Masullo.ADII.Hab.Original
