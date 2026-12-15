module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Beta
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.BetaSquare
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaProjection
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaFibre
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalEta
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalForms

/-! Complete, Part I, Chapter 3.

ADII 10.5.1. Natural comparison at cyclotomic points of order greater than one. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits

section RationalNatural

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings Simplicial
open _root_.Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "DR[" T "," A "]" => (deRhamComplexOver T A)

attribute [local instance] HasDerivedCategory.standard

open HomologicalComplex
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t₀[" m "]" => algebraMap S Habiro (cycl m)
local notation "kₘ[" m "]" => CyclotomicField m ℚ
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "Z[" ν "," A "," m "," hm "]" =>
  bockstein (algebraMap S Habiro (cycl m)) E[ν,A] (nerve_regular ν A hm (Or.inl rfl))

private theorem affine_leg {k : Type} [CommRing k]
    {K D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ}
    (p : ∀ A, (K.obj A).extend upN ⟶ (D.obj A).extend upN)
    (hp : ∀ A, QuasiIso (p A))
    (hn : ∀ {A B} (f : A ⟶ B), extendMap (K.map f) upN ≫ p B =
        p A ≫ extendMap (D.map f) upN) :
    ∃ l : K ⟶ D, ∀ A, QuasiIso (l.app A) ∧ extendMap (l.app A) upN = p A := by
  let F := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} k)
  let a (A : SmoothZ) := F.preimage (p A)
  have ha (A : SmoothZ) : F.map (a A) = p A := F.map_preimage _
  have nat {A B} (f : A ⟶ B) : K.map f ≫ a B = a A ≫ D.map f := by
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_comp, ha, ha]
    exact hn f
  refine ⟨⟨a, fun _ _ f => nat f⟩, fun A => ⟨?_, ha A⟩⟩
  apply (quasiIso_extendMap_iff (a A) upN).mp
  change QuasiIso (F.map (a A))
  rw [ha]
  exact hp A

private theorem scalar_transport {R k : Type} [CommRing R] [CommRing k]
    (g : R →+* k) {M N : ModuleCat.{0} R}
    (u : (ModuleCat.extendScalars g).obj M ⟶ (ModuleCat.extendScalars g).obj N)
    (a : k) (x : M) (y : N)
    (e : u ((1 : k) ⊗ₜ[R,g] x) = (1 : k) ⊗ₜ[R,g] y) :
    u (a ⊗ₜ[R,g] x) = a ⊗ₜ[R,g] y := by
  have hx := ModuleCat.ExtendScalars.smul_tmul g (M := M) a 1 x
  have hy := ModuleCat.ExtendScalars.smul_tmul g (M := N) a 1 y
  rw [mul_one] at hx hy
  have he := congrArg (fun z : (ModuleCat.extendScalars g).obj N => a • z) e
  exact (congrArg u.hom hx.symm).trans ((map_smul u.hom a _).trans (he.trans hy))

private theorem normalized_square (ν : Enlargement) {m : ℕ} [NeZero m] (hm : 1 < m)
    {A B : SmoothZ} (f : A ⟶ B) (t : Habiro)
    (reg : ∀ A i, IsSMulRegular (E[ν,A].X i) t)
    (u : decalage t E[ν,A] (reg A) ⟶ decalage t E[ν,B] (reg B))
    (hu : ∀ i (x : decalageCycles t E[ν,A] i),
      ((u.f i).hom x : decalageCycles t E[ν,B] i).val = (nerveArrow ν f).f i x.val)
    (π : ∀ A, G[m].obj (decalage t E[ν,A] (reg A)) ⟶ G[m].obj Z[ν,A,m,hm])
    (a : kₘ[m])
    (hπ : ∀ A (n : ℕ) (x : decalageCycles t E[ν,A] n),
      ∃ y : decalageCycles t₀[m] E[ν,A] n, y.val = x.val ∧
        (π A).f n ((1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m] x) =
          (a ^ n) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel t₀[m] E[ν,A] n) y))
    (w : G[m].obj Z[ν,A,m,hm] ⟶ G[m].obj Z[ν,B,m,hm])
    (hw : ∀ (n : ℕ) (x : decalageCycles t₀[m] E[ν,A] n)
      (y : decalageCycles t₀[m] E[ν,B] n), y.val = (nerveArrow ν f).f n x.val →
      w.f n ((1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel t₀[m] E[ν,A] n) x)) =
        (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel t₀[m] E[ν,B] n) y))
    (hs : (G[m].obj (decalage t E[ν,A] (reg A))).IsStrictlySupported upN) :
    G[m].map u ≫ π B = π A ≫ w := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    obtain ⟨y, hy, ey⟩ := hπ A n x
    obtain ⟨z, hz, ez⟩ := hπ B n ((u.f n).hom x)
    have hzy : z.val = (nerveArrow ν f).f n y.val := by
      rw [hy]
      exact hz.trans (hu n x)
    have h := (congrArg (w.f n).hom ey).trans
      (scalar_transport (zetaHom m) (w.f n) (a ^ n) _ _ (hw n y z hzy))
    exact ez.trans h.symm
  · exact ((G[m].obj (decalage t E[ν,A] (reg A))).isZero_X_of_isStrictlySupported
      upN i (fun n e => hi ⟨n, e⟩)).eq_of_src _ _

private theorem transport_square {C : Type*} [Category* C]
    {A B I J D E V W : C} (κ : A ≅ I) (κ' : B ≅ J)
    (γ : D ≅ V) (γ' : E ≅ W)
    (f : A ⟶ B) (g : D ⟶ E) (u : I ⟶ J) (π : I ⟶ V) (π' : J ⟶ W)
    (hf : f ≫ κ'.hom = κ.hom ≫ u)
    (hπ : u ≫ π' = π ≫ γ.inv ≫ g ≫ γ'.hom) :
    f ≫ κ'.hom ≫ π' ≫ γ'.inv = (κ.hom ≫ π ≫ γ.inv) ≫ g := by
  rw [← Category.assoc, hf, Category.assoc, ← Category.assoc u, hπ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. For every cyclotomic point of order
greater than one the comparison is natural in the algebra, with the specified
normalization for either divisor and descent to all smooth schemes. -/
theorem rational_natural_higher (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hm : 1 < m)
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro c
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let up := ComplexShape.embeddingUpNat
    ∃ (reg : ∀ (A : SmoothZ) i, IsSMulRegular (E[ν,A].X i) t)
      (K D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (κ : ∀ A, (K.obj A).extend up ≅ G.obj (decalage t E[ν,A] (reg A)))
      (ω : ∀ A, D.obj A ≅ DR[k,A]) (l : K ⟶ W) (r : D ⟶ W),
      (∀ (A : SmoothZ) C L, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
        IsLEta t C L → Nonempty (DerivedCategory.Q.obj ((K.obj A).extend up) ≅
          derivedBaseChange (zetaHom m) L)) ∧
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∃ u : decalage t E[ν,A] (reg A) ⟶ decalage t E[ν,B] (reg B),
          (∀ i (x : decalageCycles t E[ν,A] i),
            ((u.f i).hom x : decalageCycles t E[ν,B] i).val = (nerveArrow ν f).f i x.val) ∧
          HomologicalComplex.extendMap (K.map f) up ≫ (κ B).hom = (κ A).hom ≫ G.map u ∧
          ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
                (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) ∧
      (∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        ∀ A : SmoothZ,
          let t₀ := algebraMap S Habiro (cycl m)
          let Z := bockstein t₀ E[ν,A] (nerve_regular ν A hm (Or.inl rfl))
          ∃ γ : (W.obj A).extend up ≅ G.obj Z,
            HomologicalComplex.extendMap (r.app A) up ≫ γ.hom =
              HomologicalComplex.extendMap (ω A).hom up ≫
                (beta_normalization ν A hm).choose.hom ∧
            let π := (κ A).inv ≫ HomologicalComplex.extendMap (l.app A) up ≫ γ.hom
            ∀ (n : ℕ) (x : decalageCycles t E[ν,A] n),
              ∃ y : decalageCycles t₀ E[ν,A] n, y.val = x.val ∧
                π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
                  (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
                    (Submodule.Quotient.mk (p := bocksteinRel t₀ E[ν,A] n) y)) ∧
      ∀ Y : Descent.smoothSchemes.FullSubcategory,
        Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y D) := by
  intro k t G up
  have hc' : IsCyclOrQInt m c := hc.elim Or.inr fun h => Or.inl h.2
  let reg := fun A => nerve_regular ν A hm hc'
  obtain ⟨K, κ, hK⟩ := NaturalEta.exists_K ν m t reg
  obtain ⟨D, ω, hD⟩ := NaturalForms.exists_D k
  obtain ⟨b, hb, hne, hproj⟩ := rational_eta_projection ν hm hc'
  choose π hπ hval using hproj
  let γ (A : SmoothZ) : (D.obj A).extend up ≅ G.obj Z[ν,A,m,hm] :=
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (ω A) ≪≫ (beta_normalization ν A hm).choose
  let p (A : SmoothZ) := (κ A).hom ≫ π A ≫ (γ A).inv
  have hp (A : SmoothZ) : QuasiIso (p A) := by
    unfold p
    infer_instance
  have hn {A B} (f : A ⟶ B) : extendMap (K.map f) up ≫ p B =
      p A ≫ extendMap (D.map f) up := by
    obtain ⟨u, hu, he⟩ := hK f
    refine transport_square (κ A) (κ B) (γ A) (γ B) _ _ _ (π A) (π B) he ?_
    refine normalized_square ν hm f t reg u hu π (evalZeta m b) hval _ ?_
      (isStrictlySupported_of_iso (κ A) up)
    let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
    have hw : (γ A).inv ≫ extendMap (D.map f) up ≫ (γ B).hom =
        (beta_normalization ν A hm).choose.inv ≫ extendMap v up ≫
          (beta_normalization ν B hm).choose.hom := by
      dsimp only [γ, v, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom]
      simp only [extendMap_comp, Category.assoc]
      rfl
    rw [hw]
    exact beta_normalization_natural ν hm f v (hD f)
  obtain ⟨l, hl⟩ := affine_leg p hp hn
  have hlegs (A) : QuasiIso (l.app A) ∧ QuasiIso ((𝟙 D : D ⟶ D).app A) :=
    ⟨(hl A).1, inferInstance⟩
  refine ⟨reg, K, D, D, κ, ω, l, 𝟙 D, ?_, ?_, hlegs, ?_,
    fun Y => Descent.etaleSections_of_zigzag Y l (𝟙 D) hlegs⟩
  · intro A C L hC hL
    obtain ⟨e⟩ := rational_natural_derived ν A hm hc' C L hC hL
    exact ⟨DerivedCategory.Q.mapIso (κ A) ≪≫ e⟩
  · intro A B f g v
    obtain ⟨u, hu, he⟩ := hK f
    exact ⟨u, hu, he, hD f⟩
  · intro hm'
    refine ⟨b, hb, hne, fun A => ⟨γ A, ?_, ?_⟩⟩
    · rw [NatTrans.id_app, extendMap_id, Category.id_comp]
      rfl
    · have h : (κ A).inv ≫ extendMap (l.app A) up ≫ (γ A).hom = π A := by
        rw [(hl A).2]
        simp only [p, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only
      rw [h]
      exact hval A

end RationalNatural

end Masullo.ADII.Hab
