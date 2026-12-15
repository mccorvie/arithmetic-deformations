module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Direct
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import Masullo.GeneralBases.Sec6_Imports

/-! # Projection of crystalline forms for the explicit direct image

Specialize the two-face argument of GB Sec6 (Proposition 6.3.3) to
the right Kan extension on sheaves. We use the kernels and the units
of the derived functor as in GB, retaining the explicit extension
of complexes by zero. Sec6 keeps these steps private.
-/

noncomputable section
namespace Masullo.GlobalCris.ADIVComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u
variable {H : Situation.{u}}
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology H.X.carrier
open Masullo.ADIV.CoefficientReduction
attribute [local instance] closedPush_right closedPush_inj
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance] HasDerivedCategory.standard hasModuleSheafify hasZariskiModuleSheafify
  enoughModuleInjectives enoughZariskiModuleInjectives

/-- Regard a nonnegative complex as a bounded-below derived object. -/
@[expose] public def extendPlus (C : Type*) [Category* C] [Abelian C] :
    CochainComplex C ℕ ⥤ DerivedCategory.Plus C :=
  (CochainComplex.plus C).lift (ComplexShape.embeddingUpNat.extendFunctor C)
    (fun K ↦ ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩) ⋙ DerivedCategory.Plus.Q


attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- On an acyclic complex the bounded-below derived unit is invertible. -/
public theorem derivedUnit_of_acyclic {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (G : C ⥤ D) [G.Additive]
    (K : CochainComplex.Plus C) (h : ∀ i, G.rightAcyclic (K.obj.X i)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  let β := G.mapCochainComplexPlusDerivedUnit
  have hβ : G.rightDerivedFunctorPlus.IsRightDerivedFunctor β (CochainComplex.Plus.quasiIso C) :=
    (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus G).isRightDerivedFunctor_of_isIso
      β fun I ↦ by
        let J := (CochainComplex.Plus.localizerMorphism C).functor.obj I
        have : IsIso (G.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj J)) :=
          inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnith.app
            ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj
              ((HomotopyCategory.Plus.quotient (InjectiveObject C)).obj I))))
        change IsIso (β.app J)
        simp only [β, Functor.mapCochainComplexPlusDerivedUnit_app]
        infer_instance
  let e := Functor.rightDerivedUnique _ _ β G.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  have hK : IsIso (G.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K)) :=
    Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G _ h
  have : IsIso (β.app K) := by
    simp only [β, Functor.mapCochainComplexPlusDerivedUnit_app]
    infer_instance
  have he : β.app K ≫ e.hom.app (DerivedCategory.Plus.Q.obj K) = G.rightDerivedFunctorPlusUnit.app K :=
    Functor.rightDerivedNatTrans_app _ _ β G.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso C) (𝟙 _) K |>.trans (Category.id_comp _)
  rw [← he]
  infer_instance


section
open HomologicalComplex Pretriangulated

variable {V A : Type*} [Category* V] [Abelian V] [Category* A] [Abelian A]

local notation "emb" => ComplexShape.embeddingUpNat

private theorem extend_shortExact (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) :
    (S.map ((emb).extendFunctor V)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  cases i with
  | ofNat n =>
    let e := (emb).extendFunctorCompEvalIso V (i := n) (i' := (n : ℤ)) rfl
    exact (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm)).2
        ((shortExact_iff_degreewise_shortExact S).1 h n)
  | negSucc n =>
    have hz (K : CochainComplex V ℕ) : IsZero ((K.extend emb).X (.negSucc n)) :=
      K.isZero_extend_X emb _ (fun j ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ⟨fun _ _ _ ↦ (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ (hz S.X₃).eq_of_src _ _⟩
/-- The higher forms are killed by the underived functor and acyclic
for it. Both assertions are degreewise, including the zero terms. -/
private def KilledTerms [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) : Prop :=
  ∀ i, G.rightAcyclic ((K.extend emb).X i) ∧ IsZero (G.obj ((K.extend emb).X i))

private theorem killed_terms_zero [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (K : CochainComplex V ℕ) (h : KilledTerms G K) :
    IsZero (G.rightDerivedFunctorPlus.obj ((extendPlus V).obj K)) := by
  let B : CochainComplex.Plus V := ⟨K.extend emb, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩⟩
  have := derivedUnit_of_acyclic G B (fun i ↦ (h i).1)
  have hz : IsZero (G.mapCochainComplexPlus.obj B) := by
    rw [IsZero.iff_id_eq_zero]
    apply (CochainComplex.plus A).ι.map_injective
    exact HomologicalComplex.hom_ext _ _ (fun i ↦ (h i).2.eq_of_src _ _)
  exact (DerivedCategory.Plus.Q.map_isZero hz).of_iso
    (asIso (G.rightDerivedFunctorPlusUnit.app B)).symm

/-- The projection away from a complex of acyclic terms with zero
ordinary image becomes invertible after deriving. -/
private theorem derived_projection [EnoughInjectives V] (G : V ⥤ A) [G.Additive]
    (S : ShortComplex (CochainComplex V ℕ)) (h : S.ShortExact) (hz : KilledTerms G S.X₁) :
    IsIso ((extendPlus V ⋙ G.rightDerivedFunctorPlus).map S.g) := by
  let T := extendPlus V
  let j := DerivedCategory.Plus.ι (C := V)
  let δ : j.obj (T.obj S.X₃) ⟶ (j.obj (T.obj S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.triangleOfSESδ (extend_shortExact S h)
  let e := (j.commShiftIso (1 : ℤ)).app (T.obj S.X₁)
  let b : T.obj S.X₃ ⟶ (T.obj S.X₁)⟦(1 : ℤ)⟧ := j.preimage (δ ≫ e.inv)
  let t := Triangle.mk (T.map S.f) (T.map S.g) b
  have ht : t ∈ distTriang (DerivedCategory.Plus V) := by
    apply (j.map_distinguished_iff t).1
    refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (extend_shortExact S h)) _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (j.map (j.preimage (δ ≫ e.inv)) ≫ e.hom) ≫
        (shiftFunctor _ (1 : ℤ)).map (𝟙 (j.obj (T.obj S.X₁))) = 𝟙 _ ≫ δ
      rw [CategoryTheory.Functor.map_id]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      have he : j.map b = δ ≫ e.inv := j.map_preimage _
      exact (congrArg (· ≫ e.hom) he).trans ((Category.assoc _ _ _).trans
        ((congrArg (δ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
  let P := G.rightDerivedFunctorPlus
  exact (Triangle.isZero₁_iff_isIso₂ _ (P.map_distinguished _ ht)).1 (killed_terms_zero G S.X₁ hz)

end

section
variable {V : Type*} [Category* V] [Abelian V]
open HomologicalComplex

private theorem projection_kernel {K : CochainComplex V ℕ} {M : V}
    (p : K ⟶ (CochainComplex.single₀ V).obj M) (hp : IsIso (p.f 0)) :
    let B := kernel p
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact ∧
      ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
        (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat)) := by
  intro B
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have : Epi p := by
    apply epi_of_epi_f
    rintro (_ | n)
    · infer_instance
    · exact ⟨fun _ _ _ ↦ (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _⟩
  have hs : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p)) (inferInstanceAs (Mono (kernel.ι p)))
      (inferInstanceAs (Epi p))
  refine ⟨hs, fun i ↦ ?_⟩
  cases i with
  | negSucc n =>
    exact ⟨fun _ ↦ B.isZero_extend_X ComplexShape.embeddingUpNat _ (fun a ↦ by
      simp only [ComplexShape.embeddingUpNat_f]
      omega), fun h ↦ by omega⟩
  | ofNat n =>
    let e := (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso V
      (i := n) (i' := (n : ℤ)) rfl).app B
    have hn := (shortExact_iff_degreewise_shortExact S).1 hs n
    cases n with
    | zero => exact ⟨fun _ ↦ (hn.isIso_g_iff.mp hp).of_iso e, fun h ↦ by change (0 : ℤ) < 0 at h; omega⟩
    | succ n =>
      have hi : IsIso ((kernel.ι p).f (n+1)) :=
        hn.isIso_f_iff.mpr (isZero_single_obj_X upN 0 M (n+1) (Nat.succ_ne_zero n))
      exact ⟨fun h ↦ by change ((n + 1 : ℕ) : ℤ) ≤ 0 at h; omega, fun _ ↦ ⟨e ≪≫ asIso ((kernel.ι p).f (n+1))⟩⟩

end
section
private theorem positive_kernel_killed {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] (P : V ⥤ W) [P.Additive]
    [PreservesFiniteLimits P] (K : CochainComplex V ℕ)
    (hK : ∀ k : ℕ, 0 < k → ∀ j : ℕ, IsZero ((P.rightDerived j).obj (K.X k)))
    (B : CochainComplex V ℕ)
    (h : ∀ i : ℤ, let X := (B.extend ComplexShape.embeddingUpNat).X i
      (i ≤ 0 → IsZero X) ∧ (0 < i → Nonempty (X ≅ K.X i.toNat))) :
    KilledTerms P B := by
  intro n
  let Y := (B.extend ComplexShape.embeddingUpNat).X n
  have hz (j : ℕ) : IsZero ((P.rightDerived j).obj Y) := by
    rcases le_or_gt n 0 with hn | hn
    · have hY : IsZero Y := (h n).1 hn
      have := hY.injective
      cases j with
      | zero => exact (P.map_isZero hY).of_iso (P.rightDerivedZeroIsoSelf.app Y)
      | succ j => exact P.isZero_rightDerived_obj_injective_succ j Y
    · obtain ⟨e⟩ := (h n).2 hn
      exact (hK n.toNat (by omega) j).of_iso ((P.rightDerived j).mapIso e)
  exact ⟨(Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat P Y).2 (fun j _ ↦ hz j),
    (hz 0).of_iso (P.rightDerivedZeroIsoSelf.app Y).symm⟩

end


section
open BasisComplex
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]

private def emptyWedge (F : Crystal H) (T : Object H) :
    ((coefficients H).obj F).obj (op T) ≃+ (value F T).X 0 :=
  (degree_zero F T).choose.symm

private theorem emptyWedge_apply (F : Crystal H) (T : Object H) m (z : Fin 0 → T.D.B) :
    emptyWedge F T m = form F T 0 m z :=
  (degree_zero F T).choose.symm_apply_eq.mpr ((degree_zero F T).choose_spec m z).symm

private def linearDegreeZeroIso {E : Embedding H} {D : TensorTower E} {F : Crystal H}
    (L : LinearRealization D F) : L.sheaf ≅ (linear F).X 0 := by
  let a := L.laws.coefficient.choose
  have ha := L.laws.coefficient.choose_spec
  let e (T : (Object H)ᵒᵖ) :
      L.sheaf.obj.obj T ≃ₗ[Γ(H.S.scheme, ⊤)] ((linear F).X 0).obj.obj T :=
    { toAddEquiv := (a T.unop).trans ((emptyWedge F T.unop).trans (linearRead F T.unop 0))
      map_smul' := fun r m ↦ by
        let z : Fin 0 → T.unop.D.B := Fin.elim0
        change linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop (r • m))) =
          r • linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop m))
        rw [emptyWedge_apply F T.unop _ z, emptyWedge_apply F T.unop _ z, ha.2]
        exact linearRead_scalar F T.unop 0 r _ _ }
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun T ↦ (e T).toModuleIso) ?_)
  intro T U f
  apply ModuleCat.hom_ext
  ext m
  let z : Fin 0 → T.unop.D.B := Fin.elim0
  change linearRead F U.unop 0 (emptyWedge F U.unop (a U.unop (L.sheaf.obj.map f m))) =
    ((linear F).X 0).obj.map f (linearRead F T.unop 0 (emptyWedge F T.unop (a T.unop m)))
  have he := ha.1 U.unop T.unop f.unop m
  rw [Quiver.Hom.op_unop] at he
  erw [he, emptyWedge_apply F T.unop _ z, emptyWedge_apply F U.unop _ (f.unop.ring ∘ z)]
  exact (linearRead_restrict F f.unop 0 _ _).symm

private theorem direct_face_eq
    (M N : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))
    (q : (FirstOrder.jet H).op ⋙ M.obj ⟶ N.obj) (a b : M ⟶ N)
    (ha : a.hom = Functor.whiskerRight (NatTrans.op (FirstOrder.projection H .left)) M.obj ≫ q)
    (hb : b.hom = Functor.whiskerRight (NatTrans.op (FirstOrder.projection H .right)) M.obj ≫ q) :
    (closedPush H).map a = (closedPush H).map b := by
  let adj := closedAdj H
  apply (adj.homEquiv ((closedPush H).obj M) N).symm.injective
  rw [← Category.id_comp ((closedPush H).map a), ← Category.id_comp ((closedPush H).map b),
    adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
  let G := (closedOpen H).op ⋙ ((closedPush H).obj M).obj
  let e := sheafificationAdjunction (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
  apply (e.homEquiv G N).injective
  erw [e.homEquiv_naturality_right, e.homEquiv_naturality_right]
  let t := e.homEquiv G M ((adj.homEquiv _ _).symm (𝟙 ((closedPush H).obj M)))
  change t ≫ a.hom = t ≫ b.hom
  rw [ha, hb, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ q)
  apply NatTrans.ext
  funext X
  have hi : (closedOpen H).map (FirstOrder.face X.unop .left) =
      (closedOpen H).map (FirstOrder.face X.unop .right) := Subsingleton.elim _ _
  have hg : G.map (FirstOrder.face X.unop .left).op = G.map (FirstOrder.face X.unop .right).op :=
    congrArg (fun f : (closedOpen H).obj (FirstOrder.obj X.unop) ⟶ (closedOpen H).obj X.unop ↦
      ((closedPush H).obj M).obj.map f.op) hi
  exact (t.naturality (FirstOrder.face X.unop .left).op).symm.trans
    ((congrArg (· ≫ t.app (op (FirstOrder.obj X.unop))) hg).trans
      (t.naturality (FirstOrder.face X.unop .right).op))

/-- Paper: GB Proposition 6.3.3, p. 41. The same two faces are equal
after direct image because they fix the closed open. -/
private theorem linear_positive_forms (F : Crystal H) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    let P := (closedPush H)
    IsZero ((P.rightDerived j).obj ((linear F).X k)) := by
  intro P
  have := FirstOrder.cocontinuous H
  obtain ⟨r, hl, hr⟩ := FirstOrder.linear_faces F k hk
  let I := injectiveResolution ((linear F).X k)
  apply (I.isoRightDerivedObj P j).isZero_iff.2
  exact FirstOrder.derived_vanishing_of_faces (FirstOrder.jet H)
    (FirstOrder.projection H .left) (FirstOrder.projection H .right) r hl hr P direct_face_eq I j

end

/-- Paper: GB Proposition 6.3.3, p. 41. After direct image the projection
of the crystalline forms to their degree zero term gives an isomorphism
with the derived image of the actual linear coefficient sheaf. -/
public theorem projected [Smooth H.f] {D : TensorTower (selfEmbedding H)} {F : Crystal H}
    (L : LinearRealization D F) :
    let P := (closedPush H).rightDerivedFunctorPlus
    Nonempty (P.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅
      P.obj ((extendPlus _).obj (BasisComplex.linear F))) := by
  intro P
  let e := linearDegreeZeroIso L
  let p := (CochainComplex.toSingle₀Equiv _ _).symm e.inv
  have hp : IsIso (p.f 0) := by
    dsimp only [p]
    rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
    infer_instance
  obtain ⟨hs,hb⟩ := projection_kernel p hp
  have hk := positive_kernel_killed (closedPush H) (BasisComplex.linear F)
    (linear_positive_forms F) _ hb
  have hi := derived_projection _ _ hs hk
  let j : (extendPlus _).obj ((CochainComplex.single₀ _).obj L.sheaf) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf :=
    DerivedCategory.Plus.ι.preimageIso (DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat L.sheaf 0 (0 : ℤ) rfl))
  exact ⟨P.mapIso j.symm ≪≫ (asIso ((extendPlus _ ⋙ P).map p)).symm⟩

end Masullo.GlobalCris.ADIVComparison
