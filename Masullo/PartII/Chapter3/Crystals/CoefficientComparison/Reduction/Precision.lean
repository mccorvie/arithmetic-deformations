module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
public import StacksFrontier.Homology.CompositeCollapse
import Masullo.PartII.Chapter1.Adams.DiagonalFibre_Imports
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Category.GaloisConnection

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. Derived limits of the actual two-parameter
coefficient diagrams. The arguments on flat restriction to abelian groups
and on torsion freeness below adapt the private proofs for the unit in Sec3a. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ

/-- Torsion freeness lifts from the quotient by the regular ideal using
separatedness. This uses only the given normalization. -/
theorem normalized_torsion_free {A : Type*} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) : IsAddTorsionFree A := by
  let : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  constructor
  intro n hn x y _ hxy
  apply sub_eq_zero.mp
  have hz : n • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hdetect (z : A) (hz : n • z = 0) : z ∈ G.I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (nsmul_eq_zero_iff_right hn).mp
    rw [← map_nsmul, hz, map_zero]
  rcases N.principal with hI | ⟨t, ht, hI⟩
  · exact Ideal.mem_bot.mp (hI ▸ hdetect _ hz)
  apply N.complete.toIsHausdorff.haus (x - y)
  have hpow (m : ℕ) : x - y ∈ G.I ^ m := by
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
      obtain ⟨w, hw⟩ := ih
      have hw0 : n • w = 0 := by
        apply (ht.pow m).mul_left_eq_zero_iff.mp
        rwa [nsmul_eq_mul, mul_left_comm, ← hw, ← nsmul_eq_mul]
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hI ▸ hdetect _ hw0)
      exact ⟨v, by rw [hw, hv, pow_succ, mul_assoc]⟩
  intro m
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hpow m

section
variable {A : Type u} [CommRing A]
local notation "Fgt" => (forget₂ (ModuleCat A) AddCommGrpCat)

/-- Forgetting to abelian groups on towers preserves injectives since
extension of scalars from the integers is exact for this base. -/
theorem forgetTower_preservesInjectives [IsAddTorsionFree A] :
    ((Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt).PreservesInjectiveObjects := by
  let ext := ModuleCat.extendScalars.{0, u, u} (Int.castRingHom A)
  let e := (forget₂ (ModuleCat.{u} ℤ) Ab.{u}).asEquivalence
  let left := e.inverse ⋙ ext
  let : ext.PreservesMonomorphisms := ⟨fun f hf => by
    apply (ModuleCat.mono_iff_injective _).mpr
    let m : Module ℤ A := Module.compHom A (Int.castRingHom A)
    let : HasUniqueDiv A := ⟨fun _ hn _ _ h =>
      eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩
    have hm : AddCommGroup.toIntModule A = m := Subsingleton.elim _ _
    let : Module.IsTorsionFree ℤ A := Eq.mp (congrArg (fun M : Module ℤ A =>
      @Module.IsTorsionFree ℤ A _ _ M) hm)
      (Module.isTorsionFree_int_iff_hasUniqueDiv.mpr ‹HasUniqueDiv A›)
    let : Module.Flat ℤ A := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ‹Module.IsTorsionFree ℤ A›)
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.hom
      ((ModuleCat.mono_iff_injective f).mp hf)⟩
  let : left.PreservesMonomorphisms := inferInstanceAs ((e.inverse ⋙ ext).PreservesMonomorphisms)
  let adj : left ⊣ Fgt := e.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{u, 0, u} (Int.castRingHom A))
  let : ((Functor.whiskeringRight ℕᵒᵖ Ab.{u} (ModuleCat.{u} A)).obj left).PreservesMonomorphisms :=
    ⟨fun η _ => (NatTrans.mono_iff_mono_app _).mpr fun i => by
      have : Mono (η.app i) := (NatTrans.mono_iff_mono_app η).mp inferInstance i
      exact left.map_mono (η.app i)⟩
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adj.whiskerRight ℕᵒᵖ)

/-- The positive diagonal is initial, and restriction along it preserves
injectives. Its right adjoint on indices takes the maximum precision. -/
theorem precision_diagonal :
    ∃ (d : ℕᵒᵖ ⥤ Prec) (m : Prec ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) ∧
      ∀ k, d.obj k = (k.unop.succPNat, k.unop.succPNat) := by
  let l (n : ℕᵒᵈ) : Prec := ((OrderDual.ofDual n).succPNat, (OrderDual.ofDual n).succPNat)
  let r (p : Prec) : ℕᵒᵈ := OrderDual.toDual (max p.1.natPred p.2.natPred)
  have h : GaloisConnection l r := by
    intro n p
    change (p.1.val ≤ OrderDual.ofDual n + 1 ∧ p.2.val ≤ OrderDual.ofDual n + 1) ↔
      max p.1.natPred p.2.natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩, fun _ => rfl⟩

/-- Resolutions exist for the full two-parameter diagram category. -/
theorem precision_injectives (A : Type u) [CommRing A] :
    EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (Prec ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Prec ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence (Prec)).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Prec ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

/-- No higher limits remain for a surjective two-parameter diagram. -/
theorem precision_acyclic [IsAddTorsionFree A] (T : Prec ⥤ ModuleCat.{u} A)
    (hT : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) :
    letI := precision_injectives A
    let L := lim (J := Prec) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    ∀ n : ℕ, 0 < n → IsZero ((L.rightDerived n).obj T) := by
  intro L n hn
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := precision_injectives A
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨d, m, ⟨adj⟩, _⟩ := precision_diagonal
  have : d.Initial := Functor.initial_of_adjunction adj
  let W := (Functor.whiskeringLeft ℕᵒᵖ Prec (ModuleCat.{u} A)).obj d
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt
  let G := W ⋙ U
  let LA : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u} := lim
  have : U.PreservesInjectiveObjects := forgetTower_preservesInjectives
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (adj.whiskerLeft (ModuleCat.{u} A))
  have : G.PreservesInjectiveObjects := inferInstanceAs ((W ⋙ U).PreservesInjectiveObjects)
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ L := Functor.Initial.limIso d
  let α : G ⋙ LA ≅ L ⋙ Fgt :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso Fgt).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k Fgt
  have hML : ((G.obj T) ⋙ forget Ab.{u}).IsMittagLeffler :=
    Functor.isMittagLeffler_of_surjective _ (fun {_ _} g => hT (d.map g))
  have ha : IsZero ((LA.rightDerived n).obj (G.obj T)) :=
    Rlim.acyclic_lim_of_isMittagLeffler _ hML n hn
  let β := (Functor.rightDerivedIsoOfNatIso α n).app T
  let comp := (L.rightDerivedCompIso Fgt n).app T
  let pre := G.rightDerivedCompIsoOfPreservesInjectiveObjects LA T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (Fgt).map_injective
  exact (ha.of_iso (comp.symm ≪≫ β.symm ≪≫ pre)).eq_of_src _ _

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}

/-- The diagram of whole-chart sections of the given coefficient sheaf,
with both precision indices retained. -/
@[expose] def coefficientTower (H : CoefficientSheaf F)
    (C : DiagonalChart f) (a : SimplexCategory) : Prec ⥤ ModuleCat.{u} A :=
  let d : Prec ⥤ PrecisionIndex f :=
    { obj := fun p => ((C, a), p)
      map := fun g => ((𝟙 C, 𝟙 a), g)
      map_id := fun _ => rfl
      map_comp := fun _ _ => by
        exact Prod.ext (Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm) rfl }
  d ⋙ CoverCharts.chart f N ⋙ H.sheaf.obj

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For any resolution of the actual
two-precision coefficient diagram, the augmentation from the ordinary
limit in degree zero is a quasi-isomorphism. -/
theorem coefficient_precision_derived_limit (H : CoefficientSheaf F)
    (C : DiagonalChart f) (a : SimplexCategory) :
    let T := coefficientTower H C a
    let L := lim (J := Prec) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    Nonempty (InjectiveResolution T) ∧ ∀ I : InjectiveResolution T,
      QuasiIso (Stacks.RightDerivedComp.mapι L I) := by
  intro T L
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := precision_injectives A
  have : IsAddTorsionFree A := normalized_torsion_free N
  refine ⟨⟨InjectiveResolution.of T⟩, fun I => Stacks.RightDerivedComp.quasiIso_mapι L I ?_⟩
  exact precision_acyclic T (fun {_ _} g => coefficient_precision_surjective H C a g)

end

end Masullo.ADIV.CoefficientReduction
