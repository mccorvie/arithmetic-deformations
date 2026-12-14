module

public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Edges
public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Tests
public import Masullo.ArithmeticDeformations.IV.Sec4Examples_Crystal

/-! Comparison of the cocycle entries with logarithmic transport. -/

noncomputable section
namespace Masullo.ADIV.Torus
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth

open Module
variable {B : CrystalSpace.{0}} {C : DiagonalChart B.toBase}
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "V₀" => SimplexCategory.mk 0
local notation "V₁" => SimplexCategory.mk 1
local notation "V₂" => SimplexCategory.mk 2
local notation "p₀" => SimplexCategory.const V₀ V₁ 0
local notation "p₁" => SimplexCategory.const V₀ V₁ 1

variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
variable [hS : Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]
  {T U : Cris S} {x y : T.Bˣ} {t : (botDPRing (B.ring ⧸ B.prism.I))} {E : Crystal S}
  {u : Basis (Fin 2) T.B (E.value T)}

private theorem crystal_frame (g : T ⟶ U) (u : Basis (Fin 2) T.B (E.value T)) :
    ∃ z : Basis (Fin 2) U.B (E.value U), ∀ i, z i = res E g (u i) := by
  let adj := (ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv
    (E.value T) (E.value U)
  let k := adj.symm (E.obj.map g.op.op)
  have : IsIso k := E.property g
  obtain ⟨z,hz⟩ := pushBasis g.hom.toRingHom (asIso k) u
  exact ⟨z, fun i => (hz i).trans (congrArg (fun p => p (u i))
    (adj.apply_symm_apply (E.obj.map g.op.op)))⟩

private theorem compared (h : Transport t x y E u) (f g : T ⟶ U)
    (hU : U.B.dividedPowers.pdFiltration 2 = ⊥) {a b c d : U.B}
    (ha : res E f (u 0) = a • res E g (u 0) + c • res E g (u 1))
    (hb : res E f (u 1) = b • res E g (u 0) + d • res E g (u 1)) :
    a = 1 ∧ b = algebraMap (botDPRing (B.ring ⧸ B.prism.I)) U.B t * delta f g x ∧
      c = algebraMap (botDPRing (B.ring ⧸ B.prism.I)) U.B t * delta f g y := by
  obtain ⟨z,hz⟩ := crystal_frame (E := E) g u
  obtain ⟨hy,hx⟩ := h U f g hU
  rw [ha, ← hz, ← hz] at hy
  rw [hb, ← hz, ← hz] at hx
  have h₁ := two_eq z ((sub_eq_iff_eq_add'.mp hy).trans
    (congrArg (· + _) (one_smul U.B (z 0)).symm))
  have h₂ := two_eq z ((sub_eq_iff_eq_add.mp hx).trans
    (congrArg (_ + ·) (one_smul U.B (z 1)).symm))
  exact ⟨h₁.1,h₂.1,h₁.2⟩


/-- Evaluation of three matrix entries on square-zero lists. -/
@[expose] public def FirstOrder (t : (botDPRing (B.ring ⧸ B.prism.I))) (x y : T.Bˣ) (v : C.V → T.B) (a b c : R C V₁) : Prop :=
  ∀ (U : Cris S) [IsAddTorsionFree U.B] (f g : T ⟶ U),
    U.B.dividedPowers.pdFiltration 2 = ⊥ →
    ∃ α : R C V₁ →+* U.B,
      Values α (baseMap (B := B) U) ![fun j => g.hom (v j), fun j => f.hom (v j)] ∧
      α a = 1 ∧ α b = algebraMap (botDPRing (B.ring ⧸ B.prism.I)) U.B t * delta f g x ∧
      α c = algebraMap (botDPRing (B.ring ⧸ B.prism.I)) U.B t * delta f g y

private theorem face_scalar [IsAddTorsionFree U.B] {v : C.V → T.B}
    {w : Fin 2 → C.V → U.B} {α : R C V₀ →+* T.B} {γ : R C V₁ →+* U.B}
    (hα : Values α (baseMap (B := B) T) (fun _ => v))
    (hγ : Values γ (baseMap (B := B) U) w)
    (i : Fin 2) (q : T ⟶ U) (hi : w i = fun j => q.hom (v j)) :
    γ.comp (face C (SimplexCategory.const V₀ V₁ i)) = q.hom.toRingHom.comp α := by
  have hb : q.hom.toRingHom.comp (baseMap (B := B) T) = baseMap (B := B) U :=
    RingHom.ext fun z => q.hom.commutes _
  have h := hα.post q.hom.toRingHom
  rw [hb] at h
  have he := hγ.face (SimplexCategory.const V₀ V₁ i)
  change Values _ _ (fun _ => w i) at he
  rw [hi] at he
  exact he.unique h ((Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)).trans
    (fun _ hz => RingHom.mem_ker.mpr ((congrArg (algebraMap (botDPRing (B.ring ⧸ B.prism.I)) U.B)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero _))))


private def comparisonIso
    {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)}
    (D : AffineReduction (C := C) F ρ E) (s : FibreTest B C S ρ) :
    (ModuleCat.extendScalars s.scalar).obj (F.obj.obj (op s.site)) ≅ E.value s.tuple.thick :=
  D.val s

private def pointMap
    {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)}
    (D : AffineReduction (C := C) F ρ E) (s : FibreTest B C S ρ)
    (a : F.obj.obj (op s.site)) : E.value s.tuple.thick :=
  ((ModuleCat.extendRestrictScalarsAdj s.scalar).homEquiv _ _ (D.val s).hom) a

private theorem natural
    {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)}
    (D : AffineReduction (C := C) F ρ E) (s r : FibreTest B C S ρ)
    (p : r.site ⟶ s.site) (q : s.tuple.thick ⟶ r.tuple.thick)
    (he : r.scalar.comp ((O).map p.op).hom = q.hom.toRingHom.comp s.scalar)
    (a : F.obj.obj (op s.site)) :
    pointMap D r (F.obj.map p.op a) = E.obj.map q.op.op (pointMap D s a) := by
  cases B with
  | mk A G N X f =>
    cases A
    exact D.property s r p q he a

private theorem edge_frame
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (B.ring ⧸ B.prism.I)) S.R) = openScalars B.toBase C.U)
    (v : C.V → T.B) (hv : ∀ j, ρ (T.augmentation (v j)) = j.val)
    (F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization))
    (D : AffineReduction (C := C) F ρ E)
    (k : (C.pdEnvelope 0).object ⟶ T.B)
    (hk : IsFibreTest (B := B) (C := C) ρ ⟨V₀,2,4,T,k⟩)
    (ha : Values (C := C) (a := V₀) (FibreTest.scalar ⟨⟨V₀,2,4,T,k⟩,hk⟩)
      (baseMap (B := B) T) (fun _ => v))
    (z : Basis (Fin 2) (R C V₀) (F.obj.obj (op (site C V₀))))
    (hz : ∀ j, pointMap D ⟨⟨V₀,2,4,T,k⟩,hk⟩ (z j) = u j)
    (U : Cris S) [IsAddTorsionFree U.B] (f g : T ⟶ U)
    (hU : U.B.dividedPowers.pdFiltration 2 = ⊥) :
    ∃ (γ : R C V₁ →+* U.B) (L : F.obj.obj (op (site C V₁)) →ₛₗ[γ] E.value U),
      Values γ (baseMap (B := B) U) ![fun j => g.hom (v j), fun j => f.hom (v j)] ∧
      (∀ j, L (F.obj.restrictₛₗ (arr C p₀) (z j)) = res E g (u j)) ∧
      ∀ j, L (F.obj.restrictₛₗ (arr C p₁) (z j)) = res E f (u j) := by
  let s : FibreTest B C S ρ := ⟨⟨V₀,2,4,T,k⟩,hk⟩
  let w : Fin 2 → C.V → U.B := ![fun j => g.hom (v j), fun j => f.hom (v j)]
  have hw (i : Fin 2) (j : C.V) : ρ (U.augmentation (w i j)) = j.val := by
    have ho (q : T ⟶ U) : ρ (U.augmentation (q.hom (v j))) = j.val :=
      (congrArg ρ (DFunLike.congr_fun q.over (v j))).trans (hv j)
    fin_cases i
    · exact ho g
    · exact ho f
  obtain ⟨l,hl,hγ⟩ := list_test hρ U hU V₁ w hw
  let r : FibreTest B C S ρ := ⟨⟨V₁,2,4,U,l⟩,hl⟩
  let γ : R C V₁ →+* U.B := r.scalar
  let L := restrict (A := R C V₁) (B := U.B) (M := F.obj.obj (op (site C V₁))) (P := E.value U) γ (comparisonIso D r)
  have hb : Values γ (baseMap (B := B) U) w := hγ
  have comp (i : Fin 2) (q : T ⟶ U) (hi : w i = fun j => q.hom (v j)) (j : Fin 2) :
      L (F.obj.restrictₛₗ (arr C (SimplexCategory.const V₀ V₁ i)) (z j)) = res E q (u j) :=
    (natural D s r (arr C (SimplexCategory.const V₀ V₁ i)).unop q
      (face_scalar ha hb i q hi) (z j)).trans (congrArg (res E q) (hz j))
  exact ⟨γ,L,hb,comp 0 g rfl,comp 1 f rfl⟩

/-- Any prismatic lift supplies the entries of a cocycle with prescribed
square-zero values, in a frame lifting the chosen frame at the vertex. -/
public theorem constraints (hc : B.prism.IsICrystalline)
    (hρ : ρ.toRingHom.comp (algebraMap (botDPRing (B.ring ⧸ B.prism.I)) S.R) = openScalars B.toBase C.U)
    (hi : Function.Injective T.augmentation) (h : Transport t x y E u)
    (v : C.V → T.B) (hv : ∀ j, ρ (T.augmentation (v j)) = j.val)
    (F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)) (D : AffineReduction (C := C) F ρ E) :
    ∃ a b c : R C V₁, Cocycle a b c ∧ FirstOrder t x y v a b c := by
  have hT : T.B.dividedPowers.pdFiltration 2 = ⊥ := by
    apply eq_bot_iff.mpr
    apply (T.B.dividedPowers.pdFiltration_antitone (by decide : 1 ≤ 2)).trans
    rw [DividedPowers.pdFiltration_one, ← T.ker_eq]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp hi).le
  obtain ⟨k,hk,hα⟩ := list_test hρ T hT V₀ (fun _ => v) (fun _ => hv)
  let s : FibreTest B C S ρ := ⟨⟨V₀,2,4,T,k⟩,hk⟩
  let α : R C V₀ →+* T.B := s.scalar
  have ha : Values α (baseMap (B := B) T) (fun _ => v) := hα
  obtain ⟨hs, hn⟩ := vertex_nil hc hρ hi (fun _ => hv) ha
  have hf := F.property.2.1 (op (site C V₀))
  have : Module.Finite (R C V₀) (F.obj.obj (op (site C V₀))) := hf.1
  have : Projective (R C V₀) (F.obj.obj (op (site C V₀))) := hf.2
  obtain ⟨z,hz⟩ := liftBasis (A := R C V₀) (B := T.B) (M := F.obj.obj (op (site C V₀))) (P := E.value T) α (comparisonIso D s) hs hn u
  obtain ⟨a,b,c,d,hcoc,he,hf⟩ := entries F (C := C) z
  refine ⟨a,b,c,hcoc,?_⟩
  intro U _ f g hU
  obtain ⟨γ,L,hb,cg,cf⟩ := edge_frame (u := u) hρ v hv F D k hk ha z hz U f g hU
  refine ⟨γ,hb,compared h f g hU (d := γ d) ?_ ?_⟩
  · refine (cf 0).symm.trans ((congrArg L he).trans ?_)
    rw [map_add, map_smulₛₗ, map_smulₛₗ, cg, cg]
  · refine (cf 1).symm.trans ((congrArg L hf).trans ?_)
    rw [map_add, map_smulₛₗ, map_smulₛₗ, cg, cg]

end Masullo.ADIV.Torus
