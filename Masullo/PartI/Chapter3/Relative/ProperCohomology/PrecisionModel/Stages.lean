module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Cochain

/-! Complete (I.3.5.4.2)–(I.3.5.5.2). Descend cycles modulo h to
actual finite presentations, including non-polynomial representatives. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

open AlgebraicTopology
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" i "]" => Functor.obj (SN) ⦋i⦌
local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "alts" => alternatingCofaceMapComplex (ModuleCat R)
local notation "raw" => Functor.obj (alts) (SN)


open CategoryTheory.Limits
local notation "U(" V "," a ")" => Functor.obj (stage F V) a
local notation "J(" D ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier D) H}
local notation "Nv" => RelativeNerve.nerve F E
local notation "inV(" V "," a ")" => NatTrans.app (RelativeNerve.inclusion F V) a
local notation "tr(" u "," a ")" => NatTrans.app (CategoryTheory.Functor.map (stages F E) u) a
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

/-- The ordinary alternating complex of one finite presentation modulo h. -/
@[expose] def stageComplex (V : generators F E) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (alternatingCofaceMapComplex _).obj (stage F V ⋙ habiroFibre ⋙ algebraModules Habiro)

variable {V W' : generators F E}

/-- The transition of the special alternating complexes when labels are added. -/
@[expose] def enlarge (u : V ⟶ W') : stageComplex F V ⟶ stageComplex F W' :=
  (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight ((stages F E).map u) (habiroFibre ⋙ algebraModules Habiro))

/-- The additive comparison with the special nerve in any simplex. -/
@[expose] def represent (V : generators F E) (a : SimplexCategory) :
    ↥(habiroFibre.obj (U(V,a))) →+ ↥((SN).obj a) :=
  (habiroFibre.map (inV(V,a))).hom.toRingHom.toAddMonoidHom

theorem represent_mk (V : generators F E) (a : SimplexCategory) (x : ↥(U(V,a))) :
    represent F V a (Ideal.Quotient.mk (J(U(V,a))) x) =
      Ideal.Quotient.mk (J(Functor.obj (Nv) a)) (inV(V,a) x) := rfl

theorem represent_surjective (a : SimplexCategory) (x : (SN).obj a) :
    ∃ (V : generators F E), ∃ y, represent F V a y = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (show ↥((Nv).obj a) ⧸ J(Functor.obj (Nv) a) from x)
  obtain ⟨V, y, rfl⟩ := exists_representative F a z
  exact ⟨V, Ideal.Quotient.mk (J(U(V,a))) y, rfl⟩

theorem represent_enlarge (u : V ⟶ W') (n : ℕ) (x : (stageComplex F V).X n) :
    represent F W' ⦋n⦌ ((enlarge F u).f n x) = represent F V ⦋n⦌ x := by
  have he : tr(u,⦋n⦌) ≫ inV(W',⦋n⦌) = inV(V,⦋n⦌) :=
    NatTrans.congr_app (transition_inclusion F u) ⦋n⦌
  exact ConcreteCategory.congr_hom ((habiroFibre.map_comp _ _).symm.trans
    (congrArg habiroFibre.map he)) x

/-- If the residue of a representative vanishes, it vanishes at a finite
enlargement. Lift the witness to divisibility by h before comparing stages. -/
theorem represent_zero (V : generators F E) (n : ℕ) (x : (stageComplex F V).X n)
    (hx : represent F V ⦋n⦌ x = 0) :
    ∃ (W' : generators F E) (u : V ⟶ W'), (enlarge F u).f n x = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (show ↥(U(V,⦋n⦌)) ⧸ J(U(V,⦋n⦌)) from x)
  have hz : inV(V,⦋n⦌) z ∈ J(Functor.obj (Nv) ⦋n⦌) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨W', r, rfl⟩ := exists_representative F ⦋n⦌ y
  let r' : ↥(U(W',⦋n⦌)) := r
  let w := algebraMap Habiro ↥(U(W',⦋n⦌)) H * r'
  have h : inV(V,⦋n⦌) z = inV(W',⦋n⦌) w := by
    rw [hy]
    exact ((map_mul (inV(W',⦋n⦌)).hom _ _).trans
      (congrArg (· * inV(W',⦋n⦌) r) ((inV(W',⦋n⦌)).hom.commutes H))).symm
  obtain ⟨Z', u, v, hv⟩ := (inclusion_eq_iff F V W' ⦋n⦌ z w).mp h
  refine ⟨Z', u, ?_⟩
  change Ideal.Quotient.mk (J(U(Z',⦋n⦌))) (tr(u,⦋n⦌) z) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  erw [hv, Ideal.mem_span_singleton]
  exact ⟨tr(v,⦋n⦌) r, (map_mul (tr(v,⦋n⦌)).hom _ _).trans
    (congrArg (· * tr(v,⦋n⦌) r) ((tr(v,⦋n⦌)).hom.commutes H))⟩

section

private theorem alt_map {P Q : Type} [CommRing P] [CommRing Q]
    (X : CosimplicialObject (ModuleCat.{0} P)) (Y : CosimplicialObject (ModuleCat.{0} Q))
    (v : ∀ a, X.obj a →+ Y.obj a)
    (hv : ∀ {a b} (θ : a ⟶ b) (x : X.obj a), v b (X.map θ x) = Y.map θ (v a x))
    (i j : ℕ) (x : X.obj ⦋i⦌) :
    v ⦋j⦌ (((alternatingCofaceMapComplex _).obj X).d i j x) =
      ((alternatingCofaceMapComplex _).obj Y).d i j (v ⦋i⦌ x) := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i+1 = j := h
    have he (k : Fin (i+2)) : v ⦋i+1⦌ (X.δ k x) = Y.δ k (v ⦋i⦌ x) :=
      hv (SimplexCategory.δ k) x
    have hX : ((alternatingCofaceMapComplex _).obj X).d i (i+1) =
        AlternatingCofaceMapComplex.objD X i :=
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i
    have hY : ((alternatingCofaceMapComplex _).obj Y).d i (i+1) =
        AlternatingCofaceMapComplex.objD Y i :=
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD Y) i
    rw [hX, hY]
    change v ⦋i+1⦌ ((AlternatingCofaceMapComplex.objD X i).hom x) =
      (AlternatingCofaceMapComplex.objD Y i).hom (v ⦋i⦌ x)
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    exact Finset.sum_congr rfl (fun k _ => congrArg ((-1 : ℤ)^k.val • ·) (he k))
  · rw [HomologicalComplex.shape _ i j h, HomologicalComplex.shape _ i j h]
    exact map_zero (v _)

end

theorem represent_d (V : generators F E) (i j : ℕ) (x : (stageComplex F V).X i) :
    represent F V ⦋j⦌ ((stageComplex F V).d i j x) =
      (raw).d i j (represent F V ⦋i⦌ x) := by
  refine alt_map (stage F V ⋙ habiroFibre ⋙ algebraModules Habiro)
    (SN) (represent F V) ?_ i j x
  intro a b θ y
  exact ConcreteCategory.congr_hom
    ((Functor.whiskerRight (RelativeNerve.inclusion F V) habiroFibre).naturality θ) y

/-- A cycle in the special fibre lifts to a cycle at some finite stage. -/
theorem represent_cycle (n : ℕ) (x : (raw).X n) (hx : (raw).d n nx(n) x = 0) :
    ∃ (V : generators F E) (y : (stageComplex F V).X n),
      represent F V ⦋n⦌ y = x ∧ (stageComplex F V).d n nx(n) y = 0 := by
  obtain ⟨V, z, rfl⟩ := represent_surjective F ⦋n⦌ x
  obtain ⟨W', u, hu⟩ := represent_zero F V nx(n) ((stageComplex F V).d n nx(n) z)
    ((represent_d F V n nx(n) z).trans hx)
  exact ⟨W', (enlarge F u).f n z, represent_enlarge F u n z,
    (ConcreteCategory.congr_hom ((enlarge F u).comm n nx(n)) z).trans hu⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
