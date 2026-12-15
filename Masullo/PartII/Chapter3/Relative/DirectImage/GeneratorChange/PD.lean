module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Derived

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Substitution of polynomial expressions
in marked sections after reduction to the factorial PD envelope. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory Crystalline
open scoped AlgebraicGeometry
universe u

namespace Substitution
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Z : Scheme.{u}}
    {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    {C D E : DiagonalChart f} {m n l : ℕ}
local notation "R" => A ⧸ G.I
local notation "P[" C "]" => MvPolynomial ((DiagonalChart.V C)) (R)
local notation "P[" C "," n "]" => MvPolynomial (Fin (n+1) × (DiagonalChart.V C)) (R)

private def ev (C : DiagonalChart f) : P[C] →+* Γ(Z, C.U) :=
  MvPolynomial.eval₂Hom (openScalars f C.U) Subtype.val

private def evalAt (C : DiagonalChart f) (n : ℕ) : P[C,n] →+* Γ(Z, C.U) :=
  MvPolynomial.eval₂Hom (openScalars f C.U) fun i => i.2.val

-- A simultaneous polynomial lift of the restrictions of the named sections.
private structure Word (C D : DiagonalChart f) where
  le : D.U ≤ C.U
  poly : P[C] →ₐ[R] P[D]
  fac : (ev D).comp poly.toRingHom = (Z.presheaf.map (homOfLE le).op).hom.comp (ev C)

private theorem res_fac (h : D.U ≤ C.U) (p : P[C] →ₐ[R] P[D])
    (hp : ∀ x : C.V, ev D (p (MvPolynomial.X x)) =
      Z.presheaf.map (homOfLE h).op x.val) :
    (ev D).comp p.toRingHom = (Z.presheaf.map (homOfLE h).op).hom.comp (ev C) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have e : ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
        Z.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op) ≫ Z.presheaf.map (homOfLE h).op =
        (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
        Z.presheaf.map (homOfLE (le_top : D.U ≤ ⊤)).op := by
      simp only [Category.assoc, ← Functor.map_comp]
      rfl
    have hc : p (MvPolynomial.C r) = MvPolynomial.C r := p.commutes r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc, ev,
      MvPolynomial.eval₂Hom_C]
    exact (ConcreteCategory.congr_hom e r).symm
  · intro x
    simp only [RingHom.comp_apply, ev, MvPolynomial.eval₂Hom_X']
    exact hp x

private def inclusion (h : C.Refines D) : Word C D where
  le := h.subset
  poly := MvPolynomial.rename fun x => ⟨_, h.members x.val x.property⟩
  fac := res_fac h.subset _ (fun x => by
    rw [MvPolynomial.rename_X, ev, MvPolynomial.eval₂Hom_X'])

private def lift (h : D.U ≤ C.U) : Word C D where
  le := h
  poly := MvPolynomial.aeval fun x : C.V =>
    (D.generates (Z.presheaf.map (homOfLE h).op x.val)).choose
  fac := res_fac h _ (fun x => by
    rw [MvPolynomial.aeval_X]
    exact (D.generates _).choose_spec)

private def unit (C : DiagonalChart f) : Word C C where
  le := le_rfl
  poly := AlgHom.id _ _
  fac := by
    change _ = (Z.presheaf.map (𝟙 _)).hom.comp _
    rw [Z.presheaf.map_id]
    rfl

private def mul (p : Word C D) (q : Word D E) : Word C E where
  le := q.le.trans p.le
  poly := q.poly.comp p.poly
  fac := by
    change (ev E).comp (q.poly.toRingHom.comp p.poly.toRingHom) = _
    rw [← RingHom.comp_assoc, q.fac, RingHom.comp_assoc, p.fac, ← RingHom.comp_assoc,
      ← CommRingCat.hom_comp, ← Z.presheaf.map_comp]
    rfl

private theorem word_ext {p q : Word C D} (e : p.poly = q.poly) : p = q := by
  cases p
  cases q
  cases e
  rfl

private theorem left (w : Word C D) : mul (unit C) w = w := word_ext rfl
private theorem right (w : Word C D) : mul w (unit D) = w := word_ext rfl

private def slot (C : DiagonalChart f) (i : Fin (m+1)) : P[C] →ₐ[R] P[C,m] :=
  MvPolynomial.rename (Prod.mk i)

private def applySlots (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    P[C,m] →ₐ[R] P[D,n] :=
  MvPolynomial.aeval fun x => slot D (u x.1) ((p x.1).poly (MvPolynomial.X x.2))

private theorem apply_slot (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (i : Fin (m+1)) :
    (applySlots u p).comp (slot C i) = (slot D (u i)).comp (p i).poly := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [AlgHom.comp_apply, slot, MvPolynomial.rename_X, applySlots, MvPolynomial.aeval_X]

private theorem slots_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → Word D E) :
    (applySlots v q).comp (applySlots u p) =
      applySlots (v ∘ u) (fun i => mul (p i) (q (u i))) := by
  apply MvPolynomial.algHom_ext
  intro x
  have he := DFunLike.congr_fun (apply_slot v q (u x.1)) ((p x.1).poly (MvPolynomial.X x.2))
  simp only [AlgHom.comp_apply, applySlots, MvPolynomial.aeval_X]
  exact he

private theorem slots_eval (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    (evalAt D n).comp (applySlots u p).toRingHom =
      (Z.presheaf.map (homOfLE (p 0).le).op).hom.comp (evalAt C m) := by
  have e (i : Fin (m+1)) :
      ((evalAt D n).comp (applySlots u p).toRingHom).comp (slot C i).toRingHom =
        ((Z.presheaf.map (homOfLE (p 0).le).op).hom.comp (evalAt C m)).comp
          (slot C i).toRingHom := by
    have h (B : DiagonalChart f) {r : ℕ} (j : Fin (r+1)) :
        (evalAt B r).comp (slot B j).toRingHom = ev B := by
      apply RingHom.ext
      intro t
      change evalAt B r (MvPolynomial.rename (Prod.mk j) t) = _
      rw [evalAt, MvPolynomial.eval₂Hom_rename]; rfl
    rw [RingHom.comp_assoc, RingHom.comp_assoc, h]
    have ha := congrArg AlgHom.toRingHom (apply_slot u p i)
    change (applySlots u p).toRingHom.comp (slot C i).toRingHom =
      (slot D (u i)).toRingHom.comp (p i).poly.toRingHom at ha
    rw [ha, ← RingHom.comp_assoc, h, (p i).fac]
  apply MvPolynomial.ringHom_ext
  · intro r
    have h := RingHom.congr_fun (e 0) (MvPolynomial.C r)
    simp only [RingHom.comp_apply, slot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C] at h
    exact h
  · rintro ⟨i,x⟩
    have h := RingHom.congr_fun (e i) (MvPolynomial.X x)
    simp only [RingHom.comp_apply, slot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X] at h
    exact h


section
open DividedPowers
variable {S B : Type u} [CommRing S] [CommRing B]
    {i : botDPRing S →+* B} {J : Ideal B}

private theorem unique_lift {hi : (botDPRing S).ideal.map i ≤ J}
    (P : DividedPowerEnvelope (botDPRing S) i J hi) (T : DividedPowerRing.{u})
    (b : B →+* T) (hb : J.map b ≤ T.ideal) :
    ∃! k : P.object →+* T, IsDPMorphism P.object.dividedPowers T.dividedPowers k ∧
      k.comp P.algebraMap.toRingHom = b := by
  have h : IsDPMorphism (botDPRing S).dividedPowers T.dividedPowers (b.comp i) := by
    refine (isDPMorphism_iff _ _ _).mpr ⟨(Ideal.map_bot (f := _)).le.trans bot_le, ?_⟩
    intro n hn x hx
    obtain rfl := Ideal.mem_bot.mp hx
    erw [map_zero, dpow_eval_zero _ hn, (botDPRing S).dividedPowers.dpow_eval_zero hn, map_zero]
  let a := DPMorphism.mk' h
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hi) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (P.homEquiv T a).symm t
  have he := congrArg Subtype.val ((P.homEquiv T a).apply_symm_apply t)
  rw [P.homEquiv_apply] at he
  have e : q.val.toRingHom.comp P.algebraMap.toRingHom = b :=
    congrArg IdealPair.Hom.toRingHom he
  refine ⟨q.val.toRingHom, ⟨q.val.isDPMorphism, e⟩, ?_⟩
  intro k hk
  have h' := hk.2.trans e.symm
  refine congrArg DPMorphism.toRingHom (envelopeHom_ext P T (.mk' hk.1) q.val ?_ h')
  apply DPMorphism.ext
  funext x
  change k (P.structureMap.toRingHom x) = q.val.toRingHom (P.structureMap.toRingHom x)
  rw [← P.algebraMap_comp]
  exact RingHom.congr_fun h' (i x)

end

private theorem induced (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    let B := C.pdEnvelope m
    let T := D.pdEnvelope n
    ∃! k : B.object →+* T.object,
      DividedPowers.IsDPMorphism B.object.dividedPowers T.object.dividedPowers k ∧
      k.comp B.algebraMap.toRingHom = T.algebraMap.toRingHom.comp (applySlots u p).toRingHom := by
  intro B T
  apply unique_lift B T.object
  apply Ideal.map_le_iff_le_comap.mpr
  intro y hy
  apply T.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  change evalAt D n ((applySlots u p).toRingHom y) = 0
  exact (RingHom.congr_fun (slots_eval u p) y).trans
    ((congrArg (Z.presheaf.map (homOfLE (p 0).le).op).hom
      (show evalAt C m y = 0 from hy)).trans (map_zero _))

private def action (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    C.completedPD m →ₐ[R] D.completedPD n where
  __ := pdMap (induced u p).exists.choose_spec.1
  commutes' r := by
    let B := C.pdEnvelope m
    let T := D.pdEnvelope n
    change pdMap (induced u p).exists.choose_spec.1
      ((pdSystem B.object.dividedPowers).of (B.structureMap.toRingHom r)) =
        (pdSystem T.object.dividedPowers).of (T.structureMap.toRingHom r)
    rw [pdMap_of]
    apply congrArg (pdSystem T.object.dividedPowers).of
    have h := RingHom.congr_fun (induced u p).exists.choose_spec.2 (MvPolynomial.C r)
    rw [← B.algebraMap_comp, ← T.algebraMap_comp]
    exact h.trans (congrArg T.algebraMap.toRingHom ((applySlots u p).commutes r))

private theorem action_val (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (z : C.completedPD m) (j : ℕ) (x : (C.pdEnvelope m).object)
    (hx : z.val j = Ideal.Quotient.mk _ x) :
    (action u p z).val j = Ideal.Quotient.mk _ ((induced u p).exists.choose x) := by
  change Ideal.quotientMap _ _ (pd_le (induced u p).exists.choose_spec.1 j) (z.val j) = _
  rw [hx]; rfl

private theorem action_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → Word D E) (z : C.completedPD m) :
    action v q (action u p z) = action (v ∘ u) (fun i => mul (p i) (q (u i))) z := by
  let w := fun i => mul (p i) (q (u i))
  have he : (induced (v ∘ u) w).exists.choose =
      (induced v q).exists.choose.comp (induced u p).exists.choose := by
    refine (induced (v ∘ u) w).unique (induced _ _).exists.choose_spec
      ⟨DividedPowers.IsDPMorphism.comp _ (induced v q).exists.choose_spec.1
        (induced u p).exists.choose_spec.1, ?_⟩
    erw [RingHom.comp_assoc, (induced u p).exists.choose_spec.2, ← RingHom.comp_assoc,
      (induced v q).exists.choose_spec.2, RingHom.comp_assoc]
    dsimp only [w]
    rw [← slots_comp]
    rfl
  apply Subtype.ext
  funext j
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val j)
  rw [action_val v q _ j _ (action_val u p _ j x hx.symm), action_val _ _ _ j x hx.symm, he]
  rfl

private theorem action_id (z : C.completedPD m) :
    action id (fun _ => unit C) z = z := by
  have h : applySlots (m := m) id (fun _ => unit C) = AlgHom.id _ _ := by
    ext ⟨i,x⟩
    simp only [applySlots, MvPolynomial.aeval_X, unit, AlgHom.id_apply, slot,
      MvPolynomial.rename_X, id]
  have he : (induced (m := m) id (fun _ => unit C)).exists.choose = RingHom.id _ := by
    refine (induced (m := m) id (fun _ => unit C)).unique (induced _ _).exists.choose_spec
      ⟨(DividedPowers.DPMorphism.id _).isDPMorphism, ?_⟩
    rw [h]; rfl
  apply Subtype.ext
  funext j
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val j)
  rw [action_val _ _ _ j x hx.symm, he]
  exact hx


local notation "Δ" => SimplexCategory

private def twice {a b : ℕ} (θ : Fin a →o Fin b) : Fin (a+a) →o Fin (b+b) where
  toFun := Fin.append (Fin.castAdd b ∘ θ) (Fin.natAdd b ∘ θ)
  monotone' := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij ⊢
    · exact θ.monotone hij
    · omega
    · omega
    · exact Nat.add_le_add_left (θ.monotone (Nat.le_of_add_le_add_left hij)) _

private theorem twice_left {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.castAdd a i) = Fin.castAdd b (θ i) := Fin.append_left _ _ _

private theorem twice_right {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.natAdd a i) = Fin.natAdd b (θ i) := Fin.append_right _ _ _

private def double : Δ ⥤ Δ where
  obj a := .mk (a.len+1+a.len)
  map φ := SimplexCategory.Hom.mk (twice φ.toOrderHom)
  map_id a := by
    ext i : 3
    change twice (OrderHom.id : Fin (a.len+1) →o _) i = i
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)
  map_comp {a b c} φ ψ := by
    ext i : 3
    change twice (ψ.toOrderHom.comp φ.toOrderHom) i =
      twice ψ.toOrderHom (twice φ.toOrderHom i)
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)

private def first : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.castAdd (a.len+1), fun _ _ h => h⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_left _ _ i).symm

private def second : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.natAdd (a.len+1), fun _ _ h => Nat.add_le_add_left h _⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_right _ _ i).symm

private def fold (a : Δ) : Fin ((double.obj a).len+1) → Fin (a.len+1) :=
  Fin.append (m := a.len+1) (n := a.len+1) (id : Fin (a.len+1) → _) id

private def blocks (a : Δ) (p q : Word C D) : Fin ((double.obj a).len+1) → Word C D :=
  Fin.append (m := a.len+1) (n := a.len+1) (fun _ : Fin (a.len+1) => p) (fun _ : Fin (a.len+1) => q)

private theorem folds {a b : Δ} (θ : a ⟶ b) :
    fold b ∘ (double.map θ).toOrderHom = θ.toOrderHom ∘ fold a := by
  funext i
  change fold b (twice θ.toOrderHom i) = θ.toOrderHom (fold a i)
  cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;> simp only [fold, twice_left, twice_right, Fin.append_left, Fin.append_right, id]

private theorem blocks_natural {a b : Δ} (θ : a ⟶ b) (p q : Word C D) :
    (fun i => blocks b p q ((double.map θ).toOrderHom i)) = blocks a p q := by
  funext i
  change blocks b p q (twice θ.toOrderHom i) = _
  cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;> simp only [blocks, twice_left, twice_right, Fin.append_left, Fin.append_right]

local notation "res" => ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)

private def lin (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D) :
    (res).obj (ModuleCat.of (R) (C.completedPD m)) ⟶
      (res).obj (ModuleCat.of (R) (D.completedPD n)) :=
  (res).map (ModuleCat.ofHom (action u p).toLinearMap)

private theorem lin_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → Word C D)
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → Word D E) :
    lin u p ≫ lin v q = lin (v ∘ u) (fun i => mul (p i) (q (u i))) :=
  ModuleCat.hom_ext (LinearMap.ext fun z => action_comp u p v q z)

private theorem lin_inclusion (h : C.Refines D) {a b : Δ} (θ : a ⟶ b) :
    lin θ.toOrderHom (fun _ => inclusion h) =
      (res).map (ModuleCat.ofHom (show C.completedPD a.len →ₐ[R] D.completedPD b.len from
        { DiagonalChart.completedPDMap h θ with
          commutes' := DiagonalChart.completedPDMap_commutes h θ }).toLinearMap) := by
  let k := fun x : Fin (a.len+1) × C.V =>
    (θ.toOrderHom x.1, (⟨_, h.members x.2.val x.2.property⟩ : D.V))
  have hpoly : applySlots θ.toOrderHom (fun _ => inclusion h) =
      MvPolynomial.rename k := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [applySlots, MvPolynomial.aeval_X, slot, inclusion, MvPolynomial.rename_X]
    rfl
  have he : (induced θ.toOrderHom (fun _ => inclusion h)).exists.choose =
      (DiagonalChart.pdMap_exists h θ).exists.choose := by
    apply (DiagonalChart.pdMap_exists h θ).unique _ (DiagonalChart.pdMap_exists h θ).exists.choose_spec
    have h' := (induced θ.toOrderHom (fun _ => inclusion h)).exists.choose_spec
    refine ⟨h'.1, h'.2.trans ?_⟩
    rw [hpoly]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change pdMap (induced θ.toOrderHom (fun _ => inclusion h)).exists.choose_spec.1 z =
    pdMap (DiagonalChart.pdMap_exists h θ).exists.choose_spec.1 z
  congr 2

private theorem inclusion_self (C : DiagonalChart f) :
    inclusion (DiagonalChart.refines_refl C) = unit C := by
  apply word_ext
  apply MvPolynomial.algHom_ext
  intro x
  simp only [inclusion, unit, AlgHom.id_apply, MvPolynomial.rename_X]
  apply congrArg MvPolynomial.X
  apply Subtype.ext
  change Z.presheaf.map (𝟙 _) x.val = x.val
  rw [Z.presheaf.map_id]
  rfl

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The factorially completed divided-power
cosimplicial module of a single chart, viewed over the original base. -/
@[expose] public def pdDiagram (C : DiagonalChart f) : Δ ⥤ ModuleCat.{u} A where
  obj a := (res).obj (ModuleCat.of (R) (C.completedPD a.len))
  map {a b} θ :=
    (res).map (ModuleCat.ofHom (show C.completedPD a.len →ₐ[R] C.completedPD b.len from
      { DiagonalChart.completedPDMap (DiagonalChart.refines_refl C) θ with
        commutes' := DiagonalChart.completedPDMap_commutes (DiagonalChart.refines_refl C) θ
      }).toLinearMap)
  map_id _ := by
    rw [← lin_inclusion, inclusion_self]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => action_id z)
  map_comp θ η := by
    rw [← lin_inclusion, ← lin_inclusion, ← lin_inclusion, inclusion_self, lin_comp]
    simp only [left]
    rfl

private theorem pd_map {a b : Δ} (θ : a ⟶ b) :
    (pdDiagram C).map θ = lin θ.toOrderHom (fun _ => unit C) := by
  rw [← inclusion_self, lin_inclusion]
  rfl

private def along (p : Word C D) : pdDiagram C ⟶ pdDiagram D where
  app _ := lin id (fun _ => p)
  naturality {a b} θ := by
    rw [pd_map, pd_map]
    erw [lin_comp, lin_comp]
    simp only [left, right, Function.comp_id, Function.id_comp]
    rfl

private theorem along_unit (C : DiagonalChart f) : along (unit C) = 𝟙 (pdDiagram C) :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun z => action_id z))

private theorem along_comp (p : Word C D) (q : Word D E) :
    along p ≫ along q = along (mul p q) := by
  apply NatTrans.ext
  funext a
  exact lin_comp id (fun _ => p) id (fun _ => q)


private def interpolate (p q : Word C D) : double ⋙ pdDiagram C ⟶ pdDiagram D where
  app a := lin (fold a) (blocks a p q)
  naturality {a b} θ := by
    rw [Functor.comp_map, pd_map, pd_map]
    erw [lin_comp, lin_comp]
    simp only [left, right, folds, blocks_natural]
    rfl

private theorem along_homotopy (p q : Word C D) : BlockHomotopic (along p) (along q) := by
  refine ⟨double, first, second, interpolate p q, ?_, ?_⟩
  · apply NatTrans.ext
    funext a
    have h : fold a ∘ (first.app a).toOrderHom = id := funext fun i => Fin.append_left _ _ i
    have k : (fun i => blocks a p q ((first.app a).toOrderHom i)) = fun _ => p :=
      funext fun i => Fin.append_left _ _ i
    rw [NatTrans.comp_app, Functor.whiskerRight_app, pd_map]
    change lin id (fun _ => p) = lin _ (fun _ => unit C) ≫ lin (fold a) (blocks a p q)
    erw [lin_comp]
    simp only [left, h]
    exact congrArg (lin id) k.symm
  · apply NatTrans.ext
    funext a
    have h : fold a ∘ (second.app a).toOrderHom = id := funext fun i => Fin.append_right _ _ i
    have k : (fun i => blocks a p q ((second.app a).toOrderHom i)) = fun _ => q :=
      funext fun i => Fin.append_right _ _ i
    rw [NatTrans.comp_app, Functor.whiskerRight_app, pd_map]
    change lin id (fun _ => q) = lin _ (fun _ => unit C) ≫ lin (fold a) (blocks a p q)
    erw [lin_comp]
    simp only [left, h]
    exact congrArg (lin id) k.symm

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For two markings of the same affine,
the specified PD map has a two-sided inverse up to block homotopy.
Express each new generator as a polynomial in the old ones, using the
surjectivity in the chart. No compatibility with Adams operations is
required of those expressions over the special fibre. -/
public theorem pd_change (h : C.Refines D) (hu : C.U ≤ D.U) :
    ∃ (a : pdDiagram C ⟶ pdDiagram D) (b : pdDiagram D ⟶ pdDiagram C),
      (∀ (j : Δ) (z : C.completedPD j.len), a.app j z =
        DiagonalChart.completedPDMap h (𝟙 j) z) ∧
      BlockHomotopic (a ≫ b) (𝟙 _) ∧ BlockHomotopic (b ≫ a) (𝟙 _) := by
  refine ⟨along (inclusion h), along (lift hu), ?_, ?_, ?_⟩
  · intro j z
    exact ConcreteCategory.congr_hom (lin_inclusion h (𝟙 j)) z
  · rw [along_comp, ← along_unit]
    exact along_homotopy _ _
  · rw [along_comp, ← along_unit]
    exact along_homotopy _ _

end Substitution
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
