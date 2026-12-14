module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# The cosimplicial replacement over all affine charts

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–956).
For the functorial pullbacks in this theorem, take a small category of charts `C` with
a realization `U : C ⥤ D`. A string of charts over `Y` is determined by its underlying
chain and the map of its last chart to `Y`. Keeping all strings gives strictly functorial
maps by postcomposition, with no choices of covers. This is the categorical construction
only. Comparison with étale hyperdescent requires further arguments.

For fully faithful `U`, `augmentation` is natural on charts. The extra codegeneracy
`extra` contracts this augmentation at each individual chart. For cosimplicial
coefficients, `diagonal` combines the two simplex directions and
`diagonalAugmentation` is the resulting affine comparison map.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent.AffineBar

open CategoryTheory Limits Opposite
open scoped Simplicial

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  {E : Type 1} [Category.{0} E] [HasProducts.{0} E]
  (U : C ⥤ D) (F : Cᵒᵖ ⥤ E)

/-- A chain of charts and the structure map of its last vertex. The index is small
even when the category of bases is large. -/
structure Index (Y : D) (a : SimplexCategory) : Type where
  chain : Fin (a.len + 1) ⥤ C
  t : U.obj (chain.obj (Fin.last a.len)) ⟶ Y

namespace Index

variable {U} {Y Z W : D} {a b c : SimplexCategory}

/-- Postcompose the map to the base, keeping the entire chain. -/
@[expose] def post (s : Index U Y a) (f : Y ⟶ Z) : Index U Z a :=
  ⟨s.chain, s.t ≫ f⟩

/-- Restrict a chain and use the edge from its new last vertex to its old last vertex. -/
@[expose] def restrict (s : Index U Y b) (θ : a ⟶ b) : Index U Y a :=
  ⟨θ.toOrderHom.monotone.functor ⋙ s.chain,
    U.map (s.chain.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))) ≫ s.t⟩

/-- The edge inducing pullback of the coefficient. -/
@[expose] def first (s : Index U Y b) (θ : a ⟶ b) :
    s.chain.obj 0 ⟶ (s.restrict θ).chain.obj 0 :=
  s.chain.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))

/-- The structure map of the first vertex. -/
@[expose] def base (s : Index U Y a) : U.obj (s.chain.obj 0) ⟶ Y :=
  U.map (s.chain.map (homOfLE (Fin.le_last 0))) ≫ s.t

theorem post_id (s : Index U Y a) : s.post (𝟙 Y) = s := by
  simp only [post, Category.comp_id]

theorem post_comp (s : Index U Y a) (f : Y ⟶ Z) (g : Z ⟶ W) :
    s.post (f ≫ g) = (s.post f).post g := by
  simp only [post, Category.assoc]

theorem restrict_post (s : Index U Y b) (θ : a ⟶ b) (f : Y ⟶ Z) :
    (s.post f).restrict θ = (s.restrict θ).post f := by
  simp only [post, restrict, Category.assoc]

theorem restrict_id (s : Index U Y a) : s.restrict (𝟙 a) = s := by
  change Index.mk s.chain (U.map (s.chain.map (𝟙 _)) ≫ s.t) = s
  rw [s.chain.map_id, U.map_id, Category.id_comp]

theorem restrict_comp (s : Index U Y c) (θ : a ⟶ b) (φ : b ⟶ c) :
    s.restrict (θ ≫ φ) = (s.restrict φ).restrict θ := by
  simp only [restrict, Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
  rfl

theorem first_id (s : Index U Y a) : s.first (𝟙 a) = 𝟙 (s.chain.obj 0) :=
  s.chain.map_id _

theorem first_comp (s : Index U Y c) (θ : a ⟶ b) (φ : b ⟶ c) :
    s.first (θ ≫ φ) = s.first φ ≫ (s.restrict φ).first θ := by
  simp only [first, restrict, Functor.comp_map, ← Functor.map_comp]
  rfl

theorem base_post (s : Index U Y a) (f : Y ⟶ Z) : (s.post f).base = s.base ≫ f := by
  simp only [base, post, Category.assoc]

theorem first_base (s : Index U Y b) (θ : a ⟶ b) :
    U.map (s.first θ) ≫ (s.restrict θ).base = s.base := by
  simp only [base, first, restrict, Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
  rfl

end Index

variable {Y Z W : D} {a b : SimplexCategory}

/-- The coefficient at the first vertex of the chain. -/
@[expose] def coeff {U : C ⥤ D} (s : Index U Y a) : E := F.obj (op (s.chain.obj 0))

/-- Cosimplicial replacement over a fixed base, with product indexed by all chains. -/
@[expose] def atBase (Y : D) : SimplexCategory ⥤ E where
  obj a := ∏ᶜ (coeff F : Index U Y a → E)
  map θ := Pi.lift fun s => Pi.π (coeff F) (s.restrict θ) ≫ F.map (s.first θ).op
  map_id a := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Index.first_id, op_id, F.map_id, Category.id_comp]
    exact Pi.π_comp_eqToHom (coeff F) (s.restrict_id)
  map_comp θ φ := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Index.first_comp, op_comp, Functor.map_comp, Category.assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_comp θ φ)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

/-- Pullback along any base map. -/
@[expose] def pullback (f : Y ⟶ Z) : atBase U F Z ⟶ atBase U F Y where
  app a := Pi.lift fun s => Pi.π (coeff F) (s.post f)
  naturality a b θ := by
    apply Pi.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    dsimp only [atBase]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_post θ f)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

/-- Paper: Theorem 7.3.1, p. 16. The product diagram on all affine chains, with
strict contravariant functoriality in the base. -/
@[expose] def bar : Dᵒᵖ ⥤ SimplexCategory ⥤ E where
  obj Y := atBase U F Y.unop
  map f := pullback U F f.unop
  map_id Y := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.id_app, Category.id_comp]
    dsimp only [pullback]
    erw [Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) s.post_id
    erw [eqToHom_refl, Category.comp_id] at h
    exact h
  map_comp f g := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.comp_app, Category.assoc]
    dsimp only [pullback]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) (s.post_comp g.unop f.unop)
    erw [eqToHom_refl, Category.comp_id] at h
    exact h

/-- Projection to the value at a chain's first chart. -/
@[expose] def π {U : C ⥤ D} (s : Index U Y a) :
    ((bar U F).obj (op Y)).obj a ⟶ F.obj (op (s.chain.obj 0)) :=
  Pi.π (coeff F) s

/-- Maps into a level are determined by all their projections. -/
theorem hom_ext {U : C ⥤ D} {F : Cᵒᵖ ⥤ E} {P : E}
    {f g : P ⟶ ((bar U F).obj (op Y)).obj a}
    (h : ∀ s : Index U Y a, f ≫ π F s = g ≫ π F s) : f = g :=
  Pi.hom_ext f g h

/-- Projecting after a simplex operator restricts the chain and pulls the
coefficient back along its first edge. -/
@[reassoc] theorem map_π {U : C ⥤ D} (θ : a ⟶ b) (s : Index U Y b) :
    ((bar U F).obj (op Y)).map θ ≫ π F s =
      π F (s.restrict θ) ≫ F.map (s.first θ).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y b =>
    Pi.π (coeff F) (i.restrict θ) ≫ F.map (i.first θ).op) s

/-- Projection after pullback only changes the map to the base. -/
@[reassoc] theorem pullback_π {U : C ⥤ D} (f : Y ⟶ Z) (s : Index U Y a) :
    ((bar U F).map f.op).app a ≫ π F s = π F (s.post f) :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y a => Pi.π (coeff F) (i.post f)) s

theorem pullback_id (Y : D) : (bar U F).map (𝟙 Y).op = 𝟙 ((bar U F).obj (op Y)) :=
  (bar U F).map_id _

theorem pullback_comp (f : Y ⟶ Z) (g : Z ⟶ W) :
    (bar U F).map (f ≫ g).op = (bar U F).map g.op ≫ (bar U F).map f.op :=
  (bar U F).map_comp _ _

section Augmentation

variable [U.Full] [U.Faithful]

/-- At an affine base, the cone on the cosimplicial diagram is induced by
the first vertex's structure map to the base. -/
@[expose] def augmentationAt (X : C) :
    (Functor.const SimplexCategory).obj (F.obj (op X)) ⟶ (bar U F).obj (op (U.obj X)) where
  app a := Pi.lift fun s : Index U (U.obj X) a => F.map (U.preimage s.base).op
  naturality a b θ := by
    apply hom_ext
    intro s
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, map_π]
    dsimp only [π]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← F.map_comp, ← op_comp]
    erw [← s.first_base θ, Functor.preimage_comp, Functor.preimage_map]

/-- Paper: Theorem 7.3.1, p. 16. The augmentation of the product diagram on
affine bases, natural for all maps between charts. -/
@[expose] def augmentation :
    F ⋙ Functor.const SimplexCategory ⟶ U.op ⋙ bar U F where
  app X := augmentationAt U F X.unop
  naturality X X' f := by
    refine NatTrans.ext (funext fun a => ?_)
    dsimp only [Functor.comp_map, NatTrans.comp_app, Functor.const_map_app, Functor.op_map]
    apply hom_ext
    intro s
    rw [Category.assoc, Category.assoc, pullback_π]
    dsimp only [π, augmentationAt]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, ← F.map_comp]
    erw [Index.base_post, Functor.preimage_comp s.base (U.map f.unop),
      Functor.preimage_map f.unop, op_comp]
    rfl

/-- The affine augmentation pulls back along the unique lift of the
structure map from the first chart. -/
@[reassoc] theorem augmentation_π (X : C) (s : Index U (U.obj X) a) :
    ((augmentation U F).app (op X)).app a ≫ π F s = F.map (U.preimage s.base).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U (U.obj X) a =>
    F.map (U.preimage i.base).op) s

end Augmentation

/-! ## Appending the terminal chart

We characterize the extended string by its restriction along the last coface
and its last chart. Uniqueness will give all the contraction identities without
having to transport coefficients along equalities of chains in each identity.
-/

open SimplexCategory

section Snoc

variable {n : ℕ} (A : Fin (n + 1) ⥤ C) {X : C}
  (f : A.obj (Fin.last n) ⟶ X)

private def snocObj (X : C) : Fin (n + 2) → C :=
  Fin.lastCases X A.obj

private theorem snocObj_cast (i : Fin (n + 1)) :
    snocObj A X i.castSucc = A.obj i :=
  Fin.lastCases_castSucc i

private theorem snocObj_last : snocObj A X (Fin.last (n + 1)) = X :=
  Fin.lastCases_last

private def snocMap (i j : Fin (n + 2)) (h : i ≤ j) :
    snocObj A X i ⟶ snocObj A X j := by
  cases j using Fin.lastCases
  · cases i using Fin.lastCases
    · exact 𝟙 _
    · exact eqToHom (snocObj_cast A _) ≫ A.map (homOfLE (Fin.le_last _)) ≫ f ≫
        eqToHom (snocObj_last A).symm
  · cases i using Fin.lastCases
    · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
    · exact eqToHom (snocObj_cast A _) ≫ A.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp h)) ≫
        eqToHom (snocObj_cast A _).symm

private theorem snocMap_cast (i j : Fin (n + 1)) (h : i.castSucc ≤ j.castSucc) :
    snocMap A f _ _ h = eqToHom (snocObj_cast A i) ≫
      A.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp h)) ≫ eqToHom (snocObj_cast A j).symm := by
  simp only [snocMap, Fin.lastCases_castSucc]

private theorem snocMap_last (i : Fin (n + 1)) (h : i.castSucc ≤ Fin.last (n + 1)) :
    snocMap A f _ _ h = eqToHom (snocObj_cast A i) ≫ A.map (homOfLE (Fin.le_last i)) ≫
      f ≫ eqToHom (snocObj_last A).symm := by
  simp only [snocMap, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem snocMap_id (i : Fin (n + 2)) (h : i ≤ i) : snocMap A f i i h = 𝟙 _ := by
  cases i using Fin.lastCases
  · simp only [snocMap, Fin.lastCases_last]
  · simp only [snocMap_cast, homOfLE_refl, A.map_id, Category.id_comp, eqToHom_trans,
      eqToHom_refl]

private theorem snocMap_comp {i j k : Fin (n + 2)} (h : i ≤ j) (g : j ≤ k) :
    snocMap A f i k (h.trans g) = snocMap A f i j h ≫ snocMap A f j k g := by
  rcases h.eq_or_lt with rfl | h'
  · rw [snocMap_id, Category.id_comp]
  rcases g.eq_or_lt with rfl | g'
  · rw [snocMap_id, Category.comp_id]
  cases i using Fin.lastCases
  · exact False.elim (h'.not_ge (Fin.le_last _))
  cases j using Fin.lastCases
  · exact False.elim (g'.not_ge (Fin.le_last _))
  cases k using Fin.lastCases <;>
    simp only [snocMap_cast, snocMap_last, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← A.map_comp_assoc, homOfLE_comp]

private def snoc : Fin (n + 2) ⥤ C where
  obj := snocObj A X
  map g := snocMap A f _ _ (leOfHom g)
  map_id _ := snocMap_id A f _ _
  map_comp g g' := snocMap_comp A f (leOfHom g) (leOfHom g')

end Snoc

namespace Index

variable {U} {X : C} {n : ℕ}

/-- The last chart is the identity on the affine base. -/
@[expose] def EndsAtId (s : Index U (U.obj X) a) : Prop :=
  ∃ e : s.chain.obj (Fin.last a.len) = X, s.t = U.map (eqToHom e)

section

/-- Inclusion of the original chain, definitionally given by `Fin.castSucc`. -/
@[expose] def incl (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  mkHom Fin.castSuccOrderEmb.toOrderHom

theorem incl_eq (n : ℕ) : incl n = δ (Fin.last (n + 1)) := by
  ext i : 3
  exact (Fin.succAbove_last_apply i).symm

private theorem eq_of_chain {s r : Index U Y a} (h : s.chain = r.chain)
    (ht : s.t = U.map (eqToHom (Functor.congr_obj h (Fin.last a.len))) ≫ r.t) :
    s = r := by
  rcases s with ⟨s, f⟩
  rcases r with ⟨r, g⟩
  change s = r at h
  subst r
  simpa only [eqToHom_refl, U.map_id, Category.id_comp, mk.injEq, heq_eq_eq, true_and] using ht

private theorem congr_t {s r : Index U Y a} (h : s = r) :
    s.t = U.map (eqToHom (congrArg (fun z => z.chain.obj (Fin.last a.len)) h)) ≫ r.t := by
  subst r
  rw [eqToHom_refl, U.map_id, Category.id_comp]

private theorem exists_extension [U.Full] (s : Index U (U.obj X) ⦋n⦌) :
    ∃ r : Index U (U.obj X) ⦋n + 1⦌, r.EndsAtId ∧ r.restrict (incl n) = s := by
  let f := U.preimage s.t
  let e := snocObj_last (X := X) s.chain
  refine ⟨⟨snoc s.chain f, U.map (eqToHom e)⟩, ⟨e, rfl⟩, ?_⟩
  refine eq_of_chain (CategoryTheory.Functor.ext (fun i => snocObj_cast s.chain i) ?_) ?_
  · intro i j g
    exact snocMap_cast s.chain f i j (Fin.castSucc_le_castSucc_iff.mpr (leOfHom g))
  · change U.map (snocMap s.chain f _ _ (Fin.le_last (Fin.last n).castSucc)) ≫
      U.map (eqToHom e) = _
    erw [snocMap_last, Subsingleton.elim (homOfLE (Fin.le_last (Fin.last n))) (𝟙 _),
      s.chain.map_id, Category.id_comp, ← U.map_comp]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, U.map_comp,
      f, U.map_preimage]
    rfl

private theorem toLast {s r : Index U (U.obj X) ⦋n + 1⦌}
    (h : s.restrict (incl n) = r.restrict (incl n)) (i : Fin (n + 1))
    (hi : s.chain.obj i.castSucc = r.chain.obj i.castSucc) :
    U.map (s.chain.map (homOfLE (Fin.le_last i.castSucc))) ≫ s.t =
      U.map (eqToHom hi) ≫ U.map (r.chain.map (homOfLE (Fin.le_last i.castSucc))) ≫ r.t := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have h' : s.restrict (θ ≫ incl n) = r.restrict (θ ≫ incl n) := by
    rw [restrict_comp, restrict_comp, h]
  exact congr_t h'

private theorem extension_unique [U.Faithful] {s r : Index U (U.obj X) ⦋n + 1⦌}
    (hs : s.EndsAtId) (hr : r.EndsAtId) (h : s.restrict (incl n) = r.restrict (incl n)) :
    s = r := by
  obtain ⟨es, hs⟩ := hs
  obtain ⟨er, hr⟩ := hr
  have hc := congrArg Index.chain h
  have ho : ∀ i, s.chain.obj i = r.chain.obj i :=
    Fin.lastCases (es.trans er.symm) (fun i => Functor.congr_obj hc i)
  refine eq_of_chain (CategoryTheory.Functor.ext ho ?_) ?_
  · intro i j g
    cases i using Fin.lastCases with
    | last =>
      have hj := (Fin.le_last j).antisymm (leOfHom g)
      subst j
      rw [Subsingleton.elim g (𝟙 _), s.chain.map_id, r.chain.map_id, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    | cast i =>
      cases j using Fin.lastCases with
      | cast j =>
        exact Functor.congr_hom hc (homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom g)))
      | last =>
        have ht := toLast h i (ho i.castSucc)
        rw [hs, hr, ← U.map_comp, ← U.map_comp, ← U.map_comp] at ht
        rw [Subsingleton.elim g (homOfLE (Fin.le_last _)), ← cancel_mono (eqToHom es)]
        rw [U.map_injective ht, Category.assoc, Category.assoc, eqToHom_trans]
  · simp only [hs, hr, ← U.map_comp, eqToHom_trans]

end

/-- Append the identity chart. The last arrow lifts `s.t` through `U`. -/
def append [U.Full] (s : Index U (U.obj X) ⦋n⦌) : Index U (U.obj X) ⦋n + 1⦌ :=
  (exists_extension s).choose

theorem append_endsAtId [U.Full] (s : Index U (U.obj X) ⦋n⦌) : s.append.EndsAtId :=
  (exists_extension s).choose_spec.1

theorem append_restrict [U.Full] (s : Index U (U.obj X) ⦋n⦌) :
    s.append.restrict (δ (Fin.last (n + 1))) = s := by
  rw [← incl_eq]
  exact (exists_extension s).choose_spec.2

theorem append_incl [U.Full] (s : Index U (U.obj X) ⦋n⦌) :
    s.append.restrict (incl n) = s := by
  rw [incl_eq, append_restrict]

theorem EndsAtId.restrict_append [U.Full] [U.Faithful] {s : Index U (U.obj X) ⦋n + 1⦌}
    (hs : s.EndsAtId) : (s.restrict (δ (Fin.last (n + 1)))).append = s := by
  apply extension_unique (append_endsAtId _) hs
  rw [incl_eq, append_restrict]

theorem EndsAtId.restrict {s : Index U (U.obj X) b} (hs : s.EndsAtId) (θ : a ⟶ b)
    (e : θ.toOrderHom (Fin.last a.len) = Fin.last b.len) : (s.restrict θ).EndsAtId := by
  obtain ⟨h, ht⟩ := hs
  refine ⟨(congrArg s.chain.obj e).trans h, ?_⟩
  change U.map (s.chain.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))) ≫
    s.t = _
  rw [Subsingleton.elim (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))) (eqToHom e),
    ht, eqToHom_map, ← U.map_comp, eqToHom_trans]
  rfl

/-- The zero-simplex consisting of the identity chart. -/
@[expose] def point (U : C ⥤ D) (X : C) : Index U (U.obj X) ⦋0⦌ :=
  ⟨(Functor.const _).obj X, 𝟙 _⟩

theorem EndsAtId.eq_point {s : Index U (U.obj X) ⦋0⦌} (hs : s.EndsAtId) :
    s = point U X := by
  obtain ⟨e, he⟩ := hs
  let : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have h : ∀ i, s.chain.obj i = X := fun i =>
    (congrArg s.chain.obj (Subsingleton.elim i (Fin.last 0))).trans e
  refine eq_of_chain (CategoryTheory.Functor.ext h ?_) ?_
  · intro i j g
    obtain rfl := Subsingleton.elim i j
    rw [Subsingleton.elim g (𝟙 _), s.chain.map_id]
    change 𝟙 _ = eqToHom _ ≫ 𝟙 X ≫ eqToHom _
    erw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  · change s.t = U.map (eqToHom e) ≫ 𝟙 _
    rw [he, Category.comp_id]

end Index

/-- The last coface, on projections, just forgets the last chart of the chain. -/
@[reassoc] theorem last_map_π {n : ℕ} (s : Index U Y ⦋n + 1⦌) :
    ((bar U F).obj (op Y)).map (δ (Fin.last (n + 1))) ≫ π F s =
      π F (s.restrict (Index.incl n)) := by
  rw [← Index.incl_eq, map_π]
  have h : s.first (Index.incl n) = 𝟙 (s.chain.obj 0) := s.chain.map_id _
  erw [h, op_id, F.map_id, Category.comp_id]

section Contraction

variable (X : C) {m n : ℕ}

local notation "B" => Functor.obj (bar U F) (op (Functor.obj U X))

/-- Evaluate at the identity chart in degree zero. -/
@[expose] def retraction : (B).obj ⦋0⦌ ⟶ F.obj (op X) :=
  π F (Index.point U X)

variable [U.Full] [U.Faithful]

/-- Evaluation at the identity retracts the affine augmentation. -/
@[reassoc] theorem augmentation_retraction :
    ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X = 𝟙 (F.obj (op X)) := by
  unfold retraction
  erw [augmentation_π]
  change F.map (U.preimage (U.map (𝟙 X) ≫ 𝟙 _)).op = _
  rw [Category.comp_id, Functor.preimage_map, op_id, F.map_id]

/-- Extra codegeneracy in degree `n + 1`, evaluating cochains on strings extended
by the identity chart. -/
def extra (n : ℕ) : (B).obj ⦋n + 1⦌ ⟶ (B).obj ⦋n⦌ :=
  Pi.lift fun s : Index U (U.obj X) ⦋n⦌ =>
    π F s.append ≫ eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl)

/-- On any input chain the extra codegeneracy selects its extension. The transport
identifies the unchanged first vertex with the original first vertex. -/
@[reassoc] theorem extra_π_append (s : Index U (U.obj X) ⦋n⦌) :
    extra U F X n ≫ π F s = π F s.append ≫
      eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl) := by
  dsimp only [extra, π]
  erw [Pi.lift_comp_π]

/-- Projection formula for the extra codegeneracy, indexed by the extended chain. -/
@[reassoc] theorem extra_π (s : Index U (U.obj X) ⦋n + 1⦌) (hs : s.EndsAtId) :
    extra U F X n ≫ π F (s.restrict (Index.incl n)) = π F s := by
  have h : (s.restrict (Index.incl n)).append = s := by
    rw [Index.incl_eq, hs.restrict_append]
  rw [extra_π_append]
  exact Pi.π_comp_eqToHom (coeff F) h

section

private theorem hom_ext_terminal {P : E} {f g : P ⟶ (B).obj ⦋n⦌}
    (h : ∀ s : Index U (U.obj X) ⦋n + 1⦌, s.EndsAtId →
      f ≫ π F (s.restrict (Index.incl n)) = g ≫ π F (s.restrict (Index.incl n))) :
    f = g := by
  apply hom_ext
  intro r
  exact r.append_incl ▸ h _ r.append_endsAtId

end

/-- The last coface is split by the extra codegeneracy. -/
@[reassoc] theorem last_comp_extra (n : ℕ) :
    (B).map (δ (Fin.last (n + 1))) ≫ extra U F X n = 𝟙 _ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, last_map_π, Category.id_comp]

/-- The extra codegeneracy commutes with any simplex operator extended to
the larger ordinals by sending the new last vertex to the new last vertex. -/
@[reassoc] theorem map_comp_extra (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : δ (Fin.last (m + 1)) ≫ φ = θ ≫ δ (Fin.last (n + 1)))
    (e : φ.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)) :
    (B).map φ ≫ extra U F X n = extra U F X m ≫ (B).map θ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← (B).map_comp_assoc, ← h, (B).map_comp_assoc, map_π, last_map_π_assoc,
    extra_π_assoc U F X _ (hs.restrict φ e)]
  rfl

/-- Cofaces other than the last commute with the contraction. -/
@[reassoc] theorem δ_comp_extra (i : Fin (n + 2)) :
    (B).map (δ i.castSucc) ≫ extra U F X (n + 1) = extra U F X n ≫ (B).map (δ i) := by
  apply map_comp_extra
  · exact (δ_comp_δ (Fin.le_last i)).symm
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))

/-- Codegeneracies commute with the contraction. -/
@[reassoc] theorem σ_comp_extra (i : Fin (n + 1)) :
    (B).map (σ i.castSucc) ≫ extra U F X n = extra U F X (n + 1) ≫ (B).map (σ i) := by
  apply map_comp_extra
  · exact δ_comp_σ_of_gt (Fin.castSucc_lt_last i)
  · exact (Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i.castSucc)).trans
      (Fin.pred_succ (Fin.last (n + 1)))

/-- In degree zero the first coface followed by the contraction factors
through evaluation at the identity and the augmentation. -/
@[reassoc] theorem first_comp_extra :
    (B).map (δ (0 : Fin 2)) ≫ extra U F X 0 =
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ := by
  apply hom_ext_terminal
  intro s hs
  have h := (hs.restrict (δ (0 : Fin 2)) rfl).eq_point
  have hn (i : Fin 2) :
      ((augmentation U F).app (op X)).app ⦋0⦌ ≫ (B).map (δ i) =
        ((augmentation U F).app (op X)).app ⦋1⦌ := by
    exact (CategoryTheory.NatTrans.naturality ((augmentation U F).app (op X)) (δ i)).symm.trans
      (Category.id_comp _)
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), hn, ← hn 0, Category.assoc,
    map_π]
  have hp (i : Index U (U.obj X) ⦋0⦌) (hi : i = Index.point U X) :
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ π F i = π F i := by
    subst i
    change retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X =
      retraction U F X
    erw [augmentation_retraction, Category.comp_id]
  erw [← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), ← Category.assoc, hp _ h]
  rfl

/-- At a chain already ending in the identity chart, appending it once
more amounts to repeating the last vertex. -/
@[reassoc] theorem extra_π_endsAtId (s : Index U (U.obj X) ⦋n⦌) (hs : s.EndsAtId) :
    extra U F X n ≫ π F s = (B).map (σ (Fin.last n)) ≫ π F s := by
  have e := hs.restrict (σ (Fin.last n)) (Fin.predAbove_succ_self (Fin.last n))
  have h : δ (Fin.last (n + 1)) ≫ σ (Fin.last n) = 𝟙 _ := δ_comp_σ_succ
  calc
    _ = extra U F X n ≫ (B).map (δ (Fin.last (n + 1))) ≫ (B).map (σ (Fin.last n)) ≫
        π F s := by rw [← (B).map_comp_assoc, h, (B).map_id, Category.id_comp]
    _ = _ := by
      rw [map_π, last_map_π_assoc]
      exact extra_π_assoc U F X _ e _

/-- In degree zero the same repetition law holds for the retraction. -/
@[reassoc] theorem extra_retraction :
    extra U F X 0 ≫ retraction U F X = (B).map (σ (0 : Fin 1)) ≫ retraction U F X :=
  extra_π_endsAtId U F X (Index.point U X) ⟨rfl, (U.map_id X).symm⟩

/-- Applying the contraction twice repeats the terminal chart. -/
@[reassoc] theorem extra_comp_extra (n : ℕ) :
    extra U F X (n + 1) ≫ extra U F X n =
      (B).map (σ (Fin.last (n + 1))) ≫ extra U F X n := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, Category.assoc, extra_π U F X s hs]
  exact extra_π_endsAtId U F X s hs

/-- Mathlib's extra degeneracy is at the first vertex of a simplicial object.
Reverse the ordinals and pass to the opposite category to put the affine
augmentation in this convention. -/
@[expose] def reversedAugmented : SimplicialObject.Augmented Eᵒᵖ where
  left := (SimplexCategory.rev ⋙ B).op
  right := op (F.obj (op X))
  hom := NatTrans.op (Functor.whiskerLeft SimplexCategory.rev ((augmentation U F).app (op X)))

/-- The affine contraction packaged for Mathlib's simplicial homotopy API. -/
@[expose] def extraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy (reversedAugmented U F X) where
  s' := (retraction U F X).op
  s n := (extra U F X n).op
  s'_comp_ε := congrArg Quiver.Hom.op (augmentation_retraction U F X)
  s₀_comp_δ₁ := by
    apply Quiver.Hom.unop_inj
    change (B).map (SimplexCategory.rev.map (δ (1 : Fin 2))) ≫ extra U F X 0 = _
    erw [rev_map_δ]
    exact first_comp_extra U F X
  s_comp_δ₀ n := by
    apply Quiver.Hom.unop_inj
    change (B).map (SimplexCategory.rev.map (δ (0 : Fin (n + 2)))) ≫ extra U F X n = _
    erw [rev_map_δ, Fin.rev_zero]
    exact last_comp_extra U F X n
  s_comp_δ n i := by
    apply Quiver.Hom.unop_inj
    change (B).map (SimplexCategory.rev.map (δ i.succ)) ≫ extra U F X (n + 1) =
      extra U F X n ≫ (B).map (SimplexCategory.rev.map (δ i))
    erw [rev_map_δ, Fin.rev_succ, rev_map_δ]
    exact δ_comp_extra U F X i.rev
  s_comp_σ n i := by
    apply Quiver.Hom.unop_inj
    change (B).map (SimplexCategory.rev.map (σ i.succ)) ≫ extra U F X n =
      extra U F X (n + 1) ≫ (B).map (SimplexCategory.rev.map (σ i))
    erw [rev_map_σ, Fin.rev_succ, rev_map_σ]
    exact σ_comp_extra U F X i.rev

end Contraction

/-! ## Cosimplicial coefficients -/

section Diagonal

variable (G : Cᵒᵖ ⥤ SimplexCategory ⥤ E)

/-- In coefficient degree `i`, the projections still detect equality. -/
theorem hom_ext_app {U : C ⥤ D} {G : Cᵒᵖ ⥤ SimplexCategory ⥤ E}
    {P : E} {i : SimplexCategory} {f g : P ⟶ (((bar U G).obj (op Y)).obj a).obj i}
    (h : ∀ s : Index U Y a, f ≫ (π G s).app i = g ≫ (π G s).app i) : f = g := by
  apply (cancel_mono (piObjIso (coeff G : Index U Y a → SimplexCategory ⥤ E) i).hom).mp
  apply Pi.hom_ext
  intro s
  erw [Category.assoc, piObjIso_hom_comp_π, Category.assoc, piObjIso_hom_comp_π]
  exact h s

/-- The base pullback formula in each coefficient degree. -/
@[reassoc] theorem pullback_π_app {U : C ⥤ D} (f : Y ⟶ Z) (s : Index U Y a)
    (i : SimplexCategory) :
    (((bar U G).map f.op).app a).app i ≫ (π G s).app i = (π G (s.post f)).app i :=
  NatTrans.congr_app (pullback_π G f s) i

/-- The chain direction of the bicosimplicial replacement in coefficient degree `i`. -/
@[reassoc] theorem map_π_app {U : C ⥤ D} (θ : a ⟶ b) (s : Index U Y b)
    (i : SimplexCategory) :
    (((bar U G).obj (op Y)).map θ).app i ≫ (π G s).app i =
      (π G (s.restrict θ)).app i ≫ (G.map (s.first θ).op).app i :=
  NatTrans.congr_app (map_π G θ s) i

/-- Apply a chain operator and a coefficient operator, then project. -/
@[reassoc] theorem bimap_π {U : C ⥤ D} (θ : a ⟶ b) {i j : SimplexCategory}
    (φ : i ⟶ j) (s : Index U Y b) :
    (((bar U G).obj (op Y)).map θ).app i ≫ (((bar U G).obj (op Y)).obj b).map φ ≫
      (π G s).app j =
    (π G (s.restrict θ)).app i ≫ (G.map (s.first θ).op).app i ≫
      (G.obj (op (s.chain.obj 0))).map φ := by
  rw [(π G s).naturality, map_π_app_assoc]

/-- The diagonal, strictly contravariant in the base. -/
@[expose] def diagonal : Dᵒᵖ ⥤ SimplexCategory ⥤ E :=
  bar U G ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

/-- Project from the diagonal to the first chart in the matching degree. -/
@[expose] def diagonalπ {U : C ⥤ D} (s : Index U Y a) :
    ((diagonal U G).obj (op Y)).obj a ⟶ (G.obj (op (s.chain.obj 0))).obj a :=
  (π G s).app a

theorem diagonalπ_eq {U : C ⥤ D} (s : Index U Y a) :
    diagonalπ G s = (π G s).app a := rfl

/-- To check equality of maps into the diagonal, check each projection. -/
theorem diagonal_hom_ext {U : C ⥤ D} {G : Cᵒᵖ ⥤ SimplexCategory ⥤ E} {P : E}
    {f g : P ⟶ ((diagonal U G).obj (op Y)).obj a}
    (h : ∀ s : Index U Y a, f ≫ diagonalπ G s = g ≫ diagonalπ G s) : f = g :=
  hom_ext_app (G := G) (U := U) (Y := Y) (a := a) (i := a) h

/-- The diagonal map acts by the same operator in both directions. -/
@[reassoc] theorem diagonal_map_π {U : C ⥤ D} (θ : a ⟶ b) (s : Index U Y b) :
    ((diagonal U G).obj (op Y)).map θ ≫ diagonalπ G s =
      diagonalπ G (s.restrict θ) ≫ (G.map (s.first θ).op).app a ≫
        (G.obj (op (s.chain.obj 0))).map θ := by
  erw [Category.assoc]
  exact bimap_π G θ θ s

/-- The diagonal still uses postcomposition on every base map. -/
@[reassoc] theorem diagonal_pullback_π {U : C ⥤ D} (f : Y ⟶ Z) (s : Index U Y a) :
    ((diagonal U G).map f.op).app a ≫ diagonalπ G s = diagonalπ G (s.post f) :=
  pullback_π_app G f s a

variable [U.Full] [U.Faithful]

/-- The affine augmentation after taking the diagonal in the two simplex directions. -/
@[expose] def diagonalAugmentation : G ⟶ U.op ⋙ diagonal U G where
  app X :=
    { app a := (((augmentation U G).app X).app a).app a
      naturality := by
        intro a b θ
        let η := (augmentation U G).app X
        have hn : η.app a ≫ ((bar U G).obj (U.op.obj X)).map θ = η.app b :=
          (η.naturality θ).symm.trans (Category.id_comp _)
        change (G.obj X).map θ ≫ (η.app b).app b = (η.app a).app a ≫
          (((bar U G).obj (U.op.obj X)).map θ).app a ≫
            (((bar U G).obj (U.op.obj X)).obj b).map θ
        erw [(η.app b).naturality, ← Category.assoc, ← NatTrans.comp_app, hn]
        rfl }
  naturality _ _ f := NatTrans.ext (funext fun i =>
    NatTrans.congr_app (NatTrans.congr_app ((augmentation U G).naturality f) i) i)

/-- Projection of the diagonal augmentation in a single degree. -/
@[reassoc] theorem diagonalAugmentation_π (X : C) (s : Index U (U.obj X) a) :
    ((diagonalAugmentation U G).app (op X)).app a ≫ diagonalπ G s =
      (G.map (U.preimage s.base).op).app a :=
  NatTrans.congr_app (augmentation_π U G X s) a

end Diagonal

end Masullo.ADII.Descent.AffineBar
