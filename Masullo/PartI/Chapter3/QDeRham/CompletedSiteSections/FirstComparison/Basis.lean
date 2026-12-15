module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Envelopes
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Site

/-!
# The first level on the affine basis of the global GB site

ADII v1, Theorem 8.2.1, p. 18 and GB Definition 6.1.1, p. 30.
Use the given scheme isomorphism to transport closed opens, their rings and
the residue markings. This gives a functor on whole thickenings for arbitrary
changes of label. No algebra generators are identified unless their
restrictions to the smaller affine open agree.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Limits Opposite AlgebraicGeometry Descent Crystalline
open scoped AlgebraicGeometry Pointwise
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Pos(" Y ")" => ObjectProperty.FullSubcategory (positive Y)
local notation "SpecZ" => Spec (CommRingCat.of ℤ)
local notation "Zpd" => trivialDividedPowerScheme SpecZ

private theorem top_affine (S : DividedPowerScheme.{0}) (w : S = Zpd) :
    IsAffineOpen (⊤ : S.scheme.Opens) := by
  subst S
  exact isAffineOpen_top SpecZ

private def baseInt (S : DividedPowerScheme.{0}) (w : S = Zpd) :
    (S.dividedPowers.toDividedPowerRing (op ⊤)) ≃+* ℤ := by
  subst S
  exact (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv

private theorem base_zero (S : DividedPowerScheme.{0}) (w : S = Zpd) :
    (S.dividedPowers.toDividedPowerRing (op ⊤)).ideal = ⊥ := by
  subst S
  exact SheafOfModules.Submodule.bot_obj _ _

private theorem compatible_zero (A B : DividedPowerRing.{0}) (h : A.ideal = ⊥)
    (f : A →+* B) : DividedPowerRing.IsCompatible A B f := by
  have hf : A.dividedPowers.IsDPMorphism B.dividedPowers f := by
    refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
    · exact fun x hx => (Set.notMem_empty x hx).elim
    · exact fun x hx => (Set.notMem_empty x hx).elim
  have he : B.ideal + A.ideal.map f = B.ideal := by
    rw [h, Ideal.map_bot]
    exact add_zero _
  change ∃ δ : DividedPowers (B.ideal + A.ideal.map f),
    A.dividedPowers.IsDPMorphism δ f ∧ B.dividedPowers.IsDPMorphism δ (RingHom.id B)
  rw [he]
  exact ⟨B.dividedPowers, hf, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem over_int {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* ℤ)
    (f g : A →+* B) (x : A) : f x = g x := by
  obtain ⟨n,rfl⟩ := e.symm.surjective x
  exact RingHom.congr_fun (Subsingleton.elim (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)) n

section Global

variable {Y : SmSch} (H : GlobalCris.Situation.{0})

/-- Use the whole base and the inverse image of the specified affine open. -/
private def basisChart (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y)) : GlobalCris.Chart H where
  V := ⟨⊤, top_affine H.S w⟩
  U := ⟨_, i.obj.U.property.preimage_of_isIso e.hom⟩
  over := le_top

private def closedEquiv (e : H.X ≅ Y.obj) (i : Pos(Y)) : i.obj.stage.A.obj ≃+* Γ(H.X, e.hom ⁻¹ᵁ i.obj.U.val) :=
  (asIso (e.hom.app i.obj.U.val)).commRingCatIsoToRingEquiv

private def closedMap (e : H.X ≅ Y.obj) (i : Pos(Y)) : chart i.obj.stage →+* Γ(H.X, e.hom ⁻¹ᵁ i.obj.U.val) :=
  (closedEquiv H e i).toRingHom.comp (marking i.obj.stage i.property)

private theorem closed_surj (e : H.X ≅ Y.obj) (i : Pos(Y)) : Function.Surjective (closedMap H e i) :=
  (closedEquiv H e i).surjective.comp
    (i.obj.stage.augmentation_surjective.comp (identify i.obj.stage i.property).symm.surjective)

private theorem closed_ker (e : H.X ≅ Y.obj) (i : Pos(Y)) :
    RingHom.ker (closedMap H e i) = (chart i.obj.stage).ideal := by
  rw [← marking_ker i.obj.stage i.property]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact (map_eq_zero_iff _ (closedEquiv H e i).injective)

/-- Paper: GB Definition 6.1.1, p. 30. A whole first-level thickening is
an actual object on the global crystalline affine basis over the given
situation. Its bound is n! times the nth divided power ideal. -/
private def basisObject (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y)) : GlobalCris.Object H := by
  let A := (basisChart H w e i).A
  let D := chart i.obj.stage
  let a : A →+* D := (Int.castRingHom D).comp (baseInt H.S w).toRingHom
  letI : Algebra A D := a.toAlgebra
  let p : D →ₐ[A] (basisChart H w e i).base.R :=
    { __ := closedMap H e i
      commutes' := over_int (baseInt H.S w) ((closedMap H e i).comp a)
        (algebraMap (basisChart H w e i).A (basisChart H w e i).base.R) }
  let n := i.obj.n
  exact ⟨basisChart H w e i, {
    B := D
    alg := a.toAlgebra
    compatible := compatible_zero _ _ (base_zero H.S w) a
    augmentation := p
    surjective := closed_surj H e i
    ker_eq := closed_ker H e i
    bounded := ⟨⟨(n : ℕ).factorial, Nat.factorial_pos _⟩, n, quotient_bound _ _⟩ }⟩

/-- Every geometric change of index gives a GB morphism, including
restrictions on which distinct polynomial labels coalesce. -/
private def basisMap (w : H.S = Zpd) (e : H.X ≅ Y.obj) {i j : Pos(Y)} (f : i ⟶ j) :
    basisObject H w e i ⟶ basisObject H w e j where
  baseLE := le_rfl
  openLE := (TopologicalSpace.Opens.map e.hom.base).monotone f.hom.inc
  ring := chartMap (Index.subst f.hom) j.property i.property
  pd := chartMap_pd _ _ _
  base_comm x := by
    let a := algebraMap (basisObject H w e j).chart.A (basisObject H w e j).D.B
    let b := algebraMap (basisObject H w e i).chart.A (basisObject H w e i).D.B
    let r := H.S.scheme.presheaf.map (homOfLE (le_refl (⊤ : H.S.scheme.Opens))).op
    exact over_int (baseInt H.S w)
      ((chartMap (Index.subst f.hom) j.property i.property).comp a) (b.comp r.hom) x
  aug_comm x := by
    refine (congrArg (closedEquiv H e i) (marking_natural _ (Index.subst f.hom)
      j.property i.property x)).trans ?_
    exact ConcreteCategory.congr_hom (e.hom.naturality (homOfLE f.hom.inc).op)
      (marking j.obj.stage j.property x)

private theorem basis_id (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y)) :
    basisMap H w e (𝟙 i) = 𝟙 (basisObject H w e i) := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := (identify i.obj.stage i.property).surjective x
  refine (chartMap_apply (Index.subst (𝟙 i.obj)) i.property i.property z).trans ?_
  rw [Index.map_id]
  rfl

private theorem basis_comp (w : H.S = Zpd) (e : H.X ≅ Y.obj) {i j k : Pos(Y)}
    (f : i ⟶ j) (g : j ⟶ k) :
    basisMap H w e (f ≫ g) = basisMap H w e f ≫ basisMap H w e g := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := (identify k.obj.stage k.property).surjective x
  refine (chartMap_apply (Index.subst (f.hom ≫ g.hom)) k.property i.property z).trans ?_
  change _ = chartMap (Index.subst f.hom) j.property i.property
    (chartMap (Index.subst g.hom) k.property j.property (identify k.obj.stage k.property z))
  rw [Index.map_comp]
  exact ((congrArg (chartMap (Index.subst f.hom) j.property i.property)
    (chartMap_apply (Index.subst g.hom) k.property j.property z)).trans
      (chartMap_apply (Index.subst f.hom) j.property i.property _)).symm

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The global functor of whole
first-level charts into the GB crystalline affine basis. On the base
it chooses the whole spectrum of the integers. -/
def basis (w : H.S = Zpd) (e : H.X ≅ Y.obj) : Pos(Y) ⥤ GlobalCris.Object H where
  obj i := basisObject H w e i
  map f := basisMap H w e f
  map_id i := basis_id H w e i
  map_comp f g := basis_comp H w e f g

/-- On the closed scheme this functor takes the actual inverse image of U. -/
theorem basis_open (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y)) :
    ((basis H w e).obj i).chart.U.val = e.hom ⁻¹ᵁ i.obj.U.val := by
  simp only [basis, basisObject, basisChart]

/-- The ambient PD ring agrees with the ordinary finite quotient. -/
theorem basis_ring (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y)) :
    ((basis H w e).obj i).D.B = chart i.obj.stage := by
  simp only [basis, basisObject]

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. On all whole thickenings, the
specified additive groups are precisely the ones obtained by evaluating
the global GB structure crystal. The comparison is natural even when
the affine open, labels, simplex and precision all change. -/
theorem basis_iso (w : H.S = Zpd) (e : H.X ≅ Y.obj) :
    Nonempty (coefficients Y ≅ (basis H w e).op ⋙
      ((GlobalCris.coefficients H).obj (GlobalCris.structureCrystal H)).presheaf ⋙
        AddCommGrpCat.uliftFunctor.{1,0}) := by
  rw [GlobalCris.coefficients_structureCrystal]
  let c (i : Pos(Y)) : ULift.{1} i.obj.stage.ring ≃+ ULift.{1} (chart i.obj.stage) :=
    AddEquiv.ulift.trans ((identify i.obj.stage i.property).toAddEquiv.trans AddEquiv.ulift.symm)
  refine ⟨NatIso.ofComponents (fun i => (c i.unop).toAddCommGrpIso) ?_⟩
  intro i j f
  ext x
  exact ULift.ext (chartMap_apply (Index.subst f.unop.hom)
    i.unop.property j.unop.property x.down).symm

end Global

section Lifts

variable {Y : SmSch} {H : GlobalCris.Situation.{0}}

/-- The labelled vertex in the ambient PD ring of a global basis object. -/
def endpoint (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y))
    (j : Fin (i.obj.a.len+1)) (v : i.obj.V.val) : ((basis H w e).obj i).D.B :=
  identify i.obj.stage i.property (i.obj.stage.variableAt j v)

/-- The residue of a labelled vertex is the prescribed section on the closed open. -/
private theorem endpoint_augmentation (w : H.S = Zpd) (e : H.X ≅ Y.obj) (i : Pos(Y))
    (j : Fin (i.obj.a.len+1)) (v : i.obj.V.val) :
    ((basis H w e).obj i).D.augmentation (endpoint w e i j v) =
      e.hom.app i.obj.U.val v.val := by
  exact congrArg (closedEquiv H e i) ((marking_apply i.obj.stage i.property _).trans
    (i.obj.stage.augmentation_variable j v))

/-- The change of chart on the global affine basis is the indicated
substitution on all labelled endpoints. -/
theorem endpoint_map (w : H.S = Zpd) (e : H.X ≅ Y.obj) {i k : Pos(Y)} (f : i ⟶ k)
    (j : Fin (k.obj.a.len+1)) (v : k.obj.V.val) :
    ((basis H w e).map f).ring (endpoint w e k j v) =
      endpoint w e i (f.hom.θ.toOrderHom j)
        ⟨Y.obj.presheaf.map (homOfLE f.hom.inc).op v.val, f.hom.labels _ v.property⟩ :=
  chartMap_variable (Index.subst f.hom) k.property i.property j v

/-- Maps from any GB test object to a labelled thickening are determined
by the images of the specified variables. -/
theorem basis_ext (w : H.S = Zpd) (e : H.X ≅ Y.obj) (T : GlobalCris.Object H)
    (i : Pos(Y)) (a b : T ⟶ (basis H w e).obj i)
    (h : ∀ j v, a.ring (endpoint w e i j v) = b.ring (endpoint w e i j v)) : a = b := by
  apply GlobalCris.Hom.ext
  exact congrArg DividedPowers.DPMorphism.toRingHom
    (chart_hom_ext i.obj.stage i.property (DividedPowers.DPMorphism.mk' a.pd)
      (DividedPowers.DPMorphism.mk' b.pd) h)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Above a factorial bound for the
test object, every tuple of lifts of the restricted generators is attained
by a unique map to the indicated whole thickening on the GB site. -/
theorem basis_lift (w : H.S = Zpd) (e : H.X ≅ Y.obj) (T : GlobalCris.Object H)
    (i : Pos(Y)) (hu : T.chart.U.val ≤ e.hom ⁻¹ᵁ i.obj.U.val)
    (hb : (pdSystem T.D.B.dividedPowers).level i.obj.n = ⊥)
    (x : Fin (i.obj.a.len+1) → i.obj.V.val → T.D.B)
    (hx : ∀ j v, T.D.augmentation (x j v) =
      H.X.presheaf.map (homOfLE hu).op (e.hom.app i.obj.U.val v.val)) :
    ∃! a : T ⟶ (basis H w e).obj i, ∀ j v, a.ring (endpoint w e i j v) = x j v := by
  let r := (H.X.presheaf.map (homOfLE hu).op).hom
  let R := r.comp (closedEquiv H e i).toRingHom
  obtain ⟨g,hg,-⟩ := chart_lift i.obj.stage i.property T.D.B T.D.augmentation.toRingHom
    T.D.ker_eq R hb x hx
  let p := T.D.augmentation.toRingHom
  let q := r.comp (closedMap H e i)
  let a : T.D.B ⟶ botDPRing T.chart.base.R := dpMorphismToBot _ p
    (fun _ hz => RingHom.mem_ker.mp (T.D.ker_eq.symm ▸ hz))
  let b : chart i.obj.stage ⟶ botDPRing T.chart.base.R :=
    dpMorphismToBot _ q (fun z hz => by
      have hz' : closedMap H e i z = 0 := RingHom.mem_ker.mp ((closed_ker H e i).symm ▸ hz)
      exact (congrArg r hz').trans (map_zero _))
  have he : g ≫ a = b := by
    apply chart_hom_ext i.obj.stage i.property
    intro j v
    exact (congrArg a (hg j v)).trans ((hx j v).trans
      (congrArg r (endpoint_augmentation w e i j v)).symm)
  let u : T ⟶ (basis H w e).obj i :=
    { baseLE := le_top
      openLE := hu
      ring := g.toRingHom
      pd := g.isDPMorphism
      base_comm y := over_int (baseInt H.S w)
        (g.toRingHom.comp (algebraMap (basisObject H w e i).chart.A (basisObject H w e i).D.B))
        ((algebraMap T.chart.A T.D.B).comp (H.S.scheme.presheaf.map
          (homOfLE (show T.chart.V.val ≤ ⊤ from le_top)).op).hom) y
      aug_comm y := ConcreteCategory.congr_hom he y }
  refine ⟨u, hg, fun v hv => basis_ext w e T i v u ?_⟩
  exact fun j z => (hv j z).trans (hg j z).symm

end Lifts

section Finality

open scoped Simplicial
open Masullo.ADII.Affine

variable {Y : SmSch} {H : GlobalCris.Situation.{0}}

private def node (L : LabelledOpen Y) (n : ℕ+) (k : ℕ) : Pos(Y) :=
  ⟨⟨L.U, L.V, ⦋k⦌, 1, n⟩, rfl⟩

private def vertex (L : LabelledOpen Y) (n : ℕ+) (j : Fin 2) :
    node L n 1 ⟶ node L n 0 :=
  ObjectProperty.homMk (show Index.Hom _ _ from
    ⟨le_rfl, Index.labels_id (node L n 0).obj, SimplexCategory.const _ _ j, le_rfl, le_rfl⟩)

private theorem vertex_eval (w : H.S = Zpd) (e : H.X ≅ Y.obj)
    (L : LabelledOpen Y) (n : ℕ+) (j : Fin 2) (b : Fin 1) (v : L.V.val) :
    ((basis H w e).map (vertex L n j)).ring (endpoint w e (node L n 0) b v) =
      endpoint w e (node L n 1) j v := by
  refine (endpoint_map w e (vertex L n j) b v).trans ?_
  apply congrArg (endpoint w e (node L n 1) j)
  apply Subtype.ext
  change Y.obj.presheaf.map (homOfLE (le_refl L.U.val)).op v.val = v.val
  rw [show homOfLE (le_refl L.U.val) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Y.obj.presheaf.map_id]
  rfl

private theorem vertex_zigzag (w : H.S = Zpd) (e : H.X ≅ Y.obj)
    (T : GlobalCris.Object H) (L : LabelledOpen Y) (n : ℕ+)
    (hb : (pdSystem T.D.B.dividedPowers).level n = ⊥)
    (a b : T ⟶ (basis H w e).obj (node L n 0)) :
    Zigzag (StructuredArrow.mk (T := basis H w e) a) (StructuredArrow.mk b) := by
  let f : Fin 2 → (T ⟶ (basis H w e).obj (node L n 0)) := ![a,b]
  let x (j : Fin 2) (v : L.V.val) := (f j).ring (endpoint w e (node L n 0) 0 v)
  have hu : T.chart.U.val ≤ e.hom ⁻¹ᵁ L.U.val := a.openLE
  obtain ⟨d, hd, -⟩ := basis_lift w e T (node L n 1) hu hb x (fun j v => by
    exact ((f j).aug_comm _).trans (congrArg (H.X.presheaf.map (homOfLE hu).op)
      (endpoint_augmentation w e (node L n 0) 0 v)))
  have h (j : Fin 2) : d ≫ (basis H w e).map (vertex L n j) = f j := by
    apply basis_ext
    intro z v
    have hz : z = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst z
    exact (congrArg d.ring (vertex_eval w e L n j 0 v)).trans (hd j v)
  let C := StructuredArrow.mk (T := basis H w e) d
  exact Zigzag.of_inv_hom (j₂ := C) (StructuredArrow.homMk (vertex L n 0) (h 0))
    (StructuredArrow.homMk (vertex L n 1) (h 1))

private def labels (i : Pos(Y)) : LabelledOpen Y := ⟨i.obj.U, i.obj.V⟩

private def collapse (i : Pos(Y)) (n : ℕ+) (hn : i.obj.n ≤ n) :
    i ⟶ node (labels i) n 0 :=
  ObjectProperty.homMk (show Index.Hom _ _ from ⟨le_rfl, Index.labels_id i.obj,
    SimplexCategory.const _ _ 0, le_of_eq (show i.obj.m = 1 from i.property), hn⟩)

private def narrow {L M : LabelledOpen Y} (n : ℕ+) (h : L ≤ M) :
    node M n 0 ⟶ node L n 0 :=
  let a : LabelledOpen.Restricts L M := h
  ObjectProperty.homMk (show Index.Hom _ _ from ⟨a.inc, a.labels, 𝟙 _, le_rfl, le_rfl⟩)

private theorem to_common (w : H.S = Zpd) (e : H.X ≅ Y.obj) (T : GlobalCris.Object H)
    (M : LabelledOpen Y) (n : ℕ+) (hb : (pdSystem T.D.B.dividedPowers).level n = ⊥)
    (a : StructuredArrow T (basis H w e)) (hn : a.right.obj.n ≤ n) (hl : labels a.right ≤ M)
    (b : T ⟶ (basis H w e).obj (node M n 0)) :
    Zigzag a (StructuredArrow.mk b) := by
  let d := collapse a.right n hn
  let c := narrow n hl
  let B := StructuredArrow.mk (T := basis H w e) b
  have h := vertex_zigzag w e T (labels a.right) n hb (a.hom ≫ (basis H w e).map d)
    (b ≫ (basis H w e).map c)
  exact (Zigzag.of_hom (StructuredArrow.homMk' a d)).trans
    (h.trans (Zigzag.of_inv (StructuredArrow.homMk' B c)))

private def original (T : GlobalCris.Object H) (e : H.X ≅ Y.obj) : Y.obj.affineOpens :=
  ⟨_, T.chart.U.property.preimage_of_isIso e.inv⟩

private theorem original_over (T : GlobalCris.Object H) (e : H.X ≅ Y.obj) :
    T.chart.U.val ≤ e.hom ⁻¹ᵁ (original T e).val := by
  change T.chart.U.val ≤ e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ T.chart.U.val)
  rw [← Scheme.Hom.comp_preimage, e.hom_inv_id, Scheme.Hom.id_preimage]

private theorem original_le (w : H.S = Zpd) (e : H.X ≅ Y.obj)
    (T : GlobalCris.Object H) (a : StructuredArrow T (basis H w e)) :
    (original T e).val ≤ a.right.obj.U.val := by
  have h : T.chart.U.val ≤ e.hom ⁻¹ᵁ a.right.obj.U.val := a.hom.openLE
  refine ((TopologicalSpace.Opens.map e.inv.base).monotone h).trans ?_
  change e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ a.right.obj.U.val) ≤ _
  rw [← Scheme.Hom.comp_preimage, e.inv_hom_id, Scheme.Hom.id_preimage]

private theorem has_map (w : H.S = Zpd) (e : H.X ≅ Y.obj)
    (T : GlobalCris.Object H) (V : generatingSets Γ(Y.obj, (original T e).val))
    (n : ℕ+) (hb : (pdSystem T.D.B.dividedPowers).level n = ⊥) :
    Nonempty (T ⟶ (basis H w e).obj (node ⟨original T e, V⟩ n 0)) := by
  let r := H.X.presheaf.map (homOfLE (original_over T e)).op
  let x (v : V.val) := (T.D.surjective (r (e.hom.app (original T e).val v.val))).choose
  exact ⟨(basis_lift w e T _ (original_over T e) hb (fun _ => x)
    (fun _ v => (T.D.surjective _).choose_spec)).choose⟩

private theorem enlarge {U : Y.obj.affineOpens} (L M : LabelledOpen Y)
    (h : U.val ≤ L.U.val) (g : U.val ≤ M.U.val) :
    ∃ V : generatingSets Γ(Y.obj, U.val),
      L ≤ (⟨U,V⟩ : LabelledOpen Y) ∧ M ≤ (⟨U,V⟩ : LabelledOpen Y) := by
  classical
  obtain ⟨B⟩ := (generatingSets_filtered ⟨_, smooth_open Y U⟩).nonempty
  let r := Y.obj.presheaf.map (homOfLE h).op
  let s := Y.obj.presheaf.map (homOfLE g).op
  let V := B.val ∪ (L.V.val.image r ∪ M.V.val.image s)
  have hv : V ∈ generatingSets Γ(Y.obj, U.val) := top_unique
    (B.property.symm.trans_le (Algebra.adjoin_mono (show B.val ⊆ V from Finset.subset_union_left)))
  refine ⟨⟨V,hv⟩, ⟨h, fun v hv => ?_⟩, ⟨g, fun v hv => ?_⟩⟩
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r hv))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s hv))

/-- The geometric whole-chart functor is final. For each test thickening,
pass to a precision dominating its factorial bound, and use a one-simplex
to compare two choices of lifts. Affine labels can then be enlarged on
the closed open of the test thickening. -/
theorem basis_final (w : H.S = Zpd) (e : H.X ≅ Y.obj) : (basis H w e).Final := by
  constructor
  intro T
  obtain ⟨n,hn⟩ := T.factorial_bound
  have hb : (pdSystem T.D.B.dividedPowers).level n = ⊥ := hn
  have : Nonempty (StructuredArrow T (basis H w e)) := by
    obtain ⟨V⟩ := (generatingSets_filtered ⟨_, smooth_open Y (original T e)⟩).nonempty
    obtain ⟨g⟩ := has_map w e T V n hb
    exact ⟨StructuredArrow.mk g⟩
  apply zigzag_isConnected
  intro x y
  obtain ⟨V,hx,hy⟩ := enlarge (U := original T e) (labels x.right) (labels y.right)
    (original_le w e T x) (original_le w e T y)
  let k := max n (max x.right.obj.n y.right.obj.n)
  have hk : (pdSystem T.D.B.dividedPowers).level k = ⊥ :=
    bot_unique (((pdSystem T.D.B.dividedPowers).anti
      ((PNat.coe_le_coe _ _).mpr (show n ≤ k from le_max_left _ _))).trans_eq hb)
  obtain ⟨g⟩ := has_map w e T V k hk
  exact (to_common w e T _ k hk x ((le_max_left _ _).trans (le_max_right _ _)) hx g).trans
    (to_common w e T _ k hk y ((le_max_right _ _).trans (le_max_right _ _)) hy g).symm

/-- Ordinary sections of the GB structure crystal on the full affine basis
are exactly the compatible families of first-level coefficients. -/
theorem basis_limit (w : H.S = Zpd) (e : H.X ≅ Y.obj) :
    Nonempty (limit (coefficients Y) ≅
      limit (((GlobalCris.coefficients H).obj (GlobalCris.structureCrystal H)).presheaf ⋙
        AddCommGrpCat.uliftFunctor.{1,0})) := by
  have := basis_final w e
  exact ⟨lim.mapIso (basis_iso H w e).some ≪≫
    (Functor.Initial.limIso (basis H w e).op).app _⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Ordinary sections on the entire
induced first-level site agree with ordinary sections of the structure
crystal on the global GB site, with both groups lifted to universe one. -/
theorem first_sections (w : H.S = Zpd) (e : H.X ≅ Y.obj) :
    Nonempty (limit (additive Y).obj ≅
      limit (((GlobalCris.coefficients H).obj (GlobalCris.structureCrystal H)).presheaf ⋙
        AddCommGrpCat.uliftFunctor.{1,0})) := by
  have := whole_final Y
  exact ⟨(Functor.Initial.limIso (wholeFirst Y).op).symm.app (additive Y).obj ≪≫
    lim.mapIso (coefficients_iso Y).some.symm ≪≫ (basis_limit w e).some⟩

end Finality

end Masullo.ADII.Site.FirstComparison
