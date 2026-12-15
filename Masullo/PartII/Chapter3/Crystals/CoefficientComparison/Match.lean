module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Edge
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Transport
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Evaluation at a common list identifies the affine and global crystals.
These identifications commute with both maps of the first-order pair. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

section BaseChange

/-- Transport an evaluation from one lift to an isomorphic target ring. -/
private theorem compare_equiv {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    (a : R →+* S) (b : R →+* T) (q : S ≃+* T) (hq : q.toRingHom.comp a = b)
    (e : (extendScalars a).obj M ≅ N) (g : (extendScalars b).obj M ≅ L) :
    ∃ l : N ≃+ L, (∀ s x, l (s • x) = q s • l x) ∧
      ∀ x, l (onGen a e x) = onGen b g x := by
  obtain ⟨c, hc⟩ := comp_iso a q.toRingHom b hq e
  let f := c.symm ≪≫ g
  let adj := extendRestrictScalarsAdj q.toRingHom
  let u := asIso (adj.unit.app N) ≪≫ (restrictScalars q.toRingHom).mapIso f
  refine ⟨u.toLinearEquiv.toAddEquiv, fun s x => u.toLinearEquiv.map_smul s x, fun x => ?_⟩
  exact (congrArg f.hom (hc x).symm).trans
    (congrArg (fun k => k (gen b x)) (c.hom_inv_id_assoc g.hom))

end BaseChange

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
local notation "Sp" => specialFibreSituation B
local notation "c" => specialFibreChart B C
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

section Comparison

variable {T U : Cris S} {a b : SimplexCategory} {n : ℕ+}
variable (l : @ListTest B C S ρ T a n) (r : @ListTest B C S ρ U b n)
variable {Y Z : Cris (specialFibreChart B C).base}

private theorem arrow_exists (P : Presentation B) (q : @Identification B C S ρ T Y) :
    ∃ f : (⟨c, Y⟩ : GlobalCris.Object Sp) ⟶ P.V.obj (op (ix C a n)),
      f.ring.comp (P.π (ix C a n)).toRingHom = q.ring.toRingHom.comp l.k.toRingHom := by
  let k : (C.pdEnvelope a.len).object ⟶ Y.B := .mk' (q.pd.comp _ l.k.isDPMorphism)
  have coord (x : Fin (a.len+1) × C.V) :
      Y.augmentation (k.toRingHom ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X x))) =
        B.scheme.presheaf.map (eqToHom (rfl : C.U = C.U)).op x.2.val :=
    (q.aug _).trans (((RingHom.congr_fun l.good.2.1 (MvPolynomial.X x)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)).trans
        (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op C.U)) x.2.val).symm)
  let L : ListMap (ix C a n) (⟨c, Y⟩ : GlobalCris.Object Sp) :=
    ⟨k, rfl, fun z => (congrArg q.ring (RingHom.congr_fun l.good.1 z)).trans (q.base z), coord⟩
  refine P.factor L ?_
  intro x hx
  have hz : l.k.toRingHom x = 0 := Ideal.mem_bot.mp
    (l.bound ▸ pd_le l.k.isDPMorphism n.val hx)
  exact RingHom.mem_ker.mpr ((congrArg q.ring hz).trans (map_zero _))

variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R] {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)} {G : GlobalCris.Crystal (specialFibreSituation B)} {P : Presentation B}
  {E : Crystal S}

/-- Comparison of coefficients at a specified list, with the formula
for each generator from the prismatic coefficient. -/
structure Comparison (v : Evaluation P F G) (d : AffineReduction (C := C) (S := S) F ρ E)
    (l : @ListTest B C S ρ T a n) (q : @Identification B C S ρ T Y) where
  f : (⟨c, Y⟩ : GlobalCris.Object Sp) ⟶ P.V.obj (op (ix C a n))
  square : f.ring.comp (P.π (ix C a n)).toRingHom = q.ring.toRingHom.comp l.k.toRingHom
  e : E.value T ≃+ moduleAt G ⟨c, Y⟩
  scalar : ∀ (b : T.B) m, e (b • m) = q.ring b • e m
  gen : ∀ x, e (onGen (R := (site (ix C a n)).sections) (S := T.B) l.test.scalar (l.eval d) x) =
    ((GlobalCris.coefficients Sp).obj G).map f.op
      (onGen (R := (site (ix C a n)).sections) (S := (P.V.obj (op (ix C a n))).D.B)
        (P.scalar (ix C a n)) (v.e (ix C a n)) x)

/-- Evaluate both crystals by scalar extension at one list. -/
theorem compare_list (v : Evaluation P F G) (d : AffineReduction (C := C) (S := S) F ρ E)
    (q : @Identification B C S ρ T Y) : Nonempty (Comparison v d l q) := by
  obtain ⟨f, hf⟩ := arrow_exists l P q
  let i := ix C a n
  have h : q.ring.toRingHom.comp l.test.scalar = f.ring.comp (P.scalar i) := by
    apply section_ext (B := B) (C := C) (a := a) (n := n) (R := Y.B)
    intro y
    exact (congrArg q.ring (l.scalar y)).trans ((RingHom.congr_fun hf _).symm.trans
      (congrArg f.ring (P.scalar_apply i y).symm))
  obtain ⟨b, hb⟩ := crystal_change G f (R := (site i).sections) (q := P.scalar i)
    (M := F.obj.obj (op (site i))) (v.e i)
  obtain ⟨e, he, hg⟩ := compare_equiv (R := (site i).sections) (S := T.B) (T := Y.B)
    (M := F.obj.obj (op (site i))) (N := E.value T) (L := moduleAt G ⟨c, Y⟩)
    l.test.scalar (f.ring.comp (P.scalar i)) q.ring h (l.eval d) b
  exact ⟨⟨f, hf, e, he, fun x => (hg x).trans (hb x)⟩⟩

section Ext

private theorem semilinear_ext {R D L : Type u} [CommRing R] [CommRing D] [CommRing L]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} D} {W : ModuleCat.{u} L}
    {p : R →+* D} (e : (extendScalars p).obj M ≅ N) (q : D →+* L) (a b : N →+ W)
    (ha : ∀ r x, a (r • x) = q r • a x) (hb : ∀ r x, b (r • x) = q r • b x)
    (h : ∀ x, a (onGen p e x) = b (onGen p e x)) (y : N) : a y = b y := by
  let V := (restrictScalars q).obj W
  let f : N →ₗ[D] V := { a with map_smul' := ha }
  let g : N →ₗ[D] V := { b with map_smul' := hb }
  have he : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    gen_ext_iso e (g := ModuleCat.ofHom f) (h := ModuleCat.ofHom g) h
  exact ConcreteCategory.congr_hom he y

end Ext

variable {q : @Identification B C S ρ T Y} {q' : @Identification B C S ρ U Z}
  {v : Evaluation P F G} {d : AffineReduction (C := C) (S := S) F ρ E}

private theorem comp_arrow (A : Comparison v d l q) (D : Comparison v d r q')
    (θ : a ⟶ b) (f : T ⟶ U) (g : Y ⟶ Z)
    (hx : ∀ i w, r.x (θ.toOrderHom i) w = f.hom (l.x i w))
    (hg : ∀ x, q'.ring (f.hom x) = g.hom (q.ring x)) :
    D.f ≫ P.V.map (move C n θ).op = (c).fixed.map g.op ≫ A.f := by
  apply GlobalCris.Hom.ext
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := P.surj (ix C a n) y
  exact (congrArg D.f.ring (RingHom.congr_fun (P.natural (move C n θ)) x)).trans
    ((RingHom.congr_fun D.square _).trans
      ((congrArg q'.ring (RingHom.congr_fun (l.subst r θ f hx) x)).trans
        ((hg _).trans (congrArg g.hom (RingHom.congr_fun A.square x).symm))))

/-- The comparison at the common list is natural for a matching
substitution and a compatible pair of thickening arrows. -/
theorem Comparison.natural (A : Comparison v d l q) (D : Comparison v d r q')
    (θ : a ⟶ b) (f : T ⟶ U) (g : Y ⟶ Z)
    (hx : ∀ i w, r.x (θ.toOrderHom i) w = f.hom (l.x i w))
    (hg : ∀ x, q'.ring (f.hom x) = g.hom (q.ring x)) (m : E.value T) :
    D.e (E.obj.map f.op.op m) =
      ((GlobalCris.coefficients Sp).obj G).map ((c).fixed.map g.op).op (A.e m) := by
  let L := (GlobalCris.coefficients Sp).obj G
  let t := move C n θ
  let u := (c).fixed.map g.op
  let α : E.value T →+ moduleAt G ⟨c, Z⟩ :=
    D.e.toAddMonoidHom.comp (E.obj.map f.op.op).hom.toAddMonoidHom
  let β : E.value T →+ moduleAt G ⟨c, Z⟩ :=
    (L.map u.op).hom.toAddMonoidHom.comp A.e.toAddMonoidHom
  refine semilinear_ext (R := (site (ix C a n)).sections) (D := T.B) (L := Z.B)
    (M := F.obj.obj (op (site (ix C a n)))) (N := E.value T) (W := moduleAt G ⟨c, Z⟩)
    (p := l.test.scalar) (l.eval d) (g.hom.toRingHom.comp q.ring.toRingHom) α β ?_ ?_ ?_ m
  · intro b x
    exact (congrArg D.e (E.obj.map_smul f.op.op b x)).trans
      ((D.scalar (f.hom b) _).trans (congrArg (· • α x) (hg b)))
  · intro b x
    exact (congrArg (L.map u.op) (A.scalar b x)).trans (L.map_smul u.op (q.ring b) _)
  · intro x
    let y := onGen (R := (site (ix C a n)).sections) (S := (P.V.obj (op (ix C a n))).D.B)
      (P.scalar (ix C a n)) (v.e (ix C a n)) x
    exact (congrArg D.e (l.natural r d θ f hx x).symm).trans ((D.gen _).trans
      ((congrArg (L.map D.f.op) (v.natural t x).symm).trans
        ((L.map_comp_apply (P.V.map t.op).op D.f.op y).symm.trans
          ((L.congr_map_apply (congrArg Quiver.Hom.op (comp_arrow l r A D θ f g hx hg)) y).trans
            ((L.map_comp_apply A.f.op u.op y).trans (congrArg (L.map u.op) (A.gen x).symm))))))

end Comparison
end Masullo.ADIV.FibreConnection
