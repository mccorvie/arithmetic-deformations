module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Diagram
public import Mathlib.Algebra.Homology.CommSq
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The completed principal localizations
of one PD presentation give a short exact sequence of cosimplicial
modules. The maps to the three chosen test presentations are compatible
with the entire square. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "Q[" X "," i "," n "]" => D[X,i] ⧸ System.level F[X,i] n
local notation "R₀" => A ⧸ G.I
local notation "Poly[" X "]" => MvPolynomial (DiagonalChart.V (SmoothChart.chart X)) (R₀)


section
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

/-- The module structure induced by a scalar map. -/
@[expose] public def moduleOf (r : R →+* B) : ModuleCat.{u} R :=
  letI := r.toAlgebra
  ModuleCat.of R B

/-- Linearization of a ring homomorphism preserving scalars. -/
@[expose] public def moduleMap {r : R →+* B} {s : R →+* C} (f : B →+* C)
    (e : ∀ x, f (r x) = s x) : moduleOf r ⟶ moduleOf s :=
  letI := r.toAlgebra
  letI := s.toAlgebra
  ModuleCat.ofHom (show B →ₗ[R] C from
    { toFun := f
      map_add' := map_add f
      map_smul' := fun x y => by
        change f (r x * y) = s x * f y
        rw [map_mul, e] })

end

local notation "res" => ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)

/-- Scalar map into a completed localized presentation. -/
@[expose] public def sc (X : SmoothChart g) (i : Δ) (u : Poly[X]) : (R₀) →+* localized X i u :=
  (locLimit X i u).comp (algebraMap (R₀) _)

/-- A simplex substitution on localized modules. -/
@[expose] public def along (θ : i ⟶ j) (u : Poly[X]) :
    (res).obj (moduleOf (sc X i u)) ⟶ (res).obj (moduleOf (sc X j u)) :=
  (res).map (moduleMap (changeLimit θ u) (fun x =>
    (RingHom.congr_fun (changeLimit_loc θ u) (algebraMap (R₀) _ x)).trans
      (congrArg (locLimit X j u) (pdLimit_scalar (𝟙 X) θ x))))

/-- The localized cosimplicial module, completed after localization. -/
@[expose] public def localPD (X : SmoothChart g) (u : Poly[X]) : Δ ⥤ ModuleCat.{u} A where
  obj i := (res).obj (moduleOf (sc X i u))
  map θ := along θ u
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun x => RingHom.congr_fun (changeLimit_id i u) x)
  map_comp θ η := ModuleCat.hom_ext (LinearMap.ext fun x =>
    RingHom.congr_fun (changeLimit_comp θ η u) x)

/-- Localization on the whole cosimplicial PD diagram. -/
public def openMap (X : SmoothChart g) (u : Poly[X]) : (special g).obj X ⟶ localPD X u where
  app i := (res).map (moduleMap (r := algebraMap (R₀) (X.chart.completedPD i.len))
    (s := sc X i u) (locLimit X i u) (fun _ => rfl))
  naturality {i j} θ := by
    change (Substitution.pdDiagram X.chart).map θ ≫ _ = _
    rw [← lin_self]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (RingHom.congr_fun (changeLimit_loc θ u) x).symm)

private theorem further_loc_limit {u v : Poly[X]} (i : Δ) (h : u ∣ v)
    (z : X.chart.completedPD i.len) :
    furtherLimit i h (locLimit X i u z) = locLimit X i v z := by
  refine Subtype.ext (funext fun n => ?_)
  rw [furtherLimit_val, locLimit_val, locLimit_val, further_loc]

/-- The cosimplicial map to the overlap. -/
public def refineOpen {u v : Poly[X]} (h : u ∣ v) : localPD X u ⟶ localPD X v where
  app i := (res).map (moduleMap (r := sc X i u) (s := sc X i v)
    (furtherLimit i h) (fun x => further_loc_limit i h (algebraMap (R₀) _ x)))
  naturality {_ _} θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (RingHom.congr_fun (changeLimit_further θ h) x).symm)

/-- Comparison of the localized presentation with the chosen test presentation. -/
@[expose] public def compareOpen {u : Poly[X]} (a : X ⟶ Z)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    localPD X u ⟶ (special g).obj Z where
  app i := (res).map (moduleMap (r := sc X i u) (s := algebraMap (R₀) (Z.chart.completedPD i.len))
    (toTestLimit a (𝟙 i) h) (fun x => (RingHom.congr_fun (toTestLimit_loc a (𝟙 i) h)
      (algebraMap (R₀) _ x)).trans (pdLimit_scalar a (𝟙 i) x)))
  naturality {i j} θ := by
    change _ = _ ≫ (Substitution.pdDiagram Z.chart).map θ
    rw [← lin_self]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => RingHom.congr_fun (changeLimit_test θ a h) x)

/-- Both ways to restrict to a smaller localized presentation agree. -/
public theorem refineOpen_fac {u v : Poly[X]} (h : u ∣ v) :
    openMap X u ≫ refineOpen h = openMap X v :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => further_loc_limit i h x))

/-- The comparison recovers the actual map on the chosen charts. -/
public theorem compareOpen_fac {u : Poly[X]} (a : X ⟶ Z)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    openMap X u ≫ compareOpen a h = (special g).map a :=
  NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
    RingHom.congr_fun (toTestLimit_loc a (𝟙 i) h) x))

/-- Commutativity of a side of the square of comparisons to the overlap. -/
public theorem compareOpen_overlap {u v : Poly[X]} (h : u ∣ v)
    (a : X ⟶ Z) (b : Z ⟶ W) (c : X ⟶ W) (e : a ≫ b = c)
    (r : IsUnit (a.map.appLE _ _ a.lands (evaluate X u)))
    (s : IsUnit (c.map.appLE _ _ c.lands (evaluate X v))) :
    compareOpen a r ≫ (special g).map b = refineOpen h ≫ compareOpen c s := by
  ext1 i
  have he := toTestLimit_comp h a b c e r s (𝟙 i) (𝟙 i)
  rw [Category.id_comp] at he
  exact ModuleCat.hom_ext (LinearMap.ext fun x => RingHom.congr_fun he x)


section
variable {X Y Z W : Δ ⥤ ModuleCat.{u} A} {a : X ⟶ Y} {b : X ⟶ Z}
    {p : Y ⟶ W} {q : Z ⟶ W}

private theorem short_exact (sq : CommSq a b p q)
    (h : ∀ i, Function.Injective (fun x => (a.app i x, b.app i x)) ∧
      Function.Exact (fun x => (a.app i x, b.app i x))
        (fun x => p.app i x.1 - q.app i x.2) ∧
      Function.Surjective (fun x : Y.obj i × Z.obj i => p.app i x.1 - q.app i x.2)) :
    sq.shortComplex'.ShortExact := by
  let l : Y ⟶ Y ⊞ Z := biprod.inl
  let r : Z ⟶ Y ⊞ Z := biprod.inr
  let f : Y ⊞ Z ⟶ Y := biprod.fst
  let g : Y ⊞ Z ⟶ Z := biprod.snd
  let i₁ := biprod.lift a b
  let i₂ := biprod.desc p (-q)
  apply ShortComplex.shortExact_of_app
  intro i
  obtain ⟨hin, hex, hsur⟩ := h i
  have hf (x : X.obj i) : f.app i (i₁.app i x) = a.app i x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.lift_fst a b) i) x
  have hg (x : X.obj i) : g.app i (i₁.app i x) = b.app i x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.lift_snd a b) i) x
  have sum (x : (Y ⊞ Z).obj i) : l.app i (f.app i x) + r.app i (g.app i x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show f ≫ l + g ≫ r = 𝟙 _ from biprod.total) i) x
  have diff (s : Y.obj i) (t : Z.obj i) : i₂.app i (l.app i s + r.app i t) =
      p.app i s - q.app i t := by
    have hl : i₂.app i (l.app i s) = p.app i s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.inl_desc p (-q)) i) s
    have hr : i₂.app i (r.app i t) = -q.app i t :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.inr_desc p (-q)) i) t
    rw [map_add, hl, hr, sub_eq_add_neg]
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective (i₁.app i)).mpr ?_)
    ((ModuleCat.epi_iff_surjective (i₂.app i)).mpr ?_)
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hd : p.app i (f.app i x) - q.app i (g.app i x) = 0 := by
      rw [← diff, sum]
      exact hx
    obtain ⟨s, hs⟩ := (hex (f.app i x, g.app i x)).mp hd
    have e : f.app i (i₁.app i s) = f.app i x := (hf s).trans (congrArg Prod.fst hs)
    have d : g.app i (i₁.app i s) = g.app i x := (hg s).trans (congrArg Prod.snd hs)
    refine ⟨s, (sum (i₁.app i s)).symm.trans ?_⟩
    rw [e, d, sum]
  · intro x y he
    apply hin
    exact Prod.ext ((hf x).symm.trans ((congrArg (f.app i) he).trans (hf y)))
      ((hg x).symm.trans ((congrArg (g.app i) he).trans (hg y)))
  · intro x
    obtain ⟨⟨s,t⟩, hst⟩ := hsur x
    exact ⟨_, (diff s t).trans hst⟩

end

/-- The square of localized diagrams of the common presentation. -/
public theorem localSquare (u v : Poly[X]) :
    CommSq (openMap X u) (openMap X v) (refineOpen (dvd_mul_right u v))
      (refineOpen (dvd_mul_left v u)) :=
  ⟨(refineOpen_fac _).trans (refineOpen_fac _).symm⟩

/-- The Mayer–Vietoris sequence of completed localizations is short
exact as a sequence of cosimplicial A-modules. -/
public theorem localSquare_shortExact {u v : Poly[X]}
    (h : IsCoprime (evaluate X u) (evaluate X v)) :
    (localSquare u v).shortComplex'.ShortExact :=
  short_exact _ (fun i => localized_exact i h)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
