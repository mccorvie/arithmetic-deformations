module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Affine
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Closed
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Connection

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Take the pointwise tensor on the completed PD diagrams. Realize its reduction
by the product of the two crystals and glue on the affine basis. This also
constructs the unit on the given diagram without choosing a prismatic lift.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris FibreConnection
open scoped MonoidalCategory TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Sp" => specialFibreSituation B
local notation "O" => crystallineRings (specialFibreSituation B)
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Emb" => EmbeddedChart (selfEmbedding (specialFibreSituation B))
local notation "at₀" i:max => op (op i)

section Cartesian
-- Adapt the descent argument of Sec4SpecialFibre.sf_bundle so we retain the
-- isomorphism on coefficients, independently of any prismatic presentation.
/-- A finite cartesian presheaf on the crystalline basis is the coefficient
presheaf of a GB crystal, with no further sheaf hypothesis. -/
theorem realize {H : Situation.{u}}
    (P : PresheafOfModulesOfCommRing.{u} (crystallineRings H))
    (hP : FiniteCartesian (crystallineRings H) P) :
    ∃ E : GlobalCris.Crystal H, coeff E = P := by
  have hc {Y Z : GlobalCris.Object H} (f : Y ⟶ Z) : CartesianAt P f := by
    have hi := hP.2 f.op
    rw [chartPullback_eq] at hi
    exact hi
  have hr : Presieve.IsSheaf (zariski H) (crystallineRings H ⋙ forget CommRingCat) :=
    Presieve.isSheaf_iso (zariski H)
      (Functor.isoWhiskerLeft (PresheafOfModules.unit (rings H)).presheaf
        AddCommGrpCat.coyonedaObjIsoForget) ((GlobalCris.structure_crystal H).1.1 _)
  have hs : Presheaf.IsSheaf (zariski H) P.presheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun _ S hS => projective_sheafFor P hP S (hr S hS)
  exact exists_crystal_of_isCrystal P ⟨⟨hs, fun _ _ f _ => hc f⟩, @hc⟩

end Cartesian

variable {M N : (specialFibreSituation B).X.Modules}
  {d : ZariskiConnection (H := specialFibreSituation B) M}
  {d' : ZariskiConnection (H := specialFibreSituation B) N}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M d T) (A' : TaylorIdentification D N d' T')

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A realization of the pointwise tensor of
the completed diagrams, with the crystal comparison and its action on every
positive quotient. Each factor may have chosen different thickenings. -/
structure Product where
  sheaf : (Sp).X.Modules
  conn : ZariskiConnection (H := Sp) sheaf
  qc : sheaf.IsQuasicoherent
  integrable : Integrable conn
  quasiNilpotent : QuasiNilpotent sheaf conn
  finite : ∀ c : Chart Sp, Module.Finite c.base.R (c.sections sheaf) ∧
    Module.Projective c.base.R (c.sections sheaf)
  identification : TaylorIdentification D sheaf conn (T ⊗ T')
  iso : coeff A.crystal ⊗ coeff A'.crystal ≅ coeff identification.crystal
  eval (i : Tower) (p : identification.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i))
      (q : identification.charts.chart.obj (op i) ⟶ A'.charts.chart.obj (op i))
      (hp : ∀ z, p.ring (A.charts.identify i z) = identification.charts.identify i z)
      (hq : ∀ z, q.ring (A'.charts.identify i z) = identification.charts.identify i z)
      (x : T.obj (at₀ i.1)) (y : T'.obj (at₀ i.1)) :
    identification.eval i (x ⊗ₜ[(R).obj (at₀ i.1)] y) =
      crystalPair iso.hom (identification.charts.chart.obj (op i))
        ((coeff A.crystal).map p.op (A.eval i x)) ((coeff A'.crystal).map q.op (A'.eval i y))

section Construction

private theorem product_iso (V : FactorialCharts B) (hV : V.Compatible)
    {E : GlobalCris.Crystal Sp} (φ : coeff A.crystal ⊗ coeff A'.crystal ≅ coeff E) :
    ∃ e : (factorialTower D V hV).reduced (T ⊗ T') ≅ factorialCoefficients V E,
      ∀ (i : Tower) (p : V.chart.obj (op i) ⟶ A.charts.chart.obj (op i))
        (q : V.chart.obj (op i) ⟶ A'.charts.chart.obj (op i)),
        (∀ z, p.ring (A.charts.identify i z) = V.identify i z) →
        (∀ z, q.ring (A'.charts.identify i z) = V.identify i z) →
        ∀ (x : T.obj (at₀ i.1)) (y : T'.obj (at₀ i.1)),
        e.hom.app (at₀ i) ((factorialTower D V hV).residue (T ⊗ T') i
          (x ⊗ₜ[(R).obj (at₀ i.1)] y)) =
        crystalPair φ.hom (V.chart.obj (op i)) ((coeff A.crystal).map p.op (A.eval i x))
          ((coeff A'.crystal).map q.op (A'.eval i y)) := by
  obtain ⟨a, ha⟩ := A.compareTower V hV
  obtain ⟨b, hb⟩ := A'.compareTower V hV
  let P := factorialTower D V hV
  let r := PresheafOfModules.pushforward₀OfCommRingCat V.chart (O)
  let u := (a ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso r (coeff A.crystal) (coeff A'.crystal) ≪≫ r.mapIso φ
  refine ⟨P.tensorIso T T' ≪≫ u, fun i p q hp hq x y => ?_⟩
  exact (congrArg (u.hom.app (at₀ i)) (P.tensorIso_residue T T' i x y)).trans
    (congrArg₂ (fun m n => crystalPair φ.hom (V.chart.obj (op i)) m n)
      (ha i p hp x) (hb i q hq y))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Construct an identified Taylor fibre
of the tensor connection for any compatible choice of the output charts. -/
theorem product_on (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ P : Product A A', P.identification.charts = V := by
  have h := finiteCartesian_tensor (O) A.finiteCoefficients A'.finiteCoefficients
  obtain ⟨E, hE⟩ := realize (coeff A.crystal ⊗ coeff A'.crystal) h
  have hf : FiniteCrystal E := by
    have hf : FiniteCartesian (O) (coeff E) := hE.symm ▸ h
    exact fun Y => hf.1 (op Y)
  have : IsAffine (Sp).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (B.ring ⧸ B.prism.I))))
  obtain ⟨L, hL, ⟨s⟩⟩ := closedSections_exists E
  obtain ⟨u⟩ := s.glue
  let φ : coeff A.crystal ⊗ coeff A'.crystal ≅ coeff E := eqToIso hE.symm
  obtain ⟨e, he⟩ := product_iso A A' V hV φ
  let C : TaylorIdentification D L u.conn (T ⊗ T') :=
    ⟨finiteCartesian_tensor _ A.finite A'.finite, E, u.association, V, hV, e⟩
  exact ⟨⟨L, u.conn, hL, u.properties.1, u.properties.2, s.finite hf, C, φ, he⟩, rfl⟩

/-- Every pair of Taylor identifications has a tensor realization. -/
theorem product_exists : Nonempty (Product A A') :=
  ⟨(product_on A A' A.charts A.compatible).choose⟩

end Construction

namespace Product
variable {A A'} (P : Product A A')

/-- Canonical tensor comparison on the chosen open. Use `selfChart U` for
an arbitrary affine chart U. -/
@[expose] def sections (U : Emb) :
    U.sections M ⊗[U.base.R] U.sections N ≃ₗ[U.base.R] U.sections P.sheaf :=
  sectionTensor A.assoc A'.assoc P.identification.assoc P.iso U

/-- The bilinear map underlying the comparison on sections. -/
@[expose] def pair (U : Emb) :
    U.sections M →ₗ[U.base.R] U.sections N →ₗ[U.base.R] U.sections P.sheaf :=
  TensorProduct.curry (P.sections U).toLinearMap

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The tensor isomorphism sends the two
differentiated factors to the connection of the paired section. -/
theorem nabla (U : Emb) (x : U.sections M) (y : U.sections N) :
    let Ω := KaehlerDifferential U.A U.base.R
    P.conn.nabla U.toChart (P.pair U x y) =
      ((P.pair U).flip y).rTensor Ω (d.nabla U.toChart x) +
      (P.pair U x).rTensor Ω (d'.nabla U.toChart y) :=
  sectionTensor_nabla A.assoc A'.assoc P.identification.assoc P.iso U x y

/-- The section isomorphisms are compatible on the affine basis. -/
theorem restrict {U V : Emb} (h : U.U.1 ≤ V.U.1) (hv : U.V.1 ≤ V.V.1)
    (x : V.sections M) (y : V.sections N) :
    P.pair U (M.val.map (homOfLE h).op x) (N.val.map (homOfLE h).op y) =
      P.sheaf.val.map (homOfLE h).op (P.pair V x y) :=
  sectionTensor_restrict_of_le A.assoc A'.assoc P.identification.assoc P.iso h hv x y

end Product

section Unit
variable (D)

/-- Paper: Complete Example II.3.4.2.2, p. 185. Simultaneous identification of the
structure sheaf with differential d, the unit crystal and the unit on the
completed diagram. The comparison at each order is the actual projection. -/
structure TensorUnit where
  conn : ZariskiConnection (H := Sp) (SheafOfModules.unit (Sp).X.ringCatSheaf)
  integrable : Integrable conn
  quasiNilpotent : QuasiNilpotent _ conn
  nabla (U : Chart Sp) (x : U.base.R) :
    conn.nabla U x = (1 : U.base.R) ⊗ₜ[U.base.R] KaehlerDifferential.D U.A U.base.R x
  identification : TaylorIdentification D _ conn (PresheafOfModulesOfCommRing.unit (R))
  iso : PresheafOfModulesOfCommRing.unit (O) ≅ coeff identification.crystal
  eval (i : Tower) (x : (R).obj (at₀ i.1)) :
    identification.eval i x =
      iso.hom.app (op (identification.charts.chart.obj (op i)))
        (factorialScalar D identification.charts i x)
  value (U : Emb) (x : (U.P.fiber 0).B) :
    read identification.assoc U (iso.hom.app (op (U.level 0)) x) =
      (U.P.fiber 0).augmentation x

/-- Paper: Complete Theorem II.3.4.1.3 and Example II.3.4.2.2, pp. 182, 185. Construct the
identified unit on any compatible tower of factorial quotients. -/
theorem unit_on (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ P : TensorUnit D, P.identification.charts = V := by
  obtain ⟨E, hE⟩ := exists_crystal_of_isCrystal _ (GlobalCris.structure_crystal (Sp))
  let ψ : PresheafOfModulesOfCommRing.unit (O) ≅ coeff E := eqToIso hE.symm
  obtain ⟨δ, a, hi, hn, hd, ha⟩ := unitAssociation ψ
  let r := PresheafOfModules.pushforward₀OfCommRingCat V.chart (O)
  let e := (factorialTower D V hV).unitIso ≪≫ r.mapIso ψ
  let A : TaylorIdentification D _ δ (PresheafOfModulesOfCommRing.unit (R)) :=
    ⟨finiteCartesian_unit _, E, a, V, hV, e⟩
  exact ⟨⟨δ, hi, hn, hd, A, ψ, fun i x => congrArg (ψ.hom.app (op (V.chart.obj (op i))))
    ((factorialTower D V hV).unitIso_residue i x), ha⟩, rfl⟩

/-- The structure diagram is always an identified Taylor fibre of d. -/
theorem unit_exists : Nonempty (TensorUnit D) := by
  obtain ⟨V, hV⟩ := factorialCharts_exists B
  exact ⟨(unit_on D V hV).choose⟩

end Unit

end Masullo.ADIV.TaylorIdentification
