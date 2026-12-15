module

public import Masullo.PartII.Chapter3.Completed.ChartSubstitutions
public import Mathlib.CategoryTheory.Sites.Sheaf
import Masullo.PartII.Chapter3.Completed.TwoPrecisionSite_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §3.1. The total site of the finite-precision Zariski charts. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Paper: ADIV Definition 3.1.3, p. 15. A Zariski open of a specified finite-precision
scheme. All presentation, position and precision indices are retained. -/
structure PrismaticOpen (N : Normalization G) (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  index : PrecisionIndex f
  W : (index.scheme N).Opens

/-- Paper: ADIV Definition 3.1.3, p. 15. The specified finite indices and the scheme open determine a site object. -/
theorem PrismaticOpen.eq_iff {N : Normalization G} (Y Z : PrismaticOpen N f) :
    Y = Z ↔ Y.index = Z.index ∧ HEq Y.W Z.W := by
  constructor
  · rintro rfl
    exact ⟨rfl, HEq.rfl⟩
  · rcases Y with ⟨i, U⟩
    rcases Z with ⟨j, V⟩
    rintro ⟨rfl, h⟩
    cases h
    rfl

namespace PrismaticOpen
variable {N : Normalization G}

/-- Paper: ADIV Definition 3.1.3, p. 15. The arrow of indices in the ring direction has
to carry the source open into the target open under its contravariant scheme map. -/
structure Hom [Smooth f] (Y Z : PrismaticOpen N f) where
  indices : Z.index ⟶ Y.index
  carries : Y.W ≤ PrecisionIndex.schemeMap N indices ⁻¹ᵁ Z.W

/-- Paper: ADIV Definition 3.1.3, p. 15. For specified source and target opens,
the arrow of indices determines the entire site morphism. -/
theorem Hom.eq_iff [Smooth f] {Y Z : PrismaticOpen N f} (g h : Hom Y Z) :
    g = h ↔ g.indices = h.indices := by
  constructor
  · exact congrArg Hom.indices
  · rcases g with ⟨i, hi⟩
    rcases h with ⟨j, hj⟩
    rintro (rfl : i = j)
    rfl

/-- Paper: ADIV Definition 3.1.3, p. 15. The identity preserves the specified open. -/
theorem carries_id [Smooth f] (Y : PrismaticOpen N f) :
    Y.W ≤ PrecisionIndex.schemeMap N (𝟙 Y.index) ⁻¹ᵁ Y.W := by
  rw [PrecisionIndex.schemeMap_id, Scheme.Hom.id_preimage]

/-- Paper: ADIV Definition 3.1.3, p. 15. The composite sends the source open into the target open. -/
theorem carries_comp [Smooth f] {Y Z T : PrismaticOpen N f} (g : Hom Y Z) (h : Hom Z T) :
    Y.W ≤ PrecisionIndex.schemeMap N (h.indices ≫ g.indices) ⁻¹ᵁ T.W := by
  rw [PrecisionIndex.schemeMap_comp, Scheme.Hom.comp_preimage]
  exact g.carries.trans ((PrecisionIndex.schemeMap N g.indices).preimage_mono h.carries)

instance instOpenCategorySec3c [Smooth f] : Category (PrismaticOpen N f) where
  Hom := Hom
  id Y := ⟨𝟙 _, carries_id Y⟩
  comp g h := ⟨h.indices ≫ g.indices, carries_comp g h⟩
  id_comp g := by cases g; simp
  comp_id g := by cases g; simp
  assoc g h k := by cases g; cases h; cases k; simp [Category.assoc]

/-- Paper: ADIV Definition 3.1.3, p. 15. An inclusion of Zariski opens at fixed indices. -/
@[expose] def inclusion [Smooth f] (Y : PrismaticOpen N f) (V : (Y.index.scheme N).Opens)
    (h : V ≤ Y.W) : (⟨Y.index, V⟩ : PrismaticOpen N f) ⟶ Y :=
  ⟨𝟙 _, h.trans (carries_id Y)⟩

/-- Paper: ADIV Definition 3.1.3, p. 15. A covering sieve contains, around every
point, an open inclusion over the identity of the specified indices. -/
@[expose] def LocallyCovers [Smooth f] (Y : PrismaticOpen N f) (S : Sieve Y) : Prop :=
  ∀ x ∈ Y.W, ∃ (V : (Y.index.scheme N).Opens) (h : V ≤ Y.W),
    x ∈ V ∧ S (inclusion Y V h)

section

private theorem inclusion_comp_inclusion [Smooth f] (Y : PrismaticOpen N f)
    {U V : (Y.index.scheme N).Opens} (hUV : U ≤ V) (hV : V ≤ Y.W) :
    inclusion (⟨Y.index, V⟩ : PrismaticOpen N f) U hUV ≫ inclusion Y V hV =
      inclusion Y U (hUV.trans hV) := by
  apply (Hom.eq_iff _ _).2
  change 𝟙 Y.index ≫ 𝟙 Y.index = 𝟙 Y.index
  exact Category.id_comp _

private theorem inclusion_factor [Smooth f] {Y Z : PrismaticOpen N f}
    (g : Y ⟶ Z) (V : (Z.index.scheme N).Opens) (hV : V ≤ Z.W) :
    let U := Y.W ⊓ PrecisionIndex.schemeMap N g.indices ⁻¹ᵁ V
    ∃ k : (⟨Y.index, U⟩ : PrismaticOpen N f) ⟶ (⟨Z.index, V⟩ : PrismaticOpen N f),
      inclusion Y U inf_le_left ≫ g = k ≫ inclusion Z V hV := by
  dsimp only
  refine ⟨⟨g.indices, inf_le_right⟩, (Hom.eq_iff _ _).2 ?_⟩
  change g.indices ≫ 𝟙 Y.index = 𝟙 Z.index ≫ g.indices
  rw [Category.comp_id, Category.id_comp]

private theorem locallyCovers_pullback [Smooth f] {Y Z : PrismaticOpen N f}
    {S : Sieve Z} (g : Y ⟶ Z) (hS : LocallyCovers Z S) :
    LocallyCovers Y (S.pullback g) := by
  intro x hx
  obtain ⟨V, hV, hxV, hSV⟩ := hS _ (g.carries hx)
  obtain ⟨k, hk⟩ := inclusion_factor g V hV
  refine ⟨Y.W ⊓ PrecisionIndex.schemeMap N g.indices ⁻¹ᵁ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  change S (inclusion Y _ inf_le_left ≫ g)
  rw [hk]
  exact S.downward_closed hSV k

private def localTopology [Smooth f] : GrothendieckTopology (PrismaticOpen N f) where
  sieves Y := { S | LocallyCovers Y S }
  top_mem' Y x hx := ⟨Y.W, le_rfl, hx, trivial⟩
  pullback_stable' := fun {_ _ _} g hS => locallyCovers_pullback g hS
  transitive' := by
    intro Y S hS R hR x hx
    obtain ⟨V, hV, hxV, hSV⟩ := hS x hx
    obtain ⟨U, hUV, hxU, hRU⟩ := hR hSV x hxV
    exact ⟨U, hUV.trans hV, hxU, inclusion_comp_inclusion Y hUV hV ▸ hRU⟩

end

variable (N f)
/-- Paper: ADIV Definition 3.1.3, p. 15. The topology generated by the fixed-index
Zariski open covers, expressed as the infimum of topologies containing them. -/
@[expose] def topology [Smooth f] : GrothendieckTopology (PrismaticOpen N f) :=
  sInf {J | ∀ Y (S : Sieve Y), LocallyCovers Y S → S ∈ J Y}

/-- Paper: ADIV Definition 3.1.3, p. 15. The fixed-index open covers form a basis. -/
theorem mem_topology [Smooth f] (Y : PrismaticOpen N f) (S : Sieve Y) :
    S ∈ topology f N Y ↔ LocallyCovers Y S := by
  rw [topology, GrothendieckTopology.mem_sInf]
  exact ⟨fun h => h localTopology (fun _ _ hS => hS),
    fun h J hJ => hJ Y S h⟩

variable {N f}
/-- Paper: ADIV Definition 3.1.3, p. 15. The algebra of sections on an object is the
ordinary structure algebra of its open in the finite-precision affine scheme. -/
@[expose] def sections (Y : PrismaticOpen N f) : CommAlgCat.{u} A :=
  let B := Y.index.1.1.coefficient Y.index.1.2.len N Y.index.2.1 Y.index.2.2
  let res := (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
    (Y.index.scheme N).presheaf.map (homOfLE (le_top : Y.W ≤ ⊤)).op
  letI := (res.hom.comp (algebraMap A B)).toAlgebra
  CommAlgCat.of A Γ(Y.index.scheme N, Y.W)

section

private theorem spec_appLE_restrict {B C : CommRingCat.{u}} (k : B ⟶ C)
    (V : (Spec B).Opens) (U : (Spec C).Opens) (h : U ≤ Spec.map k ⁻¹ᵁ V) (b : B) :
    (Spec.map k).appLE V U h
      (((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) b) =
    ((Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (k b) := by
  have htop : (Spec.map k).appLE ⊤ ⊤ le_top = (Spec.map k).appTop :=
    (Spec.map k).appLE_eq_app
  have hres := (Spec.map k).appLE_map (U := ⊤) (V := ⊤) le_top
    (homOfLE (le_top : U ≤ ⊤)).op
  rw [htop] at hres
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.map_appLE, ← hres,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, CommRingCat.comp_apply]

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Pullback of a scalar section preserves its value in A. -/
theorem sectionsMap_commutes [Smooth f] {Y Z : PrismaticOpen N f} (g : Y ⟶ Z) (x : A) :
    (PrecisionIndex.schemeMap N g.indices).appLE Z.W Y.W g.carries
      (algebraMap A Z.sections x) = algebraMap A Y.sections x := by
  let k := Ideal.quotientMapₐ _ (DiagonalChart.envelopeMap N (leOfHom g.indices.1.1)
    g.indices.1.2) (DiagonalChart.precision_map N (leOfHom g.indices.1.1) g.indices.1.2
      (leOfHom g.indices.2).1 (leOfHom g.indices.2).2)
  have h := spec_appLE_restrict (CommRingCat.ofHom k.toRingHom) Z.W Y.W g.carries
    (algebraMap A _ x)
  have hk : CommRingCat.ofHom k.toRingHom (algebraMap A _ x) = algebraMap A _ x :=
    k.commutes x
  rw [hk] at h
  exact h

/-- Paper: ADIV Definition 3.1.3, p. 15. Pullback on sections uses the actual scheme
map followed by restriction to the indicated source open. -/
@[expose] def sectionsMap [Smooth f] {Y Z : PrismaticOpen N f} (g : Y ⟶ Z) : Z.sections ⟶ Y.sections :=
  CommAlgCat.ofHom (R := A) (X := Z.sections) (Y := Y.sections) { ((PrecisionIndex.schemeMap N g.indices).appLE Z.W Y.W g.carries).hom with
    commutes' := sectionsMap_commutes g }

section

private theorem appLE_eq_restriction {Q : Scheme.{u}} {k : Q ⟶ Q} (hk : k = 𝟙 Q)
    {U V : Q.Opens} (h : U ≤ V) (e : U ≤ k ⁻¹ᵁ V) :
    k.appLE V U e = Q.presheaf.map (homOfLE h).op := by
  subst k
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Pullback along an identity fixes every section. -/
theorem sectionsMap_id [Smooth f] (Y : PrismaticOpen N f) : sectionsMap (𝟙 Y) = 𝟙 _ := by
  apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
  have h := appLE_eq_restriction (PrecisionIndex.schemeMap_id N Y.index)
    (le_rfl : Y.W ≤ Y.W) (carries_id Y)
  have hid : homOfLE (le_rfl : Y.W ≤ Y.W) = 𝟙 Y.W := Subsingleton.elim _ _
  refine h.trans ?_
  rw [hid, op_id]
  exact (Y.index.scheme N).presheaf.map_id _
section

private theorem appLE_congr_hom {Q R : Scheme.{u}} {k l : Q ⟶ R} (hk : k = l)
    {U : Q.Opens} {V : R.Opens} (e : U ≤ k ⁻¹ᵁ V) (e' : U ≤ l ⁻¹ᵁ V) :
    k.appLE V U e = l.appLE V U e' := by
  subst l
  rfl

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Pullback on sections is contravariant. -/
theorem sectionsMap_comp [Smooth f] {Y Z T : PrismaticOpen N f} (g : Y ⟶ Z) (h : Z ⟶ T) :
    sectionsMap (g ≫ h) = sectionsMap h ≫ sectionsMap g := by
  apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
  exact (appLE_congr_hom (PrecisionIndex.schemeMap_comp N h.indices g.indices)
    (carries_comp g h) _).trans
    (Scheme.Hom.appLE_comp_appLE (PrecisionIndex.schemeMap N g.indices)
      (PrecisionIndex.schemeMap N h.indices) T.W Z.W Y.W h.carries g.carries).symm

variable (N f)
/-- Paper: ADIV Definition 3.1.3, p. 15. The presheaf of A-algebras on the total site. -/
@[expose] def structurePresheaf [Smooth f] : (PrismaticOpen N f)ᵒᵖ ⥤ CommAlgCat.{u} A where
  obj Y := Y.unop.sections
  map g := sectionsMap g.unop
  map_id Y := sectionsMap_id Y.unop
  map_comp g h := sectionsMap_comp h.unop g.unop

section

variable {N f}

private def chartOpens [Smooth f] (i : PrecisionIndex f) :
    (i.scheme N).Opens ⥤ PrismaticOpen N f where
  obj U := ⟨i, U⟩
  map k := inclusion ⟨i, _⟩ _ (leOfHom k)
  map_id _ := (Hom.eq_iff _ _).2 rfl
  map_comp g h := (inclusion_comp_inclusion ⟨i, _⟩ (leOfHom g) (leOfHom h)).symm

private def chartPresheafIso [Smooth f] (i : PrecisionIndex f) :
    (i.scheme N).presheaf ⋙ forget CommRingCat.{u} ≅
      (chartOpens (N := N) i).op ⋙ (structurePresheaf f N ⋙ forget (CommAlgCat.{u} A)) :=
  NatIso.ofComponents (fun U => Iso.refl _) (by
    intro U V k
    have h := appLE_eq_restriction (PrecisionIndex.schemeMap_id N i) (leOfHom k.unop)
      ((leOfHom k.unop).trans (carries_id (⟨i, U.unop⟩ : PrismaticOpen N f)))
    have hh : homOfLE (leOfHom k.unop) = k.unop := Subsingleton.elim _ _
    rw [hh, Quiver.Hom.op_unop] at h
    change (forget CommRingCat.{u}).map ((i.scheme N).presheaf.map k) ≫ 𝟙 _ =
      𝟙 _ ≫ (forget CommRingCat.{u}).map
        ((PrecisionIndex.schemeMap N (𝟙 i)).appLE U.unop V.unop _)
    rw [Category.comp_id, Category.id_comp]
    exact congrArg ((forget CommRingCat.{u}).map) h.symm)

private theorem chart_isSheafFor [Smooth f] (Y : PrismaticOpen N f) {S : Sieve Y}
    (hS : LocallyCovers Y S) :
    Presieve.IsSheafFor
      ((chartOpens Y.index).op ⋙ (structurePresheaf f N ⋙ forget (CommAlgCat.{u} A)))
      (S.functorPullback (chartOpens Y.index)).arrows := by
  let Q := Y.index.scheme N
  let T := S.functorPullback (chartOpens Y.index)
  let J := Opens.grothendieckTopology Q.carrier
  have hT : T ∈ J Y.W := by
    apply (Opens.mem_grothendieckTopology _).2
    intro x hx
    obtain ⟨V, hV, hxV, hSV⟩ := hS x hx
    exact ⟨V, homOfLE hV, hSV, hxV⟩
  have hQ := (Presheaf.isSheaf_iff_isSheaf_forget J Q.presheaf (forget CommRingCat.{u})).1
    Q.sheaf.property
  exact Presieve.isSheafFor_iso (chartPresheafIso (N := N) Y.index)
    ((isSheaf_iff_isSheaf_of_type J _).1 hQ T hT)

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Finite-level section algebras satisfy Zariski descent. -/
theorem structure_isSheaf [Smooth f] : Presheaf.IsSheaf (topology f N) (structurePresheaf f N) := by
  -- The forgetful functor from rings under A to rings is a right adjoint.
  let F := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
    Under.forget _ ⋙ forget CommRingCat
  let : Limits.PreservesLimits (forget (CommAlgCat.{u} A)) :=
    (inferInstance : Limits.PreservesLimits F)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (CommAlgCat.{u} A)),
    isSheaf_iff_isSheaf_of_type]
  let P := structurePresheaf f N ⋙ forget (CommAlgCat.{u} A)
  intro Y S hS s hs
  have hlocal := (mem_topology f N Y S).1 hS
  obtain ⟨t, ht, hunique⟩ := chart_isSheafFor Y hlocal
    (s.functorPullback (chartOpens Y.index)) (hs.functorPullback (chartOpens Y.index))
  have hc := hs.to_sieveCompatible
  -- The arrows on which the glued section agrees with the family form a covering sieve.
  let R : Sieve Y :=
    { arrows := fun _ g => ∃ hg : S g, P.map g.op t = s g hg
      downward_closed := by
        rintro Z T g ⟨hg, ha⟩ k
        exact ⟨S.downward_closed hg k, by
          calc
            P.map (k ≫ g).op t = P.map k.op (P.map g.op t) := by
              rw [op_comp, P.map_comp]
              rfl
            _ = P.map k.op (s g hg) := congrArg (fun x => P.map k.op x) ha
            _ = _ := (hc g k hg).symm⟩ }
  have hR : LocallyCovers Y R := by
    intro x hx
    obtain ⟨V, hV, hxV, hSV⟩ := hlocal x hx
    exact ⟨V, hV, hxV, hSV, ht (homOfLE hV) hSV⟩
  refine ⟨t, ?_, fun b hb => hunique b ?_⟩
  · intro Z g hg
    apply (chart_isSheafFor Z (locallyCovers_pullback g hR)).isSeparatedFor.ext
    intro U k hk
    let j := inclusion Z U (leOfHom k)
    obtain ⟨hgj, he⟩ : R (j ≫ g) := hk
    have he' := he.trans (hc g j hg)
    rw [op_comp, P.map_comp] at he'
    exact he'
  · intro V k hk
    exact hb ((chartOpens Y.index).map k) hk

/-- Paper: ADIV Definition 3.1.3, p. 15. The structure sheaf of the global prismatic site. -/
@[expose] def structureSheaf [Smooth f] : Sheaf (topology f N) (CommAlgCat.{u} A) :=
  ⟨structurePresheaf f N, structure_isSheaf f N⟩

/-- Paper: ADIV Definition 3.1.3, p. 15. The affine open of X embeds in the chart
by the finite-level augmentation. Its inverse image of W is the residual open. -/
@[expose] def residueOpen [Smooth f] (Y : PrismaticOpen N f) : Y.index.1.1.U.toScheme.Opens :=
  let i := Y.index
  let ε := DiagonalChart.augmentation N i.1.1 i.1.2.len i.2.1 i.2.2
  (i.1.1.affine.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ε)) ⁻¹ᵁ Y.W

/-- Paper: ADIV Definition 3.1.3, p. 15. The marked residual scheme maps to X by
the two open immersions, using the full augmentation ideal to define the residue. -/
@[expose] def residuePoint [Smooth f] (Y : PrismaticOpen N f) : (residueOpen f N Y).toScheme ⟶ X :=
  (residueOpen f N Y).ι ≫ Y.index.1.1.U.ι

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The affine open of X underlying each site index.
Restriction to an open of X keeps exactly the charts whose affine open lies in it. -/
@[expose] def toOpens [Smooth f] : PrismaticOpen N f ⥤ X.Opens where
  obj Y := Y.index.1.1.U
  map g := homOfLE (DiagonalChart.Refines.subset (leOfHom g.indices.1.1))

end PrismaticOpen
end Masullo.ADIV
