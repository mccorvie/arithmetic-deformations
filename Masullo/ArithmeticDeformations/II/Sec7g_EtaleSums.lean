module

public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Sections over disjoint unions on the small étale site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 947 and 951).
Restriction to the summands of a scheme coproduct gives a product cone
for any étale sheaf. The summands may be non-affine and the family may
be empty or infinite.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {D : Type*} [Category* D]
variable (F : Sheaf X.smallEtaleTopology D)
variable {ι : Type u} {Y : ι → X.Etale} {Z : X.Etale}

/-- Paper: Theorem 7.3.1, p. 16. The empty family covers any empty étale
object, so its object of sections is terminal. -/
def etaleEmptySectionsIsTerminal (W : X.Etale) [IsEmpty W.left] :
    IsTerminal (F.obj.obj (op W)) := by
  apply F.isTerminalOfBotCover
  let f : ∀ _ : Empty, W ⟶ W := fun _ => 𝟙 W
  have hf := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2
    (Set.eq_univ_of_forall fun w => isEmptyElim w)
  simpa only [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] using hf

section Cover

private theorem etaleCoproduct_cover (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) :
    Sieve.ofArrows Y c ∈ X.smallEtaleTopology Z := by
  refine (Scheme.ofArrows_mem_smallEtaleTopology_iff c).2 (Set.eq_univ_of_forall fun z => ?_)
  obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Scheme.forgetToTop ⋙ forget TopCat) h) z
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

end Cover

/-- Paper: Theorem 7.3.1, p. 16. For a disjoint union in schemes, restriction
to the components exhibits the sections of an étale sheaf as a product.
This universal property works even without chosen products in the target. -/
def etaleCoproductSectionsIsLimit (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) :
    IsLimit (Fan.mk (F.obj.obj (op Z)) (fun i => F.obj.map (c i).op)) := by
  have glue (s : Fan fun i => F.obj.obj (op (Y i))) :
      ∃! g : s.pt ⟶ F.obj.obj (op Z), ∀ i, g ≫ F.obj.map (c i).op = s.proj i := by
    refine F.property.existsUnique_amalgamation_ofArrows c (etaleCoproduct_cover c h) s.proj ?_
    intro W i j a b hab
    have e : a.left ≫ (c i).left = b.left ≫ (c j).left := congrArg (fun k => k.left) hab
    -- Over one summand the two arrows agree. Over distinct summands W is empty.
    by_cases hij : i = j
    · subst j
      have : Mono (c i).left := Mono.of_coproductDisjoint h i
      have heq : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono (c i).left).mp e)
      rw [heq]
    · have : IsEmpty W.left := isInitial_iff_isEmpty.mp
        ⟨IsInitial.ofCoproductDisjointOfCommSq hij h a.left b.left e⟩
      exact (etaleEmptySectionsIsTerminal F W).hom_ext _ _
  exact Fan.IsLimit.mk _ (fun s => (glue s).choose)
    (fun s => (glue s).choose_spec.1) (fun s => (glue s).choose_spec.2)

variable [HasProducts.{u} D]

/-- Paper: Theorem 7.3.1, p. 16. Sections on a scheme coproduct are the
product of the sections on its summands, including for an empty family. -/
def etaleCoproductSectionsIso (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) :
    F.obj.obj (op Z) ≅ ∏ᶜ fun i => F.obj.obj (op (Y i)) :=
  (etaleCoproductSectionsIsLimit F c h).conePointUniqueUpToIso (productIsProduct _)

/-- The forward map restricts to each component. -/
@[reassoc (attr := simp)]
theorem etaleCoproductSectionsIso_hom_π (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) (i : ι) :
    (etaleCoproductSectionsIso F c h).hom ≫ Pi.π _ i = F.obj.map (c i).op :=
  (etaleCoproductSectionsIsLimit F c h).conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨i⟩

/-- Gluing followed by restriction recovers the component. -/
@[reassoc (attr := simp)]
theorem etaleCoproductSectionsIso_inv_map (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) (i : ι) :
    (etaleCoproductSectionsIso F c h).inv ≫ F.obj.map (c i).op = Pi.π _ i :=
  (etaleCoproductSectionsIsLimit F c h).conePointUniqueUpToIso_inv_comp (productIsProduct _) ⟨i⟩

/-- Paper: Theorem 7.3.1, p. 16. If a map over `X` sends summand `i` to
summand `σ i` via `f i`, it acts on sections by reindexing and pullback along `f i`. -/
@[reassoc]
theorem etaleCoproductSectionsIso_naturality
    {κ : Type u} {Y' : κ → X.Etale} {Z' : X.Etale}
    (c : ∀ i, Y i ⟶ Z) (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left)))
    (c' : ∀ j, Y' j ⟶ Z') (h' : IsColimit (Cofan.mk Z'.left (fun j => (c' j).left)))
    (σ : ι → κ) (f : ∀ i, Y i ⟶ Y' (σ i)) (g : Z ⟶ Z')
    (comm : ∀ i, c i ≫ g = f i ≫ c' (σ i)) :
    F.obj.map g.op ≫ (etaleCoproductSectionsIso F c h).hom =
      (etaleCoproductSectionsIso F c' h').hom ≫ Pi.map' σ (fun i => F.obj.map (f i).op) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, etaleCoproductSectionsIso_hom_π, Category.assoc, Pi.map'_comp_π,
    etaleCoproductSectionsIso_hom_π_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, comm]

/-- A morphism of sheaves acts componentwise under the product isomorphism. -/
@[reassoc]
theorem etaleCoproductSectionsIso_sheaf_naturality {G : Sheaf X.smallEtaleTopology D}
    (α : F ⟶ G) (c : ∀ i, Y i ⟶ Z)
    (h : IsColimit (Cofan.mk Z.left (fun i => (c i).left))) :
    α.hom.app (op Z) ≫ (etaleCoproductSectionsIso G c h).hom =
      (etaleCoproductSectionsIso F c h).hom ≫ Limits.Pi.map (fun i => α.hom.app (op (Y i))) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, etaleCoproductSectionsIso_hom_π, Category.assoc, Pi.map_π,
    etaleCoproductSectionsIso_hom_π_assoc, α.hom.naturality]

end Masullo.ADII.Descent
