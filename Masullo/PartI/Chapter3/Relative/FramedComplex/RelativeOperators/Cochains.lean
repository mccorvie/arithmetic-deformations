module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Scalars
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections.Normalized

/-! Complete, Corollary I.3.5.5.2, p. 109. Assemble the termwise
h-adic completions as cosimplicial modules over the completed étale
base. Use the joint-kernel normalization and connection transfer of §9.3. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "N(" E "," a ")" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "T(" E "," a ")" => Ht(N(E,a))

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. One Taylor term,
with the scalar action induced by the base nerve. -/
@[expose] def taylorTerm (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    ModuleCat.{0} Ah(R) :=
  letI := (scalar F E a).toAlgebra
  ModuleCat.of Ah(R) T(E,a)

/-- The chosen module structure is multiplication by the common scalar. -/
theorem taylorTerm_smul (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (r : Ah(R)) (x : taylorTerm F E a) :
    r • x = scalar F E a r * (show T(E,a) from x) := by rfl

section

/-- An equivariant ring map is linear on the completed relative modules. -/
def linearSubstitution (f : N(E,a) ⟶ N(E',b))
    (hf : ∀ r, adicMap f (scalar F E a r) = scalar F E' b r) :
    taylorTerm F E a ⟶ taylorTerm F E' b := by
  refine ModuleCat.ofHom (X := (taylorTerm F E a : Type)) (Y := (taylorTerm F E' b : Type))
    (show taylorTerm F E a →ₗ[Ah(R)] taylorTerm F E' b from
    { toFun := fun x => adicMap f x
      map_add' := fun x y => map_add (adicMap f) x y
      map_smul' := fun r x => ?_ })
  change adicMap f (scalar F E a r * (show T(E,a) from x)) = scalar F E' b r * adicMap f x
  rw [map_mul, hf]

end

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The actual
cosimplicial modules on the completed relative nerve. -/
@[expose] def taylorModules (E : (smoothAlgebras R).FullSubcategory) :
    CosimplicialObject (ModuleCat.{0} Ah(R)) where
  obj := taylorTerm F E
  map g := linearSubstitution F ((nerve F E).map g) (simplex_scalar F E g)
  map_id a := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change adicMap ((nerve F E).map (𝟙 a)) x = x
    erw [(nerve F E).map_id, adicMap_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change adicMap ((nerve F E).map (f ≫ g)) x =
      adicMap ((nerve F E).map g) (adicMap ((nerve F E).map f) x)
    erw [(nerve F E).map_comp, adicMap_comp]

/-- On elements the simplex map is substitution at every h-power precision. -/
theorem taylorModules_map (E : (smoothAlgebras R).FullSubcategory) (g : a ⟶ b) (x : T(E,a)) :
    (taylorModules F E).map g x = adicMap ((nerve F E).map g) x := by rfl

/-- A map of smooth algebras gives a morphism of the completed cosimplicial modules. -/
def taylorMorphism (f : E ⟶ E') : taylorModules F E ⟶ taylorModules F E' where
  app a := linearSubstitution F ((nerveMap F f).app a) (nerveMap_scalar F f a)
  naturality a b g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change adicMap ((nerveMap F f).app b) (adicMap ((nerve F E).map g) x) =
      adicMap ((nerve F E').map g) (adicMap ((nerveMap F f).app a) x)
    erw [← adicMap_comp, ← adicMap_comp, (nerveMap F f).naturality]

/-- On elements the algebra map is the completed map of the filtered colimit. -/
theorem taylorMorphism_apply (f : E ⟶ E') (a : SimplexCategory) (x : T(E,a)) :
    (taylorMorphism F f).app a x = adicMap ((nerveMap F f).app a) x := by rfl

/-- Paper: Complete (I.3.5.5.1), p. 107, and Corollary I.3.5.5.2, p. 109.
Functoriality before normalizing. -/
@[expose] def taylorFunctor :
    (smoothAlgebras R).FullSubcategory ⥤ CosimplicialObject (ModuleCat.{0} Ah(R)) where
  obj := taylorModules F
  map := taylorMorphism F
  map_id E := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change adicMap ((nerveMap F (𝟙 E)).app a) x = x
    erw [nerveMap_id, NatTrans.id_app, adicMap_id]
  map_comp f g := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change adicMap ((nerveMap F (f ≫ g)).app a) x =
      adicMap ((nerveMap F g).app a) (adicMap ((nerveMap F f).app a) x)
    erw [nerveMap_comp, NatTrans.comp_app, adicMap_comp]

/-- Paper: Complete (I.3.5.5.4), p. 109. Each completed term carries
the connection constructed by differentiation of the single base block. -/
def termConnection (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    QConnection F ((taylorModules F E).obj a) where
  D i := adicPartial (nervePartial F E a i)
  comm i j := adicPartial_commute _ _ (nervePartial_commute F E a i j)
  leibniz := taylor_leibniz F E a

/-- The connection differentiates representatives by the actual colimit operator. -/
theorem termConnection_D (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : T(E,a)) :
    (termConnection F E a).D i x = adicPartial (nervePartial F E a i) x := by rfl

/-- Its dilation extends the Habiro scaling, on every Taylor precision. -/
theorem termConnection_dilation (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : T(E,a)) :
    (termConnection F E a).dilation i x =
      adicPartial (nerveShift F E a i).toLinearMap x := by
  have he : (show T(E,a) from (termConnection F E a).dilation i x) =
      x + unitH(N(E,a)) (nerveFactor F E a i) * adicPartial (nervePartial F E a i) x := by
    rw [← scalar_factor]
    rfl
  refine he.trans ?_
  apply AdicCompletion.ext_evalₐ
  intro m
  let π := AdicCompletion.evalₐ (taylorIdeal N(E,a)) m
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (π x)
  have ht : π (unitH(N(E,a)) (nerveFactor F E a i)) =
      Ideal.Quotient.mk _ (nerveFactor F E a i) := rfl
  erw [map_add π, map_mul π, ht, adicPartial_eval _ m x y hy.symm,
    adicPartial_eval _ m x y hy.symm, ← hy, AlgHom.toLinearMap_apply,
    nerveShift_apply, map_add, map_mul]

/-- Compatibility with every simplex map, including maps collapsing slots. -/
theorem termConnection_simplex (E : (smoothAlgebras R).FullSubcategory) (g : a ⟶ b)
    (i : Fin d) (x : (taylorModules F E).obj a) :
    (taylorModules F E).map g ((termConnection F E a).D i x) =
      (termConnection F E b).D i ((taylorModules F E).map g x) :=
  adicMap_partial _ _ _ (simplex_partial F E g i) x

/-- Compatibility with the maps of affine charts. -/
theorem termConnection_natural (f : E ⟶ E') (a : SimplexCategory) (i : Fin d)
    (x : (taylorModules F E).obj a) :
    (taylorMorphism F f).app a ((termConnection F E a).D i x) =
      (termConnection F E' a).D i ((taylorMorphism F f).app a x) :=
  adicMap_partial _ _ _ (nerveMap_partial F f a i) x

/-- The affine normalized Taylor cochain model, functorial in smooth algebras. -/
@[expose] def normalized :
    (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ :=
  taylorFunctor F ⋙ RelNormalization.functor Ah(R)

/-- An input for normalization in the presentation direction. -/
theorem compatible (E : (smoothAlgebras R).FullSubcategory) :
    RelNormalization.Compatible (Y := taylorModules F E) (fun n => termConnection F E ⦋n⦌) :=
  fun {_ _} g => termConnection_simplex F E g

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Restrict the actual
Taylor operators to the joint kernels. The resulting operators commute with d. -/
def normalizedConnection (E : (smoothAlgebras R).FullSubcategory) :
    ComplexQConnection F ((normalized F).obj E) :=
  RelNormalization.connection (Y := taylorModules F E)
    (fun n => termConnection F E ⦋n⦌) (compatible F E)

/-- Forgetting the kernel condition recovers precisely the Taylor
extension of the derivative on the colimit. -/
theorem normalizedConnection_D (E : (smoothAlgebras R).FullSubcategory)
    (n : ℕ) (i : Fin d) (x : RelNormalization.term (taylorModules F E) n) :
    (RelNormalization.inclusion (taylorModules F E)).f n
      (((normalizedConnection F E).term n).D i x) =
        adicPartial (nervePartial F E ⦋n⦌ i) x.val :=
  (RelNormalization.connection_D (Y := taylorModules F E)
    (fun m => termConnection F E ⦋m⦌) (compatible F E) n i x).trans
      (termConnection_D F E ⦋n⦌ i x.val)

/-- Normalized cochain maps of smooth algebras are horizontal. -/
theorem normalized_natural (f : E ⟶ E') (n : ℕ) (i : Fin d) (x : ((normalized F).obj E).X n) :
    ((normalized F).map f).f n (((normalizedConnection F E).term n).D i x) =
      ((normalizedConnection F E').term n).D i (((normalized F).map f).f n x) :=
  RelNormalization.map_D (Y := taylorModules F E) (Z := taylorModules F E')
    (fun m => termConnection F E ⦋m⦌) (compatible F E)
    (fun m => termConnection F E' ⦋m⦌) (compatible F E')
    (taylorMorphism F f) (fun m => termConnection_natural F f ⦋m⦌) n i x

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The induced
q-connection on cohomology of the normalized affine model. -/
def affineConnection (E : (smoothAlgebras R).FullSubcategory) (n : ℕ) :
    QConnection F (((normalized F).obj E).homology n) :=
  (normalizedConnection F E).homology n

/-- Cohomology maps are horizontal for every map of smooth algebras. -/
theorem affineConnection_natural (f : E ⟶ E') (n : ℕ) (i : Fin d)
    (x : ((normalized F).obj E).homology n) :
    HomologicalComplex.homologyMap ((normalized F).map f) n ((affineConnection F E n).D i x) =
      (affineConnection F E' n).D i (HomologicalComplex.homologyMap ((normalized F).map f) n x) :=
  (normalizedConnection F E).homologyMap_D (normalizedConnection F E') _
    (normalized_natural F f) n i x

/-- On a cocycle, the action in affine cohomology is represented by the
normalized Taylor operator. -/
theorem affineConnection_D (E : (smoothAlgebras R).FullSubcategory) (n : ℕ) (i : Fin d)
    (z : ((normalized F).obj E).cycles n) :
    (affineConnection F E n).D i (((normalized F).obj E).homologyπ n z) =
      ((normalized F).obj E).homologyπ n (((normalizedConnection F E).cycles n).D i z) :=
  (normalizedConnection F E).homology_D n i z

end Masullo.ADII.Scholze.RelativeNerve
