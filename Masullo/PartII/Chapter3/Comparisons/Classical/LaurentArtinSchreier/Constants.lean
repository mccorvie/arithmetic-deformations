module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Total
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantKernel

/-!
# The augmentation on the simplicial affines

ADIV v1, Theorem 5.5.1, p. 32 (`eq:p-et`, lines 1816–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

The horizontal pullbacks of functions induce maps on the sections of
the constant sheaf, by the kernel property of the Artin–Schreier sequence.
This works on disconnected affines as well. The global constant sections
are preserved with their usual sign.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.ArtinSchreier

universe u
variable (p : Nat.Primes)

section

variable (X : CosimplicialObject CommRingCat.{u})

/-- The section groups used in both rows are the values of the small
étale additive sheaf on the identity étale objects of the simplices. -/
theorem etaleRow_obj (a : SimplexCategory) :
    let Y := (reducedAffine p X).obj (op a)
    (X ⋙ etaleRow p).obj a =
      (additiveSheaf.{u,u+1} Y).obj.obj (op (Scheme.Etale.mk (𝟙 Y))) := rfl

/-- In both rows every simplex operator acts by pullback of functions. -/
theorem etaleRow_map {a b : SimplexCategory} (θ : a ⟶ b) :
    (X ⋙ etaleRow p).map θ =
      additiveCoefficients.{u,u+1}.map ((reducedAffine p X).map θ.op).appTop := rfl

end

variable (R : CommRingCat.{u})

local notation "Y" => Spec (Functor.obj (modPrime p) R)
local notation "O" => Scheme.Etale.mk (𝟙 Y)

/-- Global sections of the constant sheaf at the coefficient universe
of the affine comparison. -/
@[expose] def constantSections : AddCommGrpCat.{u+1} :=
  (EtaleCoefficients.coefficients Y p.val).obj.obj (op O)

/-- The augmentation of the two-term complex in one degree, obtained
by taking sections of the inclusion in the short exact sequence. -/
@[expose] def augmentation : constantSections p R ⟶ (etaleRow p).obj R :=
  (zmodSheafHom.{u,u+1} Y (prime_zero_functions p R)).hom.app (op O)

/-- The sections of the constant sheaf are killed by one minus Frobenius. -/
theorem augmentation_zero : augmentation p R ≫ (etaleArrow p).app R = 0 := by
  let F := EtaleCoefficients.sections Y O
  let i := zmodSheafHom.{u,u+1} Y (prime_zero_functions p R)
  let d := artinSchreierMap.{u,u+1} Y p.property (prime_zero_functions p R)
  change F.map i ≫ (-F.map d) = 0
  have h : i ≫ d = 0 := zmodSheafHom_comp_artinSchreierMap Y p.property _
  rw [Preadditive.comp_neg, ← Functor.map_comp, h, Functor.map_zero, neg_zero]

private def kernel_neg {C : Type*} [Category* C] [Preadditive C] {A B Z : C}
    (i : A ⟶ B) (d : B ⟶ Z) (h : i ≫ d = 0) (hl : IsLimit (KernelFork.ofι i h)) :
    IsLimit (KernelFork.ofι (f := -d) i (by rw [Preadditive.comp_neg, h, neg_zero])) :=
  KernelFork.isLimitOfIsLimitOfIff' hl (-d) (by
    intro W f
    rw [Preadditive.comp_neg, neg_eq_zero])

/-- The augmentation identifies the actual constant sheaf sections
with the kernel, by left exactness of evaluation. -/
def augmentationIsKernel :
    IsLimit (KernelFork.ofι (augmentation p R) (augmentation_zero p R)) := by
  let S := constantArtinSchreierSequence.{u,u+1} Y p.property (prime_zero_functions p R)
  have hS : S.ShortExact := constantArtinSchreierSequence_shortExact Y p.property _
  let F := sheafToPresheaf (Scheme.smallEtaleTopology Y) AddCommGrpCat.{u+1} ⋙
    (evaluation _ _).obj (op O)
  exact kernel_neg (F.map S.f) (F.map S.g) (S.map F).zero
    (KernelFork.mapIsLimit _ hS.fIsKernel F)

/-- The map on degree-zero sections remains injective. -/
theorem mono_augmentation : Mono (augmentation p R) :=
  mono_of_isLimit_fork (augmentationIsKernel p R)

variable {R} {S : CommRingCat.{u}}

/-- Pull back sections by the induced map between the kernels. -/
def restrictConstants (f : R ⟶ S) : constantSections p R ⟶ constantSections p S :=
  KernelFork.mapOfIsLimit (KernelFork.ofι _ (augmentation_zero p R)) (augmentationIsKernel p S)
    (Arrow.homMk ((etaleRow p).map f) ((etaleRow p).map f) ((etaleArrow p).naturality f))

/-- Characterizing square for pullback on constant sheaf sections. -/
theorem restrictConstants_comp (f : R ⟶ S) :
    restrictConstants p f ≫ augmentation p S = augmentation p R ≫ (etaleRow p).map f :=
  KernelFork.mapOfIsLimit_ι (KernelFork.ofι _ (augmentation_zero p R)) (augmentationIsKernel p S)
    (Arrow.homMk ((etaleRow p).map f) ((etaleRow p).map f) ((etaleArrow p).naturality f))

/-- Pullback on the constant sheaf sections, characterized by the inclusion
into global functions. -/
@[expose] def constantRow : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} where
  obj := constantSections p
  map := restrictConstants p
  map_id R := by
    have := mono_augmentation p R
    rw [← cancel_mono (augmentation p R), restrictConstants_comp,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp {R S T} f g := by
    have := mono_augmentation p T
    rw [← cancel_mono (augmentation p T), restrictConstants_comp, Functor.map_comp,
      Category.assoc, restrictConstants_comp, ← Category.assoc (restrictConstants p f),
      restrictConstants_comp, Category.assoc]

/-- Pullback on the two rows is compatible with the augmentation. -/
@[expose] def augmentationNat : constantRow.{u} p ⟶ etaleRow p where
  app := augmentation p
  naturality _ _ f := restrictConstants_comp p f

variable (R)

/-- Passage from a residue class to a global section of the constant
sheaf, via the actual sheafification morphism. -/
@[expose] def globalConstant :
    AddCommGrpCat.of (ULift.{u+1} (ZMod p.val)) ⟶ constantSections p R :=
  (toSheafify (Scheme.smallEtaleTopology Y)
    ((Functor.const (Y).Etaleᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod p.val))))).app (op O)

/-- A constant residue class maps to the usual scalar function. -/
theorem globalConstant_augmentation :
    globalConstant p R ≫ augmentation p R =
      (zmodPresheafHom.{u,u+1} Y (prime_zero_functions p R)).app (op O) :=
  NatTrans.congr_app (toSheafify_zmodSheafHom Y (prime_zero_functions p R)) (op O)

/-- The kernel pullback preserves global constants. -/
theorem restrictConstants_globalConstant {R S : CommRingCat.{u}} (f : R ⟶ S) :
    globalConstant p R ≫ restrictConstants p f = globalConstant p S := by
  have := mono_augmentation p S
  rw [← cancel_mono (augmentation p S), Category.assoc, restrictConstants_comp,
    ← Category.assoc, globalConstant_augmentation, globalConstant_augmentation]
  ext m
  apply ULift.ext
  let X := Spec ((modPrime p).obj R)
  let Z := Spec ((modPrime p).obj S)
  let i := constZModHom X (prime_zero_functions p R) (Scheme.Etale.mk (𝟙 X))
  let j := constZModHom Z (prime_zero_functions p S) (Scheme.Etale.mk (𝟙 Z))
  let g := ((functions p).map f).hom
  change g (i m.down) = j m.down
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective m.down
  have hi : i (k : ZMod p.val) = (k : (functions p).obj R) :=
    constZModHom_intCast X _ _ k
  have hj : j (k : ZMod p.val) = (k : (functions p).obj S) :=
    constZModHom_intCast Z _ _ k
  exact (congrArg g ((congrArg i hk.symm).trans hi)).trans
    ((map_intCast g k).trans (hj.symm.trans (congrArg j hk)))

section Cochains

open CochainComplex HomComplex
attribute [local implicit_reducible] mappingCocone

variable (X : CosimplicialObject CommRingCat.{u})

/-- The augmented sequence is a complex of cosimplicial groups. -/
theorem augmentation_whisker_zero :
    Functor.whiskerLeft X (augmentationNat p) ≫ Functor.whiskerLeft X (etaleArrow p) = 0 :=
  NatTrans.ext (funext fun a => augmentation_zero p (X.obj a))

/-- Exactness at the first row holds in the category of cosimplicial
groups itself. Surjectivity on sections of the second row is not needed. -/
def cosimplicialKernel :
    IsLimit (KernelFork.ofι _ (augmentation_whisker_zero p X)) := by
  let c := KernelFork.ofι _ (augmentation_whisker_zero p X)
  apply evaluationJointlyReflectsLimits
  intro a
  exact (c.isLimitMapConeEquiv ((evaluation _ _).obj a)).symm
    (augmentationIsKernel p (X.obj a))

private theorem alt_zero {U V : CosimplicialObject AddCommGrpCat.{u}} :
    (alternate _).map (0 : U ⟶ V) = 0 := by
  have h : (AlgebraicTopology.alternatingCofaceMapComplex _).map (0 : U ⟶ V) = 0 := by
    ext i
    rfl
  rw [alternate, Functor.comp_map, h, Functor.map_zero]

private theorem augmented_cochains :
    (alternate _).map (Functor.whiskerLeft X (augmentationNat p)) ≫
      (alternate _).map (Functor.whiskerLeft X (etaleArrow p)) = 0 := by
  rw [← Functor.map_comp, augmentation_whisker_zero, alt_zero]

/-- The ordinary alternating cochains of sections of the constant sheaf. -/
@[expose] def constantCochains :
    CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (Functor.whiskeringRight _ _ _).obj (constantRow p) ⋙ alternate _

private def intoFibre {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {a : K ⟶ L} {b : L ⟶ L} (h : a ≫ b = 0) :
    K ⟶ mappingCocone b :=
  mappingCocone.lift b a 0 (by simp [h])

private theorem intoFibre_fst {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {a : K ⟶ L} {b : L ⟶ L} (h : a ≫ b = 0) :
    intoFibre h ≫ mappingCocone.fst b = a :=
  mappingCocone.lift_fst b a 0 (by simp [h])

private theorem intoFibre_f {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {a : K ⟶ L} {b : L ⟶ L} (h : a ≫ b = 0) (i : ℤ) :
    (intoFibre h).f i = a.f i ≫ (mappingCocone.inl b).v i i (add_zero _) := by
  rw [← Category.comp_id ((intoFibre h).f i), ← mappingCocone.id_X b i (i + -1) rfl]
  simp [intoFibre, Preadditive.comp_add, ← Category.assoc]

private theorem intoFibre_natural {C : Type*} [Category* C] [Abelian C]
    {K L M N : CochainComplex C ℤ} {a : K ⟶ M} {b : M ⟶ M} {c : L ⟶ N} {d : N ⟶ N}
    (h : a ≫ b = 0) (h' : c ≫ d = 0) (x : K ⟶ L) (y : M ⟶ N)
    (w : x ≫ c = a ≫ y) (w' : b ≫ y = y ≫ d) :
    x ≫ intoFibre h' = intoFibre h ≫ (mappingCone.map b d y y w')⟦(-1 : ℤ)⟧' := by
  ext i
  have hw := HomologicalComplex.congr_hom w i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hw
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, intoFibre_f, intoFibre_f,
    ← Category.assoc, hw, Category.assoc, Category.assoc]
  simp [mappingCocone.inl, mappingCone.map,
    Cochain.rightShift_v (n := -1) _ _ _ _ i _ _ (i + -1) (by lia)]

/-- The natural augmentation from ordinary sections of the constant
sheaves to the total of the two rows of the resolution. -/
def constantCochainsToTotal : constantCochains.{u} p ⟶ etaleTotal p where
  app X := intoFibre (augmented_cochains p X)
  naturality X Z f := by
    let y := (alternate _).map (Functor.whiskerRight f (etaleRow p))
    let x := (alternate _).map (Functor.whiskerRight f (constantRow p))
    refine intoFibre_natural (augmented_cochains p X) (augmented_cochains p Z) x y ?_ ?_
    · dsimp only [x, y]
      rw [← Functor.map_comp, ← Functor.map_comp, Functor.whiskerLeft_comp_whiskerRight]

/-- Projection to the first row recovers the alternating cochains
of the inclusion of the constant sheaf. -/
theorem constantCochainsToTotal_fst :
    (constantCochainsToTotal p).app X ≫
      mappingCocone.fst ((alternate _).map (Functor.whiskerLeft X (etaleArrow p))) =
    (alternate _).map (Functor.whiskerLeft X (augmentationNat p)) :=
  intoFibre_fst (augmented_cochains p X)

end Cochains

end Masullo.ADIV.PrimeComparison.ArtinSchreier
