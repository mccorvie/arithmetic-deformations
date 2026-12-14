module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
public import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalResolution
public import Masullo.ArithmeticDeformations.II.Sec7g_TotalResolution

/-!
# Eilenberg–Zilber for bicosimplicial modules

Paper: ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).
For the additive totalization in the hypercover argument, compare the simple
complex with the unnormalized alternating cochains of the diagonal.
The outer degree is the hypercover degree. We take cochains in the inner
direction first, and use the vertical sign `(-1)^p` in outer degree `p`.

The two functors are represented by projective resolutions of the same
constant diagram. Precomposition by a comparison of resolutions gives
`comparison` and `inverse`, and also gives natural homotopies for both
composites. For `edgeHomotopy`, apply the outer degree-zero edge and
comparison to the diagonal of an arbitrary diagram. By Yoneda this natural
endomorphism is represented by a chain map. It preserves the augmentation,
so the uniqueness of lifts up to homotopy applies. The resulting
`augmentationHomotopy` works for any augmentation in the outer direction.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent.EilenbergZilber

open CategoryTheory Limits AlgebraicTopology HomologicalComplex₂ Preadditive Opposite
open scoped Simplicial CategoryTheory.Prod
local notation "J" => SimplexCategory × SimplexCategory
local notation "upN" => ComplexShape.up ℕ

attribute [local instance] ToricPresentation.affineTensorSigns

variable (R : Type) [CommRing R]

/-- Alternating cochains of the inner cosimplicial module in every outer degree. -/
@[expose] def inner :
    (J ⥤ ModuleCat.{0} R) ⥤ SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj (alternatingCofaceMapComplex _)

/-- The simple cochains with the outer degree first. -/
@[expose] def simple :
    (J ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  inner R ⋙ additiveTotal R

/-- Unnormalized alternating cochains on the diagonal. -/
@[expose] def diagonal :
    (J ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategory) ⋙
    alternatingCofaceMapComplex _

section Coordinates

-- The total complex uses coproducts. The representing Hom complex uses
-- products. Each antidiagonal is finite, so coordinate families reassemble
-- by a finite sum of the canonical inclusions.

variable {R} (K L : HomologicalComplex₂ (ModuleCat.{0} R) upN upN)

@[implicit_reducible] private def piece (n : ℕ) (i : {i : ℕ × ℕ // i.1 + i.2 = n}) :
    ModuleCat.{0} R :=
  (K.X i.val.1).X i.val.2

@[instance_reducible] private def indices (n : ℕ) : Fintype {i : ℕ × ℕ // i.1 + i.2 = n} :=
  Fintype.ofInjective (fun i : {i : ℕ × ℕ // i.1 + i.2 = n} =>
    (⟨i.val.1, by have := i.property; omega⟩ : Fin (n + 1)))
    (by
      rintro ⟨⟨p, q⟩, h⟩ ⟨⟨r, s⟩, k⟩ e
      simp only [Fin.mk.injEq] at e
      apply Subtype.ext
      exact Prod.ext e (by dsimp at *; omega))

private def coords (n : ℕ) :
    (K.total upN).X n ⟶ ModuleCat.of R (∀ i, piece K n i) :=
  K.totalDesc (c₁₂ := upN) fun p q h =>
    ModuleCat.ofHom (LinearMap.single R (fun i => ↥(piece K n i)) ⟨(p, q), h⟩)

private theorem ι_coords (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ coords K n =
      ModuleCat.ofHom (LinearMap.single R (fun i => ↥(piece K n i)) ⟨(p, q), h⟩) :=
  K.ι_totalDesc (c₁₂ := upN) _ p q h

private def assemble (n : ℕ) :
    ModuleCat.of R (∀ i, piece K n i) ⟶ (K.total upN).X n :=
  letI := indices n
  ModuleCat.ofHom (LinearMap.lsum R (fun i => ↥(piece K n i)) R
    (fun i => (K.ιTotal upN i.val.1 i.val.2 n i.property).hom))

private theorem assemble_single (n : ℕ) (i : {i : ℕ × ℕ // i.1 + i.2 = n}) (x : piece K n i) :
    assemble K n (Pi.single i x) = K.ιTotal upN i.val.1 i.val.2 n i.property x :=
  letI := indices n
  LinearMap.lsum_piSingle R (fun i => ↥(piece K n i)) R
    (fun j => (K.ιTotal upN j.val.1 j.val.2 n j.property).hom) i x

private def coordsIso (n : ℕ) :
    (K.total upN).X n ≅ ModuleCat.of R (∀ i, piece K n i) where
  hom := coords K n
  inv := assemble K n
  hom_inv_id := by
    apply total.hom_ext upN
    intro p q h
    rw [← Category.assoc, ι_coords, Category.comp_id]
    exact ModuleCat.hom_ext (LinearMap.ext (assemble_single K n ⟨(p, q), h⟩))
  inv_hom_id := by
    let _ := indices n
    apply ModuleCat.hom_ext
    apply LinearMap.pi_ext (φ := (fun i => ↥(piece K n i)))
    rintro ⟨⟨p, q⟩, h⟩ x
    change coords K n (assemble K n (Pi.single ⟨(p, q), h⟩ x)) = _
    rw [assemble_single]
    change (K.ιTotal upN p q n h ≫ coords K n) x = _
    rw [ι_coords]
    rfl

private def proj (p q n : ℕ) (h : p + q = n) :
    (K.total upN).X n ⟶ (K.X p).X q :=
  coords K n ≫ ModuleCat.ofHom (LinearMap.proj (φ := (fun i => ↥(piece K n i))) ⟨(p, q), h⟩)

private theorem ι_proj (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ proj K p q n h = 𝟙 _ := by
  rw [proj, ← Category.assoc, ι_coords]
  exact ModuleCat.hom_ext (LinearMap.ext
    (Pi.single_eq_same (M := (fun i => ↥(piece K n i))) ⟨(p, q), h⟩))

private theorem ι_proj_ne {p q r s n : ℕ} {h : p + q = n} {k : r + s = n} (e : p ≠ r) :
    K.ιTotal upN p q n h ≫ proj K r s n k = 0 := by
  rw [proj, ← Category.assoc, ι_coords]
  have ne : (⟨(r, s), k⟩ : {i : ℕ × ℕ // i.1 + i.2 = n}) ≠ ⟨(p, q), h⟩ :=
    fun a => e (congrArg (fun i : {i : ℕ × ℕ // i.1 + i.2 = n} => i.val.1) a.symm)
  exact ModuleCat.hom_ext (LinearMap.ext (Pi.single_eq_of_ne (M := (fun i => ↥(piece K n i))) ne))

private theorem ι_D₁_up (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ K.D₁ upN n (n + 1) =
      (K.d p (p + 1)).f q ≫ K.ιTotal upN (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega) := by
  rw [ι_D₁, K.d₁_eq upN (show (upN).Rel p (p + 1) from rfl) q (n + 1)
    (show p + 1 + q = n + 1 by omega)]
  exact one_smul ℤˣ _

private theorem ι_D₂_up (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ K.D₂ upN n (n + 1) =
      (-1 : ℤ) ^ p • ((K.X p).d q (q + 1) ≫
        K.ιTotal upN p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega)) := by
  rw [ι_D₂, K.d₂_eq upN p (show (upN).Rel q (q + 1) from rfl) (n + 1)
    (show p + (q + 1) = n + 1 by omega)]
  change ((-1 : ℤˣ) ^ p).val • ((K.X p).d q (q + 1) ≫
    K.ιTotal upN p (q + 1) (n + 1) (show p + (q + 1) = n + 1 by omega)) = _
  rw [Units.val_pow_eq_pow_val]
  rfl

private theorem D₁_proj (p q n : ℕ) (h : p + q = n) :
    K.D₁ upN n (n + 1) ≫ proj K (p + 1) q (n + 1) (by omega) =
      proj K p q n h ≫ (K.d p (p + 1)).f q := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ι_D₁_up, Category.assoc, ← Category.assoc (K.ιTotal ..)]
  by_cases e : r = p
  · subst r
    obtain rfl : s = q := by omega
    rw [ι_proj, ι_proj, Category.id_comp, Category.comp_id]
  · rw [ι_proj_ne _ (by omega), ι_proj_ne _ e, comp_zero, zero_comp]

private theorem D₂_proj (p q n : ℕ) (h : p + q = n) :
    K.D₂ upN n (n + 1) ≫ proj K p (q + 1) (n + 1) (by omega) =
      (-1 : ℤ) ^ p • (proj K p q n h ≫ (K.X p).d q (q + 1)) := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ι_D₂_up, zsmul_comp, Category.assoc, comp_zsmul,
    ← Category.assoc (K.ιTotal ..)]
  by_cases e : r = p
  · subst r
    obtain rfl : s = q := by omega
    rw [ι_proj, ι_proj, Category.id_comp, Category.comp_id]
  · rw [ι_proj_ne _ e, ι_proj_ne _ e, comp_zero, zero_comp,
      smul_zero, smul_zero]

private theorem D₁_proj_zero (n : ℕ) :
    K.D₁ upN n (n + 1) ≫ proj K 0 (n + 1) (n + 1) (Nat.zero_add _) = 0 := by
  apply total.hom_ext upN
  intro r s k
  rw [← Category.assoc, ι_D₁_up, Category.assoc, ι_proj_ne _ (Nat.succ_ne_zero _),
    comp_zero, comp_zero]

private theorem D₂_proj_zero (n : ℕ) :
    K.D₂ upN n (n + 1) ≫ proj K (n + 1) 0 (n + 1) rfl = 0 := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ι_D₂_up, zsmul_comp, Category.assoc,
    ι_proj_ne _ (by omega), comp_zero, smul_zero, comp_zero]

private theorem map_proj (φ : K ⟶ L) (p q n : ℕ) (h : p + q = n) :
    (total.map φ upN).f n ≫ proj L p q n h = proj K p q n h ≫ (φ.f p).f q := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ιTotal_map, Category.assoc, ← Category.assoc (K.ιTotal ..)]
  by_cases e : r = p
  · subst r
    obtain rfl : s = q := by omega
    rw [ι_proj, ι_proj, Category.id_comp, Category.comp_id]
  · rw [ι_proj_ne _ e, ι_proj_ne _ e, comp_zero, zero_comp]

end Coordinates

section Cochains

-- Check the chain map in coordinates. In positive bidegrees both sums occur.
-- On either axis there is just one incoming differential.

open SimplexCategory TotalResolution

variable {R} (F : J ⥤ ModuleCat.{0} R)

local notation "B" => additiveBicomplex (Functor.obj (inner R) F)

private theorem horizontal_d (p q : ℕ) :
    ((B).d p (p + 1)).f q =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • F.map (δ i ×ₘ 𝟙 ⦋q⦌) := by
  let X : CosimplicialObject (CochainComplex (ModuleCat R) ℕ) := (inner R).obj F
  change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD X) p (p + 1)).f q = _
  rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD]
  exact (map_sum (HomologicalComplex.Hom.fAddMonoidHom
    (C₁ := X.obj ⦋p⦌) (C₂ := X.obj ⦋p + 1⦌) q)
    (fun i : Fin (p + 2) => (-1 : ℤ) ^ i.val • X.δ i) Finset.univ).trans rfl

private theorem vertical_d (p q : ℕ) :
    ((B).X p).d q (q + 1) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • F.map (𝟙 ⦋p⦌ ×ₘ δ i) := by
  let X := (Functor.curry.obj F).obj ⦋p⦌
  change CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD X) q (q + 1) = _
  rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD]
  rfl

private theorem sum_apply {M N : ModuleCat.{0} R} {n : ℕ} (f : Fin n → (M ⟶ N)) (x : M) :
    (∑ i, (-1 : ℤ) ^ i.val • f i) x = ∑ i, (-1 : ℤ) ^ i.val • f i x := by
  change (∑ i, (-1 : ℤ) ^ i.val • f i).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

private def degreeIso (n : ℕ) :
    ((complex R).linearYonedaObj R F).X n ≅ ((B).total upN).X n :=
  (cochainsEquiv F n).toModuleIso ≪≫ (coordsIso B n).symm

private theorem proj_degreeIso (p q n : ℕ) (h : p + q = n) (f : (complex R).X n ⟶ F) :
    proj B p q n h ((degreeIso F n).hom f) = cochainsEquiv F n f ⟨(p, q), h⟩ := by
  let e := coordsIso B n
  have he := ConcreteCategory.congr_hom e.inv_hom_id (cochainsEquiv F n f)
  exact congrFun he ⟨(p, q), h⟩

private theorem proj_ext (n : ℕ) {x y : ((B).total upN).X n}
    (h : ∀ p q, ∀ e : p + q = n, proj B p q n e x = proj B p q n e y) : x = y := by
  apply (coordsIso B n).toLinearEquiv.injective
  funext i
  exact h _ _ i.property

private theorem horizontal_apply (n : ℕ) (f : (complex R).X n ⟶ F) :
    proj B (n + 1) 0 (n + 1) rfl (((B).total upN).d n (n + 1) ((degreeIso F n).hom f)) =
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(n + 1, 0), rfl⟩ := by
  rw [← ModuleCat.comp_apply, total_d, add_comp, D₂_proj_zero, add_zero,
    D₁_proj B n 0 n rfl, ModuleCat.comp_apply, proj_degreeIso, horizontal_d,
    cochainsEquiv_d_horizontal]
  exact sum_apply _ _

private theorem vertical_apply (n : ℕ) (f : (complex R).X n ⟶ F) :
    proj B 0 (n + 1) (n + 1) (Nat.zero_add _)
      (((B).total upN).d n (n + 1) ((degreeIso F n).hom f)) =
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(0, n + 1), Nat.zero_add _⟩ := by
  rw [← ModuleCat.comp_apply, total_d, add_comp, D₁_proj_zero, zero_add,
    D₂_proj B 0 n n (Nat.zero_add n), pow_zero, one_smul, ModuleCat.comp_apply,
    proj_degreeIso, vertical_d, cochainsEquiv_d_vertical]
  exact sum_apply _ _

private theorem add_smul_apply {M N : ModuleCat.{0} R} (a b : M ⟶ N) (z : ℤ) (x : M) :
    (a + z • b) x = a x + z • b x := rfl

private theorem interior_apply (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) (f : (complex R).X n ⟶ F) :
    proj B (p + 1) (q + 1) (n + 1) h (((B).total upN).d n (n + 1) ((degreeIso F n).hom f)) =
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(p + 1, q + 1), h⟩ := by
  rw [← ModuleCat.comp_apply, total_d, add_comp, D₁_proj B p (q + 1) n (by omega),
    D₂_proj B (p + 1) q n (by omega), add_smul_apply, ModuleCat.comp_apply,
    proj_degreeIso, horizontal_d, cochainsEquiv_d]
  congr 1
  · exact sum_apply _ _
  · rw [ModuleCat.comp_apply, proj_degreeIso, vertical_d]
    exact congrArg (fun x => (-1 : ℤ) ^ (p + 1) • x) (sum_apply _ _)

/-- Hom out of the simple resolution gives exactly the additive total complex
of the inner cochains, including both edges of the first quadrant. -/
def simpleIso :
    (complex R).linearYonedaObj R F ≅ (simple R).obj F := by
  refine HomologicalComplex.Hom.isoOfComponents (degreeIso F) ?_
  intro n m h
  obtain rfl : n + 1 = m := h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply proj_ext F
  intro p q e
  change proj B p q (n + 1) e (((B).total upN).d n (n + 1) ((degreeIso F n).hom f)) =
    proj B p q (n + 1) e ((degreeIso F (n + 1)).hom ((complex R).d (n + 1) n ≫ f))
  rw [proj_degreeIso]
  rcases p with _ | p
  · obtain rfl : q = n + 1 := by omega
    exact vertical_apply F n f
  rcases q with _ | q
  · obtain rfl : p = n := by omega
    exact horizontal_apply F p f
  exact interior_apply F p q n e f

/-- Postcomposition on resolutions matches the map obtained by applying
both alternating cochain functors and totalizing. -/
theorem simpleIso_naturality {G : J ⥤ ModuleCat.{0} R} (u : F ⟶ G) :
    (DiagonalResolution.homCochains R (complex R)).map u ≫ (simpleIso G).hom =
      (simpleIso F).hom ≫ (simple R).map u := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let L := additiveBicomplex ((inner R).obj G)
  let φ : B ⟶ L := (alternatingCofaceMapComplex _).map ((inner R).map u)
  apply proj_ext G
  intro p q h
  change proj L p q n h ((degreeIso G n).hom (f ≫ u)) =
    proj L p q n h ((total.map φ upN).f n ((degreeIso F n).hom f))
  erw [proj_degreeIso, ← ModuleCat.comp_apply, map_proj, ModuleCat.comp_apply, proj_degreeIso]
  exact cochainsEquiv_natural f u p q h

/-- The inverse identification sends a summand inclusion to the family
supported at that bidegree. -/
theorem simpleIso_inv_ι (p q n : ℕ) (h : p + q = n) (x : F.obj (⦋p⦌, ⦋q⦌)) :
    cochainsEquiv F n ((simpleIso F).inv.f n ((B).ιTotal upN p q n h x)) =
      Pi.single ⟨(p, q), h⟩ x := by
  let z := (B).ιTotal upN p q n h x
  change cochainsEquiv F n ((cochainsEquiv F n).symm (coords B n z)) = _
  refine ((cochainsEquiv F n).apply_symm_apply (coords B n z)).trans ?_
  change ((B).ιTotal upN p q n h ≫ coords B n) x = _
  rw [ι_coords]
  rfl

end Cochains

/-- Identification of simple cochains, natural in all bicosimplicial module maps. -/
@[expose] def simpleNatIso :
    DiagonalResolution.homCochains R (TotalResolution.complex R) ≅ simple R :=
  NatIso.ofComponents simpleIso (fun {F _} u => simpleIso_naturality F u)

section Comparison

open DiagonalResolution

variable {R}
    {K L : ChainComplex (J ⥤ ModuleCat.{0} R) ℕ}
    {F G : J ⥤ ModuleCat.{0} R}

/-- Precomposition by a chain map of representing complexes. -/
def precomp (f : K ⟶ L) : homCochains R L ⟶ homCochains R K where
  app A :=
    { f := fun n => ((linearYoneda R _).obj A).map (f.f n).op
      comm' := by
        intro i j _
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact (f.comm_assoc j i z).symm }
  naturality A A' u := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (Category.assoc (f.f n) z u).symm

theorem precomp_apply (f : K ⟶ L) (n : ℕ) (z : L.X n ⟶ F) :
    ((precomp f).app F).f n z = f.f n ≫ z := by rfl

/-- Pull a homotopy back to linear Hom complexes. -/
private def precompH {f g : K ⟶ L} (h : Homotopy f g) (F : J ⥤ ModuleCat.{0} R) :
    Homotopy ((precomp f).app F) ((precomp g).app F) :=
  ((linearYoneda R (J ⥤ ModuleCat.{0} R)).obj F).mapHomotopy h.op

private theorem precompH_natural {f g : K ⟶ L} (h : Homotopy f g) (u : F ⟶ G) (i j : ℕ) :
    ((homCochains R L).map u).f i ≫ (precompH h G).hom i j =
      (precompH h F).hom i j ≫ ((homCochains R K).map u).f j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (Category.assoc (h.hom j i) z u).symm

private theorem precomp_id (K : ChainComplex (J ⥤ ModuleCat.{0} R) ℕ) :
    precomp (𝟙 K) = 𝟙 _ := by
  apply NatTrans.ext
  funext A
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact Category.id_comp (show K.X n ⟶ A from z)

private theorem precomp_comp (f : K ⟶ L) (g : L ⟶ K) :
    precomp (f ≫ g) = precomp g ≫ precomp f := by
  apply NatTrans.ext
  funext A
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact Category.assoc (f.f n) (g.f n) z

variable {S T : (J ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    (a : homCochains R K ≅ S) (b : homCochains R L ≅ T)
    {f : K ⟶ L} {g : L ⟶ K} (h : Homotopy (f ≫ g) (𝟙 K))

private def cancelHomotopy (F : J ⥤ ModuleCat.{0} R) :
    Homotopy ((a.inv ≫ precomp g ≫ b.hom).app F ≫ (b.inv ≫ precomp f ≫ a.hom).app F)
      (𝟙 (S.obj F)) := by
  refine (Homotopy.ofEq ?_).trans
    ((((precompH h F).compRight (a.hom.app F)).compLeft (a.inv.app F)).trans (Homotopy.ofEq ?_))
  · simp only [NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc, precomp_comp]
  · rw [precomp_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_app]

private theorem transport_naturality {k : K ⟶ K} (H : Homotopy k (𝟙 K)) (u : F ⟶ G)
    (i j : ℕ) :
    (S.map u).f i ≫ ((a.inv.app G).f i ≫ (precompH H G).hom i j ≫ (a.hom.app G).f j) =
      ((a.inv.app F).f i ≫ (precompH H F).hom i j ≫ (a.hom.app F).f j) ≫ (S.map u).f j := by
  have ha := congrArg (fun φ => φ.f i) (a.inv.naturality u)
  have hb := congrArg (fun φ => φ.f j) (a.hom.naturality u)
  simp only [HomologicalComplex.comp_f] at ha hb
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc ((homCochains R K).map u |>.f i),
    precompH_natural, Category.assoc, hb, Category.assoc, Category.assoc]

private theorem cancelHomotopy_natural (u : F ⟶ G) (i j : ℕ) :
    (S.map u).f i ≫ (cancelHomotopy a b h G).hom i j =
      (cancelHomotopy a b h F).hom i j ≫ (S.map u).f j := by
  simp only [cancelHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, Pi.zero_apply, zero_add, add_zero]
  exact transport_naturality a h u i j

end Comparison

/-- The augmented comparison between the two resolutions. The cochain
comparison uses its forward map contravariantly. -/
def resolutionEquiv :
    HomotopyEquiv (DiagonalResolution.resolution R).complex (TotalResolution.complex R) :=
  ProjectiveResolution.homotopyEquiv (DiagonalResolution.resolution R)
    (TotalResolution.resolution R)

/-- The chosen chain map preserves augmentations. -/
theorem resolutionEquiv_hom_π :
    (resolutionEquiv R).hom ≫ TotalResolution.augmentation R =
      (DiagonalResolution.resolution R).π :=
  ProjectiveResolution.homotopyEquiv_hom_π (DiagonalResolution.resolution R)
    (TotalResolution.resolution R)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Additive comparison from simple
cochains to diagonal cochains, natural in the bicosimplicial module. -/
@[expose] def comparison : simple R ⟶ diagonal R :=
  (simpleNatIso R).inv ≫ precomp (resolutionEquiv R).hom ≫
    (DiagonalResolution.cochainsNatIso R).hom

/-- Natural homotopy inverse to the simple-to-diagonal comparison. -/
@[expose] def inverse : diagonal R ⟶ simple R :=
  (DiagonalResolution.cochainsNatIso R).inv ≫ precomp (resolutionEquiv R).inv ≫
    (simpleNatIso R).hom

section Equivalence

variable {R} (F : J ⥤ ModuleCat.{0} R)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. The additive Eilenberg–Zilber
homotopy equivalence. Both maps and both homotopies are natural. -/
def homotopyEquiv : HomotopyEquiv ((simple R).obj F) ((diagonal R).obj F) where
  hom := (comparison R).app F
  inv := (inverse R).app F
  homotopyHomInvId := cancelHomotopy (simpleNatIso R) (DiagonalResolution.cochainsNatIso R)
    (resolutionEquiv R).homotopyInvHomId F
  homotopyInvHomId := cancelHomotopy (DiagonalResolution.cochainsNatIso R) (simpleNatIso R)
    (resolutionEquiv R).homotopyHomInvId F

theorem homotopyEquiv_hom : (homotopyEquiv F).hom = (comparison R).app F := by rfl

theorem homotopyEquiv_inv : (homotopyEquiv F).inv = (inverse R).app F := by rfl

theorem comparison_quasiIso : QuasiIso ((comparison R).app F) :=
  (homotopyEquiv F).quasiIso_hom

theorem inverse_quasiIso : QuasiIso ((inverse R).app F) :=
  (homotopyEquiv F).quasiIso_inv

variable {F} {G : J ⥤ ModuleCat.{0} R}

/-- Naturality of the homotopy on the simple complex. -/
theorem simple_homotopy_naturality (u : F ⟶ G) (i j : ℕ) :
    ((simple R).map u).f i ≫ (homotopyEquiv G).homotopyHomInvId.hom i j =
      (homotopyEquiv F).homotopyHomInvId.hom i j ≫ ((simple R).map u).f j :=
  cancelHomotopy_natural (simpleNatIso R) (DiagonalResolution.cochainsNatIso R)
    (resolutionEquiv R).homotopyInvHomId u i j

/-- Naturality of the homotopy on the diagonal complex. -/
theorem diagonal_homotopy_naturality (u : F ⟶ G) (i j : ℕ) :
    ((diagonal R).map u).f i ≫ (homotopyEquiv G).homotopyInvHomId.hom i j =
      (homotopyEquiv F).homotopyInvHomId.hom i j ≫ ((diagonal R).map u).f j :=
  cancelHomotopy_natural (DiagonalResolution.cochainsNatIso R) (simpleNatIso R)
    (resolutionEquiv R).homotopyHomInvId u i j

end Equivalence

section Yoneda

open DiagonalResolution

variable {R} {K : ChainComplex (J ⥤ ModuleCat.{0} R) ℕ}
    (τ : homCochains R K ⟶ homCochains R K)

-- Yoneda in each degree, applied to a natural cochain endomorphism.
private def inducedMap (i : ℕ) : K.X i ⟶ K.X i :=
  (τ.app (K.X i)).f i (𝟙 (K.X i))

private theorem inducedMap_comp {F : J ⥤ ModuleCat.{0} R} (i : ℕ) (z : K.X i ⟶ F) :
    inducedMap τ i ≫ z = (τ.app F).f i z := by
  have g := congrArg (fun φ => φ.f i) (τ.naturality z)
  have e := ConcreteCategory.congr_hom g (𝟙 (K.X i))
  change (τ.app F).f i (𝟙 (K.X i) ≫ z) = inducedMap τ i ≫ z at e
  rw [Category.id_comp] at e
  exact e.symm

private def induced : K ⟶ K where
  f := inducedMap τ
  comm' i j _ := by
    have e := ConcreteCategory.congr_hom ((τ.app (K.X j)).comm j i) (𝟙 (K.X j))
    change K.d i j ≫ inducedMap τ j = (τ.app (K.X j)).f i (K.d i j ≫ 𝟙 _) at e
    rw [Category.comp_id] at e
    exact (inducedMap_comp τ i (K.d i j)).trans e.symm

private theorem precomp_induced : precomp (induced τ) = τ := by
  apply NatTrans.ext
  funext A
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (precomp_apply _ n (show K.X n ⟶ A from z)).trans (inducedMap_comp τ n z)

variable {Y : J ⥤ ModuleCat.{0} R} (P : ProjectiveResolution Y)

private def unitHomotopy (t : homCochains R P.complex ⟶ homCochains R P.complex)
    (ht : (t.app Y).f 0 (P.π.f 0) = P.π.f 0) :
    Homotopy (induced t) (𝟙 P.complex) := by
  apply ProjectiveResolution.liftHomotopy (𝟙 Y) (P := P) (Q := P)
  · rw [CategoryTheory.Functor.map_id, Category.comp_id]
    apply HomologicalComplex.to_single_hom_ext
    exact (inducedMap_comp t 0 (P.π.f 0)).trans ht
  · rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

variable {S : (J ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ}

private def identityHomotopy (e : homCochains R P.complex ≅ S) (u : S ⟶ S)
    (hu : ((e.hom ≫ u ≫ e.inv).app Y).f 0 (P.π.f 0) = P.π.f 0)
    (F : J ⥤ ModuleCat.{0} R) : Homotopy (u.app F) (𝟙 (S.obj F)) := by
  let h := unitHomotopy P (e.hom ≫ u ≫ e.inv) hu
  refine (Homotopy.ofEq ?_).trans
    ((((precompH h F).compRight (e.hom.app F)).compLeft (e.inv.app F)).trans (Homotopy.ofEq ?_))
  · rw [precomp_induced]
    simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  · rw [precomp_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_app]

private theorem identityHomotopy_naturality (e : homCochains R P.complex ≅ S) (u : S ⟶ S)
    (hu : ((e.hom ≫ u ≫ e.inv).app Y).f 0 (P.π.f 0) = P.π.f 0)
    {F G : J ⥤ ModuleCat.{0} R} (v : F ⟶ G) (i j : ℕ) :
    (S.map v).f i ≫ (identityHomotopy P e u hu G).hom i j =
      (identityHomotopy P e u hu F).hom i j ≫ (S.map v).f j := by
  simp only [identityHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, Pi.zero_apply, zero_add, add_zero]
  exact transport_naturality e (unitHomotopy P _ hu) v i j

end Yoneda

/-- Extend a single cosimplicial module constantly in the outer direction. -/
@[expose] def outerConstant :
    (SimplexCategory ⥤ ModuleCat.{0} R) ⥤ J ⥤ ModuleCat.{0} R :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

section Edge

variable {R} (X : SimplexCategory ⥤ ModuleCat.{0} R)

/-- The tautological augmentation of the constant outer diagram of inner cochains. -/
def constantCone :
    (Functor.const SimplexCategory).obj ((alternatingCofaceMapComplex _).obj X) ⟶
      (inner R).obj ((outerConstant R).obj X) where
  app _ := 𝟙 _
  naturality a b f := by
    erw [Category.comp_id, Category.id_comp]
    apply HomologicalComplex.Hom.ext
    funext n
    change 𝟙 (X.obj ⦋n⦌) = X.map (𝟙 _)
    exact (X.map_id _).symm

/-- The usual edge in outer degree zero. Its source is also the diagonal
cochain complex of the constant outer diagram. -/
def edge : (alternatingCofaceMapComplex _).obj X ⟶
    (simple R).obj ((outerConstant R).obj X) :=
  totalAugmentation (constantCone X)

theorem edge_f (n : ℕ) : (edge X).f n =
    (additiveBicomplex ((inner R).obj ((outerConstant R).obj X))).ιTotal upN 0 n n
      (Nat.zero_add n) := by
  rw [edge, totalAugmentation_f]
  exact Category.id_comp _

theorem edge_naturality {Y : SimplexCategory ⥤ ModuleCat.{0} R} (f : X ⟶ Y) :
    edge X ≫ (simple R).map ((outerConstant R).map f) =
      (alternatingCofaceMapComplex _).map f ≫ edge Y := by
  apply totalAugmentation_naturality (constantCone X) (constantCone Y)
    ((alternatingCofaceMapComplex _).map f) ((inner R).map ((outerConstant R).map f))
  apply NatTrans.ext
  funext a
  change 𝟙 _ ≫ (alternatingCofaceMapComplex _).map f =
    (alternatingCofaceMapComplex _).map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end Edge

-- Apply the edge followed by comparison to the diagonal of an arbitrary diagram.
-- The result is a natural endomorphism, so we may test it on the augmentation.
private def edgeEnd : diagonal R ⟶ diagonal R where
  app F := edge (Functor.diag _ ⋙ F) ≫
    (comparison R).app ((outerConstant R).obj (Functor.diag _ ⋙ F))
  naturality F G u := by
    let f := Functor.whiskerLeft (Functor.diag SimplexCategory) u
    let g := (outerConstant R).map f
    change (alternatingCofaceMapComplex _).map f ≫ edge _ ≫ _ =
      (_ ≫ _) ≫ (diagonal R).map g
    rw [Category.assoc, ← (comparison R).naturality, ← Category.assoc,
      ← edge_naturality _ f, Category.assoc]

section Unit

open DiagonalResolution
local notation "Y" => TotalResolution.constant R

private theorem diagonal_unit :
    (cochainsIso Y).hom.f 0 ((resolution R).π.f 0) = (1 : R) := by
  erw [cochainsIso_hom_f_apply, diagonalEquiv_apply, resolution_π_f_zero]
  exact augmentation_apply R _ _ _

private theorem simple_unit :
    (simpleIso Y).inv.f 0
      ((additiveBicomplex ((inner R).obj Y)).ιTotal upN 0 0 0 rfl (1 : R)) =
        TotalResolution.augmentation₀ R := by
  apply (TotalResolution.cochainsEquiv Y 0).injective
  erw [simpleIso_inv_ι]
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  change p + q = 0 at h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
  erw [Pi.single_eq_same, TotalResolution.cochainsEquiv_apply, TotalResolution.ι_augmentation₀,
    TotalResolution.homEquiv_apply]
  exact (TotalResolution.ε_basis R _).symm

private theorem comparison_unit :
    ((comparison R).app Y).f 0
      ((additiveBicomplex ((inner R).obj Y)).ιTotal upN 0 0 0 rfl (1 : R)) = (1 : R) := by
  have e := congrArg (fun z => z.f 0) (resolutionEquiv_hom_π R)
  rw [HomologicalComplex.comp_f, TotalResolution.augmentation_f_zero] at e
  change (cochainsIso Y).hom.f 0 (((precomp (resolutionEquiv R).hom).app Y).f 0
    ((simpleIso Y).inv.f 0 _)) = (1 : R)
  erw [simple_unit, precomp_apply, e]
  exact diagonal_unit R

private theorem edgeEnd_unit :
    (((cochainsNatIso R).hom ≫ edgeEnd R ≫ (cochainsNatIso R).inv).app Y).f 0
      ((resolution R).π.f 0) = (resolution R).π.f 0 := by
  let X := Functor.diag SimplexCategory ⋙ Y
  change (cochainsIso Y).inv.f 0 (((comparison R).app Y).f 0
    ((edge X).f 0 ((cochainsIso Y).hom.f 0 ((resolution R).π.f 0)))) = _
  erw [diagonal_unit, edge_f, comparison_unit, ← diagonal_unit]
  have e := congrArg (fun z => z.f 0) (cochainsIso Y).hom_inv_id
  exact ConcreteCategory.congr_hom e ((resolution R).π.f 0)

end Unit

section Augmentation

open DiagonalResolution

variable {R} (X : SimplexCategory ⥤ ModuleCat.{0} R)

/-- For a diagram constant in the outer direction, the usual inclusion of
outer degree zero followed by comparison is homotopic to the identity. -/
def edgeHomotopy :
    Homotopy (edge X ≫ (comparison R).app ((outerConstant R).obj X))
      (𝟙 ((alternatingCofaceMapComplex _).obj X)) :=
  identityHomotopy (resolution R) (cochainsNatIso R) (edgeEnd R) (edgeEnd_unit R)
    ((outerConstant R).obj X)

/-- The homotopy comparing the edge composite to the identity is natural
in the inner cosimplicial module. -/
theorem edgeHomotopy_naturality {Z : SimplexCategory ⥤ ModuleCat.{0} R} (f : X ⟶ Z) (i j : ℕ) :
    ((alternatingCofaceMapComplex _).map f).f i ≫ (edgeHomotopy Z).hom i j =
      (edgeHomotopy X).hom i j ≫ ((alternatingCofaceMapComplex _).map f).f j :=
  identityHomotopy_naturality (resolution R) (cochainsNatIso R) (edgeEnd R) (edgeEnd_unit R)
    ((outerConstant R).map f) i j

/-- The inverse comparison on a constant outer diagram agrees with the
usual edge map up to homotopy. -/
def inverseEdgeHomotopy :
    Homotopy ((inverse R).app ((outerConstant R).obj X)) (edge X) := by
  let F := (outerConstant R).obj X
  let H : Homotopy ((comparison R).app F ≫ (inverse R).app F) (𝟙 _) :=
    (homotopyEquiv F).homotopyHomInvId
  exact ((edgeHomotopy X).compRightId ((inverse R).app F)).symm.trans
    ((Homotopy.ofEq (Category.assoc _ _ _)).trans (H.compLeftId (edge X)))

/-- For constant outer diagrams one may take the actual edge as the
homotopy inverse of the comparison. -/
def edgeEquiv :
    HomotopyEquiv ((alternatingCofaceMapComplex _).obj X)
      ((simple R).obj ((outerConstant R).obj X)) :=
  (homotopyEquiv ((outerConstant R).obj X)).symm.copy (inverseEdgeHomotopy X)

theorem edgeEquiv_hom : (edgeEquiv X).hom = edge X := by rfl

theorem edgeEquiv_inv :
    (edgeEquiv X).inv = (comparison R).app ((outerConstant R).obj X) := by rfl

theorem edge_quasiIso : QuasiIso (edge X) :=
  (edgeEquiv X).quasiIso_hom

variable {X} {F : J ⥤ ModuleCat.{0} R}

/-- The comparison identifies the actual edge map of any augmented
bicosimplicial module with its diagonal augmentation up to homotopy. -/
def augmentationHomotopy (a : (outerConstant R).obj X ⟶ F) :
    Homotopy (totalAugmentation (constantCone X ≫ (inner R).map a) ≫ (comparison R).app F)
      ((diagonal R).map a) := by
  have h : edge X ≫ (simple R).map a =
      totalAugmentation (constantCone X ≫ (inner R).map a) := by
    refine (totalAugmentation_naturality (constantCone X) (constantCone X ≫ (inner R).map a)
      (𝟙 _) ((inner R).map a) ?_).trans (Category.id_comp _)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  refine (Homotopy.ofEq ?_).trans ((edgeHomotopy X).compRightId ((diagonal R).map a))
  erw [← h, Category.assoc, (comparison R).naturality]
  exact (Category.assoc (edge X) ((comparison R).app _) ((diagonal R).map a)).symm

private theorem augmentationHomotopy_hom (a : (outerConstant R).obj X ⟶ F) (i j : ℕ) :
    (augmentationHomotopy a).hom i j = (edgeHomotopy X).hom i j ≫ ((diagonal R).map a).f j := by
  exact (zero_add (((edgeHomotopy X).hom i j ≫ ((diagonal R).map a).f j) + 0)).trans (add_zero _)

private theorem paste_squares {C : Type*} [Category* C] {A B D A' B' D' : C}
    {f : A ⟶ B} {g : B ⟶ D} {fg : A ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {fg' : A' ⟶ D'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'}
    (h : u ≫ f' = f ≫ v) (k : g ≫ w = v ≫ g')
    (e : fg = f ≫ g) (e' : fg' = f' ≫ g') : u ≫ fg' = fg ≫ w := by
  rw [e, e', ← Category.assoc, h, Category.assoc, Category.assoc, k]

/-- Naturality of the augmentation homotopy for a commuting square of augmented diagrams. -/
theorem augmentationHomotopy_naturality {Z : SimplexCategory ⥤ ModuleCat.{0} R}
    {G : J ⥤ ModuleCat.{0} R} (a : (outerConstant R).obj X ⟶ F)
    (b : (outerConstant R).obj Z ⟶ G) (f : X ⟶ Z) (v : F ⟶ G)
    (h : a ≫ v = (outerConstant R).map f ≫ b) (i j : ℕ) :
    ((alternatingCofaceMapComplex _).map f).f i ≫ (augmentationHomotopy b).hom i j =
      (augmentationHomotopy a).hom i j ≫ ((diagonal R).map v).f j := by
  have e := congrArg (fun φ => ((diagonal R).map φ).f j) h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f] at e
  exact paste_squares (edgeHomotopy_naturality X f i j) e
    (augmentationHomotopy_hom a i j) (augmentationHomotopy_hom b i j)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. On unnormalized cochains the
diagonal augmentation is a quasi-isomorphism exactly when the simple
augmentation is. -/
theorem augmentation_quasiIso_iff (a : (outerConstant R).obj X ⟶ F) :
    QuasiIso ((diagonal R).map a) ↔
      QuasiIso (totalAugmentation (constantCone X ≫ (inner R).map a)) := by
  have := comparison_quasiIso F
  refine Iff.trans ?_ (quasiIso_iff_comp_right _ ((comparison R).app F))
  rw [quasiIso_iff, quasiIso_iff]
  apply forall_congr'
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  exact (congrArg IsIso ((augmentationHomotopy a).homologyMap_eq i)).symm.to_iff

end Augmentation

end Masullo.ADII.Descent.EilenbergZilber
