module

public import Masullo.PartIV.Chapter2.IntegralLocalModels
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Masullo.PartIV.Chapter2.ModularCurveCompletion_Imports

/-! Complete IV.2.9.4, pp. 440–441. Marked deformations on the component through x. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]
local notation "𝕜[" r "]" => AlgebraicClosure (ZMod r)
local notation "W₀[" r "]" => WittVector r 𝕜[r]
local notation "Q₀[" r "]" => FractionRing W₀[r]

/-- Paper: Complete IV.2.9.4, p. 440. A local Artin W(k)-algebra
with specified residue identification, k an algebraic closure of 𝔽ₚ. -/
structure ShimuraArtin (p : ℕ) [Fact p.Prime] where
  R : Type
  [ring : CommRing R]
  [localRing : IsLocalRing R]
  [artin : IsArtinianRing R]
  w : W₀[p] →+* R
  s : R →+* 𝕜[p]
  onto : Function.Surjective s
  kernel : RingHom.ker s = IsLocalRing.maximalIdeal R
  residue : s.comp w = WittVector.constantCoeff

attribute [instance] ShimuraArtin.ring ShimuraArtin.localRing ShimuraArtin.artin

/-- Paper: Complete (IV.2.9.4.1), p. 440. Base change preserves
both the structure map and the marking. -/
structure ShimuraArtinMap (R S : ShimuraArtin p) where
  f : R.R →+* S.R
  base : f.comp R.w = S.w
  mark : S.s.comp f = R.s

/-- Paper: Complete IV.2.9.4, p. 440. Projective Weierstrass points on
local algebras. Each point has a unimodular representative, unique up to
units. The group law is natural with origin [0:1:0]. The inclusion of
the Barsotti–Tate group identifies exactly the p-primary torsion.
Deviation: we use a functor of points presentation on local algebras,
with coordinate representatives supplied by the interface. -/
structure EllipticSystem (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] where
  E : WeierstrassCurve A
  smooth : E.IsElliptic
  X : BTGroup p A 2
  pts {B : Type} [CommRing B] [IsLocalRing B] : (A →+* B) → Type
  [group {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) : AddCommGroup (pts f)]
  xyz {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) : pts f → Fin 3 → B
  origin {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) : xyz f 0 = ![0,1,0]
  projective {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) (v : Fin 3 → B) :
    let x := v 0
    let y := v 1
    let z := v 2
    ((∃ i, IsUnit (v i)) ∧
      y^2*z + f E.a₁*x*y*z + f E.a₃*y*z^2 =
        x^3 + f E.a₂*x^2*z + f E.a₄*x*z^2 + f E.a₆*z^3) ↔
    ∃! t : pts f, ∃ u : Bˣ, v = u.val • xyz f t
  separated {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B)
      (x y : pts f) (u : Bˣ) (_ : xyz f x = u.val • xyz f y) : x = y
  valid {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) (t : pts f) :
    ∃ i, IsUnit (xyz f t i)
  push {B C : Type} [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
    (f : A →+* B) (g : B →+* C) : pts f →+ pts (g.comp f)
  coords {B C : Type} [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
      (f : A →+* B) (g : B →+* C) (t : pts f) :
    ∃ u : Cˣ, g ∘ xyz f t = u.val • xyz (g.comp f) (push f g t)
  torsion {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) : X.pts f →+ pts f
  injective {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) :
    Function.Injective (torsion f)
  image {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) (t : pts f) :
    t ∈ Set.range (torsion f) ↔ ∃ r : ℕ, p ^ r • t = 0
  natural {B C : Type} [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
      (f : A →+* B) (g : B →+* C) (x) :
    torsion (g.comp f) (X.push f g x) = push f g (torsion f x)

attribute [instance] EllipticSystem.group

/-- Paper: Complete IV.2.9.4, p. 440. A geometric point of Y(m)
with full prime-to-p level. The chosen point fixes the component. -/
structure ModularPoint (p : ℕ) [Fact p.Prime] where
  m : ℕ
  bound : 3 ≤ m
  primeTo : Nat.Coprime m p
  E₀ : EllipticSystem p 𝕜[p]
  level : (Fin 2 → ZMod m) →+ E₀.pts (RingHom.id _)
  full : Function.Injective level
  torsion (x) : x ∈ Set.range level ↔ m • x = 0

variable {x : ModularPoint p} {R S : ShimuraArtin p}

/-- Paper: Complete (IV.2.9.4.1), p. 440. A deformation of X₀
with its identification on k. -/
structure MarkedBT (x : ModularPoint p) (R : ShimuraArtin p) where
  X : BTGroup p R.R 2
  mark : BTIdentification R.s X x.E₀.X

/-- Paper: Complete (IV.2.9.4.1), p. 440. Pullback respects the marking
on every k-algebra. This includes isomorphism over the identity. -/
@[expose] def MarkedBT.Over (X : MarkedBT x R) (Y : MarkedBT x S)
    (f : R.R →+* S.R) : Prop :=
  ∃ (h : S.s.comp f = R.s) (e : BTIdentification f X.X Y.X),
    ∀ {B : Type} [CommRing B] (g : 𝕜[p] →+* B) (t : X.X.pts (g.comp (S.s.comp f))),
      Y.mark.iso g (e.iso (g.comp S.s) t) =
        X.mark.iso g (h ▸ t : X.X.pts (g.comp R.s))

/-- Paper: Complete (IV.2.9.4.1), p. 440. Lift a Weierstrass equation
in coordinates compatible with the specified special fibre. The
marking on p-power torsion is induced by this reduction. -/
structure MarkedCurve (x : ModularPoint p) (R : ShimuraArtin p) where
  E : EllipticSystem p R.R
  reduction : E.E.map R.s = x.E₀.E
  mark : BTIdentification R.s E.X x.E₀.X
  induced {B : Type} [CommRing B] [IsLocalRing B] (f : 𝕜[p] →+* B) (t) :
    ∃ u : Bˣ, E.xyz (f.comp R.s) (E.torsion _ t) =
      u.val • x.E₀.xyz f (x.E₀.torsion f (mark.iso f t))

/-- Paper: Complete (IV.2.9.4.1), p. 440. A point of the completion
is a marked lift together with a lift of the given level. -/
structure MarkedLevel (E : MarkedCurve x R) where
  level : (Fin 2 → ZMod x.m) →+ E.E.pts (RingHom.id _)
  full : Function.Injective level
  torsion (t) : t ∈ Set.range level ↔ x.m • t = 0
  lifts (i) : ∃ u : 𝕜[p]ˣ, R.s ∘ E.E.xyz (RingHom.id _) (level i) =
    u.val • x.E₀.xyz (RingHom.id _) (x.level i)

/-- Paper: Complete IV.2.9.4, p. 440. The prime-to-p level lifts
uniquely by finite étaleness. -/
theorem level_lifts_uniquely (E : MarkedCurve x R) : Nonempty (Unique (MarkedLevel E)) := by sorry

/-- Paper: Complete (IV.2.9.4.1), p. 440. Changes of coordinates
must reduce to the identity. -/
@[expose] def MarkedCurve.Over (E : MarkedCurve x R) (F : MarkedCurve x S)
    (f : R.R →+* S.R) : Prop :=
  ∃ c : WeierstrassCurve.VariableChange S.R, c.map S.s = 1 ∧ c • E.E.E.map f = F.E.E

/-- Paper: Complete (IV.2.9.4.1), p. 440. The completion of Y(m),
the deformation functor of E₀, and the deformation functor of X₀,
respectively, on isomorphism classes. Uniqueness of level lifting
makes a marked isomorphism automatically compatible with the level. -/
structure ModularDeformationComparison (x : ModularPoint p) where
  forget (R : ShimuraArtin p) :
    Quot (fun a b : Σ E : MarkedCurve x R, MarkedLevel E =>
      a.1.Over b.1 (RingHom.id _)) ≃
    Quot (fun a b : MarkedCurve x R => a.Over b (RingHom.id _))
  forget_eq (R : ShimuraArtin p) (E : MarkedCurve x R) (l : MarkedLevel E) :
    forget R (Quot.mk _ ⟨E,l⟩) = Quot.mk _ E
  serreTate (R : ShimuraArtin p) :
    Quot (fun a b : MarkedCurve x R => a.Over b (RingHom.id _)) ≃
    Quot (fun a b : MarkedBT x R => a.Over b (RingHom.id _))
  serreTate_eq (R : ShimuraArtin p) (E : MarkedCurve x R) :
    serreTate R (Quot.mk _ E) = Quot.mk _ ⟨E.E.X,E.mark⟩
  baseChange {R S : ShimuraArtin p} (f : ShimuraArtinMap R S) (E : MarkedCurve x R) :
    ∃ F : MarkedCurve x S, E.Over F f.f
  natural {R S : ShimuraArtin p} (f : ShimuraArtinMap R S)
      (E : MarkedCurve x R) (F : MarkedCurve x S) :
    E.Over F f.f ↔ (MarkedBT.mk E.E.X E.mark : MarkedBT x R).Over ⟨F.E.X,F.mark⟩ f.f

/-- Paper: Complete (IV.2.9.4.1) (sht:deformE), p. 440. Natural
identifications, using Drinfeld's proof of Serre–Tate [KatST, Theorem 1.2.1]. -/
theorem modular_curve_completion (x : ModularPoint p) :
    Nonempty (ModularDeformationComparison x) := by sorry

/-- Paper: Complete IV.2.9.4, p. 441. In the supersingular case
the formal group has height two and dimension one. By Lubin–Tate
[LTd, Theorem 3.1] its deformations are noncanonically Spf W(k)[[u]].
On Artin rings the image of u ranges over the maximal ideal. It is a
deformation parameter, distinct from the coordinate h on the group. -/
theorem supersingular_completion (x : ModularPoint p)
    (ss : ∀ t : x.E₀.X.pts (RingHom.id _), p • t = 0 → t = 0) :
    x.E₀.X.HasDimension (RingHom.id _) 1 ∧
    ∃ e : ∀ R : ShimuraArtin p, Quot (fun a b : MarkedBT x R =>
      a.Over b (RingHom.id _)) ≃ IsLocalRing.maximalIdeal R.R,
      ∀ {R S : ShimuraArtin p} (f : ShimuraArtinMap R S) (X : MarkedBT x R)
        (Y : MarkedBT x S), X.Over Y f.f →
          (e S (Quot.mk _ Y)).val = f.f (e R (Quot.mk _ X)).val := by sorry

/-- Paper: Complete IV.2.9.4, p. 441. Nontrivial first-order
supersingular deformations with full level prime to p. -/
theorem modular_completion_witness (p : ℕ) [Fact p.Prime] :
    ∃ (x : ModularPoint p) (R : ShimuraArtin p) (E F : MarkedCurve x R),
      (∀ t : x.E₀.X.pts (RingHom.id _), p • t = 0 → t = 0) ∧
      Nonempty (ModularDeformationComparison x) ∧ Nonempty (MarkedLevel E) ∧
      Nonempty (MarkedLevel F) ∧ (IsLocalRing.maximalIdeal R.R) ^ 2 = ⊥ ∧
      ¬ E.Over F (RingHom.id _) ∧
      ¬ (MarkedBT.mk E.E.X E.mark : MarkedBT x R).Over ⟨F.E.X,F.mark⟩ (RingHom.id _) := by sorry

/-- Paper: Complete IV.2.9.4, p. 441. Fix the isocrystal of X₀
and the bound (1,0). Only the completion at the identity framing
represents the marked deformation problem. For the formal spectrum
we specify the local ring by its Artin points. -/
theorem modular_local_completion (x : ModularPoint p) :
    ∃ (J : IntegralShimuraSite p) (F : CovariantRealization p)
      (S : IntegralLocalSpace J (F.data x.E₀.X)) (R : RZDiamond J x.E₀.X)
      (e : S.space ≅ R.space) (L : CompletedLocalDiamond (J := J) S.space),
      (F.data x.E₀.X).μ = ![1,0] ∧
      (∃ A : RZChart x.E₀.X L.X, A.a = 0 ∧ A.b = 0 ∧
        e.hom.hom.app (op L.X) (L.incl.hom.app _ L.x) = R.point A) ∧
      ∃ T : ∀ B : ShimuraArtin p, Quot (fun a b : MarkedBT x B => a.Over b (RingHom.id _)) ≃
          {f : L.A →+* B.R // f.comp L.w = B.w ∧ B.s.comp f = L.s},
        ∀ {B C : ShimuraArtin p} (g : ShimuraArtinMap B C) (X : MarkedBT x B)
          (Y : MarkedBT x C), X.Over Y g.f →
            (T C (Quot.mk _ Y)).val = g.f.comp (T B (Quot.mk _ X)).val := by sorry

/-- Paper: Complete IV.2.9.4, p. 441. Hodge embedding and level data
in a faithful symplectic representation. The extended building point is
given by its stabilizer action. The special fibre of the stabilizer
has no nontrivial idempotents. The orbit of complex structures and the
prime-to-p level are extra data, even when GL₂ = GSp₂.
Deviation: the group, building, tensors and the further hypotheses
before [PR2, Theorem 1.3.2] are inputs to the cited comparison. -/
structure HodgeEmbedding (p n : ℕ) [Fact p.Prime] where
  positive : 0 < n
  ψ : Matrix (Fin n) (Fin n) ℚ
  skew : ψ.transpose = -ψ
  alternating (i) : ψ i i = 0
  perfect : ψ.det ≠ 0
  G : Type
  [group : Group G]
  ρ : G →* GL (Fin n) ℚ
  faithful : Function.Injective ρ
  similitude (g) : ∃ a : ℚˣ, (ρ g).val.transpose * ψ * (ρ g).val = a.val • ψ
  realGroup : Subgroup (GL (Fin n) ℝ)
  real (g) : map (algebraMap ℚ ℝ) (ρ g) ∈ realGroup
  complexStructure : GL (Fin n) ℝ
  square : complexStructure.val * complexStructure.val = -1
  hodge : complexStructure ∈ realGroup
  polarizes (v : Fin n → ℝ) (_ : v ≠ 0) :
    0 < dotProduct v (((ψ.map (algebraMap ℚ ℝ)) * complexStructure.val).mulVec v)
  domain : Set (GL (Fin n) ℝ)
  orbit : domain = Set.range fun g : realGroup => g.val * complexStructure * g.val⁻¹
  Gp : Subgroup (GL (Fin n) ℚ_[p])
  padic (g) : map (algebraMap ℚ ℚ_[p]) (ρ g) ∈ Gp
  building : Type
  [act : MulAction Gp building]
  vertex : building
  Kp : Subgroup Gp
  stabilizer (g : Gp) : g ∈ Kp ↔ g • vertex = vertex
  openKp : IsOpen (Kp : Set Gp)
  compactKp : IsCompact (Kp : Set Gp)
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℤ_[p] A]
  flat : Module.Flat ℤ_[p] A
  finite : Algebra.FinitePresentation ℤ_[p] A
  universal : GL (Fin n) A
  faithfulScheme : ∀ x : A, ∃ m : ℕ, (p : A) ^ m * x ∈ Algebra.adjoin ℤ_[p]
    (insert universal⁻¹.val.det (Set.range (fun ij : Fin n × Fin n => universal.val ij.1 ij.2)))
  integral (g : Gp) : g ∈ Kp ↔ ∃ f : A →ₐ[ℤ_[p]] ℤ_[p],
    map (algebraMap ℤ_[p] ℚ_[p]) (map f.toRingHom universal) = g.val
  connected (a : A ⧸ Ideal.span {(p : A)}) : a * a = a → a = 0 ∨ a = 1
  away : Type
  [awayGroup : Group away]
  [topology : TopologicalSpace away]
  [continuous : IsTopologicalGroup away]
  localize (l : ℕ) [Fact l.Prime] (_ : l ≠ p) : away →* GL (Fin n) ℚ_[l]
  joint (x y : away) : (∀ (l : ℕ) [Fact l.Prime] (h : l ≠ p),
    localize l h x = localize l h y) → x = y
  Kaway : Subgroup away
  compact : IsCompact (Kaway : Set away)
  isOpen : IsOpen (Kaway : Set away)

/-- Paper: Complete IV.2.9.4, p. 441. A tautological family on a
v-sheaf. Restriction arrows lie over the corresponding maps of tests.
The category of shtukas with tensors is supplied by the Shimura datum. -/
structure TautologicalFamily {J : IntegralShimuraSite p} (S : Sheaf J.v (Type 1))
    {B : Type 2} [Category.{1} B] (base : B ⥤ IntegralUntilt p) where
  obj {Z} : S.obj.obj (op Z) → B
  over {Z} (x : S.obj.obj (op Z)) : base.obj (obj x) = Z
  res {W Z : IntegralUntilt p} (f : W ⟶ Z) (x : S.obj.obj (op Z)) :
    obj (S.obj.map f.op x) ⟶ obj x
  liesOver {W Z : IntegralUntilt p} (f : W ⟶ Z) (x : S.obj.obj (op Z)) :
    base.map (res f x) = eqToHom (over _) ≫ f ≫ eqToHom (over x).symm
  identity {Z} (x : S.obj.obj (op Z)) :
    res (𝟙 Z) x = eqToHom (congrArg obj (ConcreteCategory.congr_hom (S.obj.map_id (op Z)) x))
  compose {V W Z : IntegralUntilt p} (f : V ⟶ W) (g : W ⟶ Z) (x : S.obj.obj (op Z)) :
    res (f ≫ g) x = eqToHom (congrArg obj (ConcreteCategory.congr_hom
      (S.obj.map_comp g.op f.op) x)) ≫ res f (S.obj.map g.op x) ≫ res g x

section Comparison
variable {J : IntegralShimuraSite p} {B : Type 2} [Category.{1} B]
variable {base : B ⥤ IntegralUntilt p} {S T U : Sheaf J.v (Type 1)}

/-- Paper: Complete (IV.2.9.4.2), p. 441. Identification of two
tautological shtukas along maps from a common source. The isomorphisms
are over the identity of each test and commute with restriction. -/
structure IdentifiesTautological (P : TautologicalFamily (J := J) S base)
    (Q : TautologicalFamily (J := J) T base) (a : U ⟶ S) (b : U ⟶ T) where
  iso {Z} (x : U.obj.obj (op Z)) : P.obj (a.hom.app _ x) ≅ Q.obj (b.hom.app _ x)
  over {Z} (x : U.obj.obj (op Z)) :
    base.map (iso x).hom = eqToHom ((P.over _).trans (Q.over _).symm)
  natural {W Z : IntegralUntilt p} (f : W ⟶ Z) (x : U.obj.obj (op Z)) :
    eqToHom (congrArg P.obj (ConcreteCategory.congr_hom (a.hom.naturality f.op) x).symm) ≫
      (iso (U.obj.map f.op x)).hom ≫
      eqToHom (congrArg Q.obj (ConcreteCategory.congr_hom (b.hom.naturality f.op) x)) ≫
      Q.res f (b.hom.app _ x) = P.res f (a.hom.app _ x) ≫ (iso x).hom

end Comparison

/-- Paper: Complete IV.2.9.4, p. 441. Integral model at K, generic
locus, global completion at x and integral local completion at x₀.
The image of bₓ and the bound in the fixed Hodge embedding specify
the ambient GL space. A map to it forgets the tensors.
Deviation: the global integral model, the tensor conditions and the
category of shtukas in the chosen representation are interface inputs. -/
structure ShimuraCompletions (H : HodgeEmbedding p n) (J : IntegralShimuraSite p) where
  B : Type 2
  [category : Category.{1} B]
  base : B ⥤ IntegralUntilt p
  globalModel : Sheaf J.v (Type 1)
  generic : Sheaf J.v (Type 1)
  j : generic ⟶ globalModel
  openImmersion : Mono j
  genericLocus (Z : IntegralUntilt p) (x : globalModel.obj.obj (op Z)) :
    x ∈ Set.range (j.hom.app (op Z)) ↔ (Z.π ∈ Ideal.radical (Ideal.span {(p : Z.O)}))
  taut : TautologicalFamily (J := J) generic base
  atX : CompletedLocalDiamond (J := J) globalModel
  D : ShtukaDatum p n
  d : Fin (n+1)
  type_eq : D.μ = shimuraMu n d
  admissible : D.ShimuraAdmissible
  ambient : IntegralLocalSpace J D
  integral : Sheaf J.v (Type 1)
  forgetTensors : integral ⟶ ambient.space
  atBase : FormalNeighbourhood (J := J) integral
  localTaut : TautologicalFamily (J := J) integral base
  /-- Paper: Complete IV.2.9.4, p. 441. In the Hodge representation, remember the underlying modification
  in a basis of the integral Tate lattice. This forgets the framing. -/
  underlying (Z : LegTest p) : B → Set (Fin n → Z.K) → Prop
  invariant (Z : LegTest p) {a b : B} (ha : base.obj a = J.generic.obj Z)
      (hb : base.obj b = J.generic.obj Z) (i : a ≅ b)
      (_ : base.map i.hom = eqToHom (ha.trans hb.symm)) :
    underlying Z a = underlying Z b
  changeBasis (Z : LegTest p) (_ : Z.Geometric) (a : B) (L L')
      (_ : underlying Z a L) (_ : underlying Z a L') :
    ∃ k : GL (Fin n) ℤ_[p], L' =
      (GeneralLinearGroup.toLin (map ((algebraMap Z.R Z.K).comp Z.zp) k)).toLinearEquiv ⁻¹' L
  modification (Z : LegTest p) (_ : Z.Geometric)
      (y : integral.obj.obj (op (J.generic.obj Z))) (z : LocalShtukaChart ambient.Y D Z)
      (_ : ambient.restriction.hom.app (op Z) (forgetTensors.hom.app _ y) =
        ambient.generic.point z) :
    underlying Z (localTaut.obj y) (inverseLegLattice z)
  coeff : ℚ →+* Q₀[p]
  faithful : Function.Injective coeff
  tensors (r : ℕ) : Set (Matrix (Fin r → Fin n) (Fin r → Fin n) Q₀[p])
  preserve (r t) (_ : t ∈ tensors r) :
    let b := Matrix.of fun i j : Fin r → Fin n => ∏ k, D.b.val (i k) (j k)
    b * t.map (WittVector.FractionRing.frobenius p 𝕜[p]) = t * b
  rational (g : GL (Fin n) ℚ) : g ∈ Set.range H.ρ ↔
    ∀ r, ∀ t ∈ tensors r,
      let a := Matrix.of fun i j : Fin r → Fin n => ∏ k, coeff (g.val (i k) (j k))
      a * t = t * a

attribute [instance] ShimuraCompletions.category

variable {H : HodgeEmbedding p n} {J : IntegralShimuraSite p}

/-- Paper: Complete (IV.2.9.4.2) (sht:PR), p. 441. Pappas–Rapoport
[PR2, Proposition 1.3.1, Theorems 1.3.2(b),(c) and 4.5.2], under
the hypotheses immediately preceding their Theorem 1.3.2. The generic
tautological shtuka extends. The two completions are isomorphic as
v-sheaves, with an identification of the tautological shtukas.
Deviation: this is the interface to the cited comparison. Its fields
are supplied together for the chosen Hodge embedding and models. -/
structure PappasRapoportComparison (A : ShimuraCompletions H J) where
  extension : TautologicalFamily (J := J) A.globalModel A.base
  restrict : IdentifiesTautological A.taut extension (𝟙 A.generic) A.j
  comparison : A.atBase.fibre ≅ A.atX.fibre
  identifies : IdentifiesTautological A.localTaut extension A.atBase.incl
    (comparison.hom ≫ A.atX.incl)
  pointed : ∃ e : A.atBase.X ≅ A.atX.X,
    comparison.hom.hom.app _ A.atBase.x = A.atX.fibre.obj.map e.hom.op A.atX.x

/-- Paper: Complete (IV.2.9.4.2), p. 441. The represented local
specialization must lift to the tensor locus with prescribed framing
and bound, and must belong to the completion. The resulting map to
the global completion identifies the pulled-back shtukas. -/
theorem completed_shimura_map {A : ShimuraCompletions H J}
    (P : PappasRapoportComparison A) (T : Sheaf J.v (Type 1)) (sp : T ⟶ A.ambient.space)
    (lift : T ⟶ A.integral) (tensors : lift ≫ A.forgetTensors = sp)
    (z : T ⟶ A.atBase.fibre) (completion : z ≫ A.atBase.incl = lift) :
    ∃ f : T ⟶ A.atX.fibre, f = z ≫ P.comparison.hom ∧
      Nonempty (IdentifiesTautological A.localTaut P.extension lift (f ≫ A.atX.incl)) ∧
      f ≫ P.comparison.inv ≫ A.atBase.incl ≫ A.forgetTensors = sp := by
  refine ⟨z ≫ P.comparison.hom, rfl, ?_, ?_⟩
  · rw [← completion, Category.assoc]
    refine ⟨{ iso := fun x => P.identifies.iso (z.hom.app _ x)
              over := fun x => P.identifies.over (z.hom.app _ x)
              natural := ?_ }⟩
    intro W Z g x
    let y := z.hom.app (op Z) x
    let a := A.atBase.incl.hom.app (op W)
    let b := (P.comparison.hom ≫ A.atX.incl).hom.app (op W)
    have naturality (v : A.atBase.fibre.obj.obj (op W))
        (hv : v = A.atBase.fibre.obj.map g.op y)
        (ha : a v = A.integral.obj.map g.op (A.atBase.incl.hom.app (op Z) y))
        (hb : b v = A.globalModel.obj.map g.op
          ((P.comparison.hom ≫ A.atX.incl).hom.app (op Z) y)) :
        eqToHom (congrArg A.localTaut.obj ha.symm) ≫ (P.identifies.iso v).hom ≫
          eqToHom (congrArg P.extension.obj hb) ≫
          P.extension.res g ((P.comparison.hom ≫ A.atX.incl).hom.app (op Z) y) =
        A.localTaut.res g (A.atBase.incl.hom.app (op Z) y) ≫ (P.identifies.iso y).hom := by
      subst v
      exact P.identifies.natural g y
    exact naturality _ (ConcreteCategory.congr_hom (z.hom.naturality g.op) x)
      (ConcreteCategory.congr_hom ((z ≫ A.atBase.incl).hom.naturality g.op) x)
      (ConcreteCategory.congr_hom ((z ≫ (P.comparison.hom ≫ A.atX.incl)).hom.naturality g.op) x)
  · rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, completion, tensors]

/-- Paper: Complete (IV.2.9.4.2), p. 441. At a geometric point
the extended global shtuka has the modification lattice of the given
framed local chart in the chosen Hodge representation. -/
theorem completed_shimura_lattice {A : ShimuraCompletions H J}
    (P : PappasRapoportComparison A) (Z : LegTest p) (h : Z.Geometric)
    (x : A.atBase.fibre.obj.obj (op (J.generic.obj Z)))
    (z : LocalShtukaChart A.ambient.Y A.D Z)
    (chart : A.ambient.restriction.hom.app (op Z)
      (A.forgetTensors.hom.app _ (A.atBase.incl.hom.app _ x)) = A.ambient.generic.point z) :
    A.underlying Z (P.extension.obj
      (A.atX.incl.hom.app _ (P.comparison.hom.hom.app _ x))) (inverseLegLattice z) := by
  let y := A.atBase.incl.hom.app (op (J.generic.obj Z)) x
  let w := A.atX.incl.hom.app (op (J.generic.obj Z)) (P.comparison.hom.hom.app _ x)
  have hL := A.modification Z h y z chart
  have hEq : A.underlying Z (A.localTaut.obj y) = A.underlying Z (P.extension.obj w) :=
    A.invariant Z (A.localTaut.over y) (P.extension.over w)
      (P.identifies.iso x) (P.identifies.over x)
  exact hEq ▸ hL

/-- Paper: Complete IV.2.9.4, p. 441. GL₂ = GSp₂, with the multiplier
given by the determinant. -/
theorem glTwo_similitude {K : Type} [Field K] (g : GL (Fin 2) K) :
    let J : Matrix (Fin 2) (Fin 2) K := !![0,1; -1,0]
    g.val.transpose * J * g.val = g.val.det • J := by
  dsimp only
  apply Matrix.ext
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Paper: Complete IV.2.9.4, p. 441. The modular case of the cited
comparison is inhabited with bound (1,0) and a genuine one-parameter
completion. The two geometric sections have different images in the
completed global model. -/
theorem pappas_rapoport_modular_witness :
    ∃ (H : HodgeEmbedding 3 2) (J : IntegralShimuraSite 3) (A : ShimuraCompletions H J)
      (P : PappasRapoportComparison A) (x : ModularPoint 3)
      (F : CovariantRealization 3) (Z : LegTest 3),
      H.ψ = !![0,1; -1,0] ∧ Function.Surjective H.ρ ∧ H.Gp = ⊤ ∧
      A.D = F.data x.E₀.X ∧ A.D.μ = ![1,0] ∧ A.D.IsBasic ∧
      (∀ t : x.E₀.X.pts (RingHom.id _), 3 • t = 0 → t = 0) ∧
      Nonempty (ModularDeformationComparison x) ∧ Z.Geometric ∧
      ∃ a b : A.atBase.fibre.obj.obj (op (J.generic.obj Z)),
        P.comparison.hom.hom.app _ a ≠ P.comparison.hom.hom.app _ b := by sorry

end Masullo.PartIV.Shtukas
