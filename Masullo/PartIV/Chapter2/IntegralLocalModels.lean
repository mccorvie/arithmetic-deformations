module

public import Masullo.PartIV.Chapter2.OrdinarySupersingular
import Masullo.PartIV.Chapter2.IntegralLocalModels_Imports

/-! Complete IV.2.9.1 and IV.2.9.4. Integral tests and the Rapoport–Zink comparison. -/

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

/-- Paper: Complete IV.2.9.1, p. 438. Integral untilts over W(k).
Unlike the rational tests of §IV.2.8 these include characteristic p.
The ideal of topologically nilpotent elements is √(π). -/
structure IntegralUntilt (p : ℕ) [Fact p.Prime] where
  O : Type
  [ring : CommRing O]
  [nontrivial : Nontrivial O]
  [perfectoid : TauCeti.Perfectoid.IsIntegralPerfectoid p O]
  w : W₀[p] →+* O
  π : O
  reg : IsRegular π
  nonunit : ¬ IsUnit π
  divides : π ^ p ∣ (p : O)
  complete : IsAdicComplete (Ideal.span {π}) O
  closed : IsIntegrallyClosedIn O (Localization.Away π)

attribute [instance] IntegralUntilt.ring IntegralUntilt.nontrivial IntegralUntilt.perfectoid

/-- Paper: Complete IV.2.9.1, p. 438. Changes of affinoid perfectoid
tests preserve the plus rings and the topology in both directions. -/
structure IntegralTestMap (X Y : IntegralUntilt p) where
  pull : Y.O →+* X.O
  coeff : pull.comp Y.w = X.w
  openIdeal : Ideal.radical (Ideal.span {pull Y.π}) = Ideal.radical (Ideal.span {X.π})

variable {X Y Z : IntegralUntilt p}

/-- Paper: Complete IV.2.9.1, p. 438. Cofinality of the two
systems of neighbourhoods is transitive. -/
theorem integral_radicand (f : IntegralTestMap X Y) (g : IntegralTestMap Y Z) :
    Ideal.radical (Ideal.span {(f.pull.comp g.pull) Z.π}) =
      Ideal.radical (Ideal.span {X.π}) := by
  have map_radical (I : Ideal Y.O) :
      (I.radical.map f.pull).radical = (I.map f.pull).radical :=
    le_antisymm (Ideal.radical_le_radical_iff.mpr (Ideal.map_radical_le f.pull))
      (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
  have h := congrArg (fun I : Ideal Y.O => (I.map f.pull).radical) g.openIdeal
  simp only [map_radical, Ideal.map_span, Set.image_singleton] at h
  exact h.trans f.openIdeal

/-- Paper: Complete IV.2.9.1, p. 438. The category of integral tests. -/
instance instCategoryIntegralUntilt (p : ℕ) [Fact p.Prime] : Category (IntegralUntilt p) where
  Hom := IntegralTestMap
  id _ := ⟨RingHom.id _, rfl, rfl⟩
  comp f g := ⟨f.pull.comp g.pull, (congrArg (f.pull.comp ·) g.coeff).trans f.coeff,
    integral_radicand f g⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete IV.2.9.1, p. 438. Continuous valuations on
the untilt, bounded by one on the plus ring. -/
structure IntegralValuation (X : IntegralUntilt p) where
  Γ : Type
  [group : LinearOrderedCommGroupWithZero Γ]
  v : Valuation X.O Γ
  bounded (a) : v a ≤ 1
  analytic : v X.π ≠ 0
  continuous (γ : Γ) : γ ≠ 0 → ∃ n : ℕ, v X.π ^ n < γ

attribute [instance] IntegralValuation.group

/-- Paper: Complete IV.2.9.1, p. 438. The integral v-site with
the characteristic-zero tests of §IV.2.8 as an open subsite. -/
structure IntegralShimuraSite (p : ℕ) [Fact p.Prime] where
  v : GrothendieckTopology (IntegralUntilt p)
  covers (X : IntegralUntilt p) (S : Sieve X) : S ∈ v X ↔
    ∃ (r : ℕ) (Y : Fin r → IntegralUntilt p) (f : ∀ i, Y i ⟶ X),
      (∀ i, S (f i)) ∧ ∀ u : IntegralValuation X,
        ∃ (i : Fin r) (w : IntegralValuation (Y i)),
          u.v.IsEquiv (w.v.comap (IntegralTestMap.pull (f i)))
  generic : LegTest p ⥤ IntegralUntilt p
  plus (Z : LegTest p) : Z.O ≃+* (generic.obj Z).O
  constants (Z : LegTest p) (x : W₀[p]) :
    plus Z (WittVector.fontaineTheta Z.O p (WittVector.map Z.residue x)) = (generic.obj Z).w x
  pull {W Z : LegTest p} (f : LegMap W Z) (x : Z.O) :
    plus W (f.plus x) = IntegralTestMap.pull (generic.map f.arrow) (plus Z x)
  charP : ∃ X : IntegralUntilt p, CharP X.O p
  mixed : ∃ Z : LegTest p, Z.Geometric

/-- Paper: Complete IV.2.9.1, p. 438. A Rapoport–Zink chart over
an untilt. The framing over the special fibre modulo π is a quasi-isogeny
p^{-a}u. Both composites of the integral numerators equal p^{a+b}.
Using free finite levels is local for the v-topology. -/
structure RZChart (H : BTGroup p 𝕜[p] n) (X : IntegralUntilt p) where
  G : BTGroup p X.O n
  a : ℕ
  b : ℕ
  u {B : Type} [CommRing B] (f : X.O →+* B) (s : 𝕜[p] →+* B)
    (_ : f.comp X.w = s.comp WittVector.constantCoeff) (_ : f X.π = 0) : H.pts s →+ G.pts f
  v {B : Type} [CommRing B] (f : X.O →+* B) (s : 𝕜[p] →+* B)
    (_ : f.comp X.w = s.comp WittVector.constantCoeff) (_ : f X.π = 0) : G.pts f →+ H.pts s
  left {B : Type} [CommRing B] (f : X.O →+* B) (s : 𝕜[p] →+* B) (h z) (x) :
    v f s h z (u f s h z x) = p ^ (a + b) • x
  right {B : Type} [CommRing B] (f : X.O →+* B) (s : 𝕜[p] →+* B) (h z) (x) :
    u f s h z (v f s h z x) = p ^ (a + b) • x
  natural {B C : Type} [CommRing B] [CommRing C] (f : X.O →+* B) (s : 𝕜[p] →+* B)
      (h z) (g : B →+* C) (h' z') (x) :
    u (g.comp f) (g.comp s) h' z' (H.push s g x) = G.push f g (u f s h z x)

  natural_inv {B C : Type} [CommRing B] [CommRing C] (f : X.O →+* B) (s : 𝕜[p] →+* B)
      (h z) (g : B →+* C) (h' z') (x) :
    v (g.comp f) (g.comp s) h' z' (G.push f g x) = H.push s g (v f s h z x)

variable {H : BTGroup p 𝕜[p] n} {J : IntegralShimuraSite p}

/-- Paper: Complete IV.2.9.1, p. 438. Identify two restrictions
when their integral groups are isomorphic and the two rational
framings agree after clearing a common denominator. -/
@[expose] def RZChart.Agrees (A : RZChart H X) (B : RZChart H Y)
    (g : IntegralTestMap Y X) : Prop :=
  ∃ (e : BTIdentification g.pull A.G B.G) (r : ℕ),
    ∀ {C : Type} [CommRing C] (f : Y.O →+* C) (s : 𝕜[p] →+* C) (h z h' z') (x),
      p ^ (B.a + r) • e.iso f (A.u (f.comp g.pull) s h z x) =
        p ^ (A.a + r) • B.u f s h' z' x

/-- Paper: Complete IV.2.9.1, p. 438. The diamond of the Rapoport–Zink
functor via its charts. Equality of sections is tested v-locally. -/
structure RZDiamond (J : IntegralShimuraSite p) (H : BTGroup p 𝕜[p] n) where
  space : Sheaf J.v (Type 1)
  point {X : IntegralUntilt p} : RZChart H X → space.obj.obj (op X)
  cover {X : IntegralUntilt p} (z : space.obj.obj (op X)) :
    ∃ V : Sieve X, V ∈ J.v X ∧ ∀ ⦃Y⦄ (f : Y ⟶ X), V f →
      ∃ B : RZChart H Y, space.obj.map f.op z = point B
  comparison {X Y : IntegralUntilt p} (A : RZChart H X) (B : RZChart H Y) (g : Y ⟶ X) :
    space.obj.map g.op (point A) = point B ↔
      ∃ V : Sieve Y, V ∈ J.v Y ∧ ∀ ⦃Z⦄ (f : Z ⟶ Y), V f →
        ∃ C : RZChart H Z, A.Agrees C (f ≫ g) ∧ B.Agrees C f

/-- Paper: Complete IV.2.9.1, p. 438. A single Dieudonné realization
in bases, with covariant matrix b. Integral morphisms are exactly
the integral intertwiners. The determinant and the lattice bounds
normalize the Tate twist. -/
structure CovariantRealization (p : ℕ) [Fact p.Prime] where
  data {n : ℕ} : BTGroup p 𝕜[p] n → ShtukaDatum p n
  type_eq {n d : ℕ} (H : BTGroup p 𝕜[p] n) (hd : H.HasDimension (RingHom.id _) d) :
    ∃ i : Fin (n+1), i.val = d ∧ (data H).μ = shimuraMu n i ∧ (data H).ShimuraAdmissible
  integral {n : ℕ} (H : BTGroup p 𝕜[p] n) (i j : Fin n) :
    (p : Q₀[p]) * (data H).b.val i j ∈ Set.range (algebraMap W₀[p] Q₀[p]) ∧
    (data H).b⁻¹.val i j ∈ Set.range (algebraMap W₀[p] Q₀[p])
  hom {n m : ℕ} (X : BTGroup p 𝕜[p] n) (Y : BTGroup p 𝕜[p] m) :
    BTHom X Y ≃ {A : Matrix (Fin m) (Fin n) W₀[p] //
      let a := A.map (algebraMap W₀[p] Q₀[p])
      (data Y).b.val * a.map (WittVector.FractionRing.frobenius p 𝕜[p]) = a * (data X).b.val}
  additive {n m : ℕ} (X : BTGroup p 𝕜[p] n) (Y : BTGroup p 𝕜[p] m) (f g h : BTHom X Y)
      (_ : ∀ {B : Type} [CommRing B] (j : 𝕜[p] →+* B) (x), h.app j x = f.app j x + g.app j x) :
    (hom X Y h).val = (hom X Y f).val + (hom X Y g).val
  compose {n m r : ℕ} (X : BTGroup p 𝕜[p] n) (Y : BTGroup p 𝕜[p] m) (Z : BTGroup p 𝕜[p] r)
      (f : BTHom X Y) (g : BTHom Y Z) (h : BTHom X Z)
      (_ : ∀ {B : Type} [CommRing B] (j : 𝕜[p] →+* B) (x), h.app j x = g.app j (f.app j x)) :
    (hom X Z h).val = (hom Y Z g).val * (hom X Y f).val

/-- Paper: Complete Example IV.2.9.3.2, p. 440. In a basis over
the residue isocrystal field, the reduction of the group with given
flag has the indicated Frobenius. Base change of the special fibre
allows larger algebraically closed residue fields. -/
@[expose] def SWClassification.ResidueClass {M : MultiplicativeBase} {ℓ : FirstDivision M p}
    {U : ShimuraUntilt ℓ} (S : SWClassification U) (F : CovariantRealization p)
    (V : Submodule U.C (Fin 2 → U.C)) (b : Matrix (Fin 2) (Fin 2) Q₀[p]) : Prop :=
  ∃ (s : 𝕜[p] →+* S.κ) (X : BTGroup p 𝕜[p] 2) (Y : BTGroup p S.κ 2)
    (g : GL (Fin 2) Q₀[p]),
    Nonempty (BTIdentification S.s (S.group V) Y) ∧ Nonempty (BTIdentification s X Y) ∧
    (F.data X).b.val * g.val.map (WittVector.FractionRing.frobenius p 𝕜[p]) = g.val * b

/-- Paper: Complete Example IV.2.9.3.2, p. 440. The two isogeny
classes agree with the residue matrices of ordinary_frobenius and
supersingular_frobenius. This compares isocrystals only.
Deviation: E-056, q=1−h in the chosen multiplicative coordinate. -/
theorem same_two_isogeny_classes {M : MultiplicativeBase} {ℓ : FirstDivision M p}
    {U : ShimuraUntilt ℓ} (hp : 2 < p) (S : SWClassification U) :
    let q := toDivisionDisc M.G ℓ.v ℓ.v (𝓞 ℚ) 1 (1 + ℓ.cyclo.h)
    let ζ := U.cyclotomic (ℓ.k.red q)
    ∃ F : CovariantRealization p,
      S.ResidueClass F (shimuraLine 0) !![(p : Q₀[p])⁻¹, 0; 0, 1] ∧
      S.ResidueClass F (shimuraLine ζ) !![0, (p : Q₀[p])⁻¹; 1, 0] := by sorry

/-- Paper: Complete IV.2.9.1, p. 438. Integral moduli at hyperspecial
level, with its restriction to the characteristic-zero site identified
with the space of bounded framed modifications of §IV.2.8.
Deviation: the integral moduli functor is an interface, specified here
by its generic restriction and the moduli comparison below. -/
structure IntegralLocalSpace (J : IntegralShimuraSite p) (D : ShtukaDatum p n) where
  Y : LegCurve p
  ends : LegEndSystem Y
  K : TateLevel p n
  full : K.K = ⊤
  generic : LocalShtukaSpace Y D K
  space : Sheaf J.v (Type 1)
  restriction : J.generic.op ⋙ space.obj ≅ generic.sht.obj

/-- Paper: Complete IV.2.9.1, p. 438. The comparison of [SW2,
Theorem 25.1.2] for the isocrystal of a p-divisible group. The
integral extension is specified simultaneously at all heights. -/
theorem rapoport_zink_comparison (p : ℕ) [Fact p.Prime] :
    ∃ (J : IntegralShimuraSite p) (F : CovariantRealization p),
      ∀ (n d : ℕ) (H : BTGroup p 𝕜[p] n), H.HasDimension (RingHom.id _) d →
        ∃ (S : IntegralLocalSpace J (F.data H)) (R : RZDiamond J H),
          Nonempty (S.space ≅ R.space) ∧
          ∃ (X : IntegralUntilt p) (z : RZChart H X), CharP X.O p ∧
            z.a = 0 ∧ z.b = 0 := by sorry

/-- Paper: Complete (IV.2.9.4.2), p. 441. An open formal neighbourhood
in a v-sheaf. The monomorphism records the restriction to the completion
and the geometric fibre contains a specified point. -/
structure FormalNeighbourhood {J : IntegralShimuraSite p} (S : Sheaf J.v (Type 1)) where
  fibre : Sheaf J.v (Type 1)
  incl : fibre ⟶ S
  mono : Mono incl
  X : IntegralUntilt p
  special : CharP X.O p
  x : fibre.obj.obj (op X)
  opens {Z : IntegralUntilt p} (z : S.obj.obj (op Z)) :
    ∃ U : Set (Z.O × Finset Z.O),
      (∀ q ∈ U, ∃ r : ℕ, Z.π ^ r ∈ Ideal.span (insert q.1 (q.2 : Set Z.O))) ∧
      ∀ (W : IntegralUntilt p) (f : W ⟶ Z),
      S.obj.map f.op z ∈ Set.range (incl.hom.app (op W)) ↔
        ∀ v : IntegralValuation W, ∃ q ∈ U,
          v.v (IntegralTestMap.pull f q.1) ≠ 0 ∧
          ∀ a ∈ q.2, v.v (IntegralTestMap.pull f a) ≤ v.v (IntegralTestMap.pull f q.1)

/-- Paper: Complete (IV.2.9.4.2), p. 441. The diamond of a completed
local ring in the global integral model. Maps are continuous for the
maximal ideal topology and land over the selected geometric point. -/
structure CompletedLocalDiamond {J : IntegralShimuraSite p} (S : Sheaf J.v (Type 1))
    extends FormalNeighbourhood (J := J) S where
  A : Type
  [ring : CommRing A]
  [localRing : IsLocalRing A]
  [noetherian : IsNoetherianRing A]
  complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A
  w : W₀[p] →+* A
  s : A →+* 𝕜[p]
  surj : Function.Surjective s
  kernel : RingHom.ker s = IsLocalRing.maximalIdeal A
  coeff : s.comp w = WittVector.constantCoeff
  spf (Z : IntegralUntilt p) : fibre.obj.obj (op Z) ≃
    {f : A →+* Z.O // f.comp w = Z.w ∧
      ∀ a ∈ IsLocalRing.maximalIdeal A, f a ∈ Ideal.radical (Ideal.span {Z.π})}
  natural {Z W : IntegralUntilt p} (g : W ⟶ Z) (y : fibre.obj.obj (op Z)) :
    (spf W (fibre.obj.map g.op y)).val = (IntegralTestMap.pull g).comp (spf Z y).val

attribute [instance] CompletedLocalDiamond.ring CompletedLocalDiamond.localRing
  CompletedLocalDiamond.noetherian

end Masullo.PartIV.Shtukas
