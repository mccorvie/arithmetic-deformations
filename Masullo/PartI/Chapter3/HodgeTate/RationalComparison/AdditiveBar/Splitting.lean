module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Families
import Mathlib.Tactic.Abel

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3054–3058).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5744–5750).

Splitting off one coordinate on normalized polynomial cochains over a
commutative ℚ-algebra. We use the exact sequence on the auxiliary
polynomial line given by differentiation, and an explicit translation
homotopy. This gives the two summands of the tensor product calculation
directly, with the degree-one summand represented by cup product.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar.Vector

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "V[" m "]" => (Fin (m) → K)
local notation "L[" m "]" => List V[m]

variable {n : ℤ}
variable {f g : List (Fin d → K) → K} {p : List (Fin (d+1) → K) → K}

/-- Normalized polynomial bar cochains, supported in degree `n`. -/
structure Cochain (n : ℤ) (f : L[d] → K) : Prop extends Valid n f where
  poly : Poly f

/-- Normalized polynomial cocycles for the additive vector group. -/
structure Cycle (n : ℤ) (f : L[d] → K) : Prop extends Cochain n f where
  closed : diff f = 0

/-- Having a normalized polynomial primitive in the preceding degree. -/
@[expose] def Boundary (n : ℤ) (f : L[d] → K) : Prop :=
  ∃ q, Cochain (n - 1) q ∧ diff q = f

theorem cochain_zero : Cochain n (0 : L[d] → K) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, poly_zero⟩

theorem Cochain.sub (hf : Cochain n f) (hg : Cochain n g) : Cochain n (f - g) :=
  ⟨hf.toValid.sub hg.toValid, hf.poly.sub hg.poly⟩

theorem Cochain.add (hf : Cochain n f) (hg : Cochain n g) : Cochain n (f + g) := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub (cochain_zero.sub hg)

theorem Cochain.inflate (hf : Cochain n f) : Cochain n (Vector.inflate f) :=
  ⟨hf.toValid.inflate, hf.poly.inflate⟩

theorem Cochain.restrict (hp : Cochain n p) : Cochain n (Vector.restrict p) :=
  ⟨hp.toValid.restrict, hp.poly.restrict⟩

theorem Cochain.cup (hf : Cochain n f) : Cochain (n + 1) (Vector.cup f) :=
  ⟨hf.toValid.cup, hf.poly.cup⟩

theorem Cochain.diff (hf : Cochain n f) : Cycle (n + 1) (Vector.diff f) :=
  ⟨⟨hf.toValid.diff, hf.poly.diff⟩, diff_diff _⟩

theorem diff_add (f g : L[d] → K) : diff (f + g) = diff f + diff g := by
  rw [← sub_neg_eq_add, ← zero_sub g, diff_sub, diff_sub,
    show diff (0 : L[d] → K) = 0 from diff_zero, zero_sub, sub_neg_eq_add]

theorem inflate_sub (f g : L[d] → K) : inflate (f - g) = inflate f - inflate g := rfl

theorem cup_sub (f g : L[d] → K) : cup (f - g) = cup f - cup g := by
  funext xs
  cases xs <;> simp [cup, inflate, mul_sub]

/-- Moving the differential past a degree-one cup factor changes the sign. -/
theorem diff_cup (f : L[d] → K) : diff (cup f) = -cup (diff f) := by
  funext xs
  match xs with
  | [] => simp [diff, cup]
  | [x] => simp [cup, diff, rest, merge, inflate]
  | x :: y :: ys =>
    have h : (fun zs => cup f (x :: zs)) = fun zs => x 0 * inflate f zs := by
      funext zs
      rw [cup]
    rw [Pi.neg_apply, diff, rest, h, rest_mul, merge, cup, cup, cup,
      ← diff_inflate, diff, Pi.add_apply, add_mul, mul_sub]
    abel

theorem Cochain.smul (hf : Cochain n f) (c : K) : Cochain n (c • f) :=
  ⟨hf.toValid.smul c, hf.poly.smul c⟩

theorem Cycle.smul (hf : Cycle n f) (c : K) : Cycle n (c • f) :=
  ⟨hf.toCochain.smul c, by rw [diff_smul, hf.closed, smul_zero]⟩

theorem Boundary.smul (hf : Boundary n f) (c : K) : Boundary n (c • f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ⟨_, ha.smul c, diff_smul a c⟩

theorem Cycle.add (hf : Cycle n f) (hg : Cycle n g) : Cycle n (f + g) :=
  ⟨hf.toCochain.add hg.toCochain, by rw [diff_add, hf.closed, hg.closed, zero_add]⟩

theorem Cycle.sub (hf : Cycle n f) (hg : Cycle n g) : Cycle n (f - g) :=
  ⟨hf.toCochain.sub hg.toCochain, by rw [diff_sub, hf.closed, hg.closed, sub_zero]⟩

theorem Cycle.restrict (hp : Cycle n p) : Cycle n (Vector.restrict p) :=
  ⟨hp.toCochain.restrict, by rw [← restrict_diff, hp.closed]; rfl⟩

theorem Cycle.inflate (hf : Cycle n f) : Cycle n (Vector.inflate f) :=
  ⟨hf.toCochain.inflate, by rw [diff_inflate, hf.closed]; rfl⟩

theorem cup_zero : cup (0 : L[d] → K) = 0 := by
  funext xs
  cases xs <;> simp [cup, inflate]

theorem Cycle.cup (hf : Cycle n f) : Cycle (n + 1) (Vector.cup f) :=
  ⟨hf.toCochain.cup, by rw [diff_cup, hf.closed, cup_zero, neg_zero]⟩

theorem boundary_zero : Boundary n (0 : L[d] → K) := ⟨0, cochain_zero, diff_zero⟩

theorem Boundary.add (hf : Boundary n f) (hg : Boundary n g) : Boundary n (f + g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a + b, ha.add hb, diff_add a b⟩

theorem Boundary.sub (hf : Boundary n f) (hg : Boundary n g) : Boundary n (f - g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a - b, ha.sub hb, diff_sub a b⟩

theorem Boundary.inflate (hf : Boundary n f) : Boundary n (Vector.inflate f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ⟨_, ha.inflate, diff_inflate a⟩

theorem Boundary.restrict (hp : Boundary n p) : Boundary n (Vector.restrict p) := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨_, ha.restrict, (restrict_diff a).symm⟩

theorem Boundary.cup (hf : Boundary n f) : Boundary (n + 1) (Vector.cup f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨0 - Vector.cup a, cochain_zero.sub ?_, ?_⟩
  · simpa only [sub_add_cancel, add_sub_cancel_right] using ha.cup
  · rw [diff_sub, diff_cup, show diff (0 : L[d+1] → K) = 0 from diff_zero, zero_sub, neg_neg]

section

variable {F : K → List (Fin (d+1) → K) → K}

private theorem twisted_contraction (h : ∀ t, twisted F t = 0) :
    twisted (insert (F 0)) = fun t => F t - inflate (restrict (F 0)) := by
  funext t xs
  have hz : insert (0 : L[d+1] → K) t xs = 0 := insert_zero _ _
  simpa only [h, hz, zero_add, Pi.sub_apply, inflate_restrict] using
    insert_twisted F t xs

private theorem ordinary_contraction (hp : diff p = 0) :
    twisted (insert p) = fun _ => p - inflate (restrict p) :=
  twisted_contraction (F := fun _ => p) (by rw [twisted_const]; exact fun _ => hp)

variable [Algebra ℚ K]

private theorem split_derivative (hp : Cycle n p) :
    ∃ G, Deriv (insert p) G ∧ (∀ t, twisted G t = 0) ∧
      (∀ t, Valid (n - 1) (G t)) ∧ Joint G := by
  obtain ⟨G, hG, hd⟩ := hp.poly.insert.derivative
  refine ⟨G, hd, ?_, hd.valid hp.toValid.insert, hG⟩
  have h := hd.twisted
  rw [ordinary_contraction hp.closed] at h
  have h' := h.sub (deriv_const (p - inflate (restrict p)))
  simpa only [Pi.zero_apply, sub_zero] using h'.zero (by intros; ext; simp)

private theorem closed_restrict (h : ∀ t, twisted F t = 0) :
    diff (restrict (F 0)) = 0 := by
  rw [← restrict_twisted, h]
  rfl

private theorem split_primitive (hp : Cycle n p)
    (hd : Deriv (insert p) F) (hc : ∀ t, twisted F t = 0)
    (hv : ∀ t, Valid (n - 1) (F t)) (hf : Joint F) :
    Boundary n (p - (inflate (restrict p) + cup (restrict (F 0)))) := by
  let g := restrict (F 0)
  obtain ⟨J, hJ, dJ, h0⟩ := (hf.at_time 0).insert.primitive
  let E := fun t xs => insert p t xs - twisted J t xs - t * inflate g xs
  have hE : E = fun _ => E 0 := by
    apply ((hd.sub dJ.twisted).sub (deriv_linear (inflate g))).constant
    intro t
    funext xs
    rw [twisted_contraction hc]
    change F t xs - (F t xs - inflate g xs) - inflate g xs = 0
    abel
  have hvJ := dJ.valid_primitive (hv 0).insert h0
  have hvD : Valid (n - 1) (twisted J 0) := by
    simpa only [sub_add_cancel] using valid_twisted hvJ 0
  refine ⟨E 0, ?_, ?_⟩
  · have e0 : E 0 = insert p 0 - twisted J 0 := by
      funext xs
      simp [E]
    rw [e0]
    exact ⟨(hp.toValid.insert 0).sub hvD,
      (hp.poly.insert.at_time 0).sub (hJ.twisted.at_time 0)⟩
  · have he : twisted E = fun _ => p - (inflate (restrict p) + cup g) := by
      dsimp only [E]
      rw [twisted_sub (fun t xs => insert p t xs - twisted J t xs) (fun t xs => t * inflate g xs),
        twisted_sub, twisted_twisted, ordinary_contraction hp.closed, twisted_linear g (closed_restrict hc)]
      funext t xs
      simp only [Pi.sub_apply, Pi.add_apply, sub_zero, sub_add_eq_sub_sub]
    rw [hE, twisted_const] at he
    exact congrFun he 0

end

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Every cocycle is,
modulo a normalized polynomial boundary, the sum of its restriction to the
remaining coordinates and the first linear coordinate times a cocycle
of degree one less on those coordinates. -/
theorem split_cycle [Algebra ℚ K] (hp : Cycle n p) :
    ∃ g : L[d] → K, Cycle (n - 1) g ∧
      Boundary n (p - (inflate (restrict p) + cup g)) := by
  obtain ⟨F, hd, hc, hv, hf⟩ := split_derivative hp
  exact ⟨restrict (F 0), ⟨⟨(hv 0).restrict, (hf.at_time 0).restrict⟩, closed_restrict hc⟩,
    split_primitive hp hd hc hv hf⟩

/-- Restriction detects the summand omitting the first coordinate. -/
theorem restrict_parts (f g : L[d] → K) : restrict (inflate f + cup g) = f := by
  have h : restrict (cup g) = 0 := by
    funext xs
    cases xs <;> simp [restrict, cup, embed]
  change restrict (inflate f) + restrict (cup g) = f
  rw [restrict_inflate, h, add_zero]

/-- Cup with the first coordinate is injective on cohomology. -/
theorem boundary_of_cup [Algebra ℚ K] (hg : Cycle (n - 1) g) (h : Boundary n (cup g)) :
    Boundary (n - 1) g := by
  obtain ⟨q, hq, he⟩ := h
  let F := fun t xs => t * inflate g xs - q xs
  have hc : ∀ t, twisted F t = 0 := by
    dsimp only [F]
    rw [twisted_sub (fun t xs => t * inflate g xs) (fun _ => q),
      twisted_const, twisted_linear g hg.closed, he]
    intro t
    funext xs
    exact sub_self _
  have h0 : Cochain (n - 1) (F 0) := by
    have he' : F 0 = 0 - q := by funext xs; simp [F]
    rw [he']
    exact cochain_zero.sub hq
  obtain ⟨G, hG, hd⟩ := h0.poly.insert.derivative
  have hder : Deriv (twisted (insert (F 0))) (fun _ => inflate g) := by
    rw [twisted_contraction hc]
    have h₁ := ((deriv_linear (inflate g)).sub (deriv_const q)).sub
      (deriv_const (inflate (restrict (F 0))))
    simp only [Pi.zero_apply, sub_zero] at h₁
    exact h₁
  have h₂ := (hd.twisted.sub hder).zero (by intro t; funext xs; exact sub_self _)
  have hh : twisted G 0 = inflate g := by
    funext xs
    exact sub_eq_zero.mp (congrFun (h₂ 0) xs)
  refine ⟨restrict (G 0), ⟨(hd.valid h0.toValid.insert 0).restrict,
    (hG.at_time 0).restrict⟩, ?_⟩
  rw [← restrict_twisted, hh, restrict_inflate]

/-- The two summands of the coordinate splitting are independent modulo
normalized polynomial boundaries. -/
theorem split_boundary_iff [Algebra ℚ K] (hg : Cycle (n - 1) g) :
    Boundary n (inflate f + cup g) ↔ Boundary n f ∧ Boundary (n - 1) g := by
  constructor
  · intro h
    have hf := h.restrict
    rw [restrict_parts] at hf
    have hc := h.sub hf.inflate
    rw [add_sub_cancel_left] at hc
    exact ⟨hf, boundary_of_cup hg hc⟩
  · rintro ⟨hf, h⟩
    have hc := h.cup
    rw [sub_add_cancel] at hc
    exact hf.inflate.add hc

end Masullo.ADII.Hab.AdditiveBar.Vector
