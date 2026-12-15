module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Complex

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3056–3074).
Complete, Theorem I.3.1.3.1, pp. 77–78 (1:thm:hab-rat, lines 5748–5764).

Successive differences as actual elements of the quotient coordinate ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}
local notation "Q[" j "," r "]" => ((Fin ((r)+1) → E) ⧸ diagonal (j) (r))
local notation "O[" j "," t "]" => SymmetricAlgebra K (Module.Dual K Q[j,t])
variable {r : ℕ}

/-- The ambient difference at one edge, descended through the diagonal. -/
def difference (i : T →ₗ[K] E) (j : Fin r) : Q[i,r] →ₗ[K] E :=
  (diagonal i r).liftQ ((LinearMap.proj j.succ : (Fin (r+1) → E) →ₗ[K] E) -
    (LinearMap.proj j.castSucc : (Fin (r+1) → E) →ₗ[K] E)) (by
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_self (i t)))

theorem difference_mk (j : Fin r) (y : Fin (r+1) → E) :
    difference i j ((diagonal i r).mkQ y) = diff y j := by rfl

/-- A single linear coordinate on the displacement between two successive vertices. -/
@[expose] def coordinate (i : T →ₗ[K] E) (j : Fin r) (l : Module.Dual K E) : O[i,r] :=
  SymmetricAlgebra.ι K _ (l.comp (difference i j))

theorem value_coordinate (z : Q[i,r]) (j : Fin r) (l : Module.Dual K E) :
    value z (coordinate i j l) = l (difference i j z) := by
  rw [coordinate, value_ι, LinearMap.comp_apply]

/-- The coefficient and the product of linear coordinates, in edge order. -/
@[expose] def symbol (i : T →ₗ[K] E) (c : K) (v : Fin r → Module.Dual K E) : O[i,r] :=
  algebraMap K _ c * ∏ j, coordinate i j (v j)

theorem value_symbol (y : Fin (r+1) → E) (c : K) (v : Fin r → Module.Dual K E) :
    value ((diagonal i r).mkQ y) (symbol i c v) = c * ∏ j, v j (diff y j) := by
  simp only [symbol, map_mul, map_prod, value_coordinate, difference_mk, AlgHom.commutes,
    Algebra.algebraMap_self_apply]

theorem normalized_symbol (i : T →ₗ[K] E) (c : K) (v : Fin r → Module.Dual K E) :
    Normalized i r (symbol i c v) := by
  intro y j e
  rw [value_symbol, Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [diff, e, sub_self, map_zero]), mul_zero]

theorem expand_symbol (i : T →ₗ[K] E) (c : K) (v : Fin r → Module.Dual K E) :
    expand i r (symbol i c v) = c • edges v := by
  apply cochain_ext (expand_cochain (normalized_symbol i c v)) ((edges_cochain i v).smul c)
  intro y
  rw [vertices_expand, value_symbol, vertices, Pi.smul_apply, Pi.smul_apply, edges_ofFn]
  rfl

variable [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E] (p : E →ₗ[K] T)

/-- The difference product is a normalized cocycle in the actual symmetric algebra. -/
theorem symbol_cycle (h : p.comp i = LinearMap.id) (c : K) (v : Fin r → Module.Dual K E) :
    symbol i c v ∈ functionCycles i r := by
  have hn := normalized_symbol i c v
  exact mem_functionCycles.mpr ⟨hn, (coboundary_closed p h hn).mpr (by
    rw [expand_symbol, delta_smul, edges_closed, smul_zero])⟩

variable [Module.Finite K T] [Module.Projective K T]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Restriction of the symbol
to the tangent stabilizer, including arbitrary coefficients and repetitions. -/
theorem functionEquiv_symbol (h : p.comp i = LinearMap.id) (c : K) (v : Fin r → Module.Dual K E) :
    functionEquiv p h r ((functionBoundaries i r).mkQ ⟨symbol i c v, symbol_cycle p h c v⟩) =
      c • exteriorPower.ιMulti K r (fun a => (v a).comp i) := by
  rw [functionEquiv_mk p h _ ((edges_cochain i v).smul c)
    (by rw [delta_smul, edges_closed, smul_zero]) (expand_symbol i c v)]
  rw [← exteriorEquiv_edges p h v, ← map_smul, cls_mk, cls_mk, ← map_smul]
  rfl

/-- A single coordinate difference represents its restriction as a linear form. -/
theorem functionEquiv_coordinate (h : p.comp i = LinearMap.id) (l : Module.Dual K E) :
    ∃ hc : coordinate i (0 : Fin 1) l ∈ functionCycles i 1,
      functionEquiv p h 1 ((functionBoundaries i 1).mkQ ⟨_, hc⟩) =
        exteriorPower.ιMulti K 1 (fun _ => l.comp i) := by
  have he : symbol i 1 (fun _ : Fin 1 => l) = coordinate i (0 : Fin 1) l := by simp [symbol]
  rw [← he]
  refine ⟨symbol_cycle p h _ _, ?_⟩
  rw [functionEquiv_symbol, one_smul]

end Masullo.ADII.Hab.TangentNerve
