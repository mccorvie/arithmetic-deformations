module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.WeightMultiplication

/-! Theorem I.1.6.4.3, p. 46. The Koszul sign on a disjoint
union induces graded commutativity of the total product. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.WeightDiagram.Products

open CategoryTheory

local notation "Δ" => SimplexCategory
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "coeff" => SimplexWeights.coefficients

variable {R : CommRingCat.{0}} {D : WeightDiagram R} (W : D.Products)

/-- The symmetry equation is a test on a pair of homogeneous weight elements. -/
def Symmetric : Prop :=
  ∀ (I J : FintypeCat.{0}) (a : Δ)
    (i j : ℤ) (u : ((D.K I).X i).obj a) (v : ((D.K J).X j).obj a),
    HEq (((D.pull (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).f _).app a
      ((W.pair J I).mul a j i v u)) ((i*j).negOnePow • (W.pair I J).mul a i j u v)

/-- The defining identity for use with an explicit family of pairings. -/
theorem symmetric_iff : W.Symmetric ↔
  ∀ (I J : FintypeCat.{0}) (a : Δ)
    (i j : ℤ) (u : ((D.K I).X i).obj a) (v : ((D.K J).X j).obj a),
    HEq (((D.pull (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).f _).app a
      ((W.pair J I).mul a j i v u)) ((i*j).negOnePow • (W.pair I J).mul a i j u v) := Iff.rfl

/-- Transport both degrees of an evaluation before using a compatibility
equation for the pullback of a weight. -/
theorem rename_heq (X : Δ ⥤ ChainAlgebra R) {I J : FintypeCat.{0}} (f : I ↪ J)
    (a : Δ) (p i j r t : ℤ) (hi : i + p = r) (hj : j + p = t) (h : i = j)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (w : ((D.K J).X i).obj a) (z : ((D.K I).X j).obj a)
    (hw : HEq (((D.pull f).f i).app a w) z) :
    HEq (projection (D.K J) (X ⋙ coeff J) p i r hi a
      (((D.toSimplexWeights.rename f).app X).f p x) w)
    (((X.obj a).rename f).f t (projection (D.K I) (X ⋙ coeff I) p j t hj a x z)) := by
  subst j r t
  rw [projection_rename, eq_of_heq hw]
  rfl

private theorem signed_heq (A : ChainAlgebra R) (I : FintypeCat.{0})
    {i j : ℤ} (e : i = j) (s : ℤˣ) {x : (A.level I).X i} {y : (A.level I).X j}
    (h : HEq x y) : HEq (s • x) (s • y) := by
  subst j
  rw [eq_of_heq h]

private theorem signs (i j p q : ℤ) :
    (i*j).negOnePow * (q*i).negOnePow * ((i+p)*(j+q)).negOnePow =
      (p*q).negOnePow * (p*j).negOnePow := by
  simp only [mul_add, add_mul, Int.negOnePow_add, mul_comm q i]
  calc
    _ = ((i*j).negOnePow * (i*j).negOnePow) * ((i*q).negOnePow * (i*q).negOnePow) *
        ((p*q).negOnePow * (p*j).negOnePow) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

private theorem coeff_comm (A : ChainAlgebra R) (I J : FintypeCat.{0})
    (i j p q : ℤ) (x : (A.level I).X (i+p)) (y : (A.level J).X (j+q)) :
    HEq (((A.rename (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding).f _)
      ((i*j).negOnePow • (q*i).negOnePow • A.mul I J (i+p) (j+q) x y))
    ((if Even (p*q) then (1:ℤ) else -1) • (p*j).negOnePow • A.mul J I (j+q) (i+p) y x) := by
  have h := A.laws.comm I J (i+p) (j+q) x y
  rw [← negOnePow_smul_eq] at h
  have h' := signed_heq A sumI(J,I) (add_comm (i+p) (j+q)) ((i*j).negOnePow * (q*i).negOnePow) h
  rw [smul_smul, signs] at h'
  rw [smul_smul, ← negOnePow_smul_eq, smul_smul]
  rw [Units.smul_def, map_zsmul]
  exact h'

/-- Exchanging the two blocks contributes the degree sign of the totals. -/
theorem comm (hW : W.Symmetric) (X : Δ ⥤ ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (y : ((D.toSimplexWeights.level J).obj X).X q) :
    HEq (((D.toSimplexWeights.rename (I := sumI(I,J)) (J := sumI(J,I))
      (Equiv.sumComm I J).toEmbedding).app X).f _ (W.mul X I J p q x y))
      ((if Even (p*q) then (1:ℤ) else -1) • W.mul X J I q p y x) := by
  apply (W.rep J I).total_hext (Z := X ⋙ coeff sumI(J,I)) (add_comm p q)
  intro a j i v u
  have e := rename_heq (D := D) X (I := sumI(I,J)) (J := sumI(J,I))
    (Equiv.sumComm I J).toEmbedding a (p+q) (j+i) (i+j) _ (i+p+(j+q)) rfl
    (by omega) (add_comm j i) (W.mul X I J p q x y) _ _ (hW I J a i j u v)
  refine e.trans ?_
  have e' := projection_totalMul_heq (X := X ⋙ coeff J) (Y := X ⋙ coeff I)
    (Z := X ⋙ coeff sumI(J,I)) (W.rep J I) (coefficientPairing X J I)
    q p y x a j i (j+q) (i+p) (j+i+(q+p)) rfl rfl rfl v u
  have h' := signed_heq (X.obj a) sumI(J,I) (i := j+i+(q+p)) (j := j+q+(i+p))
    (by omega) (p*q).negOnePow e'
  erw [← negOnePow_smul_eq (p*q), projection_negOnePow_smul_apply]
  refine HEq.trans ?_ h'.symm
  unfold mul
  erw [Units.smul_def, map_zsmul, projection_totalMul]
  have hc := coeff_comm (X.obj a) I J i j p q
  simp only [← negOnePow_smul_eq (p*q)] at hc
  exact hc _ _

/-- The associator identifies the two orders of joining three weight elements. -/
def Associative : Prop :=
  ∀ (I J K : FintypeCat.{0}) (a : Δ) (i j k : ℤ) (u : ((D.K I).X i).obj a)
    (v : ((D.K J).X j).obj a) (w : ((D.K K).X k).obj a),
    HEq (((D.pull (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f _).app a
      ((W.pair I sumI(J,K)).mul a i (j+k) u ((W.pair J K).mul a j k v w)))
    ((W.pair sumI(I,J) K).mul a (i+j) k ((W.pair I J).mul a i j u v) w)

/-- The defining identity for use with an explicit family of pairings. -/
theorem associative_iff : W.Associative ↔
  ∀ (I J K : FintypeCat.{0}) (a : Δ) (i j k : ℤ) (u : ((D.K I).X i).obj a)
    (v : ((D.K J).X j).obj a) (w : ((D.K K).X k).obj a),
    HEq (((D.pull (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f _).app a
      ((W.pair I sumI(J,K)).mul a i (j+k) u ((W.pair J K).mul a j k v w)))
    ((W.pair sumI(I,J) K).mul a (i+j) k ((W.pair I J).mul a i j u v) w) := Iff.rfl

private theorem coeff_assoc (A : ChainAlgebra R) (I J K : FintypeCat.{0})
    (i j k p q r : ℤ) (x : (A.level I).X (i+p)) (y : (A.level J).X (j+q))
    (z : (A.level K).X (k+r)) :
    HEq (((A.rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f _)
      ((r*(i+j)).negOnePow • A.mul sumI(I,J) K _ _
        ((q*i).negOnePow • A.mul I J (i+p) (j+q) x y) z))
    (((q+r)*i).negOnePow • A.mul I sumI(J,K) _ _
      x ((r*j).negOnePow • A.mul J K (j+q) (k+r) y z)) := by
  have e : (r*(i+j)).negOnePow * (q*i).negOnePow =
      ((q+r)*i).negOnePow * (r*j).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, mul_add, add_mul,
      add_comm (r*i + r*j), add_assoc]
  have h := signed_heq A sumI(I,sumI(J,K)) (add_assoc (i+p) (j+q) (k+r))
    (((q+r)*i).negOnePow * (r*j).negOnePow) (A.laws.assoc I J K _ _ _ x y z)
  simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply, smul_smul,
    ← Units.val_mul, e] at h ⊢
  exact h

/-- The product on total complexes is associative after renaming. -/
theorem assoc (hW : W.Associative) (X : Δ ⥤ ChainAlgebra R)
    (I J K : FintypeCat.{0}) (p q r : ℤ)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (y : ((D.toSimplexWeights.level J).obj X).X q)
    (z : ((D.toSimplexWeights.level K).obj X).X r) :
    HEq (((D.toSimplexWeights.rename (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).app X).f _
        (W.mul X sumI(I,J) K (p+q) r (W.mul X I J p q x y) z))
    (W.mul X I sumI(J,K) p (q+r) x (W.mul X J K q r y z)) := by
  apply (W.rep I sumI(J,K)).total_hext_three (W.rep J K)
    (Z := X ⋙ coeff sumI(I,sumI(J,K))) (add_assoc p q r)
  intro a i j k u v w
  have e := rename_heq (D := D) X (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
    (Equiv.sumAssoc I J K).toEmbedding a (p+q+r) (i+(j+k)) (i+j+k) _
    (i+p+(j+q)+(k+r)) rfl (by omega) (add_assoc i j k).symm
    (W.mul X sumI(I,J) K (p+q) r (W.mul X I J p q x y) z) _ _ (hW I J K a i j k u v w)
  refine e.trans ?_
  have e' := projection_totalMul_heq (X := X ⋙ coeff I) (Y := X ⋙ coeff sumI(J,K))
    (Z := X ⋙ coeff sumI(I,sumI(J,K))) (W.rep I sumI(J,K)) (coefficientPairing X I sumI(J,K))
    p (q+r) x (W.mul X J K q r y z) a i (j+k) (i+p) (j+q+(k+r)) (i+(j+k)+(p+(q+r)))
    rfl (by omega) rfl u ((W.pair J K).mul a j k v w)
  refine HEq.trans ?_ e'.symm
  have e₁ := projection_totalMul_at (X := X ⋙ coeff sumI(I,J)) (Y := X ⋙ coeff K)
    (Z := X ⋙ coeff sumI(sumI(I,J),K)) (W.rep sumI(I,J) K) (coefficientPairing X sumI(I,J) K)
    (p+q) r (W.mul X I J p q x y) z a (i+j) k (i+j+k) (i+p+(j+q)) (k+r)
    (i+p+(j+q)+(k+r)) rfl (by omega) rfl (by omega) ((W.pair I J).mul a i j u v) w
  rw [Pairing.mulAt_rfl, Pairing.mulAt_rfl] at e₁
  erw [e₁]
  unfold mul
  erw [projection_totalMul, projection_totalMul]
  exact coeff_assoc (X.obj a) I J K i j k p q r _ _ _

end Masullo.ADII.Higher.Weighted.WeightDiagram.Products
