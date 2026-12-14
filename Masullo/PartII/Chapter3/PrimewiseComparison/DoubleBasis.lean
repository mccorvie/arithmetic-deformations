module

public import Masullo.PartII.Chapter3.PrimewiseComparison.PolynomialDiagram
public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
public import Masullo.PartII.Chapter3.PrimewiseComparison.QuotientDiagram
import Masullo.PartII.Chapter3.PrimewiseComparison.CofaceTransport
import Masullo.PartII.Chapter3.PrimewiseComparison.MonomialCofaces

/-! §II.3.7.1. Simultaneous polynomial and root bases for the reduced comparison. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory MvPolynomial
open scoped Simplicial
universe u

variable {B : Type u} [CommRing B] {W : Type u}
    {F D : CosimplicialObject (CommAlgCat.{u} B)}
local notation "forgetAlg" => forget₂ (CommAlgCat B) (AlgCat B) ⋙
    forget₂ (AlgCat B) (ModuleCat B)
local notation:max "V" a:arg => Fin (SimplexCategory.len a + 1) × W

private theorem vertexPolynomial_section_basis (W : Type u)
    (D : CosimplicialObject (CommAlgCat.{u} B)) :
    HasCofaceBasis (Functor.whiskerRight (vertexPolynomialSection W D) forgetAlg) := by
  let e (a : SimplexCategory) := (polyVertexEquiv (Fin (a.len+1)) W (D.obj a)).restrictScalars B
  refine hasCofaceBasis_of_linearEquiv (M := (W × ℕ) →₀ ℕ) e ?_ ?_
  · intro a x
    exact polyVertexEquiv_C (Fin (a.len+1)) W (D.obj a) x
  · intro n i s x
    exact polyVertexEquiv_rename_map_symm_single (D.δ i).hom.toRingHom
      (SimplexCategory.δ i).toOrderHom s x

private theorem vertexRoot_basis (p : ℕ) [Fact p.Prime] (j : F ⟶ D)
    (x : ∀ a : SimplexCategory, V a → ℕ → D.obj a)
    (hn : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : V a) (m : ℕ),
      (D.map θ).hom (x a i m) = x b (θ.toOrderHom i.1, i.2) m)
    (y : ∀ a : SimplexCategory, V a × ℕ → F.obj a)
    (e : ∀ a : SimplexCategory, D.obj a ≃+*
      (MvPolynomial (V a × ℕ) (F.obj a) ⧸ rootIdeal p (y a)))
    (hc : ∀ (a : SimplexCategory) (z : F.obj a), e a ((j.app a).hom z) =
      Ideal.Quotient.mk _ (C z))
    (hx : ∀ (a : SimplexCategory) (i : V a) (m : ℕ), e a (x a i m) =
      Ideal.Quotient.mk _ (X (i,m))) :
    HasCofaceBasis (Functor.whiskerRight j forgetAlg) := by
  have he (a : SimplexCategory) (b : B) : e a (algebraMap B (D.obj a) b) =
      Ideal.Quotient.mk _ (C (algebraMap B (F.obj a) b)) :=
    (congrArg (e a) ((j.app a).hom.commutes b).symm).trans (hc a _)
  let q (a : SimplexCategory) := rootVertexEquivOfRingEquiv B p (y a) rfl (e a) (he a)
  refine hasCofaceBasis_of_linearEquiv (M := (W × ℕ) →₀ ZMod p) q ?_ ?_
  · intro a z
    exact rootVertexEquivOfRingEquiv_of_C B p (y a) rfl (e a) (he a)
      (c := (j.app a).hom) (hc a) z
  · intro n i s z
    let θ := SimplexCategory.δ i
    have hi : Function.Injective θ.toOrderHom := Fin.succAbove_right_injective
    exact rootVertexEquivOfRingEquiv_map_symm_single_of_generators B p
      (y ⦋n⦌) rfl (e ⦋n⦌) (he ⦋n⦌) (y ⦋n+1⦌) rfl (e ⦋n+1⦌) (he ⦋n+1⦌)
      (b := (F.map θ).hom.toRingHom) hi (D.map θ).hom.toRingHom
      (j.app ⦋n⦌).hom (j.app ⦋n+1⦌).hom (hc _) (hc _)
      (fun r => congrArg (fun f => CommAlgCat.Hom.hom f r) (j.naturality θ).symm)
      (x _) (x _) (fun a w => hx _ (a,w)) (fun a w => hx _ (a,w))
      (fun a w => hn θ (a,w)) s z

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. A polynomial factorization with
a restricted root presentation over the source has both required coface
bases. The degree-zero variables come from the diagonal. Positive iterates
label the polynomial variables. -/
theorem hasCofaceFactorization_of_rootPolynomial (p : ℕ) [Fact p.Prime] {α : F ⟶ D}
    (j : ∀ a : SimplexCategory, F.obj a →+* MvPolynomial (V a × ℕ) (D.obj a))
    (hb : ∀ (a : SimplexCategory) (b : B),
      j a (algebraMap B (F.obj a) b) = C (algebraMap B (D.obj a) b))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j b ((F.map θ).hom z) = rename (Prod.map (Prod.map θ.toOrderHom id) id)
        (MvPolynomial.map (D.map θ).hom.toRingHom (j a z)))
    (heval : ∀ (a : SimplexCategory) (z : F.obj a),
      eval 0 (j a z) = (α.app a).hom z)
    (d : ∀ a : SimplexCategory, V a → D.obj a)
    (hd : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : V a),
      (D.map θ).hom (d a i) = d b (θ.toOrderHom i.1, i.2))
    (hroot : ∀ a : SimplexCategory, ∃ (w : V a × ℕ → F.obj a)
      (e : MvPolynomial (V a × ℕ) (D.obj a) ≃+*
        (MvPolynomial (V a × ℕ) (F.obj a) ⧸ rootIdeal p w)),
      (∀ z, e (j a z) = Ideal.Quotient.mk _ (C z)) ∧
      (∀ i, e (C (d a i)) = Ideal.Quotient.mk _ (X (i,0))) ∧
      ∀ i m, e (X (i,m)) = Ideal.Quotient.mk _ (X (i,m+1))) :
    HasCofaceFactorization (Functor.whiskerRight α forgetAlg) := by
  refine hasCofaceFactorization_of_vertexPolynomialHom j hb hnat heval ?_
    (vertexPolynomial_section_basis W D)
  choose w e hc hz hs using hroot
  let x (a : SimplexCategory) (i : V a) : ℕ → MvPolynomial (V a × ℕ) (D.obj a)
    | 0 => C (d a i)
    | m+1 => X (i,m)
  refine vertexRoot_basis p (vertexPolynomialHom j hb hnat) (W := W) x ?_ w e hc ?_
  · rintro a b θ i (_ | m)
    · exact (vertexPolynomialDiagram_map_C W D θ (d a i)).trans (congrArg C (hd θ i))
    · exact vertexPolynomialDiagram_map_X W D θ i.1 i.2 m
  · rintro a i (_ | m)
    · exact hz a i
    · exact hs a i m

section Reduction

variable (K : Ideal B) (p : ℕ) [Fact p.Prime] (α : F ⟶ D)

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Check the factorization on
representatives in each of the original rings. -/
theorem hasCofaceFactorization_of_rootRepresentatives
    (j₀ : ∀ a : SimplexCategory, F.obj a → MvPolynomial (V a × ℕ) ((crystallineReduction K p).obj (D.obj a)))
    (hb : ∀ (a : SimplexCategory) (b : B), j₀ a (algebraMap B (F.obj a) b) =
      C ((crystallineReductionMk K p (D.obj a)).hom (algebraMap B (D.obj a) b)))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (z : F.obj a),
      j₀ b ((F.map θ).hom z) = rename (Prod.map (Prod.map θ.toOrderHom id) id)
        (MvPolynomial.map ((crystallineReduction K p).map (D.map θ)).hom.toRingHom (j₀ a z)))
    (heval : ∀ (a : SimplexCategory) (z : F.obj a),
      eval 0 (j₀ a z) = (crystallineReductionMk K p (D.obj a)).hom ((α.app a).hom z))
    (d : ∀ a : SimplexCategory, V a → D.obj a)
    (hd : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : V a),
      (D.map θ).hom (d a i) = d b (θ.toOrderHom i.1, i.2))
    (hroot : ∀ a : SimplexCategory, ∃ (w : V a × ℕ → (crystallineReduction K p).obj (F.obj a))
      (j : (crystallineReduction K p).obj (F.obj a) →+* MvPolynomial (V a × ℕ) ((crystallineReduction K p).obj (D.obj a)))
      (e : MvPolynomial (V a × ℕ) ((crystallineReduction K p).obj (D.obj a)) ≃+*
        (MvPolynomial (V a × ℕ) ((crystallineReduction K p).obj (F.obj a)) ⧸ rootIdeal p w)),
      (∀ z, j ((crystallineReductionMk K p (F.obj a)).hom z) = j₀ a z) ∧
      (∀ z, e (j z) = Ideal.Quotient.mk _ (C z)) ∧
      (∀ i, e (C ((crystallineReductionMk K p (D.obj a)).hom (d a i))) = Ideal.Quotient.mk _ (X (i,0))) ∧
      ∀ i m, e (X (i,m)) = Ideal.Quotient.mk _ (X (i,m+1))) :
    HasCofaceFactorization (Functor.whiskerRight
      (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg) := by
  choose w j e hj he using hroot
  refine hasCofaceFactorization_of_rootPolynomial (W := W) p
    (α := Functor.whiskerRight α (crystallineReduction K p)) j ?_ ?_ ?_
    (fun a i => (crystallineReductionMk K p (D.obj a)).hom (d a i)) ?_ (fun a => ⟨w a, e a, he a⟩)
  · intro a b
    exact (congrArg (j a) (crystallineReduction_algebraMap_eq_mk K p _ b)).trans
      ((hj a _).trans ((hb a b).trans (congrArg C
        (crystallineReduction_algebraMap_eq_mk K p _ b).symm)))
  · intro a b θ z
    obtain ⟨x, rfl⟩ := crystallineReductionMk_surjective K p (F.obj a) z
    exact (congrArg (j b) (crystallineReduction_map_apply_mk K p (F.map θ) x)).trans
      ((hj b _).trans ((hnat θ x).trans
        (congrArg (fun y => rename (Prod.map (Prod.map θ.toOrderHom id) id)
          (MvPolynomial.map ((crystallineReduction K p).map (D.map θ)).hom.toRingHom y))
            (hj a x).symm)))
  · intro a z
    obtain ⟨x, rfl⟩ := crystallineReductionMk_surjective K p (F.obj a) z
    exact (congrArg (eval 0) (hj a x)).trans
      ((heval a x).trans (crystallineReduction_map_apply_mk K p (α.app a) x).symm)
  · intro a b θ i
    exact (crystallineReduction_map_apply_mk K p (D.map θ) _).trans
      (congrArg ((crystallineReductionMk K p (D.obj b)).hom) (hd θ i))

end Reduction

end Masullo.ADIV.PrimeComparison
