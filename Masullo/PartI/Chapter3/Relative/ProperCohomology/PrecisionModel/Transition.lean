module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Cochain

/-! ADII (9.3.1), Complete (I.3.5.5.2). Compatibility with a change of
nilpotent rational coefficient ring, including precision reduction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

open RelFrame.Precision (gen gen_smul)

section Tower

variable {P B C : Type} [CommRing P] [CommRing B] [CommRing C]
    (a : P →+* B) (b : B →+* C) (a' : P →+* C)

private theorem exists_down (hcomp : b.comp a = a') :
    ∃ t : ModuleCat.extendScalars.{0,0,0} a ⟶
        ModuleCat.extendScalars a' ⋙ ModuleCat.restrictScalars b,
      ∀ (M : ModuleCat.{0} P) (x : M), t.app M (gen a M x) = gen a' M x := by
  subst a'
  refine ⟨Functor.whiskerLeft (ModuleCat.extendScalars a)
    (ModuleCat.extendRestrictScalarsAdj b).unit ≫
    Functor.whiskerRight (ModuleCat.extendScalarsComp a b).inv
      (ModuleCat.restrictScalars b), ?_⟩
  intro M x
  change (ModuleCat.extendScalarsComp a b).inv.app M
    (gen b _ (gen a M x)) = gen (b.comp a) M x
  have hgen : (ModuleCat.extendScalarsComp a b).hom.app M (gen (b.comp a) M x) =
      gen b _ (gen a M x) := ModuleCat.extendScalarsComp_hom_app_one_tmul a b M x
  rw [← hgen]
  exact ((ModuleCat.extendScalarsComp a b).app M).hom_inv_id_apply _

/-- Scalar transition on the whole module category. -/
def down (hcomp : b.comp a = a') : ModuleCat.extendScalars.{0,0,0} a ⟶
    ModuleCat.extendScalars a' ⋙ ModuleCat.restrictScalars b :=
  (exists_down a b a' hcomp).choose

/-- The underlying additive map with its target over the new coefficient ring. -/
@[expose] def lower (hcomp : b.comp a = a') (M : ModuleCat.{0} P) :
    (ModuleCat.extendScalars a).obj M →+ (ModuleCat.extendScalars a').obj M :=
  ((down a b a' hcomp).app M).hom.toAddMonoidHom

theorem down_gen (hcomp : b.comp a = a') (M : ModuleCat.{0} P) (x : M) :
    lower a b a' hcomp M (gen a M x) = gen a' M x :=
  (exists_down a b a' hcomp).choose_spec M x

theorem down_smul (hcomp : b.comp a = a') (M : ModuleCat.{0} P)
    (r : B) (x : (ModuleCat.extendScalars a).obj M) :
    lower a b a' hcomp M (r • x) =
      b r • lower a b a' hcomp M x :=
  ((down a b a' hcomp).app M).hom.map_smul r x

end Tower

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]

open RelFrame.Precision (gen gen_smul gen_induction map_gen)
open KaehlerDifferential
variable {B : Type} [CommRing B] (f : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* B) (q : ℚ →+* B)
local notation "c" => f.comp (constIncl R)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "Y[" n "]" => Functor.obj (ModuleCat.extendScalars c) X[n]

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

variable {C : Type} [CommRing C] (b : B →+* C) (f' : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* C) (q' : ℚ →+* C)
local notation "c'" => f'.comp (constIncl R)
local notation "dc(" e ")" => lower c b c' (congrArg (fun u => RingHom.comp u (constIncl R)) e)

/-- Transition of the comparison target along a coefficient map. -/
@[expose] def transition (e : b.comp f = f') :
    relDeRham R ⋙ extC(c) ⟶ (relDeRham R ⋙ extC(c')) ⋙
      (ModuleCat.restrictScalars b).mapHomologicalComplex (.up ℕ) :=
  Functor.whiskerLeft (relDeRham R) ((down c b c' (congrArg (fun u => RingHom.comp u (constIncl R)) e)).mapHomologicalComplex (.up ℕ))

variable (E)

theorem transition_gen (e : b.comp f = f') (n : ℕ) (x : ↥(X[n])) :
    ((transition f b f' e).app E).f n (gen c _ x) = gen c' X[n] x :=
  down_gen c b c' _ X[n] x

theorem forms_transition (hf : IsNilpotent (f hA)) (hf' : IsNilpotent (f' hA))
    (e : b.comp f = f') (n : ℕ) (z : ((expandedNerve F).obj E).obj ⦋n⦌) :
    (dc(e)) X[n] (forms F E f q hf n z) = forms F E f' q' hf' n z := by
  let G : ↥(Y[n]) →+ (ModuleCat.extendScalars c').obj X[n] :=
    (dc(e)) X[n]
  let : Module ℚ ((ModuleCat.extendScalars c').obj X[n]) := Module.compHom _ q'
  refine word_ext F (G.comp (forms F E f q hf n)) (forms F E f' q' hf' n)
    (bounded_comp F (forms_bounded F E f q hf n) G)
    (forms_bounded F E f' q' hf' n) ?_ z
  intro r x
  change (dc(e)) X[n] (forms F E f q hf n (word F E r x)) = _
  rw [forms_word, forms_word, down_smul, show b (f r) = f' r from DFunLike.congr_fun e r]
  exact congrArg (f' r • ·) (down_gen c b c' (congrArg (fun u => RingHom.comp u (constIncl R)) e) X[n] (wedge E (fun i => (x i).prod)))

theorem transition_comparison (hf : IsNilpotent (f hA)) (hf' : IsNilpotent (f' hA))
    (e : b.comp f = f') (n : ℕ) (x : (K).X n) :
    ((transition f b f' e).app E).f n (((comparison F f q hf).app E).f n (gen f _ x)) =
      ((comparison F f' q' hf').app E).f n (gen f' _ x) := by
  rw [comparison_gen, comparison_gen]
  exact forms_transition F E f q b f' q' hf hf' e n _

end Masullo.ADII.Scholze.RelativeTotal.Precision
