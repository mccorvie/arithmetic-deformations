module

public import Masullo.GeneralBases.Completion

@[expose] public section
noncomputable section
namespace Masullo
variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- A ring map carrying a chosen scalar to another descends to their quotients. -/
def modMap (f : R →+* S) {a : R} {b : S} (h : f a = b) :
    R ⧸ Ideal.span {a} →+* S ⧸ Ideal.span {b} :=
  Ideal.quotientMap _ f (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_comap.mpr (Ideal.subset_span h))))

/-- The square of canonical reduction maps commutes for every compatible PD map. -/
theorem pd_reduce_natural {γ : DividedPowers I} {δ : DividedPowers J} {f : R →+* S}
    (hf : DividedPowers.IsDPMorphism γ δ f) (a : R) (b : S) (e : f a = b) :
    (modMap (pdMap hf) ((pdMap_of hf a).trans (congrArg (pdSystem δ).of e))).comp
      ((pdSystem γ).reduce a) =
    ((pdSystem δ).reduce b).comp (modMap f e) := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact congrArg (Ideal.Quotient.mk _) (pdMap_of hf x)

end Masullo
