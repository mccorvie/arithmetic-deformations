module

public import Masullo.PartIV.Chapter2.ModuliGroupoid

/-! Complete IV.2.2.1, p. 413. Coherence of parameter pullback for the punctured
and adic shtuka groupoids, and the change of parameters for the free-module presentation. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix

section TensorCoherence

variable {A B C D E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module E N]

private def onTensorGenerators {f : A →+* B} {g : B →+* E}
    (p : PullbackModule f M →ₛₗ[g] N) : M →ₛₗ[g.comp f] N :=
  have : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  p.comp (PullbackModule.toBase f M)

private theorem onTensorGenerators_apply {f : A →+* B} {g : B →+* E}
    (p : PullbackModule f M →ₛₗ[g] N) (m : M) :
    onTensorGenerators p m = p (PullbackModule.tmul f 1 m) := by
  simp only [onTensorGenerators, LinearMap.comp_apply, PullbackModule.toBase_apply]

private theorem tensor_ext_step {f : A →+* B} {g : B →+* E}
    {p q : PullbackModule f M →ₛₗ[g] N} (h : onTensorGenerators p = onTensorGenerators q) :
    p = q := by
  apply PullbackModule.semilinear_ext
  intro m
  simpa only [onTensorGenerators_apply] using DFunLike.congr_fun h m

private def tensorUnitId (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    PullbackModule (RingHom.id A) M ≃ₗ[A] M :=
  TensorProduct.lid A M

private def tensorUnit {f : A →+* A} (h : f = RingHom.id A) (M : Type*)
    [AddCommGroup M] [Module A M] : PullbackModule f M ≃ₗ[A] M :=
  (PullbackModule.congr h M).trans (tensorUnitId A M)

private theorem tensorUnit_tmul {f : A →+* A} (h : f = RingHom.id A) (a : A) (m : M) :
    tensorUnit h M (PullbackModule.tmul f a m) = a • m := by
  rw [tensorUnit, LinearEquiv.trans_apply, PullbackModule.congr_tmul]
  exact TensorProduct.lid_tmul m a

private def transportTensor (f : A →+* B) (k : C →+* D) {i : A →+* C} {i' : B →+* D}
    (h : k.comp i = i'.comp f) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule i M →ₛₗ[k] PullbackModule i' (PullbackModule f M) :=
  (((PullbackModule.compEquiv f i' M).symm.toLinearMap.comp
    (PullbackModule.congr h M).toLinearMap).comp
      (PullbackModule.compEquiv i k M).toLinearMap).comp (PullbackModule.toBase k _)

private theorem transportTensor_tmul (f : A →+* B) (k : C →+* D) {i : A →+* C} {i' : B →+* D}
    (h : k.comp i = i'.comp f) (c : C) (m : M) :
    transportTensor f k h M (PullbackModule.tmul i c m) =
      PullbackModule.tmul i' (k c) (PullbackModule.tmul f 1 m) := by
  simp only [transportTensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul, one_mul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem transportTensor_unit {f : A →+* A} {k : C →+* C} {i : A →+* C}
    (h : k.comp i = i.comp f) (hf : f = RingHom.id A) (hk : k = RingHom.id C)
    (z : PullbackModule i M) :
    PullbackModule.map i (tensorUnit hf M).toLinearMap (transportTensor f k h M z) = z := by
  induction z using PullbackModule.inductionOn with
  | tmul c m =>
    simp only [transportTensor_tmul, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
      tensorUnit_tmul, one_smul, hk, RingHom.id_apply]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

end TensorCoherence

section

variable {A B C D E T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
  [CommRing T] {M : Type*} [AddCommGroup M] [Module A M]

private def tensorComp {f : A →+* B} {k : B →+* C} {fk : A →+* C} (h : k.comp f = fk)
    (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule k (PullbackModule f M) ≃ₗ[C] PullbackModule fk M :=
  (PullbackModule.compEquiv f k M).trans (PullbackModule.congr h M)

private theorem tensorComp_generator {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    (h : k.comp f = fk) (m : M) :
    tensorComp h M (PullbackModule.tmul k 1 (PullbackModule.tmul f 1 m)) =
      PullbackModule.tmul fk 1 m := by
  simp only [tensorComp, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, map_one, mul_one]

private theorem tensorComp_natural {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    (h : k.comp f = fk) {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    (tensorComp h N).toLinearMap.comp
        (PullbackModule.mapEquiv k (PullbackModule.mapEquiv f e)).toLinearMap =
      (PullbackModule.mapEquiv fk e).toLinearMap.comp (tensorComp h M).toLinearMap := by
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [onTensorGenerators_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PullbackModule.mapEquiv_tmul, tensorComp_generator]

private theorem transportTensor_comp {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    {a : D →+* E} {b : E →+* T} {ab : D →+* T} {i : A →+* D} {i' : B →+* E} {i'' : C →+* T}
    (h₁ : a.comp i = i'.comp f) (h₂ : b.comp i' = i''.comp k)
    (h₃ : ab.comp i = i''.comp fk) (hf : k.comp f = fk) (ha : b.comp a = ab)
    (z : PullbackModule i M) :
    PullbackModule.map i'' (tensorComp hf M).toLinearMap
      (transportTensor k b h₂ (PullbackModule f M) (transportTensor f a h₁ M z)) =
      transportTensor fk ab h₃ M z := by
  induction z using PullbackModule.inductionOn with
  | tmul d m =>
    simp only [transportTensor_tmul, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
      tensorComp_generator, ← ha, RingHom.comp_apply]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end

section ParameterCoherence

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {R R' R'' : Type u} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']

section

private theorem pullbackEdge_generator (f : R →ₐ[𝓞 F] R') {M : Type*}
    [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (α : PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M)
        ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M) (m : M) :
    Shtuka.pullbackEdge G f hw j α
        (PullbackModule.tmul (puncturedDiscFrob G R' (canonicalLocalGround g hw) j) 1
          (PullbackModule.tmul (globalToPuncturedDisc G v w R' j) 1
            (PullbackModule.tmul (GlobalDisc.baseChange F H f) 1 m))) =
      transportTensor (GlobalDisc.baseChange F H f)
        (PuncturedDivisionDisc.baseChange G v w (j + 1) f)
        (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f) M
        (α (PullbackModule.tmul (puncturedDiscFrob G R (canonicalLocalGround g hw) j) 1
          (PullbackModule.tmul (globalToPuncturedDisc G v w R j) 1 m))) := by
  simp only [Shtuka.pullbackEdge, transportTensor, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]

private def shtukaUnit (r : ℕ) (X : Shtuka G R r) :
    ShtukaEquiv ((Shtuka.pullback G (AlgHom.id (𝓞 F) R) r).obj X) X where
  toLinearEquiv := tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
  comm v w hw j := by
    let f := AlgHom.id (𝓞 F) R
    let s := puncturedDiscFrob G R (canonicalLocalGround g hw) j
    let i := globalToPuncturedDisc G v w R j
    let i' := globalToPuncturedDisc G v w R (j + 1)
    let α := X.edge v w hw j
    let e := tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
    change α.toLinearMap.comp (PullbackModule.map s (PullbackModule.map i e.toLinearMap)) =
      (PullbackModule.map i' e.toLinearMap).comp (Shtuka.pullbackEdge G f hw j α).toLinearMap
    apply tensor_ext_step
    apply tensor_ext_step
    apply PullbackModule.semilinear_ext
    intro m
    simp only [onTensorGenerators_apply, LinearMap.comp_apply, PullbackModule.map_tmul,
      LinearEquiv.coe_toLinearMap, e, tensorUnit_tmul, one_smul]
    rw [pullbackEdge_generator]
    exact (transportTensor_unit _ (GlobalDisc.baseChange_id F H R)
      (PuncturedDivisionDisc.baseChange_id G v w (j + 1) R)
      (α (PullbackModule.tmul s 1 (PullbackModule.tmul i 1 m)))).symm

end

/-- Paper: Complete IV.2.2.1, p. 413. The identity pullback has the canonical unit component. -/
theorem Shtuka.idIso (r : ℕ) :
    ∃ e : Shtuka.pullback.{u, u, u, u, u} G (AlgHom.id (𝓞 F) R) r ≅ 𝟭 _,
      ∀ (X : Shtuka.{u, u, u, u} G R r) (m : X.carrier),
        (e.hom.app X).toLinearEquiv
          (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m) = m := by
  let e : Shtuka.pullback G (AlgHom.id (𝓞 F) R) r ≅ 𝟭 _ :=
    NatIso.ofComponents (fun X => asIso (shtukaUnit G r X)) (by
      intro X Y φ
      apply ShtukaEquiv.ext
      apply LinearEquiv.toLinearMap_injective
      apply PullbackModule.semilinear_ext
      intro m
      change tensorUnit (GlobalDisc.baseChange_id F H R) Y.carrier
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) φ.toLinearEquiv
            (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m)) =
        φ.toLinearEquiv (tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
          (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m))
      simp only [PullbackModule.mapEquiv_tmul, tensorUnit_tmul, one_smul])
  refine ⟨e, fun X m => ?_⟩
  exact (tensorUnit_tmul (GlobalDisc.baseChange_id F H R) 1 m).trans (one_smul _ _)

section

private theorem shtukaComp_edge (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'')
    {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (α : PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M)
        ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M) :
    let e := tensorComp (GlobalDisc.baseChange_comp F H k f).symm M
    (Shtuka.pullbackEdge G (k.comp f) hw j α).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R'' (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R'' j) e.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R'' (j + 1)) e.toLinearMap).comp
        (Shtuka.pullbackEdge G k hw j (Shtuka.pullbackEdge G f hw j α)).toLinearMap := by
  dsimp only
  apply tensor_ext_step
  apply tensor_ext_step
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [onTensorGenerators_apply, LinearMap.comp_apply, PullbackModule.map_tmul,
    LinearEquiv.coe_toLinearMap, tensorComp_generator, pullbackEdge_generator]
  exact (transportTensor_comp _ _ _ (GlobalDisc.baseChange_comp F H k f).symm
    (PuncturedDivisionDisc.baseChange_comp G v w (j + 1) k f).symm
    (α (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 m)))).symm

private def shtukaComp (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') (r : ℕ)
    (X : Shtuka G R r) :
    ShtukaEquiv ((Shtuka.pullback G k r).obj ((Shtuka.pullback G f r).obj X))
      ((Shtuka.pullback G (k.comp f) r).obj X) := by
  -- Reduce the two bundled modules, including their instances, before forming the edge square.
  dsimp +instances only [Shtuka.pullback, Vect.pullback]
  refine ⟨tensorComp (GlobalDisc.baseChange_comp F H k f).symm X.carrier, ?_⟩
  intro v w hw j
  exact shtukaComp_edge G f k (M := X.carrier) hw j (X.edge v w hw j)

end

/-- Paper: Complete IV.2.2.1, p. 413. The composition isomorphism is tensor reassociation
on the global modules. -/
theorem Shtuka.compIso (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') (r : ℕ) :
    ∃ e : (Shtuka.pullback.{u, u, u, u, u} G f r ⋙ Shtuka.pullback G k r) ≅
        Shtuka.pullback G (k.comp f) r,
      ∀ (X : Shtuka.{u, u, u, u} G R r) (m : X.carrier),
        (e.hom.app X).toLinearEquiv (PullbackModule.tmul (GlobalDisc.baseChange F H k) 1
          (PullbackModule.tmul (GlobalDisc.baseChange F H f) 1 m)) =
          PullbackModule.tmul (GlobalDisc.baseChange F H (k.comp f)) 1 m := by
  let e : (Shtuka.pullback G f r ⋙ Shtuka.pullback G k r) ≅ Shtuka.pullback G (k.comp f) r :=
    NatIso.ofComponents (fun X => asIso (shtukaComp G f k r X)) (by
      intro X Y φ
      apply ShtukaEquiv.ext
      apply LinearEquiv.toLinearMap_injective
      exact tensorComp_natural (GlobalDisc.baseChange_comp F H k f).symm φ.toLinearEquiv)
  refine ⟨e, fun X m => ?_⟩
  exact tensorComp_generator (GlobalDisc.baseChange_comp F H k f).symm m

section

private theorem pullbackComp_generator (f : R →ₐ[𝓞 F] R') {M : Type*}
    [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    let leg := fun a => legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) a
    let leg' := fun a => legMap G (canonicalLocalGround g hw) R'
      (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) a
    ∀ (α : PullbackModule (leg 1) M ≃ₗ[AdicLocalRing G v w R] PullbackModule (leg 0) M)
      (m : M),
      AdicShtuka.pullbackComp G f hw α
          (PullbackModule.tmul (leg' 1) 1
            (PullbackModule.tmul (GlobalDisc.baseChange F H f) 1 m)) =
        transportTensor (GlobalDisc.baseChange F H f) (AdicLocalRing.baseChange G v w f)
          (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0) M
          (α (PullbackModule.tmul (leg 1) 1 m)) := by
  intro leg leg' α m
  dsimp only [leg, leg'] at α ⊢
  simp only [AdicShtuka.pullbackComp, transportTensor, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]

private def adicShtukaUnit (r : ℕ) (X : AdicShtuka G R r) :
    AdicShtukaEquiv ((AdicShtuka.pullback G (AlgHom.id (𝓞 F) R) r).obj X) X where
  toLinearEquiv := tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
  comm v w hw := by
    let f := AlgHom.id (𝓞 F) R
    let leg := fun a => legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) a
    let α := X.adicComp v w hw
    let e := tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
    change α.toLinearMap.comp (PullbackModule.map (leg 1) e.toLinearMap) =
      (PullbackModule.map (leg 0) e.toLinearMap).comp (AdicShtuka.pullbackComp G f hw α).toLinearMap
    apply tensor_ext_step
    apply PullbackModule.semilinear_ext
    intro m
    simp only [onTensorGenerators_apply, LinearMap.comp_apply, PullbackModule.map_tmul,
      LinearEquiv.coe_toLinearMap, e, tensorUnit_tmul, one_smul]
    rw [pullbackComp_generator]
    exact (transportTensor_unit _ (GlobalDisc.baseChange_id F H R)
      (AdicLocalRing.baseChange_id G v w R)
      (α (PullbackModule.tmul (leg 1) 1 m))).symm

end

/-- Paper: Complete IV.2.2.1, p. 413. The identity pullback has the canonical unit component. -/
theorem AdicShtuka.idIso (r : ℕ) :
    ∃ e : AdicShtuka.pullback.{u, u, u, u, u} G (AlgHom.id (𝓞 F) R) r ≅ 𝟭 _,
      ∀ (X : AdicShtuka.{u, u, u, u} G R r) (m : X.carrier),
        (e.hom.app X).toLinearEquiv
          (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m) = m := by
  let e : AdicShtuka.pullback G (AlgHom.id (𝓞 F) R) r ≅ 𝟭 _ :=
    NatIso.ofComponents (fun X => asIso (adicShtukaUnit G r X)) (by
      intro X Y φ
      apply AdicShtukaEquiv.ext
      apply LinearEquiv.toLinearMap_injective
      apply PullbackModule.semilinear_ext
      intro m
      change tensorUnit (GlobalDisc.baseChange_id F H R) Y.carrier
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) φ.toLinearEquiv
            (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m)) =
        φ.toLinearEquiv (tensorUnit (GlobalDisc.baseChange_id F H R) X.carrier
          (PullbackModule.tmul (GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m))
      simp only [PullbackModule.mapEquiv_tmul, tensorUnit_tmul, one_smul])
  refine ⟨e, fun X m => ?_⟩
  exact (tensorUnit_tmul (GlobalDisc.baseChange_id F H R) 1 m).trans (one_smul _ _)

section

private theorem adicShtukaComp_local (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'')
    {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    let leg := fun a => legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) a
    let leg'' := fun a => legMap G (canonicalLocalGround g hw) R''
      (algebraMap (LocalDisc F H w R'') (AdicLocalRing G v w R'')) a
    let e := tensorComp (GlobalDisc.baseChange_comp F H k f).symm M
    ∀ α : PullbackModule (leg 1) M ≃ₗ[AdicLocalRing G v w R] PullbackModule (leg 0) M,
      (AdicShtuka.pullbackComp G (k.comp f) hw α).toLinearMap.comp
          (PullbackModule.map (leg'' 1) e.toLinearMap) =
        (PullbackModule.map (leg'' 0) e.toLinearMap).comp
          (AdicShtuka.pullbackComp G k hw (AdicShtuka.pullbackComp G f hw α)).toLinearMap := by
  intro leg leg'' e α
  dsimp only [leg, leg'', e] at α ⊢
  apply tensor_ext_step
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [onTensorGenerators_apply, LinearMap.comp_apply, PullbackModule.map_tmul,
    LinearEquiv.coe_toLinearMap, tensorComp_generator, pullbackComp_generator]
  exact (transportTensor_comp _ _ _ (GlobalDisc.baseChange_comp F H k f).symm
    (AdicLocalRing.baseChange_comp G v w k f).symm (α (PullbackModule.tmul _ 1 m))).symm

private def adicShtukaComp (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') (r : ℕ)
    (X : AdicShtuka G R r) :
    AdicShtukaEquiv ((AdicShtuka.pullback G k r).obj ((AdicShtuka.pullback G f r).obj X))
      ((AdicShtuka.pullback G (k.comp f) r).obj X) := by
  dsimp +instances only [AdicShtuka.pullback, Vect.pullback]
  refine ⟨tensorComp (GlobalDisc.baseChange_comp F H k f).symm X.carrier, ?_⟩
  intro v w hw
  exact adicShtukaComp_local G f k (M := X.carrier) hw (X.adicComp v w hw)

end

/-- Paper: Complete IV.2.2.1, p. 413. The composition isomorphism is tensor reassociation
on the global modules. -/
theorem AdicShtuka.compIso (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') (r : ℕ) :
    ∃ e : (AdicShtuka.pullback.{u, u, u, u, u} G f r ⋙ AdicShtuka.pullback G k r) ≅
        AdicShtuka.pullback G (k.comp f) r,
      ∀ (X : AdicShtuka.{u, u, u, u} G R r) (m : X.carrier),
        (e.hom.app X).toLinearEquiv (PullbackModule.tmul (GlobalDisc.baseChange F H k) 1
          (PullbackModule.tmul (GlobalDisc.baseChange F H f) 1 m)) =
          PullbackModule.tmul (GlobalDisc.baseChange F H (k.comp f)) 1 m := by
  let e : (AdicShtuka.pullback G f r ⋙ AdicShtuka.pullback G k r) ≅
      AdicShtuka.pullback G (k.comp f) r :=
    NatIso.ofComponents (fun X => asIso (adicShtukaComp G f k r X)) (by
      intro X Y φ
      apply AdicShtukaEquiv.ext
      apply LinearEquiv.toLinearMap_injective
      exact tensorComp_natural (GlobalDisc.baseChange_comp F H k f).symm φ.toLinearEquiv)
  refine ⟨e, fun X m => ?_⟩
  exact tensorComp_generator (GlobalDisc.baseChange_comp F H k f).symm m

end ParameterCoherence

section

variable {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing E]

private theorem pushforwardComp_generator (f : A →+* B) (k : C →+* E)
    {i s : A →+* C} {i' s' : B →+* E} (hi : k.comp i = i'.comp f)
    (hs : k.comp s = s'.comp f) {M : Type*} [AddCommGroup M] [Module A M]
    (α : PullbackModule s M ≃ₗ[C] PullbackModule i M) (m : M) :
    pushforwardComp f k hi hs α (PullbackModule.tmul s' 1 (PullbackModule.tmul f 1 m)) =
      transportTensor f k hi M (α (PullbackModule.tmul s 1 m)) := by
  simp only [pushforwardComp, transportTensor, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]

private theorem piEquiv_transport (f : A →+* B) (k : C →+* E) {i : A →+* C} {i' : B →+* E}
    (hi : k.comp i = i'.comp f) (r : ℕ) (z : PullbackModule i (Fin r → A)) :
    PullbackModule.piEquiv i' r (PullbackModule.mapEquiv i' (PullbackModule.piEquiv f r)
      (transportTensor f k hi (Fin r → A) z)) =
      fun j => k (PullbackModule.piEquiv i r z j) := by
  funext j
  induction z using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [transportTensor_tmul, PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul,
      one_mul, map_mul]
    rw [← RingHom.comp_apply i' f, ← hi, RingHom.comp_apply]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, Pi.add_apply, h₁, h₂]

private theorem map_matrixVector (f : A →+* B) {r : ℕ} (a : GL (Fin r) A) (m : Fin r → A) :
    (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map f a)).toLinearEquiv
      (fun j => f (m j)) =
      fun j => f ((Matrix.GeneralLinearGroup.toLin a).toLinearEquiv m j) := by
  funext j
  change ((f.mapMatrix (a : Matrix (Fin r) (Fin r) A)) *ᵥ fun l => f (m l)) j =
    f (((a : Matrix (Fin r) (Fin r) A) *ᵥ m) j)
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul]

private theorem piEquiv_map_matrix (f : A →+* B) {r : ℕ} (a : GL (Fin r) A) :
    (PullbackModule.piEquiv f r).toLinearMap.comp
        (PullbackModule.mapEquiv f (Matrix.GeneralLinearGroup.toLin a).toLinearEquiv).toLinearMap =
      (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map f a)).toLinearEquiv.toLinearMap.comp
        (PullbackModule.piEquiv f r).toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul,
    PullbackModule.piEquiv_tmul, one_mul, map_matrixVector]

end

section MatrixBaseChange

universe uB

variable {B B' : Type uB} [CommRing B] [CommRing B'] {I : Type*}
variable {L L' : I → Type*} [∀ x, CommRing (L x)] [∀ x, CommRing (L' x)]
variable {D : ModuliDiagram B I L} {D' : ModuliDiagram B' I L'}

private theorem matrixBaseChange_smul
    (f : B →+* B') (k : ∀ x, L x →+* L' x)
    (hi : ∀ x, (k x).comp (D.iMap x) = (D'.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D'.sMap x).comp f)
    (r : ℕ) (g : GL (Fin r) B) (C : D.GLProd r) :
    (fun x => Matrix.GeneralLinearGroup.map (k x) ((g • C) x)) =
      @SMul.smul (GL (Fin r) B') (D'.GLProd r) (instMulActionGLProd D' r).toSMul
        (Matrix.GeneralLinearGroup.map f g) (fun x => Matrix.GeneralLinearGroup.map (k x) (C x)) := by
  funext x
  change Matrix.GeneralLinearGroup.map (k x)
    (Matrix.GeneralLinearGroup.map (D.iMap x) g * C x *
      (Matrix.GeneralLinearGroup.map (D.sMap x) g)⁻¹) =
    Matrix.GeneralLinearGroup.map (D'.iMap x) (Matrix.GeneralLinearGroup.map f g) *
      Matrix.GeneralLinearGroup.map (k x) (C x) *
      (Matrix.GeneralLinearGroup.map (D'.sMap x) (Matrix.GeneralLinearGroup.map f g))⁻¹
  simp only [map_mul, map_inv, ← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp, hi x, hs x]

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1), p. 414. Extend the matrices at every puncture
and the single global change of basis along the corresponding ring homomorphisms. -/
def ModuliDiagram.actionBaseChange
    (f : B →+* B') (k : ∀ x, L x →+* L' x)
    (hi : ∀ x, (k x).comp (D.iMap x) = (D'.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D'.sMap x).comp f) (r : ℕ) :
    ActionGroupoid (GL (Fin r) B) (D.GLProd r) ⥤
      ActionGroupoid (GL (Fin r) B') (D'.GLProd r) where
  obj C := ⟨fun x => Matrix.GeneralLinearGroup.map (k x) (C.pt x)⟩
  map {X Y} e := ⟨Matrix.GeneralLinearGroup.map f e.act,
    (matrixBaseChange_smul f k hi hs r e.act X.pt).symm.trans
      (congrArg (fun C : D.GLProd r => fun x => Matrix.GeneralLinearGroup.map (k x) (C x))
        e.act_eq)⟩
  map_id _ := ActionGroupoid.Hom.ext (map_one _)
  map_comp e d := ActionGroupoid.Hom.ext (map_mul _ d.act e.act)

section

private theorem matrixComp_baseChange
    (f : B →+* B') (k : ∀ x, L x →+* L' x)
    (hi : ∀ x, (k x).comp (D.iMap x) = (D'.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D'.sMap x).comp f)
    (r : ℕ) (C : D.GLProd r) (x : I) :
    (PullbackModule.mapEquiv (D'.sMap x) (PullbackModule.piEquiv f r)).trans
        (D'.matrixCompEquiv r (fun j => Matrix.GeneralLinearGroup.map (k j) (C j)) x) =
      (pushforwardComp f (k x) (hi x) (hs x) (D.matrixCompEquiv r C x)).trans
        (PullbackModule.mapEquiv (D'.iMap x) (PullbackModule.piEquiv f r)) := by
  apply LinearEquiv.toLinearMap_injective
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  apply (PullbackModule.piEquiv (D'.iMap x) r).injective
  simp only [onTensorGenerators_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul, pushforwardComp_generator, piEquiv_transport]
  simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    PullbackModule.piEquiv_tmul, one_mul]
  have h : (fun j => D'.sMap x (f (m j))) = fun j => k x (D.sMap x (m j)) :=
    funext fun j => (RingHom.congr_fun (hs x) (m j)).symm
  rw [h, map_matrixVector]

private def matrixBaseChangeComponent
    (f : B →+* B') (k : ∀ x, L x →+* L' x)
    (hi : ∀ x, (k x).comp (D.iMap x) = (D'.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D'.sMap x).comp f)
    (r : ℕ) (C : ActionGroupoid (GL (Fin r) B) (D.GLProd r)) :
    ((D.actionToModuli r ⋙ ModuliDiagram.pushforward f k hi hs r).obj C) ⟶
      ((ModuliDiagram.actionBaseChange f k hi hs r ⋙ D'.actionToModuli r).obj C) where
  hom := PullbackModule.piEquiv f r
  comm := by
    apply PiGroupoid.Hom.ext
    intro x
    exact matrixComp_baseChange f k hi hs r C.pt x

end

/-- Paper: Complete IV.2.2.2, p. 414. The embedding of the free-module action groupoid
commutes with extension of scalars by the standard basis identification. -/
theorem ModuliDiagram.actionToModuli_baseChange
    (f : B →+* B') (k : ∀ x, L x →+* L' x)
    (hi : ∀ x, (k x).comp (D.iMap x) = (D'.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D'.sMap x).comp f) (r : ℕ) :
    ∃ e : (D.actionToModuli r ⋙ ModuliDiagram.pushforward f k hi hs r) ≅
        (ModuliDiagram.actionBaseChange f k hi hs r ⋙ D'.actionToModuli r),
      ∀ C, (e.hom.app C).hom = PullbackModule.piEquiv f r := by
  let e : (D.actionToModuli r ⋙ ModuliDiagram.pushforward f k hi hs r) ≅
      (ModuliDiagram.actionBaseChange f k hi hs r ⋙ D'.actionToModuli r) :=
    NatIso.ofComponents (fun C => asIso (matrixBaseChangeComponent f k hi hs r C)) (by
      intro C C' φ
      apply HomotopyEqualizer.Hom.ext
      apply LinearEquiv.toLinearMap_injective
      exact piEquiv_map_matrix f φ.act)
  exact ⟨e, fun _ => rfl⟩

end MatrixBaseChange

end Masullo.PartIV.Shtukas
