/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightMatrixEndomorphisms
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCurveInputs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree

/-! The top compact group of the actual endomorphism sheaf of a positive-rank
representation on a smooth geometrically connected arithmetic curve. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (U : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
  (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)

/-- The scalar identity supplies the eigenvalue #k on compact H² of End(ρ).
The finite field, the compactification, and the representation are arbitrary. -/
theorem curveEndomorphism_tateRoot (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ} (rank : 0 < r)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) ℚ_[ℓ]) (continuous : Continuous ρ) :
    let τ := kroneckerRepresentation (contragredient ρ) ρ
    let c := continuous_kroneckerRepresentation _ _ (continuous_contragredient continuous) continuous
    Module.End.HasEigenvalue (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar p n hcard
      (LAdicSheaf.representationSheaf B U x τ c) 2).hom (Fintype.card k : ℚ_[ℓ]) := by
  intro τ c
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  obtain ⟨φ,hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x kbar
  obtain ⟨e,action⟩ := Deligne.geometricCurveTopCoinvariants B U ℓ k f j kbar p n hcard hℓp x τ c φ hφ
  obtain ⟨w,hw⟩ := (matrixEndomorphismCoinvariants_fixed ρ rank (etaleFundamentalGroupMap f x).toMonoidHom.ker φ).exists_hasEigenvector
  obtain ⟨eq,nz⟩ := Module.End.hasEigenvector_iff.mp hw
  have fixed := Module.End.mem_eigenspace_iff.mp eq
  rw [one_smul] at fixed
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=e.symm w)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply e.injective
    rw [action,map_smul,e.apply_symm_apply,fixed,hcard]
  · intro zero
    exact nz ((e.apply_symm_apply w).symm.trans ((congrArg e zero).trans (map_zero e)))

end DimensionGrowth
