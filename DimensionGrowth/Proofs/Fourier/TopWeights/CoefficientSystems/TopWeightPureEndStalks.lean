/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndSpectrum
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointwiseMixedSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

/-! Pointwise weight zero, real Frobenius polynomials and the actual rational
stalk trace of the endomorphism sheaf in the `Claim.detectTopWeight` moment formula. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Representation
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {E : Type*} [Field E] [TopologicalSpace E] {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (ι : E →+* ℂ)
local notation "τ" => kroneckerRepresentation (contragredient ρ) ρ
local notation "Frob" y:arg => geometricFrobeniusFamily f x y

/-- Equal absolute values at each closed point suffice. The common radius may
vary with the point, as it does for a pure representation of any weight. -/
theorem pureEndRepresentation_weights (q : ℕ) (R : closedPoints X → ℝ) (positive : ∀ y, 0 < R y)
    (pure : ∀ y z, ((ρ (Frob y)).val.charpoly.map ι).IsRoot z → ‖z‖ = R y) :
    IsPointwiseMixedOfWeightLE f x q ι 0 (τ) ∧ IsIotaRealizable f x ι (τ) := by
  constructor
  · intro y z hz
    refine ⟨0,le_rfl,?_⟩
    simpa using matrixEndomorphism_root_norm ρ ι (Frob y) (positive y) (pure y) hz
  · refine ⟨0,1,continuous_const,fun y j ↦ ?_⟩
    rw [Matrix.charpoly_isEmpty (n := Fin 0), mul_one]
    exact matrixEndomorphism_coeff_real ρ ι (Frob y) (pure y) j

end Representation

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [ConnectedSpace U.obj] (x : GeometricPoint U.obj)
    (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (ℓ ^ (n+1))))
        (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [IsNoetherian U.obj] {k : Type} [Field k] [Finite k] (f : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) ℚ_[ℓ]) (cont : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ)
local notation "τ" => kroneckerRepresentation (contragredient ρ) ρ
local notation "hc" => continuous_kroneckerRepresentation _ _ (continuous_contragredient cont) cont
local notation "T" => LAdicSheaf.representationSheaf B U x (τ) (hc)
local notation "Frob" y:arg => geometricFrobeniusFamily f x y
local notation "Z" y:arg => ((ρ (Frob y)).val.charpoly.map ι).roots
local notation "φ" y:arg => LAdicSheaf.rationalStalkFrobenius B U ℓ (T) (y).val (finite_residueField f (y).val (y).property)

section Weights
variable
  [∀ (n : ℕ) (V : B.Scheme) (W : SmallEtale B V.obj V.property),
    HasWeakSheafify ((SmallEtale.topology B V.obj V.property).over W) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]

/-- The actual represented End sheaf satisfies both weight inputs used by
the compact Weil estimate over the original finite field. -/
theorem pureEndSheaf_weights (q : ℕ) (R : closedPoints U.obj → ℝ) (positive : ∀ y, 0 < R y)
    (pure : ∀ y z, ((ρ (Frob y)).val.charpoly.map ι).IsRoot z → ‖z‖ = R y) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B U ℓ f (T) q ι 0 ∧ LAdicSheaf.IsIotaRealizable B U ℓ f (T) ι := by
  have h := pureEndRepresentation_weights f x ρ ι q R positive pure
  exact ⟨(LAdicSheaf.isPointwiseMixedOfWeightLE_representationSheaf_iff B U ℓ f x (τ) (hc) q ι 0).mpr h.1,
    LAdicSheaf.isIotaRealizable_representationSheaf B U ℓ f x (τ) (hc) h.2⟩

end Weights

/-- At a pure closed point the actual stalk polynomial has real embedded
coefficients and every complex root has absolute value one. -/
theorem pureEndSheaf_stalkPureReal (y : closedPoints U.obj) {R : ℝ} (positive : 0 < R)
    (pure : ∀ z, ((ρ (Frob y)).val.charpoly.map ι).IsRoot z → ‖z‖ = R) :
    (∀ z, ((φ y).charpoly.map ι).IsRoot z → ‖z‖ = 1) ∧
      ∀ j, ι ((φ y).charpoly.coeff j) ∈ Set.range ((↑) : ℝ → ℂ) := by
  rw [charpoly_rationalStalkFrobenius_representationSheaf_eq B U x f (τ) (hc) y]
  exact ⟨fun _ ↦ matrixEndomorphism_root_norm ρ ι (Frob y) positive pure,
    matrixEndomorphism_coeff_real ρ ι (Frob y) pure⟩

/-- The actual stalk trace over every residue extension is the power sum
of all ordered quotients of the original eigenvalues at that point. -/
theorem pureEndSheaf_stalkTracePowers (y : closedPoints U.obj) (m : ℕ) :
    ι (LinearMap.trace ℚ_[ℓ] _ ((φ y)^m)) =
      ((Z y).map (· ^ m)).sum * ((Z y).map (fun z ↦ z⁻¹ ^ m)).sum := by
  rw [trace_rationalStalkFrobenius_representationSheaf_pow B U x f (τ) (hc) y m]
  exact matrixEndomorphism_tracePowers ρ ι (Frob y) m

/-- Over a degree-m residue extension, the retained eigenvalues are the m-th
powers of the original stalk eigenvalues, with multiplicity. -/
theorem pureEndSheaf_stalkTrace_topWeightPowers (y : closedPoints U.obj) (m : ℕ) (Q : ℝ) (i : ℕ)
    (s : Multiset ℂ) (spectrum : s.filter (fun a ↦ ‖a‖ = Q^((i:ℝ)/2)) = (Z y).map (· ^ m)) :
    ι (LinearMap.trace ℚ_[ℓ] _ ((φ y)^m)) = topWeightEndTrace Q i s := by
  classical
  simpa only [topWeightEndTrace,spectrum,Multiset.map_map,Function.comp_def,inv_pow] using
    pureEndSheaf_stalkTracePowers B U x ℓ f ρ cont ι y m

/-- If the stalk realizes the retained weight-`i` multiset, its trace agrees with the prescribed
End trace, including multiplicities. -/
theorem pureEndSheaf_stalkTrace_topWeight (y : closedPoints U.obj) (Q : ℝ) (i : ℕ) (s : Multiset ℂ)
    (spectrum : s.filter (fun a ↦ ‖a‖ = Q^((i:ℝ)/2)) = (Z y)) :
    ι (LinearMap.trace ℚ_[ℓ] _ (φ y)) = topWeightEndTrace Q i s := by
  classical
  simpa [topWeightEndTrace,spectrum] using pureEndSheaf_stalkTracePowers B U x ℓ f ρ cont ι y 1

end DimensionGrowth
