/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightEndomorphismPowers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

/-! The Grothendieck trace formula over each finite extension in terms of
powers of a single geometric compact Frobenius. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] {k : Type} [Field k] [Fintype k]
  (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hℓ : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) (G : LAdicSheaf.{0,1} B X 2)
  (K : Type) [Field K] [Fintype K] [Algebra k K] [Module.Finite k K]
local notation "XK" => fieldExtensionScheme B X f K
local notation "fK" => pullback.snd f (specAlgebraMap k K)
local notation "GK" => LAdicSheaf.inverseImage (fieldExtensionProj B X f K) G
local notation "V" r:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) G r
local notation "Fr" r:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f j (Alg k) p q hcard G r).hom

/-- Over every finite extension of degree `m+1`, the actual sum of rational
stalk traces is the alternating sum of `(m+1)`-th powers of the roots,
with multiplicities, of the fixed compact Frobenius over `k`. -/
theorem compactFrobenius_extensionTracePowers (a : ℕ) (dim : topologicalKrullDim X.obj ≤ a)
    (m : ℕ) (degree : Module.finrank k K = m+1) :
    letI : AlgebraicGeometry.IsNoetherian (XK).obj := isNoetherian_fieldExtensionScheme B X f K
    ι (∑ᶠ (y : closedPoints (XK).obj) (_ : residueDegree (fK) y.val = 1),
      LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkFrobenius B (XK) 2 (GK)
        y.val (finite_residueField (fK) y.val y.property))) =
      Deligne.alternatingRootPowers a (m+1) (fun r ↦ (Deligne.arithmeticCompactPolynomial B X f j p q hcard hℓ ι G r).roots) := by
  have : IsNoetherian (XK).obj := isNoetherian_fieldExtensionScheme B X f K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let embed : K →ₐ[k] Alg k := IsAlgClosed.lift
  let : Algebra K (Alg k) := embed.toRingHom.toAlgebra
  have : IsScalarTower k K (Alg k) := IsScalarTower.of_algebraMap_eq' embed.comp_algebraMap.symm
  have : Algebra.IsAlgebraic K (Alg k) := Algebra.IsAlgebraic.tower_top (K := k) K
  have : IsAlgClosure K (Alg k) := ⟨inferInstance, inferInstance⟩
  have hK : Fintype.card K = p^(q*(m+1)) := by rw [Module.card_eq_pow_finrank (K := k),degree,hcard,pow_mul]
  let op (r : ℤ) : (V r) ⟶ (V r) := ModuleCat.ofHom ((Fr r)^(m+1))
  rw [Marmon.arithmeticSchemeTrace B (XK) 2 (fK) (compactificationFieldBaseChange f j K)
    (Alg k) p (q*(m+1)) hK hℓ (GK)]
  have eq := Marmon.rationalEulerTrace_eq_sum (fun r ↦ V r) op a
    (Deligne.arithmeticCompact_amplitude B X f j p q hcard hℓ G a dim)
  have compare := fun r ↦ LAdicSheaf.trace_rationalGeometricCompactlySupportedFrobenius_fieldExtension
    B X 2 f j K (Alg k) G r p q hcard m hK
  simp_rw [compare]
  rw [show (∑ᶠ r : ℤ, (if Even r then (1:ℚ_[2]) else -1) * LinearMap.trace ℚ_[2] _ ((Fr r)^(m+1))) =
    ∑ r ∈ Finset.range (2*a+1), (-1:ℚ_[2])^r * LinearMap.trace ℚ_[2] _ ((Fr (r:ℤ))^(m+1)) from eq]
  rw [map_sum,Deligne.alternatingRootPowers]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have := Deligne.arithmeticCompact_finite B X f j p q hcard hℓ G r
  simp only [map_mul,map_pow,map_neg,map_one]
  exact congrArg _ (map_trace_pow_eq_sum_roots_map_pow ι (Fr (r:ℤ)) (m+1))

end DimensionGrowth
