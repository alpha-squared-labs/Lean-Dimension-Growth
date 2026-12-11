/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueSpectrumRigidity
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedPowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightPointEndomorphismPowers

/-! Comparison of the common realization with a geometric compact
fibre model at every rational point of every finite extension. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1)
    (j : E →ₐ[k] Alg k) (z : Vec E p)
local notation "t" => extendVec j.toRingHom z
local notation "F" => parameterResidueField (t)
local notation "d" => parameterExtensionDegree j z

include odd desc size nt in
/-- At a rational parameter over any finite extension, the selected
weight-i roots, with multiplicity, are the appropriate powers of the
weight-i roots in any compact residue model with the same degree cutoff. -/
theorem arithmeticSeed_topRoots_of_extensionSpectrum {other : EtaleData} {ι' : Coeff →+* ℂ}
    (M : CompactFibreSpectrum other ι' A ψ (t)) {i : ℕ} (degree : i ≤ 2*n)
    (cut : ∀ q > i, (H).rank A ψ (t) q = 0) (cutM : ∀ q > i, M.roots q = 0) :
    ((H).eigenvalues A ψ j z i).filter (fun α ↦ ‖α‖ = (residueSize E)^((i:ℝ)/2)) =
      ((M.roots i).filter (fun α ↦ ‖α‖ = (residueSize (F))^((i:ℝ)/2))).map (·^(d)) := by
  obtain ⟨L,roots,_⟩ := arithmeticSeed_residueSpectrumWithRoots raw ι A ψ odd desc size nt (t)
  have matchTop := compactFibreSpectrum_topRoots_unique L M degree
    (fun q hq ↦ Multiset.card_eq_zero.mp ((L.card q).trans (cut q hq))) cutM
  have field : residueSize E = (residueSize (F))^(d) := by
    unfold residueSize
    exact_mod_cast (parameterResidue_card_pow j z).symm
  change ((σ).eigenvalues A ψ j z i).filter _ = _
  have pos : 0 < residueSize (F) := Nat.cast_pos.mpr Fintype.card_pos
  rw [arithmeticSeed_eigenvalues_residuePower raw ι A ψ odd desc size nt j z i,
    ← roots i,field,topWeightRoots_filter_pow _ pos _ _ (parameterExtensionDegree_pos j z)]
  exact congrArg (Multiset.map (·^(d))) matchTop

include odd desc size nt in
/-- A compact model of the original geometric realization inherits its
higher-degree vanishing from the prescribed cutoff on the parameter set. -/
theorem arithmeticSeed_topRoots_of_geometricModel (M : CompactFibreSpectrum raw ι A ψ (t))
    {i : ℕ} (degree : i ≤ 2*n) (cut : ∀ q > i, (H).rank A ψ (t) q = 0) :
    ((H).eigenvalues A ψ j z i).filter (fun α ↦ ‖α‖ = (residueSize E)^((i:ℝ)/2)) =
      ((M.roots i).filter (fun α ↦ ‖α‖ = (residueSize (F))^((i:ℝ)/2))).map (·^(d)) :=
  arithmeticSeed_topRoots_of_extensionSpectrum raw ι A ψ odd desc size nt j z M degree cut
    (fun q hq ↦ Multiset.card_eq_zero.mp ((M.card q).trans (cut q hq)))

end DimensionGrowth.Deligne
