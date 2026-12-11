/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSpectrumComparison

/-! Frobenius powers on a parameter field tower with arbitrary compatible
embeddings into the fixed closure. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (raw : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
variable {k L E : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Field E] [Fintype E]
    [Algebra k L] [Algebra k E] (j : E →ₐ[k] Alg k) (e : L →ₐ[k] E)
    {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1) (z : Vec L p) {m : ℕ}

include odd desc size nt in
/-- Extending an arbitrary field of definition raises the chosen
arithmetic roots in every single cohomological degree to the relative power. -/
theorem arithmeticSeed_eigenvalues_overTower (card : Fintype.card E = Fintype.card L ^ m) (i : ℕ) :
    (σ).eigenvalues A ψ j (extendVec e.toRingHom z) i =
      ((σ).eigenvalues A ψ (j.comp e) z i).map (·^m) := by
  let u := extendVec e.toRingHom z
  let t := extendVec (j.comp e).toRingHom z
  have same : extendVec j.toRingHom u = t := rfl
  let F := parameterResidueField t
  have large := parameterResidue_card_pow j u
  rw [same,card] at large
  have small := parameterResidue_card_pow (j.comp e) z
  have deg : parameterExtensionDegree j u = parameterExtensionDegree (j.comp e) z * m := by
    apply Nat.pow_right_injective (Fintype.one_lt_card (α:=F))
    exact large.trans ((congrArg (fun s : ℕ ↦ s^m) small).symm.trans (pow_mul ..).symm)
  rw [arithmeticSeed_eigenvalues_residuePower raw ι A ψ odd desc size nt j _ i,
    arithmeticSeed_eigenvalues_residuePower raw ι A ψ odd desc size nt (j.comp e) _ i,Multiset.map_map]
  change ((σ).eigenvalues A ψ F.val (residueParameter t) i).map (·^parameterExtensionDegree j u) = _
  rw [deg]
  simp only [pow_mul,Function.comp_def]
  rfl

include odd desc size nt in
/-- The same comparison holds for any specified weight on a parameter
field tower, including the pure constituents needed on curve strata. -/
theorem arithmeticSeed_weightRoots_overTower (card : Fintype.card E = Fintype.card L ^ m) (i : ℕ) (w : ℤ) :
    (((σ).eigenvalues A ψ j (extendVec e.toRingHom z) i).filter
      (fun α ↦ ‖α‖ = (residueSize E)^((w:ℝ)/2))) =
      (((σ).eigenvalues A ψ (j.comp e) z i).filter (fun α ↦ ‖α‖ = (residueSize L)^((w:ℝ)/2))).map (·^m) := by
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have h := Fintype.one_lt_card (α:=E)
    simp only [pow_zero] at card
    omega
  have field : residueSize E = (residueSize L)^m := by
    unfold residueSize
    exact_mod_cast card
  rw [arithmeticSeed_eigenvalues_overTower raw ι j e A ψ odd desc size nt z card i,field]
  exact topWeightRoots_filter_pow _ (Nat.cast_pos.mpr Fintype.card_pos) _ _ hm

end DimensionGrowth.Deligne
