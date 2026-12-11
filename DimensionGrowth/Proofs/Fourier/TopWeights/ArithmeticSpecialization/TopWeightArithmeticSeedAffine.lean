/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactFibreRealization

/-! The Tate factor and phase at the origin on a complete affine fibre both
raise to the extension degree of its arithmetic parameter. -/
public noncomputable section
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m) (ψ : AddChar k ℂ)
local notation "t" => extendVec j.toRingHom z
local notation "F" => parameterResidueField (t)
local notation "z₀" => residueParameter (t)
local notation "d" => parameterExtensionDegree j z

include desc in
/-- Whenever the fibre contains the origin, its multiplicative Tate factor
and additive-character value give the powers of the canonical residue root. -/
theorem affineTopRoot_residuePower (zero : (0 : Vec (Alg k) n) ∈ A.domain (t)) :
    affineTopRoot A ψ j z = (affineTopRoot A ψ (F).val (z₀))^(d) := by
  let φ := parameterFieldEmbedding j z
  let := φ.toRingHom.toAlgebra
  let : IsScalarTower k (F) E := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  let c := geometricValue (F).val (A.value (t) 0)
  have zeroMap {L : Type} [Field L] (γ : L →+* Alg k) : extendVec (n:=n) γ 0 = 0 := funext fun _ ↦ map_zero _
  have coords : extendVec (F).val.toRingHom (z₀) = (t) := rfl
  have h := phaseFibre_values_descend (F).val A desc (z₀) (0 : Vec (F) n) (by simpa only [zeroMap,coords] using zero)
  have hc : (F).val c = A.value (t) 0 := by simpa only [zeroMap,coords,c] using h.1
  have val : geometricValue j (A.value (t) 0) = algebraMap (F) E c := by
    have eq : j (algebraMap (F) E c) = A.value (t) 0 := (parameterFieldEmbedding_commutes j z c).trans hc
    rw [←eq]
    exact Function.leftInverse_invFun j.injective _
  have phase : extendChar ψ (geometricValue j (A.value (t) 0)) = (extendChar ψ c)^(d) := by
    rw [val]
    change ψ (Algebra.trace k E (algebraMap (F) E c)) = ψ (Algebra.trace k (F) c)^(Module.finrank (F) E)
    rw [← Algebra.trace_trace (S:=(F)),Algebra.trace_algebraMap,map_nsmul,ψ.map_nsmul_eq_pow]
  have sizes : (Fintype.card E : ℂ) = (Fintype.card (F) : ℂ)^(d) := by exact_mod_cast (parameterResidue_card_pow j z).symm
  change (Fintype.card E : ℂ)^n * extendChar ψ (geometricValue j (A.value (t) 0)) = ((Fintype.card (F) : ℂ)^n * extendChar ψ c)^(d)
  rw [sizes,phase,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (d) n]

end DimensionGrowth.Deligne
