/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticFieldTower
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterFieldExtensions
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueSpectrumRigidity

/-! Comparison with a compact fibre defined over a larger parameter field.
The model can be tested by its original exponential sums without any
descent of its sheaf or Frobenius to the smallest coordinate field. -/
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
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1)
    (z : Vec E p)
local notation "Q" => residueSize E
local notation "param" => extendVec j.toRingHom z

include odd desc size nt in
/-- When a fibre over E has the correct traces on its extensions, the roots
of weight i in its last degree are exactly those of the common arithmetic
realization over E, with algebraic multiplicities. -/
theorem arithmeticSeed_topRoots_of_fieldTraces {i : ℕ} (hi : i ≤ 2*n) (M : ℕ → Multiset ℂ)
    (cut : ∀ a > i, (H).rank A ψ (param) a = 0) (cutM : ∀ a > i, M a = 0)
    (weights : ∀ a, ∀ β ∈ M a, ∃ w : ℤ, w ≤ a ∧ ‖β‖ = (Q)^((w:ℝ)/2))
    (original : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (v : L →ₐ[k] Alg k) (u : E →ₐ[k] L),
      v.comp u = j → ∀ m, 0 < m → Fintype.card L = Fintype.card E ^ m →
        extensionSum A v ψ (extendVec u.toRingHom z) = alternatingRootPowers n m M) :
    ((σ).eigenvalues A ψ j z i).filter (fun β ↦ ‖β‖ = (Q)^((i:ℝ)/2)) =
      (M i).filter (fun β ↦ ‖β‖ = (Q)^((i:ℝ)/2)) := by
  let trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have spec := (trace k p n A ψ odd desc ⟨b,size⟩ nt E j z).1
  have q : 1 < (Q) := by
    change 1 < (Fintype.card E : ℝ)
    exact_mod_cast Fintype.one_lt_card (α:=E)
  apply alternatingRootPowers_topRoots_unique q _ M hi
    (fun a ha ↦ Multiset.card_eq_zero.mp ((spec a).1.trans (cut a ha))) cutM
    (fun a ↦ (spec a).2.1) weights
  let : Algebra E (Alg k) := j.toRingHom.toAlgebra
  have : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq fun a ↦ (j.commutes a).symm
  obtain ⟨F,alg,tower,compat,degree⟩ := topWeightExtensions_overDefinitionField k E
  intro m hm
  let L := (F m).carrier
  let u := IsScalarTower.toAlgHom k E L
  let v := (F m).embedding
  have agrees : v.comp u = j := AlgHom.ext (compat m)
  have card : Fintype.card L = Fintype.card E ^ m := (Module.card_eq_pow_finrank (K:=E) (V:=L)).trans (by rw [degree m hm])
  have t := (trace k p n A ψ odd desc ⟨b,size⟩ nt L v (extendVec u.toRingHom z)).2
  have powers (a : ℕ) := arithmeticSeed_eigenvalues_overTower raw ι v u A ψ odd desc size nt z card a
  simp only [agrees] at powers
  exact (Finset.sum_congr rfl (fun a _ ↦ congrArg (fun s : Multiset ℂ ↦ (-1:ℂ)^a*s.sum) (powers a).symm)).trans
    (t.symm.trans (original L v u agrees m hm card))

end DimensionGrowth.Deligne
