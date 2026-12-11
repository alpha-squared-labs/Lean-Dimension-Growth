/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleRowSelection
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCoordinateGraph
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata

/-! Original exponential sums over extensions of a field of definition
of the parameter, computed by the canonical rows of its signed graph. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {k E L : Type} [Field k] [Fintype k] [Field E] [Field L] [Fintype L]
    [Algebra k E] [Algebra k L] [Algebra E L] [Algebra E (Alg k)] [IsScalarTower k E (Alg k)]
    [IsGalois E (Alg k)] {p n b : ℕ} (A : Phase k p n) (desc : A.definedOver) (size : A.bounded b)
    (z : Vec E p) (j : L →ₐ[k] Alg k) (overE : ∀ c : E, j (algebraMap E L c) = algebraMap E (Alg k) c)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "t" => extendVec (algebraMap E (Alg k)) z
local notation "G" => graph (A.domain (t)) (A.value (t)) (A.unit (t))
local notation "rows" => canonicalSupportRows E (G) ((n+2)+1)
local notation "P₀" => (X ((0 : Fin 2).natAdd n) : Poly E (n+2))
local notation "Q₀" => (X ((1 : Fin 2).natAdd n) : Poly E (n+2))

include desc size overE odd in
/-- Equations already vanishing on the graph may be imposed before
applying the arithmetic rows, including the ideal of its entire closure. -/
theorem arithmeticGraphRows_extensionSum_of_ideal (I : Ideal (Poly E (n+2)))
    (vanish : I ≤ (vanishingIdeal (Alg k) (G)).comap (MvPolynomial.map (algebraMap E (Alg k)))) :
    extensionSum A j ψ (extendVec (algebraMap E L) z) = polynomialRowsProjectedCount j (P₀) (Q₀) ψ I (rows) := by
  classical
  let w := extendVec (algebraMap E L) z
  let B := phaseCoordinateGraph A
  let v : L →ₐ[E] Alg k := { j.toRingHom with commutes' := overE }
  have same : extendVec j.toRingHom w = (t) := funext fun i ↦ overE (z i)
  obtain ⟨c,bc⟩ := phaseCoordinateGraph_bounded A size
  have values (x : {y : Vec L (n+2) // extendVec j.toRingHom y ∈ B.domain (extendVec j.toRingHom w)}) :
      j (aeval x.val (P₀)) = B.value (extendVec j.toRingHom w) (extendVec j.toRingHom x.val) ∧
      j (aeval x.val (Q₀)) = B.unit (extendVec j.toRingHom w) (extendVec j.toRingHom x.val) := by
    simp only [aeval_X]
    exact ⟨rfl,rfl⟩
  rw [phaseCoordinateGraph_sum A desc j w ψ,extensionSum_projectedValueAt j (P₀) (Q₀) ψ B
    (phaseCoordinateGraph_definedOver A desc) w odd bc values,polynomialRowsProjectedCount_sum]
  apply Finset.sum_congr rfl
  intro x _
  have stable := parameterGraph_stable_of_coordinates A desc (t) z rfl
  have cx := complexity_nullary (A.geometricFibre (t)) (A.geometricFibre_bounded size (t))
  have mem := canonicalRows_pointTest (G) ⟨_,cx⟩ stable v x
  apply if_congr _ rfl rfl
  rw [same]
  change extendVec j.toRingHom x ∈ (G) ↔ _
  refine ⟨fun hx ↦ ⟨fun f hf ↦ ?_,?_,mem.mpr hx⟩,fun h ↦ mem.mp h.2.2⟩
  · apply v.injective
    rw [map_zero]
    exact (MvPolynomial.comp_aeval_apply x v f).trans
      ((eval₂_eq_eval_map (algebraMap E (Alg k)) (extendVec v.toRingHom x) f).trans
        ((mem_vanishingIdeal_iff.mp (vanish hf)) _ hx))
  · intro zero
    have non := unit_nonzero (A.geometricFibre (t)) (A.geometricFibre_bounded size (t)) _ hx
    apply non
    simpa [coordinate,extendVec] using (congrArg j zero).trans (map_zero j)

include desc size overE odd in
/-- Starting on the ambient affine space gives the same sum for every
constructible fibre, including the empty one. -/
theorem arithmeticGraphRows_extensionSum :
    extensionSum A j ψ (extendVec (algebraMap E L) z) = polynomialRowsProjectedCount j (P₀) (Q₀) ψ ⊥ (rows) :=
  arithmeticGraphRows_extensionSum_of_ideal A desc size z j overE ψ odd ⊥ bot_le

end DimensionGrowth.Deligne
