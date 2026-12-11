/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentrePhase
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The finite-field fixed-U estimate in a residue-field split frame.
The original shifted cubic is summed over every tangential variable,
with the two scalar normalizations of the correlation. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroCentreFixedUSum (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (U : k) (keep : k → Vec k 2 → Prop) : ℂ := by
  classical
  exact ((Fintype.card k:ℂ)^2)⁻¹ * ∑ ρ ∈ quadricZeroCentreRatios k,
    ∑ z ∈ Finset.univ.filter (keep ρ), ∑ x : Vec k N, ψ (quadricZeroCentrePairPhase M B C d v p l U ρ z x)

/-- Exact tangential orthogonality, including the full residual phase
at x=0 and the endpoint mask on the normal coordinates. -/
theorem quadricZeroCentre_fixedU_orthogonality [NeZero (2:k)] (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (U : k)
    (keep : k → Vec k 2 → Prop) :
    quadricZeroCentreFixedUSum M B C d v p l ψ U keep =
      ((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2) *
        quadricZeroCentreResidual (RingHom.id k) (quadricZeroCentreRestriction B) v
          (quadricZeroCentreShift M B d p) U (fun _ ↦ Function.Embedding.refl _) keep
          (fun ρ z ↦ ψ (quadricZeroCentrePairPhase M B C d v p l U ρ z 0)) := by
  classical
  let q : ℂ := Fintype.card k
  let Q := quadricZeroCentreRestriction B
  let D := quadricZeroCentreShift M B d p
  let g := quadricZeroCentrePairPhase M B C d v p l U
  let coeff (ρ : k) (z : Vec k 2) := v+U • D + (U/(ρ*(1-ρ))) • (fun i ↦ eval z (Q i))
  let T (ρ : k) := quadricZeroCentreBinarySlice Q v D U ρ (Function.Embedding.refl _) (keep ρ)
  have one (ρ : k) (on : ρ ∈ quadricZeroCentreRatios k) :
      (∑ z ∈ Finset.univ.filter (keep ρ), ∑ x, ψ (g ρ z x)) =
        q^N * ∑ z ∈ T ρ, ψ (g ρ z 0) := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp on).2
    have linear (z : Vec k 2) (x : Vec k N) :
        g ρ z x=dot (coeff ρ z) x+g ρ z 0 := quadricZeroCentre_pairPhase_linear M sym B hom C d v p l U ρ n0 n1 z x
    have fibre (z : Vec k 2) : (∑ x, ψ (g ρ z x)) =
        (if coeff ρ z=0 then q^N else 0) * ψ (g ρ z 0) := by
      calc
        _ = ∑ x : Vec k N, ψ (dot (coeff ρ z) x)*ψ (g ρ z 0) :=
          Finset.sum_congr rfl (fun x _ ↦ (congrArg ψ (linear z x)).trans (ψ.map_add_eq_mul ..))
        _ = _ := by rw [←Finset.sum_mul,sum_char_dot ψ hψ]
    rw [Finset.mul_sum,Finset.sum_filter]
    change _ = ∑ z ∈ (Finset.univ.filter (fun z : Vec k 2 ↦ keep ρ z ∧ coeff ρ z=0)), q^N*ψ (g ρ z 0)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases ok : keep ρ z <;> by_cases hit : coeff ρ z=0 <;> simp [fibre,ok,hit]
  change (q^2)⁻¹ * (∑ ρ ∈ quadricZeroCentreRatios k, ∑ z ∈ Finset.univ.filter (keep ρ), ∑ x, ψ (g ρ z x)) =
    (q^N / q^2) * ∑ ρ ∈ quadricZeroCentreRatios k, ∑ z ∈ T ρ, ψ (g ρ z 0)
  rw [Finset.sum_congr rfl one,←Finset.mul_sum,div_eq_inv_mul,mul_assoc]

/-- For a nonzero output and binary output rank at least two, the
normalized fixed-U row has absolute value at most 4 q^(N-1). -/
theorem quadricZeroCentre_fixedU_nonzero_bound [NeZero (2:k)] (hN : 1 ≤ N) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (U : k) (nu : U ≠ 0) (nz : v+U • quadricZeroCentreShift M B d p ≠ 0) (keep : k → Vec k 2 → Prop) :
    ‖quadricZeroCentreFixedUSum M B C d v p l ψ U keep‖ ≤ 4*(Fintype.card k:ℝ)^(N-1) := by
  let Q := quadricZeroCentreRestriction B
  let D := quadricZeroCentreShift M B d p
  let g (ρ : k) (z : Vec k 2) := ψ (quadricZeroCentrePairPhase M B C d v p l U ρ z 0)
  let q : ℝ := Fintype.card k
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have cap := quadricZeroCentre_residual_bound (RingHom.id k) Q (fun i ↦ homogeneous_linearPullback _ (hom i))
    rank v D U nu nz (fun _ ↦ Function.Embedding.refl _) keep g (fun ρ z ↦ (AddChar.norm_apply ..).le)
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ hψ U keep,
    norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ q^N/q^2*(4*q) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = 4*q^(N-1) := by
      rw [show q^N=q^(N-1)*q from by rw [←pow_succ,Nat.sub_add_cancel hN]]
      field_simp

/-- Summing over any selected nonzero scalars retains their actual
cardinality, also when it is bounded independently of the field. -/
theorem quadricZeroCentre_nonzero_scalar_family [NeZero (2:k)] (hN : 1 ≤ N) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (V : Finset k) (nonzero : ∀ U ∈ V, U ≠ 0 ∧ v+U • quadricZeroCentreShift M B d p ≠ 0)
    (keep : k → k → Vec k 2 → Prop) :
    ‖∑ U ∈ V, quadricZeroCentreFixedUSum M B C d v p l ψ U (keep U)‖ ≤
      V.card * (4*(Fintype.card k:ℝ)^(N-1)) := by
  calc
    _ ≤ ∑ U ∈ V, ‖quadricZeroCentreFixedUSum M B C d v p l ψ U (keep U)‖ := norm_sum_le ..
    _ ≤ ∑ _U ∈ V, 4*(Fintype.card k:ℝ)^(N-1) := Finset.sum_le_sum fun U hU ↦
      quadricZeroCentre_fixedU_nonzero_bound hN M sym B hom rank C d v p l ψ hψ U
        (nonzero U hU).1 (nonzero U hU).2 (keep U)
    _ = _ := by simp

end DimensionGrowth
