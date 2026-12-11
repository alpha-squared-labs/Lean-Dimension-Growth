/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalPlaneZeroCentrePair
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import Mathlib.Combinatorics.Nullstellensatz

/-! Cubic oscillation on the residual binary coordinates of a rational
single-line base plane. Translation along an original-field direction
with nonzero cubic coefficient gives a uniform half power for every
linear twist. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre
variable {k : Type} [Field k] [Fintype k]
variable [NeZero (2:k)] [NeZero (3:k)]

/-- Every rational line parallel to a direction where the cubic is
nonzero has the same invertible leading coefficient, for every twist. -/
theorem binaryResidual_weil (P : Poly k 2) (hom : P.IsHomogeneous 3)
    (v : Vec k 2) (nv : eval v P≠0) (σ : k) (ns : σ≠0) (l : Vec k 2) (c : k)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3) :
    ‖∑ z : Vec k 2,ψ (σ*eval z P+dot l z+c)‖≤2*residueSize k*Real.sqrt (residueSize k) := by
  let q := residueSize k
  let g (z : Vec k 2) := ψ (σ*eval z P+dot l z+c)
  have estimate (z : Vec k 2) : ‖∑ t : k,g (z+t • v)‖≤2*Real.sqrt q := by
    let A := σ*eval v P
    let B := σ*(z ⬝ᵥ gradientAt P v)
    let C := σ*(v ⬝ᵥ gradientAt P z)+dot l v
    let D := σ*eval z P+dot l z+c
    have value (t : k) : g (z+t • v)=ψ (cubicValue A B C D t) := by
      have eq := cubic_add_polars hom z (t • v)
      simp only [hom.eval_smul,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
      change eval (z+t • v) P=eval z P+t^3*eval v P+(t • v) ⬝ᵥ gradientAt P z+z ⬝ᵥ (t^2 • gradientAt P v) at eq
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
      change ψ (σ*eval (z+t • v) P+l ⬝ᵥ (z+t • v)+c)=_
      rw [eq,dotProduct_add,dotProduct_smul,smul_eq_mul]
      congr 1
      dsimp only [cubicValue,A,B,C,D]
      change _=σ*eval v P*t^3+σ*(z ⬝ᵥ gradientAt P v)*t^2+
        (σ*(v ⬝ᵥ gradientAt P z)+l ⬝ᵥ v)*t+(σ*eval z P+l ⬝ᵥ z+c)
      ring
    simp_rw [value]
    exact cubicCharacterSum_bound ψ nt p3 A B C D (mul_ne_zero ns nv)
  have total : (Fintype.card k:ℂ)*(∑ z,g z)=∑ z : Vec k 2,∑ t : k,g (z+t • v) := by
    rw [Finset.sum_comm]
    have tr (t : k) : (∑ z : Vec k 2,g (z+t • v))=∑ z,g z := Equiv.sum_comp (Equiv.addRight _) _
    simp_rw [tr];simp
  have Q : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have all : q*‖∑ z,g z‖≤q^2*(2*Real.sqrt q) := by
    rw [show q=‖(Fintype.card k:ℂ)‖ by simp [q,residueSize],←norm_mul,total]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _z : Vec k 2,2*Real.sqrt q := Finset.sum_le_sum fun z _ ↦ estimate z
      _ = _ := by simp [Vec,q,residueSize]
  apply (le_of_mul_le_mul_left ?_ Q : ‖∑ z,g z‖≤2*q*Real.sqrt q)
  exact all.trans_eq (by ring)

omit [NeZero (2:k)] [NeZero (3:k)] in
/-- Good residue fields have a rational direction witnessing every
nonzero homogeneous binary cubic. -/
theorem binaryResidual_direction (P : Poly k 2) (hom : P.IsHomogeneous 3) (nz : P≠0)
    (size : 3<Fintype.card k) : ∃ v : Vec k 2,eval v P≠0 := by
  obtain ⟨a,ha,bound⟩ := P.support.exists_max_image (fun d ↦ d.degree) (support_nonempty.mpr nz)
  have deg : P.totalDegree=a.degree := le_antisymm (Finset.sup_le fun b hb ↦ bound b hb) (le_totalDegree ha)
  have cap := hom.totalDegree_le
  obtain ⟨v,_,nv⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P a (mem_support_iff.mp ha) deg
    (fun _ ↦ (Finset.univ:Finset k)) (fun i ↦ by rw [Finset.card_univ]; have := Finsupp.le_degree i a;omega)
  exact ⟨v,nv⟩

end DimensionGrowth.RationalPlaneZeroCentre
