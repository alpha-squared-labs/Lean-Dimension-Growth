/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalCorankOneShear
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! Stationarity after the rank-one shear fixes one nonzero or zero
product level. Along this level the entire tangential Gauss factor
depends only on the marked scalar. -/
public noncomputable section
open Matrix MvPolynomial Finset Module
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

@[expose] def scalarGauss (ψ : AddChar k ℂ) (M : Mat k N) (y : k) (v : Vec k N) :=
  ∑ x : Vec k N,ψ (y*quad M x+dot v x)

theorem scalarGauss_station (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (M : Mat k N) (sym : M.IsSymm) (y : k) (ny : y≠0) (v : Vec k N) :
    ‖scalarGauss ψ M y v‖≤residueSize k^((N:ℝ)-M.rank/2) ∧
      (v∉M.mulVecLin.range → scalarGauss ψ M y v=0) := by
  have sumEq : scalarGauss ψ M y v=phaseSum ψ Set.univ (fun x ↦ quad (y • M) x+dot v x) := by
    simp only [scalarGauss,phaseSum,Set.mem_univ,ite_true]
    refine sum_congr rfl fun x _ ↦ ?_
    change ψ (y*(x ⬝ᵥ (M*ᵥx))+_)=ψ ((x ⬝ᵥ ((y • M)*ᵥx))+_)
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [sumEq]
  have ker (x : Vec k N) : (y • M)*ᵥx=0 ↔ M*ᵥx=0 := by rw [smul_mulVec,smul_eq_zero_iff_right ny]
  have rank := Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ny)
  have bound := quadratic_rank_radical ψ nt odd (y • M) (sym.smul _) v
  have ic := endpointQuadratic_compatibility_iff M sym v
  by_cases valid : v∈M.mulVecLin.range
  · exact ⟨(bound.1 fun x hx ↦ ic.mpr valid x ((ker x).mp hx)).le.trans_eq (by rw [rank]),fun no ↦ (no valid).elim⟩
  have miss := mt ic.mp valid
  push Not at miss
  obtain ⟨x,hx,off⟩ := miss
  have van := bound.2 ⟨x,(ker x).mpr hx,off⟩
  exact ⟨van ▸ (norm_zero.le.trans (Real.rpow_nonneg (Nat.cast_nonneg _) _)),fun _ ↦ van⟩

theorem centred_factor {n : ℕ} (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N)
    (C : Poly k 4) (u : Vec k N) (ℓ : Dual k (Vec k 4))
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (ℓ t • u)+eval t C)
    (t : Vec k 4) (σ : k) (v : Vec k N) (l : Vec k 4) (ψ : AddChar k ℂ) :
    (∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot v x+dot l t))=
      scalarGauss ψ M (σ*t 0) (v+(σ*(t 0*ℓ t)) • u)*ψ (σ*eval t C+dot l t) := by
  rw [scalarGauss,sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [←AddChar.map_add_eq_mul,model]
  congr 1
  have dd (a b : Vec k N) : dot a b=a ⬝ᵥ b := rfl
  simp only [dd,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_comm u x]
  ring

omit [Fintype k] in
theorem station_level {M : Mat k N} (g : Dual k (Vec k N)) (ker : g.ker=M.mulVecLin.range)
    (u : Vec k N) (gu : g u=1) (v : Vec k N) (σ : k) (ns : σ≠0) (a : k) :
    v+(σ*a) • u∈M.mulVecLin.range ↔ a= -(g v)/σ := by
  rw [←ker]
  change g (v+(σ*a) • u)=0 ↔ _
  rw [map_add,map_smul,gu,smul_eq_mul,mul_one,eq_div_iff ns]
  constructor <;> intro h <;> linear_combination h

end DimensionGrowth.QuadricFourNormal
