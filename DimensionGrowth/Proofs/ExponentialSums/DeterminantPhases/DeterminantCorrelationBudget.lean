/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation

/-! Sum the fixed displacement-frequency table of the determinant and hyperplane-section counts on the
original number-field lattice, including the actual dual frequencies.
The same argument applies to any fixed table at an admissible scale. -/

public noncomputable section
open NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- On a finite set of shifts the complete Fourier coefficients may be
majorized by any function satisfying the table there. The bound is
uniform in the ideals, reduced function, shifts and geometric supports. -/
theorem fixedTable_correlationAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (table : List (ℝ × ℕ))
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (realWeight : ∀ z,w z=(u z:ℂ)) (M : ℝ) (mo : 1≤M) :
    ∃ C ≥ (0:ℝ), ∀ (θ : ℝ), 0<θ → θ<1 →
      (∀ a∈table,(1+θ)*a.1-θ*a.2≤(n:ℝ)-3-θ) →
      ∀ (B t : ℝ), 0<t → 2≤B → 2^(finrank ℚ K)*M<B → t^(finrank ℚ K)=B →
      let L := B^θ
      let weight (x : Vec (𝓞 K) n) := ∏ i,∏ j,u ((b.equivFun (x i) j:ℝ)/t)
      (Function.support weight).Finite →
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∀ (g : Vec (𝓞 K ⧸ Q) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ),
          let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk Q ∘ x
          (∀ x,f x=weight x*g (red x)) →
          ∀ (H : Finset (Vec (𝓞 K) n)), (∀ h∈H,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
          ∀ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table d M →
            (∀ h∈H,∀ l,‖correlationFT ψ (fun x ↦ (g x:ℂ)) (red h) l‖≤‖V (Fin.append (red h) l)‖) →
            (∑ h∈H,|finiteShiftPair f f h|)/L^n≤C*B^((n:ℝ)-3-θ) := by
  obtain ⟨C,cp,kernel⟩ := fixedTable_kernelAverage budget K n d table b w M mo
  refine ⟨C,cp,?_⟩
  intro θ tp smallTheta exps B t ht two room vol L weight finite P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nt g f red val H shifts V tableV dominates
  obtain ⟨f',val',identity⟩ := finiteCutoffCorrelation b u w realWeight Q g t ht finite
  have eq : f'=f := Finsupp.ext (fun x ↦ (val' x).trans (val x).symm)
  subst f'
  let G (h x : Vec (𝓞 K ⧸ Q) n) := (g (x+h):ℂ)*(g x:ℂ)
  have phys (h) := congrArg norm (identity h)
  simp only [Complex.norm_real,Real.norm_eq_abs] at phys
  change (∑ h∈H,|∑ x∈f.support,f (x+h)*f x|)/L^n≤_
  simp_rw [phys]
  exact kernel θ tp smallTheta exps B t ht two room vol P Q small big distinct
    ψ nt G H shifts V tableV dominates

end DimensionGrowth
