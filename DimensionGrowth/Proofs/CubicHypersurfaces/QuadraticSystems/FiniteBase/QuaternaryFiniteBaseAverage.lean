/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteStableFrame
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The `Claim.finiteFourNormalBase` nonopposite contribution on the original number-field lattice
at the 4/5 and 6/5 prime windows. A stable geometric free plane is sufficient
at the large prime. -/

public noncomputable section
open NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- All displacements of an arbitrary subset of the original shift box,
including reduced vertex directions, satisfy the nonopposite mean. -/
theorem quaternaryFiniteBase_nonoppositeAverage
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 4≤f) (hi : f≤10) (fit : f+4≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) :
    ∃ (c T : ℝ) (p : ℕ),0≤c ∧ ∀ B≥T, ∀ t : ℝ,∀ ht : 0<t,t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)),I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k],p<ringChar k → ∀ F : Poly k n,quaternaryFiniteGroundFrame f F → ∀ ψ : AddChar k ℂ, ψ≠1 →
        let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
        ∀ D : Finset (Vec (𝓞 K) n),(∀ h∈D,∀ i,h i∈I ∧ integralWidth (h i:K) B) →
        (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x *
          nonoppositePhysicalKernel ψ F (red h) (red x)‖)/(B^(1/5:ℝ))^n≤c*B^((n:ℝ)-16/5) := by
  let table := quotientFrequencyTable (n-(f+4)) (quaternaryFiniteBaseTable f)
  obtain ⟨d,p,C,_,test,rows₀⟩ := quaternaryFiniteBase_originalRows f n lo hi fit endpoint top
  let M := max 1 C
  have mo : 1≤M := le_max_left ..
  obtain ⟨c,pos,average⟩ := fixedTable_kernelAverage budget K n d table basis w M mo
  refine ⟨c,max 2 ((2:ℝ)^finrank ℚ K*M+1),p,pos,?_⟩
  intro B large t ht vol I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ high F frame ψ nt red D pool
  have two : 2≤B := (le_max_left ..).trans large
  have room : (2:ℝ)^finrank ℚ K*M<B := by linarith [(le_max_right (2:ℝ) ((2:ℝ)^finrank ℚ K*M+1)).trans large]
  let V (z : Vec k (n+n)) := scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  obtain ⟨U,sets,point⟩ := rows₀ k high F frame ψ nt
  have tableM : rows V table d M := by
    refine ⟨U,sets,?_⟩
    intro z
    obtain ⟨a,mem,inside,bound⟩ := point z
    exact ⟨a,mem,inside,bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have ft (h l : Vec k n) : singleFT ψ (nonoppositePhysicalKernel ψ F h) l=V (Fin.append h l) := by
    simp only [V,show front (Fin.append h l)=h from funext (Fin.append_left h l),
      show back (Fin.append h l)=l from funext (Fin.append_right h l),scalarPiece_nonopposite_physical]
  have bound := average (1/5) (by norm_num) (by norm_num) test B t ht two room vol I J
    (by norm_num;exact small) (by norm_num;exact big) apart ψ nt (nonoppositePhysicalKernel ψ F) D
    (fun h hh i ↦ ⟨(pool h hh i).1,(pool h hh i).2.1,fun v ↦
      ((pool h hh i).2.2 v).trans (le_mul_of_one_le_left (by linarith) mo)⟩) V tableM (fun h _ l ↦ (congrArg norm (ft (red h) l)).le)
  simpa only [show (n:ℝ)-3-1/5=(n:ℝ)-16/5 by ring] using bound

/-- At eight or more outputs, and also away from a ramified residual base
direction at smaller widths, the large prime only needs the geometric model. -/
theorem quaternaryFiniteBase_stableAverage
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 4≤f) (hi : f≤10) (fit : f+4≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) :
    ∃ (c T : ℝ) (p : ℕ),0≤c ∧ ∀ B≥T, ∀ t : ℝ,∀ ht : 0<t,t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)),I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k],p<ringChar k → ∀ F : Poly k n,geoForm 3 F →
        geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite ∧ (8≤f ∨ ¬ramifiedResidualBase M)) →
        ∀ ψ : AddChar k ℂ,ψ≠1 →
        let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
        ∀ D : Finset (Vec (𝓞 K) n),(∀ h∈D,∀ i,h i∈I ∧ integralWidth (h i:K) B) →
        (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x *
          nonoppositePhysicalKernel ψ F (red h) (red x)‖)/(B^(1/5:ℝ))^n≤c*B^((n:ℝ)-16/5) := by
  obtain ⟨c,T,p,pos,estimate⟩ := quaternaryFiniteBase_nonoppositeAverage endpoint top budget K f n lo hi fit basis w
  refine ⟨c,T,max p 3,pos,?_⟩
  intro B large t ht vol I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ high F geo model
  exact estimate B large t ht vol I J small big apart ((le_max_left ..).trans_lt high) F
    (quaternaryFinite_groundFrame_of_stable ((le_max_right ..).trans_lt high) geo model)

end DimensionGrowth
