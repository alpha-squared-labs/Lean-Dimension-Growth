/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankBudgets
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockShiftGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual nonvertex opposite-scalar correlations in the count using smooth cubic slices, averaged
over the original short difference set and normalized by the shift scale. -/

public noncomputable section
open NumberField MvPolynomial Filter
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- For a single positive Hessian rank, the original normalized sum meets
the common correlation budget under the appropriate exponent inequality. -/
theorem smoothBlockOpposite_rankAverage (K : Type) [Field K] [NumberField K] (m s r : ℕ)
    (hm : 1≤m) (pos : 1≤r) (fits : r≤m+s)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (hA : 1≤A) (θ : ℝ) (θpos : 0<θ)
    (lowBudget : r≤2 → 1≤θ*((m:ℝ)-r)) (highBudget : 3≤r → 2≤θ*m+(1-3*θ)*r/2) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(Module.finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → 3<ringChar (𝓞 K ⧸ Q) →
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 → singularCone (geometric (freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F))⊆{0} →
      ∀ D : Finset (Vec (𝓞 K) (m+s)), (D:Set _)⊆shiftPool (K:=K) (m+s) P (A*B) →
      let red := fun x : Vec (𝓞 K) (m+s) ↦ (Ideal.Quotient.mk Q) ∘ x
      (∀ h∈D,(hessian F (red h)).rank=r) →
      (∑ h∈D,‖∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)‖)/L^(m+s)
        ≤C*B^(((m+s:ℕ):ℝ)-3-θ) := by
  let n := m+s
  have nz : 1≤n := by dsimp only [n];omega
  have le : r≤n := fits
  obtain ⟨H,ho,B₁,shift⟩ := smoothBlock_rankShiftCount K m s r hm A hA
  obtain ⟨c₁,p₁,low⟩ := smoothBlockOpposite_lowRank K n nz A hA
  obtain ⟨c₂,p₂,high⟩ := smoothBlockOpposite_highRank K n r (n-r) (by omega) b u w hw A hA
  let p := if r≤2 then n-1 else n-r
  let e := if r≤2 then (0:ℝ) else (r:ℝ)/2
  have ep : 0≤e := by dsimp only [e];split <;> positivity
  let c := max c₁ c₂
  have cp : 0≤c := p₁.trans (le_max_left ..)
  have hp := zero_le_one.trans ho
  let a := (2:ℝ)^Module.finrank ℚ K*A
  obtain ⟨B₂,room⟩ := eventually_atTop.mp ((tendsto_rpow_atTop θpos).eventually_gt_atTop a)
  refine ⟨H*c*(2:ℝ)^e,by positivity,max 1 (max B₁ B₂),?_⟩
  intro B large t ht scale outer L P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv prime F hom smooth D subset red ranks
  let k := 𝓞 K ⧸ Q
  let q : ℝ := Q.absNorm
  obtain ⟨one,level₁,level₂⟩ := (and_congr_right fun _ ↦ max_le_iff).mp (max_le_iff.mp large)
  have bp := zero_lt_one.trans_le one
  have apart : (2:ℝ)^Module.finrank ℚ K*(A*B)<q := calc
    _ = a*B := (mul_assoc ..).symm
    _ < B^θ*B := mul_lt_mul_of_pos_right (room B level₂) bp
    _ = B^(1+θ) := by rw [add_comm (1:ℝ),Real.rpow_add_one bp.ne']
    _ ≤ _ := big.2.2.1
  have bq : B≤q := ((Real.rpow_one B).ge.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith : 1≤1+θ))).trans big.2.2.1
  have char (j : ℕ) (jp : 0<j) (jl : j≤3) : (j:k)≠0 := fun zero ↦
    (jl.trans_lt prime).not_ge (Nat.le_of_dvd jp ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using char 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using char 3 (by decide) (by decide)⟩
  let ι := algebraMap k (Alg k)
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))
  have three : (3:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))
  have card := shift B level₁ θ θpos.le P Q small big distinct F hom smooth two three D subset (fun h hh ↦ (ranks h hh).le)
  let Y (h : Vec (𝓞 K) n) := ‖∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)‖
  have each (h) (hh : h∈D) : Y h≤c*B^p*(q^e/q) := by
    by_cases lo : r≤2
    · have gr : 0<(hessian (geometric F) (extendVec ι (red h))).rank := by
        rw [geometricHessian_rank,ranks h hh];omega
      obtain ⟨unit,box⟩ := shiftProduct_unit_width b u w hw t ht h (A*B) (outer n)
      have bound := (low B one Q apart F hom h gr _ unit box).2
      simp only [p,e,lo,ite_true,Real.rpow_zero]
      change Y h≤c*B^(n-1)*(1/q)
      calc Y h ≤ c₁*B^(n-1)/q := bound
           _ ≤ c*B^(n-1)/q := by
             have qp := bp.trans_le bq
             gcongr
             exact le_max_left .. 
           _ = _ := by ring
    · have result := (high Q big.1 B t ht one bq scale outer ψ nontriv (by omega) F hom h (ranks h hh)).2
      simp only [p,e,lo,ite_false]
      apply result.trans
      have qp := bp.trans_le bq
      gcongr
      exact le_max_right ..
  have bound := oppositeRank_exponent (m:=m) nz le θpos.le
  have exponent : (p:ℝ)+(1+θ)*(e-1)-θ*((m-r:ℕ):ℝ)≤(n:ℝ)-3-θ := by
    by_cases lo : r≤2
    · simpa only [p,e,lo,ite_true] using bound.1 (lowBudget lo)
    · simpa only [p,e,lo,ite_false] using bound.2 (highBudget (by omega))
  exact oppositeRank_primeBudget (n:=n) (p:=p) (j:=m-r) (by dsimp only [n];omega) D Y one
    big.2.2.1 big.2.2.2 ep hp cp card each exponent

end DimensionGrowth
