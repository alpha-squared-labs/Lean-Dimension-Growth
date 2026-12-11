/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeNonvertex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! Summation of all three types of genuine shifts at the two the count using smooth cubic slices scales,
using the same original finite real cutoff in the differencing inequality. -/

public noncomputable section
open NumberField MvPolynomial
open scoped SchwartzMap Classical
namespace DimensionGrowth

theorem smoothBlockCorrelation_scales {m : ℕ} {θ : ℝ} (scales : (8≤m ∧ θ=1/5) ∨ (m=9 ∧ θ=2/9)) :
    0≤θ ∧ 4≤(1-θ)*(1+(m:ℝ)/2) ∧ (1+θ)*((m:ℝ)/2+1)≤m := by
  rcases scales with ⟨large,rfl⟩|⟨rfl,rfl⟩
  · have eight : (8:ℝ)≤m := by exact_mod_cast large
    exact ⟨by norm_num,(smoothBlockNonopposite_scales m large).1,by linarith⟩
  · norm_num

theorem coprimeThree_of_largeResidue {k : Type} [Field k] [Fintype k] (large : 3<ringChar k) :
    Nat.Coprime 3 (ringChar k) :=
  ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
    large.not_ge (Nat.le_of_dvd (by decide) divides)).symm

/-- For every admissible set of actual differences, the normalized sum
of absolute finite autocorrelations is small, including rank zero. -/
theorem smoothBlock_correlationAverage (weil : Claim.smoothLeadingFormSum) (K : Type) [Field K] [NumberField K]
    (m s : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A E : ℝ) (hA : 1≤A) (hE : 0≤E) (θ : ℝ)
    (scales : (8≤m ∧ θ=1/5) ∨ (m=9 ∧ θ=2/9)) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(Module.finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → 3<ringChar (𝓞 K ⧸ Q) →
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 → 2≤θ*effective F →
      let F₀ := freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F
      F₀≠0 → singularCone (geometric F₀)⊆{0} →
      ∀ D : Finset (Vec (𝓞 K) (m+s)), (D:Set _)⊆shiftPool (K:=K) (m+s) P (A*B) →
      let red := fun x : Vec (𝓞 K) (m+s) ↦ (Ideal.Quotient.mk Q) ∘ x
      ∀ f : Vec (𝓞 K) (m+s) →₀ ℝ, (∀ x,f x=cutoffProduct b u t x*centeredReal F (red x)) →
      (∑ x∈f.support,(f x)^2)≤E*B^(m+s)/Q.absNorm →
      (∑ h∈D,|finiteShiftPair f f h|)/L^(m+s)≤C*B^(((m+s:ℕ):ℝ)-3-θ) := by
  obtain ⟨a,ap,nonopp⟩ := smoothBlockNonopposite_average weil K m s b u w hw A hA
  obtain ⟨o,op,B₁,opposite⟩ := smoothBlockOpposite_nonvertexAverage K m s b u w hw A hA θ scales
  obtain ⟨v,vo,vertexBound⟩ := vertexDisplacement_budget K (m+s) A hA
  have vp := zero_le_one.trans vo
  let n := m+s
  let d := Module.finrank ℚ K
  refine ⟨a+o+v*E,by positivity,max (max B₁ 1) ((2:ℝ)^d*A+1),?_⟩
  intro B high t ht scale outer L P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv prime F hom cost F₀ nz smooth D subset red f val diag
  have one := (le_max_right B₁ 1).trans ((le_max_left ..).trans high)
  have bp := zero_lt_one.trans_le one
  have tp := (smoothBlockCorrelation_scales scales).1
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have lpow := pow_pos lp n
  have qp : 0<(Q.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have hc := coprimeThree_of_largeResidue prime
  let cut (h : Vec (𝓞 K) n) := red h∈vertex F
  let V := D.filter cut
  let U := D.filter (fun h ↦ ¬cut h)
  have pool : (U:Set _)⊆shiftPool (K:=K) n P (A*B) := fun h hh ↦ subset (Finset.mem_filter.mp hh).1
  let N (h : Vec (𝓞 K) n) := ∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ F (red h) (red x)
  let O (h : Vec (𝓞 K) n) := ∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)
  have bN : (∑ h∈U,‖N h‖)/L^n≤a*B^((n:ℝ)-3-θ) :=
    nonopp B t θ ht one scale tp (smoothBlockCorrelation_scales scales).2.1 outer P Q small big ψ nontriv hc F hom nz smooth U pool
  have bO : (∑ h∈U,‖O h‖)/L^n≤o*B^((n:ℝ)-3-θ) :=
    opposite B ((le_max_left B₁ 1).trans ((le_max_left ..).trans high)) t ht scale outer P Q small big distinct ψ nontriv prime
      F hom smooth U pool (fun h hh ↦ (Finset.mem_filter.mp hh).2)
  obtain ⟨J,box,_⟩ := cutoffGrid (K:=K) n one hA
  have finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite :=
    J.finite_toSet.subset (fun x ne ↦ (box x).mpr (outer n x ne))
  have physical (h : Vec (𝓞 K) n) : |finiteShiftPair f f h|≤‖N h‖+‖O h‖ := by
    have eq := finiteCutoff_centered_physicalSplit b u w (fun z ↦ (hw z).1) t ht finite Q F ψ nontriv f val h
    calc _ = ‖(finiteShiftPair f f h:ℂ)‖ := by simp
         _ = ‖N h+O h‖ := congrArg norm eq
         _ ≤ _ := norm_add_le .. 
  have off : (∑ h∈U,|finiteShiftPair f f h|)/L^n≤(a+o)*B^((n:ℝ)-3-θ) := calc
    _ ≤ (∑ h∈U,(‖N h‖+‖O h‖))/L^n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h _ ↦ physical h)) lpow.le
    _ ≤ _ := by rw [Finset.sum_add_distrib,add_div,add_mul];exact add_le_add bN bO
  have room : 2^d*A<B := by linarith [(le_max_right (max B₁ 1) ((2:ℝ)^d*A+1)).trans high]
  obtain ⟨cop,width,_,_,_,apart⟩ := twoPrime_dyadic_scales bp small big distinct.symm room
  have raw := (vertexBound P Q small.1 cop B L one (Real.one_le_rpow one tp) width apart D F f (fun h hh i ↦
    ⟨(subset hh).1 i,(subset hh).2.1 i,(subset hh).2.2 i⟩)).2
  have save : B^(3+θ)≤(Q.absNorm:ℝ)*L^(effective F) := calc
    _ = B^(1+θ)*B^(2:ℝ) := by rw [←Real.rpow_add bp];congr 1;ring
    _ ≤ (Q.absNorm:ℝ)*B^(θ*(effective F:ℝ)) := mul_le_mul big.2.2.1
      (Real.rpow_le_rpow_of_exponent_le one cost) (Real.rpow_nonneg bp.le _) qp.le
    _ = _ := by rw [Real.rpow_mul bp.le,Real.rpow_natCast]
  have on : (∑ h∈V,|finiteShiftPair f f h|)/L^n≤v*E*B^((n:ℝ)-3-θ) := calc
    _ ≤ v*(∑ x∈f.support,(f x)^2)/L^(effective F) := raw
    _ ≤ v*(E*B^n/Q.absNorm)/L^(effective F) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left diag vp) (pow_nonneg lp.le _)
    _ = (v*E)*B^n/((Q.absNorm:ℝ)*L^(effective F)) := by ring
    _ ≤ (v*E)*B^n/B^(3+θ) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos bp _) save
    _ = v*E*B^((n:ℝ)-3-θ) := by
      rw [mul_div_assoc,←Real.rpow_natCast B n,←Real.rpow_sub bp];congr 2;ring
  have split : (∑ h∈V,|finiteShiftPair f f h|)+(∑ h∈U,|finiteShiftPair f f h|)=∑ h∈D,|finiteShiftPair f f h| :=
    Finset.sum_filter_add_sum_filter_not D cut _
  rw [←split,add_div]
  exact (add_le_add on off).trans_eq (by ring)

end DimensionGrowth
