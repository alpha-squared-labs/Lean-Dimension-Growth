/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.WeightedAffineSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.WeightedAffineCutoff
public import DimensionGrowth.Sharp.HigherDegrees
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
import Mathlib.Tactic

public import DimensionGrowth.Sharp.HigherCut
public import DimensionGrowth.Sharp.StrictBudget
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices


import Mathlib.Tactic

/-! Exact endpoint. Adapted from WeightedAffineCutoff. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

theorem highDilation (K : Type) [Field K] [NumberField K] :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (B : ℝ), 2 ≤ B → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      smoothTop f → B ≤ weightedCoefficientHeight g B → ∃ (l : K) (nl : l ≠ 0) (a : Vec K 3),
        s*B^(39/10:ℝ) ≤ coeffHeight (affineCubicClosure f l a) ∧
        ∀ x ∈ integralBox K 3 B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  classical
  let ξ := (1/40:ℝ)
  obtain ⟨T,V,hV,specialize⟩ := weightedAffine_specialization K 3 (ξ := ξ) (by norm_num [ξ]) (by norm_num [ξ])
  let seed (t : ℤ) (i : Fin 3) := t^(4^i.val)
  obtain ⟨M,hM,choose⟩ := dilationPoint_box_scale K (T.image seed)
  have vp := zero_lt_one.trans_le hV
  refine ⟨M,hM,V⁻¹,inv_pos.mpr vp,?_⟩
  intro g B hB deg f smooth high
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have same := support_map_of_injective g (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  have degree : f.totalDegree = 3 := by simpa only [f,totalDegree,same] using deg
  obtain ⟨l,nl,scale,_,points⟩ := choose B hB
  obtain ⟨t,ht,retain⟩ := specialize f (l:K) degree (smoothTernaryTop_geo degree smooth).irreducible.ne_zero nl
  let a : Vec K 3 := powerCurve 4 (t:K)
  have coords : (fun i ↦ (seed t i:K)) = a := funext fun i ↦ by simp only [seed,a,powerCurve,Int.cast_pow]
  refine ⟨l,nl,a,?_,fun x hx ↦ coords ▸ points _ (Finset.mem_image_of_mem seed ht) x hx⟩
  let Y := dilationCoefficientPair f (l:K) (fun e : g.support ↦ e.val)
  have pair : B^4 ≤ Height.mulHeight Y := calc
    B^4 = B^3*B := pow_succ B 3
    _ ≤ B^3*weightedCoefficientHeight g B := mul_le_mul_of_nonneg_left high (pow_nonneg bp.le _)
    _ ≤ _ := weightedCoefficientHeight_dilation g deg B unit l scale
  have exponent : (39/10:ℝ) ≤ 4*(1-ξ) := by dsimp [ξ]; linarith
  have bound := retain g.support (fun e ↦ e.val) (fun e ↦ same.symm ▸ e.property)
  have le : B^(39/10:ℝ) ≤ V*coeffHeight (affineCubicClosure f (l:K) a) := calc
    _ ≤ B^(4*(1-ξ)) := Real.rpow_le_rpow_of_exponent_le unit exponent
    _ = (B^4)^(1-ξ) := by rw [Real.rpow_mul bp.le,Real.rpow_ofNat]
    _ ≤ (Height.mulHeight Y)^(1-ξ) := Real.rpow_le_rpow (pow_nonneg bp.le _) pair (by norm_num [ξ])
    _ ≤ _ := bound
  calc
    _ ≤ V⁻¹*(V*coeffHeight (affineCubicClosure f (l:K) a)) := mul_le_mul_of_nonneg_left le (inv_nonneg.mpr vp.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ vp.ne',one_mul]

theorem weighted (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (B : ℝ), 2 ≤ B → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      smoothTop f → B ≤ weightedCoefficientHeight g B → CardBound (zeroBox f B) (C*B) := by
  obtain ⟨M,hM,s,hs,model⟩ := highDilation K
  have root : Real.sqrt 3/2+(39/10)*(-1/(6*Real.sqrt 3)) ≤ 494/1000 := by
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have lower : 1732/1000 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    field_simp
    nlinarith
  obtain ⟨D,hD,cut⟩ := auxiliaryDegree_of_heightExponent K aux M s (39/10) (494/1000) (1/200)
    hM hs (by norm_num) (by norm_num) root
  let ρ : ℝ := 1/1000
  have pos : 0 < ρ := by norm_num [ρ]
  have dp' := hD
  let d : ℕ := 3
  have hd : 3 ≤ d := le_rfl
  have dp : 0 < (d:ℝ) := by norm_num [d]
  obtain ⟨L,lp,lines⟩ := fixedDegreeAffineSurface_repeatedLines K d hd
  obtain ⟨A,ap,curves⟩ := Result.sharpStrictCurveBudget K (D*d) ρ (mul_pos dp' dp) pos
  refine ⟨L+D*d*d+A,by positivity,?_⟩
  intro g B hB deg f smooth high
  have degree : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  obtain ⟨l,nl,a,height,points⟩ := model g B hB deg smooth high
  have geo := affineCubicClosure_geo degree smooth l nl a
  obtain ⟨m,P,hm,hom,proper,van⟩ := cut _ B geo hB height
  have vanishes (x) (hx : x ∈ zeroBox f B) : eval (dilationVector a x l) P = 0 := by
    apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
    exact (affineCubicClosure_point f degree l a x).trans (by rw [hx.2,mul_zero])
  obtain ⟨H,homH,pr,hit⟩ := affineCut_pullback nl hom proper vanishes
  let F := affineCubicClosure f 1 0
  have top := smoothTernaryTop_geo degree smooth
  have geo : geoForm d F := affineCubicClosure_geo degree smooth 1 one_ne_zero 0
  have boundary : freezeTrailing (0 : Vec K 1) F = homogeneousComponent d f := by
    simp only [F,d,affineCubicClosure_boundary,one_pow,map_one,one_mul]
  have many := lines F geo.1 geo.irreducible (boundary ▸ top) B hB
  have prop : ¬ F ∣ H := pr
  have hm : (m:ℝ) ≤ D*B^(1/2-ρ) := by
    rw [show 1/2-ρ = 494/1000+1/200 by norm_num [ρ]];exact hm
  obtain ⟨r,I,δ,budget,prime,pos,degreeC,inside,parts⟩ := surfaceSection_curveFamily geo (by omega) homH prop
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let U := B^(1/2-ρ)
  have total : (∑ i, (δ i:ℝ)) ≤ D*d*U := calc
    _ ≤ (m:ℝ)*d := by exact_mod_cast budget
    _ ≤ D*d*U := (mul_le_mul_of_nonneg_right hm dp.le).trans_eq (by dsimp [U]; ring)
  have terms : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := calc
    _ = ∑ _ : Fin r, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
  have small : (r:ℝ)*d ≤ D*d*d*B := by
    have uv : U ≤ B := (Real.rpow_le_rpow_of_exponent_le bOne (show 1/2-ρ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right ((terms.trans total).trans
      (mul_le_mul_of_nonneg_left uv (mul_nonneg dp'.le dp.le))) dp.le).trans_eq (by ring)
  have linear := (affineLinearExceptions_of_degree F geo.1 (by omega) B r I δ prime degreeC inside).weaken small
  have nonlinear := curves B hB r I δ prime degreeC total
  have allPts := (many.union linear).union nonlinear
  apply (allPts.subset ?_).weaken (by ring_nf; rfl)
  intro x hx
  by_cases repeatPt : x∈repeatedAffineLinePoints F B
  · exact Or.inl (Or.inl repeatPt)
  have nz : Fin.snoc (α := fun _ ↦ K) x 1≠0 := fun h ↦ (one_ne_zero : (1:K)≠0)
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun h (Fin.last 3))
  have fx : eval (Fin.snoc x 1) F = 0 := by
    simpa only [F,dilationVector,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul,hx.2] using
      affineCubicClosure_point f degree 1 0 x
  obtain ⟨i,hit⟩ := parts _ nz fx (hit x hx)
  by_cases high : 2≤δ i
  · exact Or.inr ⟨hx.1,i,high,hit⟩
  · exact Or.inl (Or.inr ⟨hx.1,repeatPt,i,by have := pos i; omega,hit⟩)


end DimensionGrowth.SharpCut
