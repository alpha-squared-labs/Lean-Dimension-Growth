/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryNormalSample
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Polynomial-size original integral data for both levels of the `Claim.largeTernaryBlock` flag.
One coordinate of the integral normal controls specialization of its kernel. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The integral input gives short bases of the exact tangent plane and
of the distinguished normal hyperplane simultaneously. The original
quotient and all its presented coefficients can have arbitrary height. -/
theorem largeTernary_integralFlag (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 5≤n) :
    ∃ D ≥ (1:ℝ),∀ (T : ℝ),2≤T → ∀ (m : ℕ),6≤m → ∀ (F : Poly K n),geoForm 3 F → largeCoefficients F T →
      ∀ (L : Vec K n →ₗ[K] Vec K (m+3)),Function.Surjective L → ∀ (M : Mat K m),M.IsSymm → M.det≠0 →
      ∀ (B : Fin m → Poly K 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly K 3),c.IsHomogeneous 3 →
      2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) →
      (∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x))) →
      let N := (LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
      let row := L.toMatrix'.row ((0:Fin 3).natAdd m)
      let H := (dotProductEquiv K (Fin n) row).ker
      ∃ (b : Basis (Fin (n-3)) K N.ker) (h : Basis (Fin (finrank K H)) K H) (v : Vec (𝓞 K) n) (j : Fin n),
        (∀ i,(b i : Vec K n)∈integralBox K n (T^D)) ∧ (∀ i,(h i : Vec K n)∈integralBox K n (T^D)) ∧
        (∀ i,integralWidth (v i:K) (T^D)) ∧ v j≠0 ∧ ((Ideal.span {v j}).absNorm:ℝ)≤T^D ∧
        ∃ a : K,a≠0 ∧ (fun i ↦ (v i:K))=a • row := by
  obtain ⟨C,A,cp,ap,frame⟩ := largeTernary_tangentIntegralFrame K n large
  obtain ⟨s,hs,first⟩ := constant_times_power_bound C A
  obtain ⟨g,hg,grad⟩ := gradientAt_box (K:=K) n
  let W := ((n+1:ℕ):ℝ)^finrank ℚ K*2^finrank ℚ K
  obtain ⟨t,ht,cap⟩ := constant_times_power_bound (g*W^2) (1+2*s)
  obtain ⟨p,hp,hyper⟩ := flagSmallPlaneBasis K n t
  let D := max s (max t p)
  refine ⟨D,hs.trans (le_max_left ..),?_⟩
  intro T big m hm F geo widths L onto M sym det B bh c ch rank form N row H
  have one : 1≤T := by linarith
  have pos := zero_lt_one.trans_le one
  have wt : coeffHeight F≤T := height_of_integralWidth _ one (fun i ↦ widths i.val i.property)
  obtain ⟨_,_,_,b,bs⟩ := frame m hm F geo L onto M sym det B bh c ch rank form
  have cost := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Height.mulHeight_pos _).le wt ap.le) cp.le).trans (first T big)
  have small (i) : (b i : Vec K n)∈integralBox K n (T^s) := ⟨(bs i).1,fun j w ↦ ((bs i).2 j w).trans cost⟩
  obtain ⟨u,a,na,scalar⟩ := largeTernary_normalGridPoint (by omega) geo.1 L onto M sym det B bh c ch form b
  let x := frameEmbedding b (quadraticGridPoint u)
  have bx : x∈integralBox K n (W*T^s) := sectionSample_box b (Real.rpow_nonneg pos.le _) small u
  have nnW : 0≤W := by dsimp [W];positivity
  have bg := grad F geo.1 pos.le (mul_nonneg nnW (Real.rpow_nonneg pos.le _)) widths x bx
  have top : g*T*(W*T^s)^2≤T^t := le_trans (le_of_eq ?_) (cap T big)
  case refine_1 =>
    rw [Real.rpow_add pos,Real.rpow_one,mul_comm (2:ℝ) s,Real.rpow_mul pos.le,Real.rpow_two]
    ring
  let v : Vec (𝓞 K) n := fun i ↦ ⟨gradientAt F x i,bg.1 i⟩
  have bound (i) : integralWidth (v i:K) (T^t) := ⟨(v i).property,fun w ↦ (bg.2 i w).trans top⟩
  have veq : (fun i ↦ (v i:K))=a • row := scalar
  obtain ⟨z,hz⟩ := onto (Pi.single ((0:Fin 3).natAdd m) 1)
  have rowValue : row ⬝ᵥ z=1 := (congrFun (L.toMatrix'_mulVec z) _).trans ((congrFun hz _).trans (Pi.single_eq_same ..))
  have nr : row≠0 := fun zero ↦ zero_ne_one (by simpa only [zero,zero_dotProduct] using rowValue)
  have nonzero : (fun i ↦ (v i:K))≠0 := veq ▸ smul_ne_zero na nr
  obtain ⟨j,entry⟩ := Function.ne_iff.mp nonzero
  have nv : v j≠0 := fun h ↦ entry (congrArg (fun z : 𝓞 K ↦ (z:K)) h)
  have ker : (dotProductEquiv K (Fin n) (fun i ↦ (v i:K))).ker=H := by
    ext z
    change (fun i ↦ (v i:K)) ⬝ᵥ z=0 ↔ row ⬝ᵥ z=0
    rw [veq,smul_dotProduct,smul_eq_mul,mul_eq_zero]
    simp [na]
  obtain ⟨h,bh⟩ := hyper T big H ((hyperplane_height_le_givenNormal H _ nonzero ker).trans
    (height_of_integralWidth _ (Real.one_le_rpow one (zero_le_one.trans ht)) bound))
  have sm := Real.rpow_le_rpow_of_exponent_le one (show s≤D from le_max_left ..)
  have tm := Real.rpow_le_rpow_of_exponent_le one (show t≤D from (le_max_left ..).trans (le_max_right ..))
  have pm := Real.rpow_le_rpow_of_exponent_le one (show p≤D from (le_max_right ..).trans (le_max_right ..))
  exact ⟨b,h,v,j,fun i ↦ ⟨(small i).1,fun j w ↦ ((small i).2 j w).trans sm⟩,
    fun i ↦ ⟨(bh i).1,fun j w ↦ ((bh i).2 j w).trans pm⟩,fun i ↦ ⟨(bound i).1,fun w ↦ ((bound i).2 w).trans tm⟩,
    nv,(norm_le_relativeWidth (Real.rpow_nonneg pos.le _) _ (bound j)).trans tm,a,na,veq⟩

end DimensionGrowth
