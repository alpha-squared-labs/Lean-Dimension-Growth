/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import Mathlib.Tactic

public import DimensionGrowth.Sharp.VertexLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexSubspaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! Keep m coordinates, even if the effective rank k is smaller.
The last m+1-k minima may all be used in bounding the last
minimum of the subspace that is actually removed. -/
@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

theorem vertexRank {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (h : (U : Set _) = vertex F) :
    effective F + finrank K U = n := by
  have eq := SetLike.coe_injective (h.trans (vertex_kernel_rank F).1)
  rw [eq]
  exact (vertex_kernel_rank F).2

theorem vertexHeightByRank (K : Type) [Field K] [NumberField K] (n δ r : ℕ) (hd : 1 ≤ δ) :
    ∃ C ≥ (1:ℝ), ∀ F : Poly K n, F.IsHomogeneous δ → effective F ≤ r →
      ∃ U : Submodule K (Vec K n), (U : Set (Vec K n)) = vertex F ∧
        planeHeight U ≤ C*(coeffHeight F)^r := by
  obtain ⟨a,ha,bal⟩ := cubicFrame_balanceCoefficients K
  let k := finrank ℚ K
  let c := (δ:ℝ)^k*a
  let V := (n.factorial:ℝ)^k*2^n
  have unit : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd)) ha
  have vp : 0 < V := by dsimp [V]; positivity
  refine ⟨max 1 (V*c^r),le_max_left ..,?_⟩
  intro F hom rank
  obtain ⟨s,h⟩ := bal n F
  let row (m : Fin n →₀ ℕ) (i : Fin n) := (s:K)*(pderiv i F).coeff m
  let S := Submodule.span K (Set.range row)
  let T := c * coeffHeight F
  have one : 1 ≤ T := one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight _)
  have short : S ≤ integralBoxSpan S T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    refine Submodule.subset_span ⟨Submodule.subset_span (Set.mem_range_self m),?_⟩
    dsimp only [T,c]
    rw [mul_assoc]
    exact derivativeRows_width F hom s _ (mul_nonneg (zero_le_one.trans ha)
      (Height.mulHeight_pos _).le) h m
  have hr : finrank K S ≤ r := by
    have eq : (coordinateAnnihilator S : Set (Vec K n)) = vertex F := derivativeRows_vertex F s
    have h1 := vertexRank eq
    have h2 := coordinateAnnihilator_rank S
    exact (Nat.add_right_cancel (h2.trans h1.symm)).le.trans rank
  have prod : (∏ i : Fin (finrank K S), relMinimum S (i.val+1)) ≤ T^r := calc
    _ ≤ ∏ _i : Fin (finrank K S), T := Finset.prod_le_prod₀
      (fun i _ ↦ zero_le_one.trans (relMinimum_one_le S (by omega) i.isLt)) (fun i _ ↦
        relMinimum_le_of_rank S (zero_le_one.trans one) (i.isLt.trans_le (Submodule.finrank_mono short)))
    _ = T^finrank K S := Fin.prod_const ..
    _ ≤ _ := pow_le_pow_right₀ one hr
  refine ⟨coordinateAnnihilator S,derivativeRows_vertex F s,?_⟩
  rw [coordinateAnnihilator_height]
  calc
    _ ≤ V*T^r := (planeHeight_le_minima S).trans (mul_le_mul_of_nonneg_left prod vp.le)
    _ = V*c^r*(coeffHeight F)^r := by dsimp only [T]; rw [mul_pow]; ring!
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Height.mulHeight_pos _).le _)

theorem vertexRangeQuotient {K : Type} [Field K] [NumberField K] {a m : ℕ}
    {F : Poly K (a+m)} (U : Submodule K (Vec K (a+m))) (eq : (U : Set _) = vertex F)
    (rank : a ≤ finrank K U) {T : ℝ} (hT : 0 ≤ T) (short : relMinimum U a ≤ T) :
    ∃ (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m), Function.Surjective L ∧
      (∀ x, eval x F = eval (L x) G) ∧ relMinimum (LinearMap.ker L) a ≤ 2*T := by
  obtain ⟨V,sub,dimV,small⟩ := shortVertexSubspace_of_minimum U rank hT short
  have dim := V.finrank_quotient_add_finrank
  rw [dimV,finrank_fin_fun] at dim
  let e := (finBasisOfFinrankEq K (Vec K (a+m) ⧸ V) (Nat.add_right_cancel (dim.trans (Nat.add_comm a m)))).equivFun
  let L := e.toLinearMap.comp V.mkQ
  have onto : Function.Surjective L := e.surjective.comp V.mkQ_surjective
  have ker : LinearMap.ker L = V := by
    ext x
    change e (V.mkQ x) = 0 ↔ x ∈ V
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero V
  obtain ⟨J,sec⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨linearPullback J F,L,onto,?_,?_⟩
  · intro x
    let w := x - J (L x)
    have hw : w ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (by
      dsimp only [w]
      rw [map_sub,show L (J (L x)) = L x from DFunLike.congr_fun sec _,sub_self])
    have vertexW : w ∈ vertex F := by rw [←eq]; exact sub (ker ▸ hw)
    have shift := eval_add_vertex F vertexW (J (L x)) 1
    rw [one_smul, show J (L x)+w = x by dsimp only [w]; abel] at shift
    rwa [eval_linearPullback]
  · rwa [ker]

def Claim.sharpVertexRange : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a m δ r : ℕ), 3 ≤ m → 3 ≤ δ → r ≤ m →
    (4 ≤ m → sharpHypersurfaceAt K (m-2) δ) →
    ∃ C > (0:ℝ), ∀ F : Poly K (a+1+m), geoForm δ F → effective F ≤ r →
      ∀ B ≥ (2:ℝ), coeffHeight F ^ r ≤ B ^ (m+1-r) →
      CardBound (atHeight (hypersurface F) B) (C * B ^ (a+1+m-2))

theorem Result.sharpVertexRange : Claim.sharpVertexRange := by
  intro K _ _ a m δ r hm hd hr base
  obtain ⟨A,ha,plane⟩ := vertexHeightByRank K (a+1+m) δ r (by omega)
  obtain ⟨c,hc,mins⟩ := latticeMinima K (a+1+m)
  let D := c*A
  have unit : 1 ≤ D := one_le_mul_of_one_le_of_one_le hc ha
  have dp := zero_lt_one.trans_le unit
  obtain ⟨C,hC,count⟩ := Result.sharpVertex K (a+1) m δ hm hd base (2*D) (by positivity)
  refine ⟨C,hC,?_⟩
  intro F geo rank B hb low
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨U,eq,cap⟩ := plane F geo.1 rank
  have dim := vertexRank eq
  let t := m+1-effective F
  have tp : 0 < t := by dsimp [t]; omega
  have tail := minimumTail_pow_le_product U (show finrank K U = a+t by dsimp [t]; omega) tp
  have small : relMinimum U (a+1) ≤ D*B := by
    apply le_of_pow_le_pow_left₀ tp.ne' (by positivity)
    calc
      _ ≤ _ := tail
      _ ≤ c*planeHeight U := (mins U).2.1
      _ ≤ c*(A*coeffHeight F ^ r) := mul_le_mul_of_nonneg_left cap (by positivity)
      _ ≤ D*B^(m+1-r) := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left low dp.le
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul (le_self_pow₀ unit tp.ne') (pow_le_pow_right₀ bo (by unfold t; omega))
          (by positivity) (by positivity)
  obtain ⟨G,L,onto,values,cut⟩ := vertexRangeQuotient U eq (by omega) (by positivity) small
  exact count F G L geo onto values B hb (by rwa [mul_assoc])

end DimensionGrowth
