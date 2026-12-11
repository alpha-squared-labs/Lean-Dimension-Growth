/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourWeightGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ProjectiveConeBoxes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBaseWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! In ten original coordinates a full Hessian in the eight-variable
quotient pays for every coefficient height up to B^(2/3). -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem eightLight_twoThirds (six : Claim.cubicSixfolds) (K : Type) [Field K] [NumberField K]
    (A : ℝ) (unit : 1≤A) : ∃ M≥(1:ℝ), withEpsilon K 10 (fun F B ↦ effective F=8 ∧ coeffHeight F≤B^(2/3:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧ ∀ i, w i≤1/2) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨k,ko,project⟩ := projectiveBoxInCoordinates I
  let D := A^2*k
  have od : 1≤D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ unit) ko
  have pd := zero_lt_one.trans_le od
  let d := (2:ℝ)^finrank ℚ K
  have ud : 1≤d := one_le_pow₀ (by norm_num)
  refine ⟨d*k,one_le_mul_of_one_le_of_one_le ud ko,?_⟩
  intro ε ep
  let τ := 3*ε/8
  have tp : 0<τ := by dsimp only [τ];positivity
  obtain ⟨c,pc,points⟩ := cubicEstimate_of_variety (d:=6) (six K 7 τ tp)
  obtain ⟨C,pC,cone⟩ := coneBox_of_projectiveCount K 8 6 c τ (by norm_num) pc tp
  let b := 6+2*τ
  refine ⟨C*D^b,by positivity,?_⟩
  rintro F geo B two ⟨rank,height,free,G,w,⟨L,onto,values,weights,_,frameBox⟩,light⟩
  have gg := surjectiveQuotient_geoForm L onto geo values
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have ap := zero_lt_one.trans_le unit
  have fc : 0<coeffHeight F := Height.mulHeight_pos _
  have aH := one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight (fun i : F.support ↦ F.coeff i.val))
  let R := k*B
  let S := D*B^(4/3:ℝ)
  have ro : 1≤R := one_le_mul_of_one_le_of_one_le ko bo
  have so : 1≤S := one_le_mul_of_one_le_of_one_le od (Real.one_le_rpow bo (by norm_num))
  have proj := project F geo.1 B bo
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at proj
  have vtx := surjectiveQuotient_vertex_of_effective L onto G
    (MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm) rank
  have inj : (zeroBox F R).InjOn L := by
    intro x hx y hy same
    apply sub_eq_zero.mp (free _ ⟨?_,?_⟩)
    · rw [vtx]; change L (x-y)=0; rw [map_sub,same,sub_self]
    simpa only [R,d,mul_assoc] using integralDifference_mem (zero_le_one.trans ro) hx.1 hy.1
  have maps : Set.MapsTo L (zeroBox F R) (zeroBox G S) := by
    intro x hx
    have box := frameBox R ro (Set.mem_image_of_mem L hx.1)
    refine ⟨⟨fun i ↦ (box i).1,fun i v ↦ ((box i).2 v).trans ?_⟩,(values x).symm.trans hx.2⟩
    have av : A^(1/2:ℝ)≤A := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (1/2:ℝ)≤1)
    have hv : (coeffHeight F)^(1/2:ℝ)≤B^(1/3:ℝ) := by
      calc _ ≤ (B^(2/3:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le height (by norm_num)
           _ = _ := by rw [←Real.rpow_mul bp.le];norm_num
    calc A*R*(A*coeffHeight F)^(w i) ≤ A*R*(A*coeffHeight F)^(1/2:ℝ) :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aH (light i)) (by positivity)
         _ ≤ A*R*(A*B^(1/3:ℝ)) := by rw [Real.mul_rpow ap.le fc.le];gcongr
         _ = S := by
           have power : B*B^(1/3:ℝ)=B^(4/3:ℝ) := by
             calc B*B^(1/3:ℝ) = B^(1:ℝ)*B^(1/3:ℝ) := by rw [Real.rpow_one]
                  _ = _ := by rw [←Real.rpow_add bp];norm_num
           dsimp only [R,S,D]; rw [←power];ring
  have bound := cone G 3 gg.1 (by
    intro T big
    convert points G gg T big trivial using 1; norm_num) S so
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans ((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn L maps inj bound.1)).trans (bound.2.trans_eq ?_))⟩
  change C*(D*B^(4/3:ℝ))^b= C*D^b*B^((10:ℝ)-2+ε)
  rw [Real.mul_rpow pd.le (Real.rpow_nonneg bp.le _),←Real.rpow_mul bp.le]
  have ex : (4/3:ℝ)*b=(10:ℝ)-2+ε := by dsimp only [b,τ];ring
  rw [ex];ring

private theorem eightLinear_twoThirds (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1≤A) :
    withEpsilon K 10 (fun F B ↦ coeffHeight F≤B^(2/3:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8) (p : Fin 8), quotientFrame F A G w ∧
        G.degreeOf p=1 ∧ (∑ i ∈ Finset.univ.erase p,w i)≤3) := by
  have ap := zero_lt_one.trans_le hA
  have linear := linearQuotientBox_count boxesAndGrid_proved latticeMinima resultantCount K 10 0 2 7
    (by decide) (by decide) (A*A) (A^7*A^(3:ℝ)) (by positivity)
  intro η pos
  obtain ⟨C,pc,count⟩ := linear η pos
  refine ⟨C,pc,?_⟩
  rintro F geo B two ⟨height,free,G,w,p,⟨L,sur,values,weights,_,box⟩,degree,cost⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  apply count F geo B two
  have bo : 1≤B := by linarith
  exact ⟨G,L,p,_,sur,values,degree,by omega,quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA (by linarith),
    box B bo,weightedLinearQuotientWidths p w hA (Height.one_le_mulHeight _) bo (by norm_num : (2/3:ℝ)≤1)
    (by norm_num : (0:ℝ)≤3) weights.1 height cost (by norm_num : (2/3:ℝ)*3≤(2:ℕ))⟩

/-- Every ten-coordinate cubic of effective rank eight admitting a full
geometric Hessian has the original number-field estimate below B^(2/3),
provided the two original vertex directions are short-free. -/
theorem eightFullHessian_ten_twoThirds (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ effective F=8 ∧
      (∃ x : Vec (Alg K) 10,8≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(2/3:ℝ) ∧ shortFree F (M*B)) := by
  classical
  obtain ⟨A,one,frames⟩ := quotientMonomials K 10 8
  obtain ⟨T,unit,light⟩ := eightLight_twoThirds cubicSixfolds_proved K A one.le
  have heavy := eightLinear_twoThirds K A one.le
  refine ⟨max T A,unit.trans (le_max_left ..),fun ε pos ↦ ?_⟩
  obtain ⟨C,pc,count⟩ := (light.union heavy) ε pos
  refine ⟨C,pc,?_⟩
  rintro F geo B two ⟨rank,⟨x,full⟩,height,free⟩
  have shrink {c : ℝ} (le : c≤max T A) : shortFree F (c*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i z ↦ (hv.2.2 i z).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  obtain ⟨G,w,frame⟩ := frames F geo rank
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  apply count F geo B two
  by_cases cap : u 7≤1/2
  · exact Or.inl ⟨rank,height,shrink (le_max_left ..),G,w,frame,fun i ↦ ((congrArg w (σ.apply_symm_apply i)).symm.trans_le
      (ord (show σ.symm i≤(7:Fin 8) from Fin.le_last _))).trans cap⟩
  have saved := frame
  obtain ⟨L,onto,values,weights,_,_⟩ := frame
  have g := surjectiveQuotient_geoForm L onto geo values
  have rk := (surjectiveQuotient_effective L onto values).symm.trans rank
  let P := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have eq : F=linearPullback L G := MvPolynomial.funext fun y ↦ (values y).trans (eval_linearPullback L y G).symm
  have eqG : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have ghom : (geometric G).IsHomogeneous 3 := g.1.map _
  rw [eqG,hessian_linearPullback P ghom] at full
  have r8 : 8≤(hessian (geometric G) (P x)).rank := full.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))
  have geom : normalWeights (geometric G) w := ⟨weights.1,fun a ha ↦ weights.2 a (by
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha)⟩
  have h := (eightWeight_fullHessian_matching (g.1.map _) geom _ r8).2
  have mix₁ : u 0+u 1+u 6≤1 := h 1 6 (by decide)
  have mix₂ : u 0+u 2+u 5≤1 := h 2 5 (by decide)
  have mix₃ : u 0+u 3+u 4≤1 := h 3 4 (by decide)
  have sum : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [←Equiv.sum_comp σ w];simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  have del := Finset.univ.sum_erase_add w (Finset.mem_univ (σ 7))
  rw [sum] at del
  change (∑ j ∈ Finset.univ.erase (σ 7),w j)+u 7=_ at del
  refine Or.inr ⟨height,shrink (le_max_right ..),G,w,σ 7,saved,
    le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge cap)) (effective_degreeOf_pos rk _),?_⟩
  have zero : 0≤u 0 := (weights.1 _).1
  linarith only [del,mix₁,mix₂,mix₃,zero]

end DimensionGrowth
