/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary

/-! A preliminary bound for cubic hypersurfaces with an arbitrary number
of variables. Smooth ternary sections suffice after the nonnormal case.
The exponent is used for point witnesses on cubic sixfolds. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A uniform bound for every affine cubic surface with smooth leading form.
The auxiliary degree is at most a constant times B^(7/12). -/
theorem weakSmoothTernaryCubic_count (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      CardBound (zeroBox f B) (C*B^(7/6+ε)) := by
  obtain ⟨M,mOne,s,sp,choose⟩ := affineSlice_dilation_exponent K 0 1 (299/100)
    (by norm_num) (by norm_num) zero_lt_one
  have lower : (173/100:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have exponent : Real.sqrt 3/2+299/100*(-1/(6*Real.sqrt 3)) ≤ 29/50 := by
    have eq : Real.sqrt 3/2+299/100*(-1/(6*Real.sqrt 3)) = (601/100)/(6*Real.sqrt 3) := by
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [eq]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [lower]
  obtain ⟨D,dp,cuts⟩ := auxiliaryDegree_of_heightExponent K surfaceAndConicCovers M s (299/100)
    (29/50) (1/300) mOne sp (by norm_num) (by norm_num) exponent
  obtain ⟨C,cp,count⟩ := smoothAffine_count_of_cut_exponents curveCountingInput_proved K D (1/12) ε dp
    (by norm_num) hε
  refine ⟨C,cp,?_⟩
  intro f B big degree smooth
  have topHeight : 1*B^(0:ℝ) ≤ coeffHeight (homogeneousComponent 3 f) := by
    rw [Real.rpow_zero,mul_one]
    exact Height.one_le_mulHeight _
  obtain ⟨l,nl,a,height,points⟩ := choose f B big degree topHeight
  have geo := affineCubicClosure_geo degree smooth l nl a
  obtain ⟨m,P,hm,hom,proper,van⟩ := cuts _ B geo big height
  have hit (x) (hx : x ∈ zeroBox f B) : eval (dilationVector a x l) P = 0 := by
    apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
    exact (affineCubicClosure_point f degree l a x).trans (by rw [hx.2,mul_zero])
  obtain ⟨H,homH,properH,hitH⟩ := affineCut_pullback nl hom proper hit
  rw [show (29/50+1/300:ℝ) = 1/2+1/12 by norm_num] at hm
  simpa only [show (1+2*(1/12):ℝ) = 7/6 by norm_num] using
    count f B big degree smooth m H hm homH properH hitH

/-- For an arbitrary fixed number field, every geometrically integral cubic
hypersurface of dimension d ≥ 2 has O_{K,d,ε}(B^(d+1/6+ε)) points in its
original relative height. The finite list of coordinate changes is chosen
before the cubic. -/
theorem weakProjectiveCubic_count (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n)
    (ε : ℝ) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^((n:ℝ)-2+1/6+ε)) := by
  classical
  obtain ⟨s,rfl⟩ : ∃ s, n = 3+s := ⟨n-3,by omega⟩
  obtain ⟨A,ap,singular⟩ := nonnormalOrPlaneCubicBase_proved K (3+s) (1/6+ε) (by linarith)
  obtain ⟨frames,_,_,select⟩ := retainedTernaryRestriction K (3+s) 1 hn zero_lt_one
  obtain ⟨M,mOne,complete⟩ := finiteTernaryCompletions K s frames
  obtain ⟨D,dp,slices⟩ := weakSmoothTernaryCubic_count K ε hε
  let S := (3:ℝ)^Module.finrank ℚ K
  let p := (s:ℝ)+7/6+ε
  let L := S^s*D*M^p
  have mp := zero_lt_one.trans_le mOne
  refine ⟨max A L,ap.trans_le (le_max_left ..),?_⟩
  intro F geo B hB
  have bOne : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bOne
  have exponent : (((3+s:ℕ):ℝ)-2+1/6+ε) = p := by dsimp [p]; push_cast; ring
  by_cases divisorial : singularCodim F 1
  · have pts := singular F geo B hB ⟨by omega,Or.inl divisorial⟩
    rw [← add_assoc] at pts
    exact pts.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _))
  obtain ⟨frame,good,smooth,_⟩ := select F geo divisorial
  let cols (i j) := (frame i j : K)
  let G := restricted F cols
  obtain ⟨nz,inj⟩ := smoothCubicRestriction_frame geo.1 cols smooth
  obtain ⟨e,completion,transfer⟩ := complete frame good inj
  let P := linearPullback e.toLinearMap F
  have hom : P.IsHomogeneous 3 := homogeneous_linearPullback _ geo.1
  have hg : G.IsHomogeneous 3 := by
    rw [show G = linearPullback (ternaryFrameMap cols) F from restricted_eq_linearPullback ..]
    exact homogeneous_linearPullback _ geo.1
  let T := M*B
  have tTwo : 2 ≤ T := hB.trans (le_mul_of_one_le_left bp.le mOne)
  have tp : 0 < T := mul_pos mp bp
  have each (z : Vec K s) (_ : z ∈ integralBox K s T) :
      CardBound (zeroBox (freezeTrailing z P) T) (D*T^(7/6+ε)) := by
    have top : homogeneousComponent 3 (freezeTrailing z P) = G := completedTernarySlice_top F geo.1 cols e completion z
    have degree : (freezeTrailing z P).totalDegree = 3 :=
      (cubicSlice_leading P hom z).1.antisymm (le_of_not_gt fun h ↦
        nz (top.symm.trans (homogeneousComponent_eq_zero 3 _ h)))
    apply slices _ T tTwo degree
    change singularCone (atInfinity (freezeTrailing z P)) ⊆ {0}
    change singularCone (atInfinity G) ⊆ {0} at smooth
    simpa only [atInfinity,degree,top,hg.totalDegree nz,homogeneousComponent_eq_self hg] using smooth
  have bound := parallelSliceBox_count P (by linarith : 1≤T)
    (mul_nonneg dp.le (Real.rpow_nonneg tp.le _)) each
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (transfer F B geo.1 bOne)).trans (bound.2.trans ?_)⟩
  change (S*T)^s*(D*T^(7/6+ε)) ≤ _
  rw [exponent,mul_pow,←Real.rpow_natCast T s]
  calc
    _ = S^s*D*T^p := by
      rw [show p=(s:ℝ)+(7/6+ε) by dsimp [p]; ring,Real.rpow_add tp (s:ℝ) (7/6+ε)]
      ring
    _ = L*B^p := by dsimp only [L,T]; rw [Real.mul_rpow mp.le bp.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _)

end DimensionGrowth
