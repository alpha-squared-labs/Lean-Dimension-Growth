/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.Denominators
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeVertexHeight

/-! The individual integral singular cubics in the pencil of the ruled affine cubic estimate.
Two distinct geometric points at infinity suffice. Both the singularity
and the coefficients of the affine equation may vary with the box. -/

public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

private theorem singularCubic_count_normalized (K : Type) [Field K] [NumberField K] (a η : ℝ)
    (ha : 1 ≤ a) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 2) (B : ℝ), 2 ≤ B → f.totalDegree = 3 →
      Irreducible (geometric f) → (singularCone (geometric f)).Nonempty →
      (hypersurface (geometric (homogeneousComponent 3 f))).Nontrivial →
      largeCoefficients f (B^a) → CardBound (zeroBox f B) (C*B^η) := by
  classical
  obtain ⟨D,hD,inputs⟩ := singularCubic_inputHeights K a ha
  obtain ⟨E,hE,scale⟩ := singularCubicParameters_scale K D
  obtain ⟨M,hM,direction⟩ := translatedDirection_height K 2
  obtain ⟨J,_,exp⟩ := constant_times_power_bound M (1+D)
  let A := max E J
  obtain ⟨C,count⟩ := twoDenominatorRoots_bound K 2 3 A η (hE.trans (le_max_left ..)) hη
  refine ⟨1+max 1 C,by linarith [le_max_left 1 C],?_⟩
  intro f B hB deg irr sing poles coeff
  have unit : 1 ≤ B := by linarith
  have pos : 0 < B := by linarith
  obtain ⟨v,hv,input,vertex⟩ := inputs B f hB deg irr sing coeff
  let p := affineTranslate v f
  let Q := homogeneousComponent 2 p
  let G := homogeneousComponent 3 p
  let ι := algebraMap K (Alg K)
  have hp : p = Q+G := singularAffineCubic_parts deg hv
  obtain ⟨common,base⟩ := singularPlaneCubic_directions deg irr hv
  let forms := singularCubicParameters v Q G
  obtain ⟨s,model⟩ := scale B f v hB deg input
  let F (i : Fin 3) := (s:K) • forms i
  have normalized (i) : (F i).IsHomogeneous 3 ∧ largeCoefficients (F i) (B^A) := by
    refine ⟨?_,fun e he ↦ ⟨(model i e he).1,fun w ↦ ((model i e he).2 w).trans
      (Real.rpow_le_rpow_of_exponent_le unit (le_max_left ..))⟩⟩
    change ((s:K) • forms i).IsHomogeneous 3
    rw [smul_eq_C_mul]
    exact (singularCubicParameters_homogeneous (homogeneousComponent_mem 2 p) (homogeneousComponent_mem 3 p) v i).C_mul _
  have geoEval (z : Point (Alg K) 2) (i) : eval z.rep (geometric (F i)) =
      ι (s:K) * eval z.rep (geometric (forms i)) := by
    simp [F,geometric,ι,smul_eq_C_mul]
  have nonzero : ι (s:K) ≠ 0 := (map_ne_zero ι).mpr s.ne_zero
  have free (z : Point (Alg K) 2) : ∃ i, eval z.rep (geometric (F i)) ≠ 0 := by
    obtain ⟨i,h⟩ := singularCubicParameters_baseFree v Q G common z
    exact ⟨i,geoEval z i ▸ mul_ne_zero nonzero h⟩
  obtain ⟨z,hz,w,hw,zw⟩ := poles
  have pole {z : Point (Alg K) 2} (hz : z ∈ hypersurface (geometric (homogeneousComponent 3 f))) :
      z ∈ hypersurface (geometric (F (Fin.last 2))) := by
    change eval z.rep _ = 0
    rw [geoEval,show forms (Fin.last 2) = G from Fin.snoc_last ..,show G = _ from affineTranslate_cubicTop v deg]
    exact mul_eq_zero_of_right _ hz
  have pts := count B F hB normalized free ⟨z,w,zw,pole hz,pole hw⟩
  let recover (y : Point K 2) (i : Fin 2) := eval y.rep (F i.castSucc) / eval y.rep (F (Fin.last 2))
  let image := recover '' denominatorPoints F B A
  have imageBound : CardBound image (C*B^η) := ⟨pts.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le pts.1)).trans pts.2⟩
  have centre : CardBound ({v} : Set (Vec K 2)) 1 := ⟨Set.finite_singleton _,by simp⟩
  have grow := Real.one_le_rpow unit hη.le
  apply ((centre.union imageBound).weaken (show 1+C*B^η ≤ (1+max 1 C)*B^η by
    rw [add_mul,one_mul]; exact add_le_add grow (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))).subset
  intro x hx
  by_cases atNode : x = v
  · exact Or.inl atNode
  let d := x-v
  have nd : d ≠ 0 := sub_ne_zero.mpr atNode
  let y := Projectivization.mk K d nd
  have onCurve : eval d (Q+G) = 0 := by
    rw [← hp,affineTranslate_eval,sub_add_cancel]; exact hx.2
  obtain ⟨ng,rec⟩ := singularCubicParameters_recover nd (homogeneousComponent_mem 2 p) (homogeneousComponent_mem 3 p) base onCurve
  have val (i) : eval y.rep (F i) = (s:K) * eval y.rep (forms i) := by simp [F,smul_eq_C_mul]
  have back : recover y = x := by
    funext i
    change eval y.rep (F _) / eval y.rep (F _) = _
    rw [val,val,mul_div_mul_left _ _ s.ne_zero]; exact rec i
  refine Or.inr ⟨y,⟨?_,(val _).symm ▸ mul_ne_zero s.ne_zero ng,fun i ↦ ?_⟩,back⟩
  · rw [Projectivization.mulHeight_mk]
    calc
      _ ≤ M*B*Height.mulHeight (Fin.snoc v 1) := direction v x B unit hx.1
      _ ≤ M*B*B^D := mul_le_mul_of_nonneg_left vertex (by positivity)
      _ = M*B^(1+D) := by rw [Real.rpow_add pos,Real.rpow_one,mul_assoc]
      _ ≤ B^J := exp B hB
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le unit (le_max_right ..)
  · change integralWidth (recover y i) B
    rw [back]; exact ⟨hx.1.1 i,hx.1.2 i⟩

/-- Every geometrically integral singular affine plane cubic with two
distinct geometric points at infinity has O_{K,η}(B^η) integral points in
the original relative box. The constant is uniform in its equation. -/
theorem singularPlaneCubic_count (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 2) (B : ℝ), 2 ≤ B → f.totalDegree = 3 →
      Irreducible (geometric f) → (singularCone (geometric f)).Nonempty →
      (hypersurface (geometric (homogeneousComponent 3 f))).Nontrivial →
      CardBound (zeroBox f B) (C*B^η) := by
  classical
  obtain ⟨M,reconstruct⟩ := polynomialCoefficient_reconstruction K 2 3 15 (by decide)
  obtain ⟨a,ha,power⟩ := constant_times_power_bound M 45
  obtain ⟨C,hC,count⟩ := singularCubic_count_normalized K a η ha hη
  refine ⟨max C M,hC.trans_le (le_max_left ..),?_⟩
  intro f B hB deg irr sing poles
  have unit : 1 ≤ B := by linarith
  have slots : f.support.card ≤ 16 := by
    have sub : f.support ⊆ Finset.univ.image binaryCubicExponent := by
      intro e he
      obtain ⟨j,hj⟩ := binaryCubicExponent_covers deg.le he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))
  rcases reconstruct B unit f irr deg.le (by omega) with small | ⟨s,ns,coeff⟩
  · have bound : CardBound (zeroBox f B) M := by simpa using small
    exact bound.weaken ((le_max_right ..).trans (le_mul_of_one_le_right
      (hC.trans_le (le_max_left ..)).le (Real.one_le_rpow unit hη.le)))
  let g := s • f
  let ι := algebraMap K (Alg K)
  have nz : ι s ≠ 0 := (map_ne_zero ι).mpr ns
  have geo : geometric g = MvPolynomial.C (ι s) * geometric f := by simp [g,smul_eq_C_mul,geometric,ι]
  have dg : g.totalDegree = 3 := by simpa only [g,totalDegree,support_smul_eq ns] using deg
  have ig : Irreducible (geometric g) := geo ▸ (irreducible_isUnit_mul (nz.isUnit.map MvPolynomial.C)).mpr irr
  have sg : singularCone (geometric g) = singularCone (geometric f) := by
    ext x; simp [geo,singularCone,nz]
  have infinity : hypersurface (geometric (homogeneousComponent 3 g)) = hypersurface (geometric (homogeneousComponent 3 f)) := by
    ext x; simp [g,smul_eq_C_mul,geometric,hypersurface,ns]
  have same : zeroBox g B = zeroBox f B := by ext x; simp [g,zeroBox,smul_eq_C_mul,ns]
  rw [← same]
  refine (count g B hB dg ig (sg ▸ sing) (infinity ▸ poles) ?_).weaken
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  intro e he
  exact ⟨(coeff e he).1,fun w ↦ ((coeff e he).2 w).trans (by simpa only [Real.rpow_ofNat] using power B hB)⟩

end DimensionGrowth
