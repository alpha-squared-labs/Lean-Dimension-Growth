/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicPointProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Point counts on a single conic in a moving plane. Projecting with
a small loss of equation height preserves the additive term uniformly
at every height. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The inequality $z^{1-ξ}≤1+z$ absorbs the projection loss in both
height ranges, with the same constant. -/
theorem conicHeight_interpolation (T H h c D ξ : ℝ) (ht : 1 ≤ T) (hh : 0 < H)
    (hc : 0 < c) (hd : 0 ≤ D) (lo : 0 ≤ ξ) (hi : ξ ≤ 1) (retain : c*H^(1-ξ) ≤ h) :
    1+D*T*h^(-1/4:ℝ) ≤ (1+D*c^(-1/4:ℝ))*T^ξ*(1+T*H^(-1/4:ℝ)) := by
  let e : ℝ := -1/4
  let z := T*H^e
  have pt := zero_lt_one.trans_le ht
  have pz : 0 ≤ z := by dsimp only [z]; positivity
  have atMost : z^(1-ξ) ≤ 1+z := by
    rcases le_total z 1 with hsmall | hbig
    · exact (Real.rpow_le_one pz hsmall (by linarith)).trans (le_add_of_nonneg_right pz)
    · exact (Real.rpow_le_self_of_one_le hbig (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
  have expr : T^ξ*z^(1-ξ) = T*(H^(1-ξ))^e := by
    rw [show z = T*H^e from rfl,Real.mul_rpow pt.le (Real.rpow_nonneg hh.le _),
      ← mul_assoc,← Real.rpow_add pt,show ξ+(1-ξ) = 1 by ring,Real.rpow_one,← Real.rpow_mul hh.le,
      ← Real.rpow_mul hh.le,mul_comm e]
  have neg : h^e ≤ (c*H^(1-ξ))^e := Real.rpow_le_rpow_of_nonpos (by positivity) retain (by norm_num [e])
  have pc : 0 ≤ D*c^e := by positivity
  have bound : D*T*h^e ≤ (D*c^e)*(T^ξ*(1+z)) := calc
    _ ≤ D*T*((c*H^(1-ξ))^e) := mul_le_mul_of_nonneg_left neg (mul_nonneg hd pt.le)
    _ = (D*c^e)*(T^ξ*z^(1-ξ)) := by rw [expr,Real.mul_rpow hc.le (Real.rpow_nonneg hh.le _)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left atMost (Real.rpow_nonneg pt.le _)) pc
  have yge := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ht lo) (le_add_of_nonneg_right pz : 1 ≤ 1+z)
  change 1+D*T*h^e ≤ (1+D*c^e)*T^ξ*(1+z)
  calc
    _ ≤ T^ξ*(1+z)+(D*c^e)*(T^ξ*(1+z)) := add_le_add yge bound
    _ = _ := by ring

/-- The point-count assertion of the residual conic estimate from the conic projection estimate and the plane
conic estimate in AUX. Constants are chosen before the conic. -/
theorem residualConic_pointCount (proj : Claim.conicProjections) (aux : Claim.surfaceAndConicCovers)
    (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), smoothConic (K := K) S →
      chowConic S Ψ → ∀ T : ℝ, 2 ≤ T → CardBound (atHeight (descPoints (K := K) S) T)
        (C*T^η*(1+T*coeffHeight Ψ^(-1/4:ℝ))) := by
  let ε := η/2
  let ξ := min ε (1/2)
  have pe : 0 < ε := half_pos hη
  have px : 0 < ξ := lt_min pe (by norm_num)
  have small : ξ < 1 := (min_le_right ..).trans_lt (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨maps,c,pc,select⟩ := proj K ξ px small
  obtain ⟨D,one,height⟩ := finiteIntMaps_height_bound (K := K) maps
  obtain ⟨a,curves⟩ := aux K ε pe
  let A := max 1 a
  have pa : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have pd := zero_lt_one.trans_le one
  let E := 1+D*c^(-1/4:ℝ)
  have pE : 0 < E := by dsimp only [E]; positivity
  refine ⟨A*D^ε*E,by positivity,?_⟩
  intro S Ψ smooth chow T hT
  obtain ⟨M,mem,q,geo,inj,im,retained⟩ := select S Ψ smooth chow
  have pt : 0 < T := by linarith
  have unit : 1 ≤ T := by linarith
  have hlarge := hT.trans (le_mul_of_one_le_left pt.le one)
  have fromPlane := (curves (D*T) hlarge).2 q geo
  have original := conicProjection_pointTransfer S M q geo.1 inj im D pd.le (height M mem) T _ fromPlane
  let H := coeffHeight Ψ
  let G := coeffHeight q
  have pH : 0 < H := Height.mulHeight_pos _
  have pG : 0 < G := Height.mulHeight_pos _
  have interpolate := conicHeight_interpolation T H G c D ξ unit pH pc pd.le px.le small.le retained
  have total : ε+ξ ≤ η := by have h : ξ ≤ ε := min_le_left ..; dsimp only [ε] at *; linarith
  refine original.weaken ?_
  calc
    _ ≤ A*(D*T)^ε*(E*T^ξ*(1+T*H^(-1/4:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) interpolate
        (by positivity) (by positivity)
    _ = (A*D^ε*E)*T^(ε+ξ)*(1+T*H^(-1/4:ℝ)) := by rw [Real.mul_rpow pd.le pt.le,Real.rpow_add pt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit total)
      (by positivity)) (by positivity)

def residualConicParameterCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ F : Poly K 4, geoForm 3 F → ¬ ruled (geometric F) → ∀ R : ℝ, 2 ≤ R →
      CardBound {S : Set (Vec (Alg K) 4) | smoothConic (K := K) S ∧
        (∀ x ∈ S, eval x (geometric F) = 0) ∧ ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R}
        (C*R^(2/3+η))

theorem residualConics_of_parameterCount (proj : Claim.conicProjections) (aux : Claim.surfaceAndConicCovers)
    (pencils : residualConicParameterCount) : Claim.residualConics := by
  intro K _ _ η hη
  obtain ⟨c,pc,points⟩ := residualConic_pointCount proj aux K η hη
  obtain ⟨a,_,params⟩ := pencils K η hη
  refine ⟨max c a,pc.trans_le (le_max_left ..),?_,?_⟩
  · intro S Ψ hs hc T hT
    have p : 0 < coeffHeight Ψ := Height.mulHeight_pos _
    have t : 0 < T := by linarith
    exact (points S Ψ hs hc T hT).weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Real.rpow_nonneg t.le _)) (by positivity))
  · intro F hF nr R hR
    exact (params F hF nr R hR).weaken (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (by linarith) _))

end DimensionGrowth
