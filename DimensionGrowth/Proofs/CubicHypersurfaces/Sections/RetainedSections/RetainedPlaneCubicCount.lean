/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.FramedPlaneDirections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentPlaneTaylor
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicDegreeDropCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedComponentCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The planar cubic contribution to the strong coefficient-height cutoff in the original number-field
box. The point used as origin belongs to the component. The two coordinates
used in both determinant estimates are unchanged short-frame coordinates. -/

public noncomputable section
open Filter NumberField Matrix MvPolynomial
namespace DimensionGrowth

theorem retainedOriginalPlaneCubic_count (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {η ζ : ℝ} (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
      Function.Surjective red → (Fintype.card k).Prime →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
      f.totalDegree ≤ 3 → ordinaryCubicResidue (map red f) r →
      ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 3 →
      (∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I) →
      CardBound (retainedComponentPoints red f B (B^(3/22-ζ)) r I) (C*B^(1/12+ζ/3+η)) := by
  obtain ⟨L,hL,frames⟩ := retainedClass_shortBox K ζ
  have l1 : 1 ≤ L := by linarith
  refine ⟨32*L,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop L,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/22)).eventually_gt_atTop 5,
    frames,cubicDegreeDrop_intersection other gain K 2 η (by norm_num) hη] with B large char frame count
  intro k _ _ red sur hp P lo hi f r deg ordinary I pr geom dim plane
  let φ := algebraMap (𝓞 K) K
  let Y := B^(3/22-ζ)
  let S := retainedComponentPoints red f B Y r I
  have hB := l1.trans large
  have bp := zero_lt_one.trans_le hB
  have l0 : 0 ≤ L := zero_le_one.trans l1
  rcases S.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · change CardBound S _; rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  obtain ⟨F,box⟩ := frame k red sur hp lo hi f r a ha.1
  let e := (firstToLastChart K 3).symm.trans F.projectiveCoordinates
  let J := linearChangeIdeal e I
  have chart (z : Vec K 3) : e (Fin.snoc z 1) = Fin.snoc (F.toOriginal z) 1 := by
    change F.projectiveCoordinates ((firstToLastChart K 3).symm _) = _
    rw [← firstToLastChart_apply,(firstToLastChart K 3).symm_apply_apply,F.projectiveCoordinates_chart]
  have centre : Fin.snoc (0 : Vec K 3) 1 ∈ zeroLocus K J := by
    rw [show J = linearChangeIdeal e I from rfl,linearChangeIdeal_points,chart]
    have origin : F.toOriginal 0 = fun i ↦ (a i:K) := by
      funext i
      simp [TangentResidueFrame.toOriginal]
    rw [origin]
    exact ha.2
  obtain ⟨w,j,q,unit,dq,irr,members⟩ := centeredPlaneCubic_chart red sur J (linearChangeIdeal_projective e I pr)
    (linearChangeIdeal_geometric e geom) (linearChangeIdeal_dimDegree e dim) (linearChangeIdeal_plane e I plane) centre
  let V := planeDirectionMatrix w j
  have rank : Function.Injective (V.map red).mulVec := by
    rw [show V = planeDirectionMatrix w j from rfl,planeDirectionMatrix_map]
    exact planeDirectionMatrix_injective (red ∘ w) j unit
  have ord := show let ι := (algebraMap k (Alg k)).comp red
      ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v+ι ∘ a) (map ι f) ≠ 0 from by
    simpa only [ordinaryCubicResidue,geometric,MvPolynomial.map_map,← ha.1.2,RingHom.coe_comp,Function.comp_assoc] using ordinary
  obtain ⟨H,dH,loH,hiH,model⟩ := F.planeTaylorModel sur deg ha.1.1.1.1 (retainedClass_gradient ha.1).1 ord V rank (w j) unit
  let T := L*B^(5/11+ζ)
  have t1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le l1 (Real.one_le_rpow hB (by linarith))
  have hpow : B^(5/11+ζ) ≤ B := by simpa using Real.rpow_le_rpow_of_exponent_le hB (by linarith : 5/11+ζ ≤ 1)
  have cap : T ≤ B^(2:ℝ) := (mul_le_mul large hpow (Real.rpow_nonneg bp.le _) bp.le).trans_eq (by norm_num [pow_two])
  have primeCap : P ≤ B^(2:ℝ) := hi.trans ((mul_le_mul (hL.trans large) (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (9/22:ℝ) ≤ 1))
      (Real.rpow_nonneg bp.le _) bp.le).trans_eq (by norm_num [pow_two]))
  have norm : P = Fintype.card k := by
    change ((RingHom.ker red).absNorm:ℝ) = _
    exact_mod_cast (RingHom.ker red).absNorm_eq_natCard.trans
      ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  have ch : 5 < ringChar k := by
    rw [ringChar.eq_iff.mpr ((CharP.charP_iff_prime_eq_zero hp).mpr (Nat.cast_card_eq_zero k))]
    exact_mod_cast (char.trans_le (lo.trans_eq norm))
  have projected := count q H T t1 cap dq irr dH k red sur ch loH hiH primeCap
  let Z := {z ∈ integralBox K 3 T | Fin.snoc z 1 ∈ zeroLocus K J ∧ eval (F.toOriginal z) (map φ f) = 0}
  have pivot : φ (w j) ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (fun z ↦ unit (z ▸ red.map_zero))
  have into : Set.MapsTo j.removeNth Z (zeroBox q T ∩ zeroBox (map φ H) T) := by
    intro z hz
    obtain ⟨qz,recover⟩ := members z hz.2.1
    have boxz : j.removeNth z ∈ integralBox K 2 T := ⟨fun i ↦ hz.1.1 _,fun i ↦ hz.1.2 _⟩
    refine ⟨⟨boxz,qz⟩,boxz,model _ ?_⟩
    have framePoint : (F.ρ/φ (w j)) • ((F.A*V).map φ *ᵥ j.removeNth z) + φ ∘ a = F.toOriginal z := by
      rw [Matrix.map_mul,← mulVec_mulVec,show V.map φ *ᵥ j.removeNth z = φ (w j) • z from recover,mulVec_smul,
        smul_smul,div_mul_cancel₀ _ pivot,add_comm]
      rfl
    rw [framePoint]
    exact hz.2.2
  have inj : Set.InjOn j.removeNth Z := by
    intro x hx y hy eq
    exact smul_right_injective (Vec K 3) pivot ((members x hx.2.1).2.symm.trans (eq ▸ (members y hy.2.1).2))
  have zfin := Set.Finite.of_injOn into inj projected.1
  have card := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard_of_injOn _ into inj projected.1)
  have scales := cubicDegreeDrop_scales hB l1 hζ (zero_le_one.trans t1) (le_refl T) lo
  have budget : CardBound Z ((32*L)*B^(1/12+ζ/3+η)) := ⟨zfin,card.trans (projected.2.trans (calc
    _ ≤ 32*B^η*(L*B^(1/12+ζ/3)) := mul_le_mul_of_nonneg_left scales (by positivity)
    _ = _ := by rw [Real.rpow_add bp (1/12+ζ/3)]; ring))⟩
  apply integralLifts_count (T := F.toOriginal '' Z) _ ⟨budget.1.image _,
    (Nat.cast_le.mpr (Set.ncard_image_le budget.1)).trans budget.2⟩
  intro x hx
  obtain ⟨z,wz,back⟩ := box x hx.1
  refine ⟨z,⟨wz,?_,?_⟩,back⟩
  · rw [show J = linearChangeIdeal e I from rfl,linearChangeIdeal_points,chart,back]
    exact hx.2
  · rw [back]
    change eval (φ ∘ x) (map φ f) = 0
    rw [← map_eval,hx.1.1.1.1,map_zero]

end DimensionGrowth
