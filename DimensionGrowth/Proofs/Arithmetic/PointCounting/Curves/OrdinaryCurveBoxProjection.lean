/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.GlobalProjectedRoots
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.ScaledTaylorModel
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.SingleBoundaryProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedBoundaryHeight

/-! One bounded plane projection supplies the box count, the primitive
equation, and the rational heights on the full-degree special fibre. The
same choice is used for cubic and quartic space curves. -/

public noncomputable section
open NumberField Module Matrix MvPolynomial
namespace DimensionGrowth

theorem ordinaryCurve_boxProjection (K : Type) [Field K] [NumberField K] (e : ℕ) (he : 2 ≤ e)
    (D τ : ℝ) (hD : 1 ≤ D) (hτ : 0 < τ) (lt : τ ≤ 1) :
    ∃ (m : ℕ) (R : ℝ), 0 < m ∧ 1 ≤ R ∧
    ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 e → X 0 ∉ I →
    ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
    5 < ringChar k → m ≤ ringChar k → ∀ (π b : Integers K) (ρ : K),
    red π = 0 → π ∉ (RingHom.ker red)^2 → red b ≠ 0 → (b:K)*ρ = π →
    ∀ (A : Matrix (Fin 3) (Fin 3) (Integers K)) (l q c : Poly (Integers K) 3),
    l.IsHomogeneous 1 → q.IsHomogeneous 2 → c.IsHomogeneous 3 →
    (∀ y : Vec (Alg k) 3, eval y (geometric (map red l)) = 0 →
      eval y (geometric (map red q)) = 0 → eval y (geometric (map red c)) = 0 → y = 0) →
    map red (scaledTail A l) = 0 → scaledTaylorEquation A ρ l q c ∈ I →
    Function.Injective (A.map (algebraMap (Integers K) K)).mulVec →
    ∀ (i j : Fin 3), red (boundaryFrame A i j).det ≠ 0 → ∀ U : InfinitePlace K → ℝ,
    (∀ v i j, v (A i j:K) ≤ U v) →
    let P := ((RingHom.ker red).absNorm:ℝ)
    3^(finrank ℚ K)*(∏ v, (U v)^v.mult) ≤ D*P^(1/2:ℝ) →
    ∃ g : Poly (𝓞 K) 2, g.totalDegree = e ∧ Irreducible (geometric (map (algebraMap (𝓞 K) K) g)) ∧
      map red g ≠ 0 ∧ (∀ T ≥ (1:ℝ),
        let S := {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I}
        S.Finite ∧ S.ncard ≤ e*(zeroBox (map (algebraMap (𝓞 K) K) g) (((m:ℝ)+1)^finrank ℚ K*T)).ncard) ∧
      ((map red g).totalDegree < e ∨
        let p := planeBoundaryPolynomial g
        p.natDegree = e ∧ projectedBoundaryChart p (RingHom.ker red) ∧
        (∀ x : K, p.IsRoot x → P^((1/2:ℝ)*(1-τ)) ≤ R*Height.mulHeight₁ x) ∧
        ((spaceCurveBoundary (I.map (map (algebraMap K (Alg K))))).Subsingleton → p.Splits)) ∧
      (∃ u : ℤ × ℤ, let G := homogenized (map (algebraMap (𝓞 K) K) g) e
        RingHom.ker (projectionMap I (boundaryCentreMatrix u)) = Ideal.span {G} ∧
        projectionGeometry I (boundaryCentreMatrix u) G) := by
  obtain ⟨m,retain,hm,hR,choose⟩ := ordinarySpaceCurve_projection K e (by omega) τ hτ lt
  refine ⟨m,D^(1-τ)*retain,hm,one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD (sub_nonneg.mpr lt)) hR,?_⟩
  intro I hi geom curve affine k _ _ red sur ch char π b ρ zero simple ub scale A l q c hl hq hc
    ordinary tangent eq inj i j minor U upper P arch
  let p₀ := RingHom.ker red
  let : p₀.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have pp : 0 < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne p₀)))
  let W := boundaryFrame A i j
  obtain ⟨slope,row⟩ := boundaryFrame_goodSlope red A i j minor
  obtain ⟨u,grid,slopeOK,finite,_,⟨G,kerG,hG,projG⟩,separate,keep⟩ :=
    choose I hi geom curve affine k red sur char slope
  have relG : G ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)) := kerG ▸ Ideal.mem_span_singleton_self _
  obtain ⟨H,g,hom,rel,proj,dg,irr,nz,reduced,generic,recover,a,na,scalar⟩ :=
    projectedCurve_integralEquation red sur I u G he hG relG projG
  let φ := algebraMap (Integers K) K
  let G' := map φ H
  have roots : projectedInfinityPolynomial G' = planeBoundaryPolynomial g := by
    change projectedInfinityPolynomial (map (algebraMap (Integers K) K) H) = _
    rw [← recover,← dg,projectedInfinity_homogenized]
  refine ⟨g,dg,irr,nz,?_,?_,u,?_,recover.symm ▸ proj⟩
  · intro T one
    have count := spaceCurve_affineBox_count I hi geom curve (by omega) u grid G' rel proj T one
    rwa [← generic] at count
  · by_cases drop : (map red g).totalDegree < e
    · exact Or.inl drop
    apply Or.inr
    have full : (firstChart 1 (map red H)).totalDegree = e := by
      rw [← reduced]
      exact ((Finset.sup_mono (support_map_subset red g)).trans dg.le).antisymm (Nat.le_of_not_gt drop)
    have dim := fullReduction_boundaryDimension I red u H hom (by omega) rel finite full
    obtain ⟨s,t,L,us,ut,model⟩ := scaledTaylor_integralModel red π b zero simple ub ρ scale A l q c tangent I eq
    have ord (y : Vec (Alg k) 3) (vl : eval y (geometric (map red l)) = 0)
        (vq : eval y (geometric (map red (C s*q))) = 0) (vc : eval y (geometric (map red (C t*c))) = 0) : y = 0 := by
      exact ordinary y vl (by simpa [geometric,us] using vq) (by simpa [geometric,ut] using vc)
    have depth := ordinaryScaledFrame_depth red sur ch π zero simple A L l (C s*q) (C t*c) hl (hq.C_mul s)
      (hc.C_mul t) ord tangent I hi curve dim model i j
    obtain ⟨degree,chart⟩ := frameProjectedRoots_fullDegree red sur I hi geom W depth u minor (row u slopeOK)
      G' (by omega) (hom.map φ) proj separate
    refine ⟨roots ▸ degree,roots ▸ chart,?_,fun single ↦ roots ▸ projectedInfinity_splits_of_subsingleton I hi geom u G' proj single⟩
    intro x root
    have lower (p : Point K 3) (hp : p ∈ spaceCurveBoundary I) : P^(1/2:ℝ) ≤ D*Height.mulHeight p.rep := by
      have nonzero : A.map φ *ᵥ p.rep ≠ 0 := fun z ↦ p.rep_ne_zero (inj (z.trans (mulVec_zero _).symm))
      have height := ordinaryScaledBoundary_height red sur ch π zero simple A L l (C s*q) (C t*c) hl
        (hq.C_mul s) (hc.C_mul t) ord tangent I hi curve dim model p.rep p.rep_ne_zero hp nonzero U upper
      apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos pp (1/2:ℝ))).mp
      calc
        _ = P := by rw [← Real.rpow_add pp]; norm_num
        _ ≤ (D*P^(1/2:ℝ))*Height.mulHeight p.rep := height.trans (mul_le_mul_of_nonneg_right arch (Height.mulHeight_pos _).le)
        _ = _ := by ring
    have height := projectedInfinity_rationalHeight I hi geom u G' proj separate (τ := τ) lt
      (Real.rpow_nonneg pp.le (1/2:ℝ)) (zero_le_one.trans hD) lower (fun p hp ↦ (keep p hp).2)
      x (roots ▸ root)
    rwa [← Real.rpow_mul pp.le] at height

  · rw [recover,kerG,scalar,Ideal.span_singleton_mul_left_unit (na.isUnit.map C)]

end DimensionGrowth
