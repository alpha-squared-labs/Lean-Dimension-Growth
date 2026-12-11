/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedEndpoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseGoodReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOriginalSquare
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original projective `Claim.planeInBase` field after good-prime choice and removal
of the rank-at-most-five hyperplane on the original number-field grid. -/
public noncomputable section
open Module Matrix NumberField MvPolynomial Filter
namespace DimensionGrowth

/-- The omitted integral zeros at the specified prime. The estimate is
uniform in the mark, the geometric normal frame and the original vertex. -/
theorem planeBase_deletedPrimeBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 2≤n) :
    ∃ C > (0:ℝ), ∀ B≥(1:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal],
      (2:ℝ)^finrank ℚ K*B<Q.absNorm → letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, let G := map (Ideal.Quotient.mk Q) F
        geoForm 3 G → PlaneBaseEndpointData G →
        CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0 ∧
          (hessian G (Ideal.Quotient.mk Q ∘ x)).rank≠8} (C*B^((n:ℝ)-2)) := by
  obtain ⟨C,cp,loss⟩ := deletedEndpointBox_bound K n (n+14) hn 1 le_rfl
  refine ⟨C,cp,?_⟩
  intro B big Q _ room
  let _ := Ideal.Quotient.field Q
  intro F G geo D
  have bd := loss B big Q (by simpa using room) F _ _ geo D.admissible
  rw [one_mul] at bd
  apply bd.subset
  rintro x ⟨box,zero,small⟩
  refine ⟨box,zero,fun outside ↦ small (D.outside _ ?_)⟩
  intro inside
  exact outside (Submodule.subset_span ⟨_,inside,rfl⟩)

/-- The arithmetic input still required on the marked open at θ=1/3.
All coordinates, reductions and primes refer to the original lattice. -/
def PlaneBaseRankEightPrimeBox : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),8≤n →
    ∃ (p : ℕ) (C B₀ : ℝ),0<C ∧ ∀ B≥B₀,∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(2/3:ℝ)) → ∀ (big : Q∈primeDyad K (B^(4/3:ℝ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ (F : Poly (𝓞 K) n),F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
        p<ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
        geoForm 3 G → singularCodim G 3 ∧ geomNormal G 4 4 (fun M ↦ containsPlane M.base) →
        CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0 ∧
          (hessian G (Ideal.Quotient.mk Q ∘ x)).rank=8} (C*B^((n:ℝ)-2))

/-- Recovering the complete sharp projective bound uses the original good
reduction premise. The lower-output epsilon bound uses the `Claim.basesThroughFive` premise. -/
theorem planeInBase_of_rankEightPrimeBox (good : Claim.goodReduction) (small : Claim.basesThroughFive)
    (rest : PlaneBaseRankEightPrimeBox) : Claim.planeInBase := by
  have sharpFour (K : Type) [Field K] [NumberField K] (n : ℕ) :
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ containsPlane M.base)) := by
    by_cases fit : 8≤n
    swap
    · refine ⟨1,zero_lt_one,?_⟩
      rintro F geo B two ⟨cod,M,⟨L,onto,_⟩,_⟩
      have dim := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim
      omega
    let fam (k : Type) [Field k] (F : Poly k n) := singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ containsPlane M.base)
    apply sharp_of_scaledIntegralBoxes K n (fam K)
    · intro F a geo nz h
      have sig : singularCone (geometric (a • F))=singularCone (geometric F) := by
        ext x
        simp [singularCone,geometric,smul_eq_C_mul,nz]
      obtain ⟨⟨d,dim,total⟩,shape⟩ := h
      exact ⟨⟨d,sig ▸ dim,total⟩,geomNormal_cubic_scale geo.1 nz shape⟩
    obtain ⟨p,c,Z,cp,count⟩ := rest K n fit
    apply cubicIntegralBox_of_residueEstimate good K n (max p 3) fam (2/3) (4/3) (by norm_num) (by norm_num)
    · obtain ⟨D,cert⟩ := planeBase_reductionCertificate K n 4
      exact ⟨D,fun F T two hom width geo model ↦ by
        obtain ⟨z,nz,norm,keep⟩ := cert F T two hom width geo model
        exact ⟨z,nz,norm,fun l _ ρ hit ↦ ⟨(keep l ρ hit).1,(keep l ρ hit).2.2⟩⟩⟩
    obtain ⟨a,ap,lost⟩ := planeBase_deletedPrimeBox K n (by omega)
    obtain ⟨B₁,wide⟩ := eventually_atTop.mp <|
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually_gt_atTop ((2:ℝ)^finrank ℚ K)
    refine ⟨c+a,add_pos cp ap,max 1 (max Z B₁),?_⟩
    intro B large P Q sq bq apart
    let : Q.IsMaximal := bq.2.1.isMaximal bq.1
    let _ := Ideal.Quotient.field Q
    let _ := Ring.HasFiniteQuotients.finiteQuotient bq.1
    let _ : Fintype (𝓞 K ⧸ Q) := Fintype.ofFinite _
    intro F hom positive char G geo mark
    obtain ⟨one,hz⟩ := max_le_iff.mp large
    obtain ⟨big,late⟩ := max_le_iff.mp hz
    have bp := zero_lt_one.trans_le one
    have diameter : (2:ℝ)^finrank ℚ K*B<Q.absNorm := calc
      _ < B^(1/3:ℝ)*B := mul_lt_mul_of_pos_right (wide B late) bp
      _ = B^(4/3:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
      _ ≤ _ := bq.2.2.1
    obtain ⟨E⟩ := planeBase_originalEndpoint G ((le_max_right ..).trans_lt char) geo mark.2
    have kept := count B big P Q sq bq apart F hom positive ((le_max_left ..).trans_lt char) geo mark
    have removed := lost B one Q diameter F geo E
    have whole : CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0}
        ((c+a)*B^((n:ℝ)-2)) := by
      rw [add_mul]
      apply (kept.union removed).subset
      intro x hx
      by_cases reg : (hessian G (Ideal.Quotient.mk Q ∘ x)).rank=8
      · exact Or.inl ⟨hx.1,hx.2,reg⟩
      · exact Or.inr ⟨hx.1,hx.2,reg⟩
    rw [zeroBox_integral_image]
    exact ⟨whole.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le whole.1)).trans whole.2⟩
  intro K _ _ n
  refine ⟨?_,sharpFour K n⟩
  apply ((small K n).union (sharpFour K n).withEpsilon).monoFamily
  rintro F _ _ ⟨cod,f,M,model,plane⟩
  have le := quaternaryPlaneBase_outputBound M plane
  by_cases four : f=4
  · subst f
    exact Or.inr ⟨cod,M,model,plane⟩
  · have size := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
    exact Or.inl (by omega)

end DimensionGrowth
