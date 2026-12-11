/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankThreeIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ConjugateLowPolarImages
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Statements.Flags

/-! The original-box contribution of two distinct conjugate radicals
of small descended sum in the quadric-span count in effective rank eight. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Both transverse ranks give the required original-box count over any
fixed number field. The height hypothesis is imposed on the descended sum
before counting its occupied classes. -/
theorem conjugateRadicalPair_bound : Claim.conjugateRadicalPair := by
  intro K _ _ n A₀ η hn one pos
  obtain ⟨b,hb,images⟩ := conjugateLowPolar_openImage K n (by omega) A₀ η one pos
  obtain ⟨c,hc,three⟩ := conjugateRankThree_classEstimate K n hn A₀ b η one hb pos
  obtain ⟨d,_,four⟩ := conjugateRankFour_boxCount K n A₀ η hn one pos
  refine ⟨max c d,?_⟩
  intro F B geo eff cod big free height H A A' S S' R ranks flag flag' width ne ns cross cross' orbit _section swapFlags _smallRadical
  have swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A' : Set _) := by
    obtain ⟨σ,_,exchange⟩ := swapFlags
    exact ⟨σ,exchange⟩
  have power : 0 ≤ B^((n:ℝ)-2+η) := Real.rpow_nonneg (by linarith) _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ranks
  rcases ranks with rfl | rfl
  · let I := planeFieldPoints K (A ⊓ A')
    let D := planeFieldPoints K (A ⊔ A')
    obtain ⟨inter,sum⟩ := conjugatePlanes_descend A A' ne orbit swaps
    refine ⟨I,D,inter,sum,?_⟩
    intro small
    obtain ⟨σ,conj⟩ := swaps
    have act : geometricPlaneAction n σ A=A' := SetLike.coe_injective conj
    have same := (geometricPlaneAction_finrank σ A).symm.trans
      (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) act)
    obtain ⟨dimD,_,rankI⟩ := conjugateRankThree_radicalDimensions geo eff cod H I D flag flag'
      width same ne ns cross cross' inter sum
    let E := D ⊓ sectionVertexSpace F H
    have coeff : coeffHeight F ≤ A₀*B^A₀ := height.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (zero_le_one.trans one))
    have original : shortFree F B := fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans
      (le_mul_of_one_le_left (by linarith) one)⟩
    have per := images F B H I D A A' S S' 3 geo cod big coeff flag flag' width same ne ns
      cross cross' inter sum σ conj
    have estimate := three F H I D E B geo big original (baseSpace_finrank H ▸ flag.2.2.1) dimD
      (conjugateRadicals_groundSumSingular geo.1 flag flag' (cross'.trans inf_le_left) sum)
      small rankI inf_le_left (fun h mem off low ↦ ⟨mem,conjugateRadicals_lowPolar_sectionVertex
        geo.1 H I D flag (cross'.trans inf_le_left) inter sum σ conj mem off low⟩)
      (fun h mem short off ↦ per h mem off short)
    exact estimate.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) power)
  · obtain ⟨I,D,inter,sum,count⟩ := four F B geo eff cod big free height H A A' S S' flag flag'
      width ne ns cross cross' orbit swaps
    exact ⟨I,D,inter,sum,fun small ↦ (count small).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) power)⟩

end DimensionGrowth
