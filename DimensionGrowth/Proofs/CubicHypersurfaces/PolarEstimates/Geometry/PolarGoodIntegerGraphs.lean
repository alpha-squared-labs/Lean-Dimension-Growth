/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarCubicGraphTest

/-! One bounded integer graph simultaneously controls both leading forms,
the dimension of their intersection, and the singular locus of that
intersection. All input dimensions are measured before taking a section. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

/-- Uniform graph selection for the smooth and isolated polar strata.
The same finite grid works for every algebraically closed field of
sufficiently large residue characteristic and every pair of the stated
degrees. The singular bound d is measured on the affine cone. -/
theorem polarPair_goodIntegerGraph (r s d : ℕ) (head : 1≤r) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (Q F : Poly k ((r+1)+(s+1))), Q.IsHomogeneous 2 → F.IsHomogeneous 3 → F≠0 →
      dimAtMost (singularCone F) (s+1:ℕ) →
      dimAtMost {x | eval x Q=0 ∧ eval x F=0} ((r+1)+(s+1)-2:ℕ) →
      dimAtMost (singularCI ![Q,F]) (s+1+d:ℕ) →
      ∃ u : Fin ((r+1)*(s+1)) → Fin (D+1),
        let L := chartSectionMap (finSumFinEquiv : Fin (r+1) ⊕ Fin (s+1) ≃ Fin ((r+1)+(s+1))) (fun j ↦ ((u j).val:k))
        let q := linearPullback L Q
        let f := linearPullback L F
        q≠0 ∧ f≠0 ∧ singularCone f ⊆ {0} ∧
          affineDim {x | eval x q=0 ∧ eval x f=0}=↑((r+1)-2) ∧
          dimAtMost (singularCI ![q,f]) d ∧ (d=0 → singularCI ![q,f] ⊆ {0}) := by
  let n := (r+1)+(s+1)
  obtain ⟨a,cut⟩ := graphSection_fibrePolynomial r (s+1) n 3 ((r+1)-2) (Nat.succ_pos s)
  obtain ⟨b,sing⟩ := graphSection_fibrePolynomial r (s+1) n (n*n+3) d (Nat.succ_pos s)
  obtain ⟨c,cubic⟩ := graphSection_cubicSmoothPolynomial r s ((r+1)+s)
  obtain ⟨g,tangent⟩ := graphSection_conormalPolynomial r s n
  refine ⟨a+b+c+g,?_⟩
  intro k _ _ large Q F homQ homF nF dimF dimZ dimS
  let e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin n := finSumFinEquiv
  let Z : Chart k n := ⟨[Q,F],[]⟩
  have cz : Z.carrier = {x | eval x Q=0 ∧ eval x F=0} := by
    ext x
    change (_ ∧ _) ↔ eval x Q=0 ∧ eval x F=0
    simp [Z]
  have bounded : Z.bounded 3 := by
    refine ⟨by simp [Z],?_⟩
    intro f hf
    obtain rfl | rfl : f=Q ∨ f=F := by simpa [Z] using hf
    · exact homQ.totalDegree_le.trans (by decide)
    · exact homF.totalDegree_le
  have size : (s+1)+((r+1)-2)=n-2 := by dsimp [n];omega
  obtain ⟨A,na,da,goodA⟩ := cut k Z e bounded (by rw [cz,size];exact dimZ)
  obtain ⟨B,nb,db,goodB⟩ := sing k (pairSingularChart Q F) e (pairSingularChart_bounded homQ.totalDegree_le homF.totalDegree_le)
    (by rw [pairSingularChart_carrier];exact dimS)
  obtain ⟨C,nc,dc,goodC⟩ := cubic k F e homF nF dimF
  obtain ⟨G,ng,dg,goodG⟩ := tangent k Q F e homQ homF dimZ
  have deg : (A*B*C*G).totalDegree≤a+b+c+g := by
    apply (totalDegree_mul ..).trans (Nat.add_le_add _ dg)
    apply (totalDegree_mul ..).trans (Nat.add_le_add _ dc)
    exact (totalDegree_mul ..).trans (Nat.add_le_add da db)
  obtain ⟨u,hit⟩ := positiveChar_boundedPolynomialValue _ (mul_ne_zero (mul_ne_zero (mul_ne_zero na nb) nc) ng) deg large
  simp only [map_mul,mul_ne_zero_iff] at hit
  let W (j) := ((u j).val:k)
  let L := chartSectionMap e W
  let q := linearPullback L Q
  let f := linearPullback L F
  have smooth := goodC W hit.1.2
  obtain ⟨J,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (chartSectionMap_injective e W))
  have sectionDim : dimAtMost {x | eval x q=0 ∧ eval x f=0} ((r+1)-2:ℕ) := by
    apply dimAtMost_of_affineDim_le
    apply (linearImage_dimension_le (Z.carrier ∩ chartSection e W) _ L J _ (fun x _ ↦ DFunLike.congr_fun inv x)).trans
      (affineDim_le_of_dimAtMost (goodA W hit.1.1.1))
    intro x hx
    rw [cz]
    exact ⟨⟨(eval_linearPullback ..).symm.trans hx.1,(eval_linearPullback ..).symm.trans hx.2⟩,chartVector_mem e W x⟩
  have hq : q.IsHomogeneous 2 := homogeneous_linearPullback L homQ
  have hf : f.IsHomogeneous 3 := homogeneous_linearPullback L homF
  obtain ⟨nq,nf,expected⟩ := pairSection_expectedDimension (by omega) (Q:=q) (F:=f)
    (by rw [eval_zero];exact hq.coeff_eq_zero (by simp)) (by rw [eval_zero];exact hf.coeff_eq_zero (by simp)) sectionDim
  have singDim : dimAtMost (singularCI ![q,f]) d := by
    have bounds := goodB W hit.1.1.2
    rw [pairSingularChart_carrier] at bounds
    apply dimAtMost_of_affineDim_le
    exact (linearImage_dimension_le _ _ L J (pairSection_singularMapsTo Q F e W homF smooth (goodG W hit.2))
      (fun x _ ↦ DFunLike.congr_fun inv x)).trans (affineDim_le_of_dimAtMost bounds)
  refine ⟨u,nq,nf,smooth,expected,singDim,?_⟩
  intro zero
  apply pairSingular_zeroDim_smooth hq hf
  simpa only [zero,Nat.cast_zero] using singDim

end DimensionGrowth
