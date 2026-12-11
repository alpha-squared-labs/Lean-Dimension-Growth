/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryTwelveSharp
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineNonsingularOutputCount

/-! The global geometric alternatives in the ten- and eleven-coordinate
residual family. A local finite-field table is unnecessary on a cubic
already counted by one of these original number-field estimates. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Either there is a maximal linear singular component, or a single
nonsingular binary output is accompanied by an actual rank-nine Hessian
somewhere on the geometric affine space. The output hyperplane descends. -/
def ninePositiveGlobalCase {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  spanCase F 4 ∨ ((∃ x,9≤(hessian (geometric F) x).rank) ∧ ∃ (H : Submodule K (Vec K n))
    (E S : Submodule (Alg K) (Vec (Alg K) n)),oneBinaryOutput (geometric F) E S (baseSpace H) ∧ finrank (Alg K) S+3=n)

private theorem oneOutput_scale {k : Type} [Field k] {n : ℕ} (u : kˣ) (F : Poly k n)
    {E S H : Submodule k (Vec k n)} (output : oneBinaryOutput F E S H) :
    oneBinaryOutput ((u:k) • F) E S H := by
  obtain ⟨es,sh,dim,L,f,Q,sur,nf,sym,det,ker,kerf,values⟩ := output
  refine ⟨es,sh,dim,L,(u:k) • f,Q,sur,smul_ne_zero u.ne_zero nf,sym,det,ker,?_,?_⟩
  · intro v
    simpa [u.ne_zero] using kerf v
  · intro v x
    have scale : polar ((u:k) • F) v.val=C (u:k)*polar F v.val := by
      simp only [polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [scale,map_mul,eval_C,values]
    simp [mul_assoc]

/-- The exclusions in the residual box are geometric predicates of the
projective equation. Balancing the integral coefficients preserves both. -/
theorem ninePositiveGlobalCase_unitScale {K : Type} [Field K] {n : ℕ} (u : Kˣ) (F : Poly K n) :
    ninePositiveGlobalCase ((u:K) • F) ↔ ninePositiveGlobalCase F := by
  have step (v : Kˣ) (G : Poly K n) : ninePositiveGlobalCase G → ninePositiveGlobalCase ((v:K) • G) := by
    let a : (Alg K)ˣ := Units.map (algebraMap K (Alg K)) v
    have eq : geometric ((v:K) • G)=(a:Alg K) • geometric G := by
      simp only [geometric,smul_eq_C_mul,map_mul,MvPolynomial.map_C]
      rfl
    rintro (⟨Z,base,dim⟩|⟨⟨x,rk⟩,H,E,S,output,dim⟩)
    · left
      refine ⟨Z,?_,dim⟩
      have sing : singularCone (geometric ((v:K) • G))=singularCone (geometric G) := by
        rw [eq]
        ext z
        simp [singularCone,smul_eq_C_mul,a.ne_zero]
      exact (show maxSingularComponent (geometric ((v:K) • G)) Z by simpa only [maxSingularComponent,sing] using base)
    · right
      rw [eq]
      refine ⟨⟨x,?_⟩,H,E,S,oneOutput_scale a (geometric G) output,dim⟩
      have scaled : hessian ((a:Alg K) • geometric G) x=(a:Alg K) • hessian (geometric G) x := by
        ext i j
        simp [hessian,smul_eq_C_mul]
      rwa [scaled,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr a.ne_zero)]
  exact ⟨fun h ↦ by simpa [smul_smul] using step u⁻¹ ((u:K) • F) h,step u F⟩

/-- First remove both counted global geometries from the residual rational
point count. The combined dilation is fixed before the choice of equation. -/
theorem nineVariableQuadricSpan_of_tenElevenOutsideGlobal (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (lattice : Claim.latticeMinima) (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (det : Claim.hessianFlagHeight)
    (boxes : Claim.boxesAndGrid) (linear : Claim.maximalLinearComponent)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤11 →
      ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ¬ninePositiveGlobalCase F)) :
    Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_tenEleven pub quad lattice seven ind strong flags sectionBound det boxes linear
  intro K _ _ n small fit
  obtain ⟨a,ha,remaining⟩ := lower K n small fit
  obtain ⟨b,hb,nondeg⟩ := nineNonsingularOutput_projective det sectionBound K n small
  refine ⟨max a b,ha.trans (le_max_left ..),?_⟩
  intro η pos
  obtain ⟨c,pc,count⟩ := (((linear K n).union nondeg).union remaining) η pos
  refine ⟨c,pc,?_⟩
  rintro F geo B big ⟨flag,eff,low,free⟩
  apply count F geo B big
  have shrink {r : ℝ} (le : r≤max a b) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  by_cases hit : ninePositiveGlobalCase F
  · rcases hit with power|⟨rk,output⟩
    · exact Or.inl (Or.inl ⟨by omega,flag.1,power⟩)
    · exact Or.inl (Or.inr ⟨eff,flag.1,low,shrink (le_max_right ..),rk,output⟩)
  · exact Or.inr ⟨flag,eff,low,shrink (le_max_left ..),hit⟩

end DimensionGrowth
