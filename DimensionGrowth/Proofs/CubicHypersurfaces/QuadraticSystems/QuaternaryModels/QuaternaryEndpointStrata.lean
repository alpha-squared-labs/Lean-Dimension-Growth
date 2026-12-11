/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels

/-! Codimension in the original displacement and frequency. The exceptional
conditions on H(p) and v occupy different blocks of coordinates. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem quaternaryCentre_codim {k : Type} [Field k] [IsAlgClosed k] {f : ℕ} (M : NormalForms k 4 f)
    (gen : M.genericallyFinite) (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) :
    codimAtLeast {z : Vec k (4+f) | affineDim (nonzeroCentreEndpointFiber M (front z) (back z)) = 3} (f-1) := by
  classical
  let Z := {z : Vec k (4+f) | affineDim (nonzeroCentreEndpointFiber M (front z) (back z)) = 3}
  refine Or.inr ⟨by omega, ?_⟩
  by_cases small : f ≤ 1
  · rw [Nat.sub_eq_zero_of_le small,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ _)
  let I := vanishingIdeal k (exceptionalQuadricOutputs M)
  obtain ⟨equations,span⟩ := I.fg_of_isNoetherianRing
  let V : Chart k f := ⟨equations.toList,[]⟩
  let U : Chart k 4 := ⟨equations.toList.map (aeval M.outputs),[]⟩
  have ev (g : Poly k f) (x : Vec k 4) : eval x (aeval M.outputs g) = eval (M.mapValue x) g := by
    change aeval (R := k) x (aeval M.outputs g) = _
    rw [comp_aeval_apply,aeval_eq_eval]; rfl
  have hV : V.carrier = exceptionalOutputCone M := by
    change V.carrier = zeroLocus k I
    rw [← span,zeroLocus_span]
    ext y
    simp [V,Chart.carrier,aeval_eq_eval]
  have hU : U.carrier = M.mapValue ⁻¹' V.carrier := by
    ext x
    simp [U,V,Chart.carrier,ev]
  have prod := U.product_dimension V (d := 3) (e := 2)
    (hU ▸ hV ▸ exceptionalOutputCone_preimage M gen) (hV ▸ exceptionalOutputCone_dimAtMost M gen)
  have sub : Z ⊆ (U.product V).carrier := by
    intro z hz
    obtain ⟨vIn,pIn⟩ := quaternaryCentre_exceptional M fib _ _ hz
    apply (U.product_mem V z).mpr
    rw [hU,hV]
    exact ⟨pIn,vIn⟩
  rw [show (4+f)-(f-1) = 5 by omega]
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost prod)

/-- The nonzero-centre geometric inference in the count for four normal variables with finite
projective base. The inverse-image condition used for its last clause also follows from generic
finiteness. -/
theorem fourNormalRows : Claim.fourNormalRows := by
  intro k _ _ f M gen fib
  exact ⟨exceptionalOutputCone_dimAtMost M gen,quaternaryCentre_exceptional M fib,
    fun _ ↦ quaternaryCentre_codim M gen fib⟩

end DimensionGrowth
