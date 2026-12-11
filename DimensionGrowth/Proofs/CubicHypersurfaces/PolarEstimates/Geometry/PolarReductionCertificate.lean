/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate

/-! One certificate for all the displacement dimensions in the polar estimates in singular
codimension at least five and the polar pencil estimates in singular codimension four. The
original integral equation determines the certificate; its norm exponent depends only on the
number field and the ambient rank. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The same good reduction preserves all original Hessian rank strata,
with or without the equation, and all dimension bounds on the loci of
polar fibre jumps. The property of the fibre dimension is arbitrary. -/
theorem polarDisplacement_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ A : ℕ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) n, F.totalDegree≤3 →
      (∀ v,integralWidth (F.coeff v:K) T) →
      let f := geometric (map (algebraMap (𝓞 K) K) F)
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^A ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z≠0 →
          let g := geometric (map ρ F)
          (∀ (r : Fin (n+1)) (cut : Bool),
            affineDim {h | (cut=true → eval h g=0) ∧ (hessian g h).rank≤r.val} =
            affineDim {h | (cut=true → eval h f=0) ∧ (hessian f h).rank≤r.val}) ∧
          ∀ (d : Fin (n+1)) (P : WithBot ℕ∞ → Prop),
            dimAtMost {h | P (affineDim (polarInfinity f h))} d.val →
            dimAtMost {h | P (affineDim (polarInfinity g h))} d.val := by
  let p := FlagParameters n
  let U : Poly (Poly ℤ p) n := flagCubicModel X
  choose H rank using fun r : Fin (n+1) ↦ fun cut : Bool ↦ hessianCut_reductionTests U r.val cut
  choose S fibre using fun d : Fin (n+1) ↦ polarFibreJump_reductionTests U d.val
  let V := Finset.univ.biUnion (fun r ↦ Finset.univ.biUnion (H r))
  let W := Finset.univ.biUnion S
  obtain ⟨A,cert⟩ := tests_normProduct K (V ∪ W)
  refine ⟨A,?_⟩
  intro T big F deg width f
  let t (i : Fin p) := F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ U=F := smoothCubic_originalFamily F deg
  obtain ⟨z,nz,sz,preserve⟩ := cert T t big (fun i ↦ width _)
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good g
  let φ := ((algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)).comp θ
  let ψ := ((algebraMap k (Alg k)).comp ρ).comp θ
  have generic : map φ U=f := by
    rw [show φ=_ from rfl,←map_map,model]
    exact (map_map ..).symm
  have special : map ψ U=g := by
    rw [show ψ=_ from rfl,←map_map,model]
    exact (map_map ..).symm
  have keep (v) (hv : v∈V ∪ W) : ψ v=0 ↔ φ v=0 := by
    change algebraMap k (Alg k) (ρ (θ v))=0 ↔ algebraMap K (Alg K) ((θ v:𝓞 K):K)=0
    rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective,
      map_eq_zero_iff _ (algebraMap K (Alg K)).injective, RingOfIntegers.coe_eq_zero_iff]
    exact preserve (RingHom.ker ρ) good v hv
  constructor
  · intro r cut
    simpa only [generic,special] using rank r cut (Alg k) (Alg K) ψ φ (fun v hv ↦ keep v
      (Finset.mem_union_left W (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨cut,Finset.mem_univ _,hv⟩⟩)))
  · intro d P
    simpa only [generic,special] using fibre d (Alg K) (Alg k) φ ψ (fun v hv ↦
      (keep v (Finset.mem_union_right V (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hv⟩))).symm) P

end DimensionGrowth
