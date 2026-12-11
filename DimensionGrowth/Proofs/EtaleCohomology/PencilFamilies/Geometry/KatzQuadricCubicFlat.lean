/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricPencil
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientReducedSections
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs

/-! Katz, Theorem 13, applied to the homogeneous quadric–cubic pencil.
The expected dimensions of the fixed cone and each moving cut give flatness
over the original parameter line, including at nonreduced members. -/

public noncomputable section
open MvPolynomial AlgebraicGeometry
namespace DimensionGrowth.Katz.ProjectivePencil
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {M : ℕ}

/-- The moving equation avoids all associated components of the fixed complete
intersection. The argument uses its scheme ideal and does not require it to be radical. -/
theorem pairSection_nonZeroDivisor (Q F L : Poly K (M+1)) (width : 3 ≤ M)
    (q0 : eval 0 Q = 0) (f0 : eval 0 F = 0)
    (pairDim : affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(M-1))
    (cutDim : affineDim (homogeneousSection Q F L) ≤ ↑(M-2)) :
    Ideal.Quotient.mk (Ideal.span {Q,F}) L ∈ nonZeroDivisors _ := by
  let I : Ideal (Poly K (M+1)) := Ideal.span {Q,F}
  have nz := (pairSection_expectedDimension (by omega : 2 ≤ M+1) q0 f0
    (dimAtMost_of_affineDim_le _ (d := M+1-2) (by simpa only [show M+1-2=M-1 by omega] using pairDim.le))).1
  have cop := pair_isRelPrime_of_codimension nz (by
    rw [pairDim]
    exact_mod_cast (show M-1+1 < M+1 by omega))
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I L * Ideal.Quotient.mk I x = 0 at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply polynomialPair_detectedAtMinimalPrimes Q F nz cop x
  intro P minP
  refine ⟨L, ?_, hx⟩
  intro member
  have sub : zeroLocus K P ⊆ homogeneousSection Q F L := fun x h ↦
    ⟨h Q (minP.le (Ideal.subset_span (Set.mem_insert ..))),
      h F (minP.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))), h L member⟩
  have upper := (affineDim_mono sub).trans cutDim
  have bad := (pairComponent_dimensionLower Q F nz P minP).trans (add_le_add_left upper 2)
  have strict : ((M-2 : ℕ) : WithBot ℕ∞) + 2 < (M+1 : ℕ) := by
    exact_mod_cast (show M-2+2 < M+1 by omega)
  exact strict.not_ge bad

variable {k : Type} [Field k] (q f : Poly k (M+1)) (v : Vec k M)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
local notation "P" => quadricCubic q f v hq hf
local notation "V" => rename (Fin.castAdd 1) (geometric (linForm v))
local notation "z₀" => X (R := Alg k) (Fin.last M)

/-- The ideal on the geometric fixed cone retains the two given equations with
their multiplicities. -/
theorem quadricCubic_geometricIdeal :
    (P).geometricIdeal (Ω := Alg k) = Ideal.span {geometric q, geometric f} := by
  change (Ideal.span (Set.range ![q,f])).map (MvPolynomial.map (algebraMap k (Alg k))) = _
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [geometric]
  · rintro (rfl | hx)
    · exact ⟨0,rfl⟩
    · exact ⟨1,Set.mem_singleton_iff.mp hx |>.symm⟩

/-- The dimension hypotheses of the KATZ node alone give flatness over k[T].
They are measured on the affine cones after extending k to its algebraic closure. -/
theorem quadricCubic_projection_flat (width : 3 ≤ M)
    (pairDim : affineDim {x | eval x (geometric q) = 0 ∧ eval x (geometric f) = 0} = ↑(M-1))
    (fibres : ∀ t : Alg k, affineDim (homogeneousSection (geometric q) (geometric f) (V - C t*z₀))
      ≤ ↑(M-2)) : Flat (P).projection := by
  apply (P).projection_flat_of_members (Ω := Alg k)
  intro t
  rw [quadricCubic_geometricIdeal]
  change Ideal.Quotient.mk _ (map _ (rename (Fin.castAdd 1) (linForm v)) - C t * map _ (X (Fin.last M))) ∈ _
  rw [map_rename, map_X]
  apply pairSection_nonZeroDivisor _ _ _ width _ _ pairDim (fibres t)
  · have h : (geometric q).IsHomogeneous 2 := hq.map _
    rw [eval_zero]
    exact h.coeff_eq_zero (d := 0) (by simp)
  · have h : (geometric f).IsHomogeneous 3 := hf.map _
    rw [eval_zero]
    exact h.coeff_eq_zero (d := 0) (by simp)

end DimensionGrowth.Katz.ProjectivePencil
