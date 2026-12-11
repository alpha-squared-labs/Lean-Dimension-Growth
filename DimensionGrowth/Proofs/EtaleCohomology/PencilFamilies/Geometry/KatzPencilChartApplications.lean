/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilChartVanishing

/-! The same compact Leray cutoff supplies the singular-at-infinity
estimate and the all-geometric-sections lemma in dimensions four and five. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false

/-- The numerical types occurring in KATZ and `Claim.allGeometricSections`. For each fixed ambient
dimension the finitely many singular-dimension bounds share a threshold. -/
abbrev PencilChartVanishingInRange (ι : Coeff →+* ℂ) : Prop :=
  ∀ n, 4 ≤ n → n ≤ 6 → ∃ p₀, ∀ b ≤ n-3, ProperPencilChartVanishing ι n b p₀

/-- Recover the KATZ numerical input for the original homogenizations. -/
theorem wittTraceInRange_of_chart (E : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (E.withGeometricRanks ι)) (betti : Claim.uniformBetti (E.withGeometricRanks ι))
    (chart : PencilChartVanishingInRange ι) (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    ∀ b ≤ n-3, ∃ C p₀, ProperPencilWittTraceBound (ι.comp (algebraMap ℚ_[2] Coeff)) n b C p₀ := by
  obtain ⟨p₀,van⟩ := chart n lo hi
  obtain ⟨C,N,_,bound⟩ := properPencilWittTraceBound_of_chart E ι trace betti n (by omega)
  exact fun b cap ↦ ⟨C,max N p₀,bound b cap p₀ (van b cap)⟩

/-- The given KATZ specialization supplies the critical surjection used by `Claim.allGeometricSections`
on the same pencil as the chart, including every singular parameter. -/
theorem allGeometricSections_of_chart (E : EtaleData) (ι : Coeff →+* ℂ)
    (chart : PencilChartVanishingInRange ι) (katz : Claim.singularAtInfinity (E.withGeometricRanks ι))
    (trace : Claim.traceAndWeights (E.withGeometricRanks ι)) (betti : Claim.uniformBetti (E.withGeometricRanks ι)) :
    Claim.allGeometricSections := by
  apply PencilSections.allGeometricSections_of_rankCutoff _ trace betti
  intro M hM
  obtain ⟨N,van⟩ := chart M (by omega) (by omega)
  obtain ⟨S,specialize⟩ := PencilSections.specialization_of_fibreDimensions _ katz M hM
  obtain ⟨T,top⟩ := ProjectivePencil.quadricCubic_twistedLineCompactTwo_uniform M
  obtain ⟨W,wild⟩ := ProjectivePencil.quadricCubic_wildAction_uniform M
  let p₀ := max (max 2 N) (max S (max T W))
  refine ⟨p₀,?_⟩
  intro k _ _ large q f v ψ a nt nv ha hq hf dim
  have odd : ringChar k ≠ 2 := ne_of_gt (by dsimp [p₀] at large; omega)
  let c := complexWittCharacter (ι.comp (algebraMap ℚ_[2] Coeff)) ψ odd
  let P := ProjectivePencil.quadricCubic q f v hq hf
  have small : ∀ t : Alg k,
      let L := rename (Fin.castAdd 1) (geometric (linForm v)) - C t * X (Fin.last M)
      dimAtMost (singularCI ![geometric q,geometric f,L]) (a+1) := by
    intro t L
    have mask : singularCI ![geometric q,geometric f,L] = {x |
        x ∈ homogeneousSection (geometric q) (geometric f) L ∧ (jacobian ![geometric q,geometric f,L] x).rank < 3} := by
      ext x
      simp [singularCI,homogeneousSection,Fin.forall_fin_succ]
    rw [mask]
    simpa only [Nat.cast_add,Nat.cast_one] using dimAtMost_of_affineDim_le _ (d := a+1) (dim.2.2 t).2
  have geom (z : Alg k) : P.memberGeometry z (M-3) a :=
    ⟨ProjectivePencil.quadricCubic_projection_flat q f v hq hf (by omega) dim.1 (fun t ↦ (dim.2.2 t).1.le),
      ProjectivePencil.quadricCubic_traitGeneric_dimension q f v hq hf (by omega) (fun t ↦ (dim.2.2 t).1.le) z,
      ProjectivePencil.quadricCubic_specialSingular_dimension q f v hq hf z a (small z)⟩
  have range : P.specializationRange (M-2+a) := by
    intro z i hi
    rw [← geometricPencilSpecialization_eq E v hq hf z i]
    exact specialize k (by dsimp [p₀] at large; omega) q f v a hq hf nv ha dim z i hi
  have control := pencilTwistControl_of_top q f v hq hf c nt odd
    (wild k (by dsimp [p₀] at large; omega) q f v hq hf)
    (top k (by dsimp [p₀] at large; omega) q f v hq hf).finite
  exact pencilChart_rankCutoff E ι trace q f v hq hf odd ψ nt (M-2+a)
    (van a (by omega) k (by dsimp [p₀] at large; omega) odd q f v hq hf ψ c nt nv geom range control)

end DimensionGrowth.Katz
