/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilTraceReduction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule

/-! The compact group and the exponent for the original affine chart in
Katz's pencil argument. Deligne's weights and the uniform Betti bound are
applied on the same geometric realization as this compact group. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

abbrev pencilChartDomain (Q F : Poly k (n+1)) : Set (Vec (Alg k) n) :=
  {x | eval x (geometric (PencilSections.dehomogenizeLast Q)) = 0 ∧
    eval x (geometric (PencilSections.dehomogenizeLast F)) = 0}

omit [Fintype k] in
theorem pencilChart_constructible (Q F : Poly k (n+1)) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3) :
    ∃ b, complexity (pencilChartDomain Q F) b := by
  obtain ⟨b,bound⟩ := PencilSections.affinePhase_bounded n
  exact Phase.nullaryDomain_constructible (bound k Q F 0 hq hf)

abbrev pencilChartCompact (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2)
    (hf : F.IsHomogeneous 3) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :=
  geometricPolynomialCompactModule (pencilChartDomain Q F) (geometric (linForm v))
    (pencilChart_constructible Q F hq hf) odd ι ψ i

/-- Specialization at and above the critical degree on the actual proper pencil. -/
@[expose] def ProjectivePencil.specializationRange {r : ℕ} (P : ProjectivePencil k n r) (u : ℕ) : Prop :=
  ∀ (z : Alg k) (i : ℕ), u ≤ i →
    Function.Surjective (P.geometricStalkSpecialization z i).map ∧
      (u < i → Function.Bijective (P.geometricStalkSpecialization z i).map)

theorem ProjectivePencil.specializationRange_of_members {r : ℕ} (P : ProjectivePencil k n r)
    (width : 3 ≤ n) {b : ℕ} (cap : b ≤ n-3) (odd : ringChar k ≠ 2)
    (geom : ∀ z : Alg k, P.memberGeometry z (n-3) b) : P.specializationRange (n-2+b) := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro z i hi
  have range := P.geometricStalkSpecialization_range_of_memberGeometry z odd (n-3) b cap (geom z)
  rw [show n-3+b+1 = n-2+b by omega] at range
  exact range i hi

/-- Vanishing of the compact groups of the original affine phase above
the specialization cutoff through degree `2*n`, under the member geometry,
specialization and twist-control hypotheses. -/
@[expose] def ProperPencilChartVanishing (ι : Coeff →+* ℂ) (n b p₀ : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k → ∀ (odd : ringChar k ≠ 2)
    (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (ψ : AddChar k ℂ) (c : ComplexWittCharacter (ι.comp (algebraMap ℚ_[2] Coeff)) ψ), ψ ≠ 1 → v ≠ 0 →
    let P := ProjectivePencil.quadricCubic Q F v hq hf
    (∀ z : Alg k, P.memberGeometry z (n-3) b) → P.specializationRange (n-2+b) → PencilTwistControl P c →
    ∀ i, n-2+b < i → i ≤ 2*n → Subsingleton (pencilChartCompact Q F v hq hf odd ι ψ i)

theorem pencilChart_rankCutoff (E : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (E.withGeometricRanks ι)) (Q F : Poly k (n+1)) (v : Vec k n)
    (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (u : ℕ)
    (van : ∀ i, u < i → i ≤ 2*n → Subsingleton (pencilChartCompact Q F v hq hf odd ι ψ i)) :
    ∀ i > u, (E.withGeometricRanks ι).rank (PencilSections.affinePhase Q F v) ψ 0 i = 0 := by
  intro i hi
  by_cases size : i ≤ 2*n
  · have := van i hi size
    exact (geometricRanks_polynomial _ _ (pencilChart_constructible Q F hq hf) E odd ι ψ i).trans
      (Module.finrank_zero_of_subsingleton (R := Coeff) (M := pencilChartCompact Q F v hq hf odd ι ψ i))
  · obtain ⟨B,bound⟩ := PencilSections.affinePhase_bounded n
    have degrees := (trace k 0 n _ ψ odd (PencilSections.affinePhase_definedOver Q F v)
      ⟨B,bound k Q F v hq hf⟩ nt k (Algebra.ofId k (Alg k)) 0).1
    simpa only [show extendVec (Algebra.ofId k (Alg k)).toRingHom (0 : Vec k 0) = 0 from Subsingleton.elim ..]
      using (degrees i).2.2.2 (by omega)

/-- The bound comes from the affine phase itself, uniformly in both defining
forms, the residue field and the singular-dimension parameter. -/
theorem properPencilWittTraceBound_of_chart (E : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (E.withGeometricRanks ι)) (betti : Claim.uniformBetti (E.withGeometricRanks ι))
    (n : ℕ) (width : 3 ≤ n) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ b ≤ n-3, ∀ p₀, ProperPencilChartVanishing ι n b p₀ →
      ProperPencilWittTraceBound (ι.comp (algebraMap ℚ_[2] Coeff)) n b C (max N p₀) := by
  obtain ⟨N,C,pos,bound⟩ := PencilSections.affinePhase_bound_of_cutoff _ trace betti n
  refine ⟨C,N,pos,?_⟩
  intro b cap p₀ van k _ _ large Q F v hq hf ψ c nt nv P geom control p e _ _ card hp
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ hp.symm
  have range := P.specializationRange_of_members width cap odd geom
  have cutoff := pencilChart_rankCutoff E ι trace Q F v hq hf odd ψ nt (n-2+b)
    (van k ((le_max_right ..).trans_lt large) odd Q F v hq hf ψ c nt nv geom range control)
  rw [c.weightedSum,← quadricCubic_chart_eq_memberTraces Q F v hq hf ψ nt p e card hp]
  exact bound k ((le_max_left ..).trans_lt large) Q F v ψ (n-2+b) hq hf nt cutoff

end DimensionGrowth.Katz
