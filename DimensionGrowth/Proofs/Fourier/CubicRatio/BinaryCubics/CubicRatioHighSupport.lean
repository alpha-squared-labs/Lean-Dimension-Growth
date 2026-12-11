/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioFixedRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The original ternary high-degree support in `Claim.cubicRatio`. The uniform chart
bound is selected before the finite field and all coefficients. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph

/-- The Fourier rank support estimate controls the codimension and complexity of every actual
support. The codimension grows with the cohomological degree. -/
theorem ternaryDegreeSupports (hFourierSupport : Claim.fourierSupport referenceEtale) :
    ∃ p₀ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Poly k 3) (U : k) (ψ : AddChar k ℂ), P.totalDegree≤3 → P≠0 → U≠0 → ψ≠1 →
      ∀ i : ℕ, let Z := {w | referenceEtale.rank (ratioPhase P U) ψ w i≠0}
        complexity Z b ∧ codimAtLeast Z (i-4) := by
  obtain ⟨c,size⟩ := fixedSize
  obtain ⟨b,p,support⟩ := hFourierSupport c
  refine ⟨max 2 p,4+b,?_⟩
  intro k _ _ high P U ψ deg nz hu nt i
  let T := fixedTwists P U
  let X := ratioGraph P U 0
  let Z := {w | referenceEtale.rank (ratioPhase P U) ψ w i ≠ 0}
  have odd : ringChar k≠2 := ((le_max_left ..).trans_lt high).ne'
  have cap : affineDim X ≤ (4:ℕ) := (dimension_le _ _ _ ⟨_,graph_complexity P deg U 0⟩).trans
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 4))
  obtain ⟨e,eq,emax⟩ : ∃ e : ℕ, affineDim X=e ∧ e≤4 := by
    rcases dimAtMost_of_affineDim_le X cap with empty|⟨e,eq,le⟩
    · exact ((graph_nonempty P U 0).ne_empty empty).elim
    · exact ⟨e,eq,by exact_mod_cast le⟩
  let supp := fun z : Vec (Alg k) 0 ↦ {w | referenceEtale.rank T.family ψ (Fin.append z w) i≠0}
  have dim (z : Vec (Alg k) 0) : affineDim (T.domain z)=e := eq
  have equiv (z : Vec (Alg k) 0) : supp z=Z := by
    rw [Subsingleton.elim z 0]
    ext w
    exact not_congr (congrArg (· = 0) (rank_eq_fixed odd P deg nz U hu ψ w i).symm).to_iff
  have main := support k ((le_max_right ..).trans_lt high) 0 6 4 T ψ nt (size _ P deg U)
    (fun _ ↦ rfl) (fixedFinite P U) e i
  have cx := main.1.pullCoordinates (fun j : Fin (0+4) ↦ j)
  have mask : {y : Vec (Alg k) 4 | y ∘ (fun j : Fin (0+4) ↦ j) ∈
      joint (fun z ↦ {w | affineDim (T.domain z)=e ∧ w ∈ supp z})} = Z := by
    ext y
    change (affineDim (T.domain _) = e ∧ back (m:=0) (n:=4) y ∈ supp _) ↔ y ∈ Z
    rw [dim,equiv,show back (m:=0) (n:=4) y=y from funext fun j ↦ congrArg y (Fin.ext (Nat.zero_add j.val))]
    simp
  have cd := (main.2 0 (dim 0)).1
  change codimAtLeast (supp 0) (i-e) at cd
  rw [equiv] at cd
  have cz : complexity Z (4+b) := by rw [←mask]; exact cx
  refine ⟨cz,?_⟩
  rcases cd with empty|⟨le,bound⟩
  · exact Or.inl empty
  · refine Or.inr ⟨by omega,bound.trans ?_⟩
    exact_mod_cast (show 4-(i-e)≤4-(i-4) by omega)

/-- The complete exceptional set D in the ternary part of `Claim.cubicRatio`. -/
theorem ternaryHighSupport_bound (hFourierSupport : Claim.fourierSupport referenceEtale) :
    ∃ p₀ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Poly k 3) (U : k) (ψ : AddChar k ℂ), P.totalDegree≤3 → P≠0 → U≠0 → ψ≠1 →
      let D := {w | ∃ i ≥ 5, referenceEtale.rank (ratioPhase P U) ψ w i≠0}
      complexity D b ∧ codimAtLeast D 1 := by
  obtain ⟨p,b,H⟩ := ternaryDegreeSupports hFourierSupport
  refine ⟨max 2 p,b+b+b+b,?_⟩
  intro k _ _ hi P U ψ deg nz hu nt
  have odd : ringChar k≠2 := ((le_max_left ..).trans_lt hi).ne'
  let Z := fun i : ℕ ↦ {w | referenceEtale.rank (ratioPhase P U) ψ w i≠0}
  have bound (j : ℕ) (lo : 5≤j) : complexity (Z j) b ∧ codimAtLeast (Z j) 1 := by
    obtain ⟨cx,cd⟩ := H k ((le_max_right ..).trans_lt hi) P U ψ deg nz hu nt j
    refine ⟨cx,?_⟩
    rcases cd with empty|⟨le,dim⟩
    · exact Or.inl empty
    · refine Or.inr ⟨by decide,dim.trans ?_⟩
      exact_mod_cast (show 4-(j-4)≤4-1 by omega)
  have eq : (⋃ j : Fin 4, Z (5+j.val)) = Z 5 ∪ Z 6 ∪ Z 7 ∪ Z 8 := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j,hj⟩;fin_cases j <;> tauto
    · rintro (((h|h)|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  dsimp only
  rw [ternaryHighSupport odd P deg U ψ]
  change complexity (⋃ j : Fin 4,Z (5+j.val)) _ ∧ codimAtLeast _ _
  rw [eq]
  exact ⟨complexity_union_add (complexity_union_add (complexity_union_add (bound 5 (by decide)).1 (bound 6 (by decide)).1)
    (bound 7 (by decide)).1) (bound 8 (by decide)).1,
    codimAtLeast_union (codimAtLeast_union (codimAtLeast_union (bound 5 (by decide)).2 (bound 6 (by decide)).2)
      (bound 7 (by decide)).2) (bound 8 (by decide)).2⟩

end DimensionGrowth.CubicRatio
