/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The codimension-five locus for physical endpoint deletions in the quadric-span count in
effective rank at least ten, including the kernel of the effective projection in the original
displacement space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Outside the prescribed section vertex, displacements of Hessian
rank at most two form a locus of uniformly bounded complexity and
codimension at least five, allowing an arbitrary original vertex. -/
theorem positiveFlag_lowHessian_original (n s : ℕ) (large : 9≤s) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n), 3<ringChar k →
      geoForm 3 F → effective F=s → singularCodim F 3 → ∀ H : Submodule k (Vec k n),
      positiveBinaryFlag (geometric F) (baseSpace H) →
      let T := {h | h∉sectionVertex (geometric F) (baseSpace H) ∧ (hessian (geometric F) h).rank≤2}
      complexity T b ∧ codimAtLeast T 5 := by
  obtain ⟨b,complex⟩ := oppositeLowRank_complexity n
  refine ⟨b,?_⟩
  intro k _ _ F char geo eff codim H pos T
  refine ⟨complex (Alg k) (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) (geo.1.map _),?_⟩
  let φ := algebraMap k (Alg k)
  have high := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:Alg k)≠0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec (Alg k) j).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let H₀ := H.map L
  obtain ⟨saturated,posG⟩ := positiveFlag_originalHyperplaneQuotient L onto eq geo.1 codim H pos
  change H=H₀.comap L at saturated
  let P := (L.toMatrix'.map φ).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have E := (geometricPositiveFlag_surjectiveQuotient L onto eq geo.1 codim H₀).1
  rw [←saturated] at E
  let Z := {u | u∉sectionVertex (geometric G) (baseSpace H₀) ∧ (hessian (geometric G) u).rank≤2}
  have pullback : T=P ⁻¹' Z := by
    ext h
    have vertex : h∈sectionVertex (geometric F) (baseSpace H) ↔ P h∈sectionVertex (geometric G) (baseSpace H₀) := by
      change h∈sectionVertexSpace (geometric F) (baseSpace H) ↔ _
      rw [E]; rfl
    have rank : (hessian (geometric F) h).rank=(hessian (geometric G) (P h)).rank := by
      rw [ground]
      exact cubicHessian_rank_surjectivePullback P sur (G:=geometric G) (geoG.1.map φ) h
    exact and_congr (not_congr vertex) (rank ▸ Iff.rfl)
  have tests := positiveFlag_oppositeTests (geoG.1.map φ)
    ((effective_baseChange (E:=Alg k) G).trans full) large posG
  have low : dimAtMost Z (s-5:ℕ) := cubicLowRank_dimensionOfOppositeTests _ _ tests.1
  have total := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  change s+finrank (Alg k) P.ker=n at total
  refine Or.inr ⟨by omega,?_⟩
  rw [pullback,affineDim_surjection_preimage P sur]
  have sum : s-5+finrank (Alg k) P.ker=n-5 := by omega
  calc
    _ ≤ (s-5:ℕ)+(finrank (Alg k) P.ker:WithBot ℕ∞) :=
      add_le_add_left (affineDim_le_of_dimAtMost low) _
    _ = _ := by rw [←Nat.cast_add,sum]

end DimensionGrowth
