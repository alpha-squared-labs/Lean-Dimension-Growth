/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalIntersectionFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceDescendedRadicalCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility

/-! The entire rank-four alternative of `Claim.conjugateRadicalPair` in the original
coefficient field. Restriction to the intersection gives a rank-two
flag with descended radical, including for identically singular
pencils of first polars. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Rank-four conjugate-pair counting in the original box under coefficient-height and
short-vertex bounds. -/
theorem conjugateRankFour_boxCount (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ η : ℝ)
    (hn : 10 ≤ n) (one : 1 ≤ A₀) (positive : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → effective F = 8 → singularCodim F 3 →
      2 ≤ B → shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
      ∀ (H : Submodule K (Vec K n)) (A A' S S' : Submodule (Alg K) (Vec (Alg K) n)),
      normalFlag (geometric F) A S (baseSpace H) 4 → normalFlag (geometric F) A' S' (baseSpace H) 4 →
      finrank (Alg K) S+3=n → A ≠ A' → S ≠ S' → A ≤ S ⊓ S' → A' ≤ S ⊓ S' →
      (∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A : Set _) ∨
        extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A' : Set _)) →
      (∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A' : Set _)) →
      ∃ I D : Submodule K (Vec K n), baseSpace I=A ⊓ A' ∧ baseSpace D=A ⊔ A' ∧
        (planeHeight D ≤ A₀*B^2 → CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η))) := by
  obtain ⟨C,pC,count⟩ := fiveSpaceSmallRadical_pairFlagBox latticeMinima divisibilityOnFlag K n hn A₀ η one positive
  refine ⟨C,pC,?_⟩
  intro F B cubic eff cod big free height H A A' S S' flag flag' width ne ns cross cross' orbit swaps
  obtain ⟨inter,sum⟩ := conjugatePlanes_descend A A' ne orbit swaps
  obtain ⟨σ,eq⟩ := swaps
  have act : geometricPlaneAction n σ A=A' := SetLike.coe_injective eq
  have same := (geometricPlaneAction_finrank σ A).symm.trans
    (congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) P) act)
  obtain ⟨induced,_⟩ := conjugateRadical_intersectionFlag cubic H flag flag' width same ne ns cross cross' sum
  obtain ⟨_,_,size,rank⟩ := conjugateRankFour_radicalDimensions cubic.1 eff cod flag flag' width ne same sum
  have bound : coeffHeight F ≤ A₀*B^A₀ := height.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (zero_le_one.trans one))
  have noShort : shortFree F B := fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans
    (le_mul_of_one_le_left (by linarith) one)⟩
  exact ⟨_,_,inter,sum,fun cheap ↦ count F _ B _ _ 2 cubic eff big noShort bound size cheap
    (conjugateRadicals_groundSumSingular cubic.1 flag flag' (cross'.trans inf_le_left) sum) rank induced (by decide)⟩

end DimensionGrowth
