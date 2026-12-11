/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCompactCharacterComparisons
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCompactCharacterComparisons
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedCharacterEnds

/-! The remaining comparison for the curve descent is in the first compact
cohomology of the original marked open, for two nontrivial character lines
in distinct binary coefficient orbits. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)

/-- Among coinduced characters of odd cyclic subgroups, compare H¹ with
compact support on the given open for equal-kernel nontrivial characters
outside each other's binary coefficient orbit. -/
def SameKernelFirstRankComparisons : Prop :=
  ∀ (H : Subgroup (Γ)), IsCyclic H → ¬ 2 ∣ Nat.card H →
    ∀ (S : Type) [Field S] [Finite S] [Algebra (κ) S],
      letI : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
      ∀ α β : H →* Sˣ, α ≠ 1 → β ≠ 1 → α.ker = β.ker → ¬BinaryConjugate α β →
        ∀ (A : GenericCurveLocalSystem (Alg k) D.u ((induce H α).comp (res)))
          (B : GenericCurveLocalSystem (Alg k) D.u ((induce H β).comp (res))),
          finrank S ((fourierCompactModuleFunctor D.u S 1).obj A.F) =
            finrank S ((fourierCompactModuleFunctor D.u S 1).obj B.F)

/-- On this very same marked curve and common cover the first-rank
comparisons are equivalent to the compact Euler tests. -/
theorem sameKernelFirstRankComparisons_iff_compact (odd : ringChar k ≠ 2) :
    SameKernelFirstRankComparisons D C ↔ SameKernelCompactComparisons D C := by
  let := Fintype.ofEquiv P D.boundary
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have onto : Function.Surjective (res) := AlgEquiv.restrictNormalHom_surjective _
  constructor
  · intro first H cyclic oddH S _ _ _ α β same orbit A B
    let : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
    by_cases trivial : α = 1
    · have hβ : β = 1 := MonoidHom.ker_eq_top_iff.mp (same.symm.trans (MonoidHom.ker_eq_top_iff.mpr trivial))
      subst α
      subst β
      exact A.compactEuler_eq B
    have nt : β ≠ 1 := fun eq ↦ trivial (MonoidHom.ker_eq_top_iff.mp (same.trans (MonoidHom.ker_eq_top_iff.mpr eq)))
    rw [A.compactEuler_coindCharacter H α (res) trivial onto, B.compactEuler_coindCharacter H β (res) nt onto,
      first H cyclic oddH S α β trivial nt same orbit A B]
  · intro compact H cyclic oddH S _ _ _ α β ntα ntβ same orbit A B
    let : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
    have eq := compact H cyclic oddH S α β same orbit A B
    rw [A.compactEuler_coindCharacter H α (res) ntα onto, B.compactEuler_coindCharacter H β (res) ntβ onto] at eq
    exact_mod_cast (neg_injective eq)

/-- Descent data whose sole character comparison asks for this first compact
rank on the original open, with its original finite coefficient field extension. -/
def IntegralCurveFirstRankComparisonModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (T : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E T) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
        ∃ C : CommonConductorCover Q, (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤
          (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N).ker ∧
          SameKernelFirstRankComparisons D C

/-- The first compact rank comparisons on nonconjugate, nontrivial characters
give the integral descent premise used by the fourth FOURIER assertion. -/
theorem descentModels_of_firstRankComparisonModels (models : IntegralCurveFirstRankComparisonModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_compactComparisonModels
  intro k _ _ P T odd
  obtain ⟨Q,D,tests⟩ := models k P T odd
  refine ⟨Q,D,fun wild ↦ ?_⟩
  obtain ⟨C,descends,rank⟩ := tests wild
  exact ⟨C,descends,(sameKernelFirstRankComparisons_iff_compact D C odd).mp rank⟩

end DimensionGrowth.Fourier
