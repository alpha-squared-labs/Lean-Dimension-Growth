/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveKernelCharacterTests
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveInducedCharacterTests

/-! A sufficient comparison of actual cohomology on the original open.
The contributing pairs have the same kernel and distinct binary Galois orbits. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

/-- Binary coefficient conjugation of character values inside their given finite field. -/
def BinaryConjugate {S H : Type} [Field S] [CharP S 2] [Group H] (α β : H →* Sˣ) : Prop :=
  letI : Algebra (ZMod 2) S := ZMod.algebra _ _
  ∃ a : S ≃ₐ[ZMod 2] S, ∀ h, a (α h : S) = (β h : S)

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)

/-- For each odd cyclic subgroup only the comparisons between distinct coefficient
orbits require a geometric computation; both Euler characteristics concern actual lisse sheaves. -/
def SameKernelCompactComparisons : Prop :=
  ∀ (H : Subgroup (Γ)), IsCyclic H → ¬ 2 ∣ Nat.card H →
    ∀ (S : Type) [Field S] [Finite S] [Algebra (κ) S],
      letI : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
      ∀ α β : H →* Sˣ, α.ker = β.ker → ¬BinaryConjugate α β →
        ∀ (A : GenericCurveLocalSystem (Alg k) D.u ((induce H α).comp (res)))
          (B : GenericCurveLocalSystem (Alg k) D.u ((induce H β).comp (res))), A.compactEuler = B.compactEuler

/-- Subgroup permutations and binary coefficient conjugation supply all the
remaining inputs to the modular induction test. -/
theorem inducedCurveCharacterTests_of_sameKernelCompactComparisons
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) (comparisons : SameKernelCompactComparisons D C) : InducedCurveCharacterTests D C := by
  classical
  let := Fintype.ofEquiv P D.boundary
  intro H cyc hc S _ _ alg χ nt L
  let : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
  by_cases three : χ.ker.index = 3
  · exact C.eulerPoincare_of_inducedCubicCharacter D S descends odd H χ three L
  refine C.eulerPoincare_of_sameKernelCompactEuler D S descends odd H χ ?_ L
  intro α β ker A B
  by_cases orbit : BinaryConjugate α β
  · let : Algebra (ZMod 2) S := ZMod.algebra _ _
    obtain ⟨a,conj⟩ := orbit
    have op : IsOpen ((res).ker : Set (GeometricGroup (Alg k))) :=
      (isOpen_discrete ({1} : Set (Γ))).preimage (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)
    exact compactEuler_coind_conjugate H α β a conj D.u (res) descends op A B
  · exact comparisons H cyc hc S α β ker orbit A B

/-- The integral premises expressed using cohomological comparisons with the
same kernel, after removing all coefficient conjugates. -/
def IntegralCurveCompactComparisonModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (T : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E T) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
        ∃ C : CommonConductorCover Q, (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤
          (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N).ker ∧
          SameKernelCompactComparisons D C

theorem descentModels_of_compactComparisonModels (models : IntegralCurveCompactComparisonModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_inducedCharacterModels
  intro k _ _ P T odd
  obtain ⟨Q,D,tests⟩ := models k P T odd
  refine ⟨Q,D,fun wild ↦ ?_⟩
  obtain ⟨C,descends,eq⟩ := tests wild
  exact ⟨C,descends,inducedCurveCharacterTests_of_sameKernelCompactComparisons D C descends odd eq⟩

end DimensionGrowth.Fourier
