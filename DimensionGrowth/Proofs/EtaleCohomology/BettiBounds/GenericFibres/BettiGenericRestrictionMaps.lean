/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFibres

/-! A finite family of morphisms of constructible étale sheaves can be
specialized on a single flag, preserving a prescribed monomorphism or
epimorphism at each index. The two conditions for an isomorphism may
be enforced on two indices of the same family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
variable {r : ℕ} {Ω : Type} [Field Ω] [Infinite Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
local notation "T" => PrimeSpectrum (MvPolynomial (Index r) Ω)
local notation "S" => Spec (CommRingCat.of (MvPolynomial (Index r) Ω))
local notation "pullM" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- For weak restriction the endpoint can impose only one of the two
conditions, while the other degrees may impose both. -/
theorem exists_regular_flag_with_fibre_comparisons {I : Type*} [Finite I]
    (surj : I → Bool) (F G : I → EtaleModules.{0,0} Λ S) (a : ∀ i, F i ⟶ G i)
    (hF : ∀ i, IsConstructibleEtaleModule Λ (F i)) (hG : ∀ i, IsConstructibleEtaleModule Λ (G i))
    (η : T) (hη : η ∈ genericPoints T) (p : GeometricPoint S) (hp : p.LiesOver η)
    (gen : ∀ i, if surj i then Epi ((pullM p.hom).map (a i)) else Mono ((pullM p.hom).map (a i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i, let f := (pullM (parameterMap fun b ↦ (x b : Ω))).map (a i)
            if surj i then Epi f else Mono f) ∧ ∀ t, (pivot x t).det ≠ 0 := by
  let Z (i : I) := if surj i then cokernel (a i) else kernel (a i)
  have hZ (i : I) : IsConstructibleEtaleModule Λ (Z i) := by
    dsimp only [Z]
    split
    · exact (IsConstructibleEtaleModule Λ).prop_cokernel (a i) (hF i) (hG i)
    · exact (IsConstructibleEtaleModule Λ).prop_kernel (a i) (hF i) (hG i)
  have test {A : Type} [Field A] (t : Spec (.of A) ⟶ S) (i : I) :
      (if surj i then Epi ((pullM t).map (a i)) else Mono ((pullM t).map (a i))) ↔
      IsZero ((pullM t).obj (Z i)) := by
    dsimp only [Z]
    by_cases hs : surj i
    · simp only [hs, ite_true]
      exact (Preadditive.epi_iff_isZero_cokernel _).trans (PreservesCokernel.iso (pullM t) (a i)).isZero_iff.symm
    · simp only [hs]
      exact (Preadditive.mono_iff_isZero_kernel _).trans (PreservesKernel.iso (pullM t) (a i)).isZero_iff.symm
  have genericStalk (i : I) :
      IsZero ((smallEtaleStalkAb p.hom).obj ((etaleModuleForgetAb.{0,0} Λ S).obj (Z i))) :=
    stalk_zero_of_inverseImage_zero Λ p (Z i) ((test p.hom i).1 (gen i))
  obtain ⟨L,fd,x,hx,reg⟩ := exists_regular_flag_with_zero_pullbacks k Λ Z hZ η hη p hp genericStalk
  exact ⟨L,fd,x,fun i ↦ (test _ i).2 (hx i),reg⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
