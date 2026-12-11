/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierCharacterFieldConductor
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelPermutationPowers

/-! The remaining geometric computation is a comparison of compact Euler
characteristics for characters with equal kernels. Cubic character images
already satisfy the original formula in every odd geometric characteristic. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)
local notation "lineClass" η:arg => residualClass (FDRep.of (characterLine η))
variable (S : Type) [Field S] [Finite S] [Algebra (IsLocalRing.ResidueField Q.R) S] [CharP S 2]

private theorem zeroCoset
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (J : Subgroup H) :
    C.eulerDefectOver D S descends odd (indK0 S H (permK0 S H (H ⧸ J))) = 0 := by
  let J' := J.map H.subtype
  have inc : J' ≤ H := by rintro _ ⟨h,_,rfl⟩; exact h.property
  have eq : J'.subgroupOf H = J := by
    ext h
    change H.subtype h ∈ J.map H.subtype ↔ h ∈ J
    constructor
    · rintro ⟨x,hx,e⟩
      exact H.subtype_injective e ▸ hx
    · intro hx
      exact ⟨h,hx,rfl⟩
  rw [← eq]
  exact C.eulerDefectOver_inducedCosets D S descends odd inc

private theorem actualEuler_of_inducedClass
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (χ : H →* Sˣ)
    (A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res)))
    (v : C.eulerDefectOver D S descends odd (indK0 S H (lineClass χ)) = 0) :
    letI := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  let W := FDRep.of (induce H χ)
  apply (C.eulerDefectOver_eq_zero_iff D S descends odd W A).mp
  have cls : indK0 S H (lineClass χ) = residualClass W :=
    indK0_of_asModule_of_equiv S H _ _ (Representation.indCoindEquiv _)
  rw [← cls]
  exact v

/-- Every scalar character with image of order three, induced from any subgroup
of the common quotient, satisfies the actual Euler formula at all original punctures. -/
theorem CommonConductorCover.eulerPoincare_of_inducedCubicCharacter
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (χ : H →* Sˣ) (index : χ.ker.index = 3)
    (A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res))) :
    letI := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  let f := (C.eulerDefectOver D S descends odd).comp (indK0 S H)
  let F := ZMod 2
  let : Algebra F S := ZMod.algebra _ _
  let a := FiniteField.frobeniusAlgEquivOfAlgebraic F S
  have conj (h : H) : a (χ h : S) = ((χ^2) h : Sˣ) := by
    change (χ h : S) ^ Fintype.card (ZMod 2) = _
    simp
  have eq := C.eulerDefectOver_inducedConjugate D S descends odd H χ (χ^2) a conj
  have v := characterDefect_zero_of_index_three χ f index (zeroCoset D C S descends odd H χ.ker)
    (C.eulerDefectOver_inducedUnit D S descends odd H) eq
  exact actualEuler_of_inducedClass D C S descends odd H χ A v

/-- For a fixed subgroup the permutation computation suffices once coinduced
characters with the same kernel have equal actual compact Euler characteristics. -/
theorem CommonConductorCover.eulerPoincare_of_sameKernelCompactEuler
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (χ : H →* Sˣ)
    (eq : ∀ α β : H →* Sˣ, α.ker = β.ker →
      ∀ (A : GenericCurveLocalSystem (Alg k) D.u ((induce H α).comp (res)))
        (B : GenericCurveLocalSystem (Alg k) D.u ((induce H β).comp (res))), A.compactEuler = B.compactEuler)
    (A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res))) :
    letI := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  let f := (C.eulerDefectOver D S descends odd).comp (indK0 S H)
  have v := characterDefect_zero_of_sameKernel χ f (fun η ↦ zeroCoset D C S descends odd H η.ker)
    (fun α β h ↦ C.eulerDefectOver_induced_eq_of_compactEuler D S descends odd H α β h (eq α β h))
  exact actualEuler_of_inducedClass D C S descends odd H χ A v

end DimensionGrowth.Fourier
