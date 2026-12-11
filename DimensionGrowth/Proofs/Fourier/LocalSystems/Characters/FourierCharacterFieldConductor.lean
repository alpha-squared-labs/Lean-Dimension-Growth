/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveInducedCharacterTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedConjugateRanks
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveGrothendieckConductor
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveCoefficientExtension
import all TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Permutation.Basic

/-! The geometric defect over a character field still kills induced permutation
classes and is constant on its coefficient-conjugate induced characters. -/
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
variable (S : Type) [Field S] [Finite S] [CharP S 2]

private theorem openKernel : IsOpen ((res).ker : Set (GeometricGroup (Alg k))) :=
  (isOpen_discrete ({1} : Set (Γ))).preimage (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)

/-- Extension of the residual field retains the full geometric computation of
the induced unit for every subgroup. -/
theorem CommonConductorCover.eulerDefectOver_inducedUnit
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) [Algebra (κ) S] (H : Subgroup (Γ)) :
    C.eulerDefectOver D S descends odd (indK0 S H 1) = 0 := by
  let := Fintype.ofEquiv P D.boundary
  let X := (Γ) ⧸ H
  let A := FDRep.of (Representation.ofMulAction (κ) (Γ) X)
  let B := FDRep.of (Representation.ofMulAction S (Γ) X)
  let N := FDRep.of (Representation.baseChange S A.ρ)
  let L := quotientResidualSystem D.u (res) descends (openKernel C) A
  let M := quotientResidualSystem D.u (res) descends (openKernel C) N
  have e : Representation.Equiv N.ρ B.ρ := baseChangeOfMulActionEquiv (κ) S (Γ) X
  have hR : L.eulerPoincare (Q.O ∘ D.boundary.symm) := by
    apply (C.eulerDefect_eq_zero_iff D descends odd A L).mp
    have h := C.eulerDefect_inducedUnit D descends odd H
    rw [indK0_one,permK0_def] at h
    exact h
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  rw [indK0_one,permK0_def]
  change C.eulerDefectOver D S descends odd (residualClass B) = 0
  rw [← residualClass_of_equiv N B e]
  apply (C.eulerDefectOver_eq_zero_iff D S descends odd N M).mpr
  exact (eulerPoincare_baseChange_iff S D.u (res) descends (openKernel C) A L M _).mpr hR

/-- The character field also sees zero on each subgroup's induced coset class. -/
theorem CommonConductorCover.eulerDefectOver_inducedCosets
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) [Algebra (κ) S] {H J : Subgroup (Γ)} (inc : J ≤ H) :
    C.eulerDefectOver D S descends odd (indK0 S H (permK0 S H (H ⧸ J.subgroupOf H))) = 0 := by
  rw [← indK0_one, indK0_indK0 S J inc, resK0_one]
  exact C.eulerDefectOver_inducedUnit D S descends odd J

local notation "lineClass" η:arg => residualClass (FDRep.of (characterLine η))
local notation "induce" h:arg η:arg => Representation.coind (Subgroup.subtype h) (characterLine η)

/-- For characters with the same kernel the only geometric comparison left in the
induced numerical invariant is the compact Euler characteristic on the original open. -/
theorem CommonConductorCover.eulerDefectOver_induced_eq_of_compactEuler
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) (χ ψ : H →* Sˣ) (same : χ.ker = ψ.ker)
    (eq : ∀ (A : GenericCurveLocalSystem (Alg k) D.u ((induce H χ).comp (res)))
      (B : GenericCurveLocalSystem (Alg k) D.u ((induce H ψ).comp (res))), A.compactEuler = B.compactEuler) :
    C.eulerDefectOver D S descends odd (indK0 S H (lineClass χ)) =
      C.eulerDefectOver D S descends odd (indK0 S H (lineClass ψ)) := by
  let W (η : H →* Sˣ) := FDRep.of (induce H η)
  let M (η : H →* Sˣ) := quotientResidualSystem D.u (res) descends (openKernel C) (W η)
  have cls (η : H →* Sˣ) : indK0 S H (lineClass η) = residualClass (W η) :=
    indK0_of_asModule_of_equiv S H (characterLine η) _ (Representation.indCoindEquiv _)
  have rank : finrank S (W χ) = finrank S (W ψ) := (coindCharacter_finrank H χ).trans (coindCharacter_finrank H ψ).symm
  have swan (x : P) : coefficientSwan (Q.O x) ((W χ).ρ.comp (res)) = coefficientSwan (Q.O x) ((W ψ).ρ.comp (res)) :=
    coefficientSwan_coind_eq_of_ker_eq H χ ψ same (res) (Q.O x)
  rw [cls, cls, C.eulerDefectOver_apply D S descends odd (W χ) (M χ), C.eulerDefectOver_apply D S descends odd (W ψ) (M ψ),
    eq (M χ) (M ψ), rank]
  simp_rw [swan]

/-- On induced lines the numerical defect itself is invariant under any
coefficient automorphism over a finite binary subfield. -/
theorem CommonConductorCover.eulerDefectOver_inducedConjugate
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (H : Subgroup (Γ)) {R : Type} [Field R] [Finite R] [CharP R 2] [Algebra R S]
    (χ ψ : H →* Sˣ) (a : S ≃ₐ[R] S) (conj : ∀ h, a (χ h : S) = (ψ h : S)) :
    C.eulerDefectOver D S descends odd (indK0 S H (lineClass χ)) =
      C.eulerDefectOver D S descends odd (indK0 S H (lineClass ψ)) := by
  apply C.eulerDefectOver_induced_eq_of_compactEuler D S descends odd H χ ψ
  · ext h
    change χ h = 1 ↔ ψ h = 1
    constructor
    · intro hh
      apply Units.ext
      simpa only [hh,Units.val_one,map_one] using (conj h).symm
    · intro hh
      apply Units.ext
      apply a.injective
      simpa only [hh,Units.val_one,map_one] using conj h
  · intro A B
    exact compactEuler_coind_conjugate H χ ψ a conj D.u (res) descends (openKernel C) A B

end DimensionGrowth.Fourier
