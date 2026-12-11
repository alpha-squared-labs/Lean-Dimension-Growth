/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicScalarInduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierInducedCharacterSwan
public import Mathlib.FieldTheory.Finite.Basic

/-! Galois-conjugate coefficient characters have equal compact ranks on
the original open in every degree, even when the smaller field does not split them. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity EtaleCompactSections

variable {R S G : Type} [Field R] [Field S] [Algebra R S] [Group G] (H : Subgroup G)
    (χ ψ : H →* Sˣ) (a : S ≃ₐ[R] S) (conj : ∀ h, a (χ h : S) = (ψ h : S))

include conj in
/-- Applying a coefficient automorphism to each value of an equivariant function
intertwines the two induced representations over its fixed base field. -/
def coindConjugateEquiv :
    (residualRestrictScalars R (Representation.coind H.subtype (characterLine χ))).Equiv
      (residualRestrictScalars R (Representation.coind H.subtype (characterLine ψ))) := by
  let ρ := residualRestrictScalars R (characterLine χ)
  let e : ρ.Equiv (residualRestrictScalars R (characterLine ψ)) :=
    .mk a.toLinearEquiv fun h ↦ LinearMap.ext fun x ↦ by
      change a ((χ h : S) * x) = (ψ h : S) * a x
      rw [map_mul, conj]
  exact (coindRestrictScalarEquiv H ρ (characterLine χ) (Representation.Equiv.refl ρ)).symm.trans
    (coindRestrictScalarEquiv H ρ (characterLine ψ) e)

variable [Finite R] [CharP R 2] [Finite S] [Finite G] {K : Type} [Field K]
    {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (π : GeometricGroup K →* G) (desc : (curveGenericMonodromy K j).toMonoidHom.ker ≤ π.ker)
    (op : IsOpen (π.ker : Set (GeometricGroup K)))
    (A : GenericCurveLocalSystem K j ((Representation.coind H.subtype (characterLine χ)).comp π))
    (B : GenericCurveLocalSystem K j ((Representation.coind H.subtype (characterLine ψ)).comp π))

include desc op conj in
/-- At every degree the two actual compact groups have equal dimension over
the character field. The automorphism may be any power of binary Frobenius. -/
theorem compactRank_coind_conjugate (d : ℕ) :
    finrank S ((fourierCompactModuleFunctor j S d).obj A.F) =
      finrank S ((fourierCompactModuleFunctor j S d).obj B.F) := by
  let T (η : H →* Sˣ) := FDRep.of (residualRestrictScalars R (Representation.coind H.subtype (characterLine η)))
  let M := quotientResidualSystem j π desc op (T χ)
  let e := coindConjugateEquiv H χ ψ a conj
  let e' : Representation.Equiv ((T χ).ρ.comp π) ((T ψ).ρ.comp π) :=
    .mk e.toLinearEquiv fun g ↦ e.isIntertwining' (π g)
  let N := M.changeRepresentation e'
  have eqA := A.compactRank_restrictScalars R M d
  have eqB := B.compactRank_restrictScalars R N d
  have eq : finrank R S * finrank S ((fourierCompactModuleFunctor j S d).obj A.F) =
      finrank R S * finrank S ((fourierCompactModuleFunctor j S d).obj B.F) := eqA.symm.trans eqB
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos eq

include desc op conj in
/-- Conjugation of the character preserves the geometric Euler characteristic. -/
theorem compactEuler_coind_conjugate : A.compactEuler = B.compactEuler := by
  unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
  rw [compactRank_coind_conjugate H χ ψ a conj j π desc op A B 0,
    compactRank_coind_conjugate H χ ψ a conj j π desc op A B 1,
    compactRank_coind_conjugate H χ ψ a conj j π desc op A B 2]

include desc op conj in
/-- In particular, each orbit of the character under coefficient Galois
has a single geometric GOS test at the labelled punctures. -/
theorem coindEulerPoincare_iff_of_conjugate [Fintype (punctures K j)] (O : punctures K j → ValuationSubring (GenericPoint K)) :
    A.eulerPoincare O ↔ B.eulerPoincare O := by
  have ker : χ.ker = ψ.ker := by
    ext h
    change χ h = 1 ↔ ψ h = 1
    constructor
    · intro t
      apply Units.ext
      simpa only [t,Units.val_one,map_one] using (conj h).symm
    · intro t
      apply Units.ext
      apply a.injective
      simpa only [t,Units.val_one,map_one] using conj h
  exact coindEulerPoincare_iff_of_compactEuler H χ ψ ker j π O A B
    (compactEuler_coind_conjugate H χ ψ a conj j π desc op A B)

end DimensionGrowth.Fourier
