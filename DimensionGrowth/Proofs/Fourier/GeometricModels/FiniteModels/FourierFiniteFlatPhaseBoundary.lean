/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierProjectedPhaseBoundary
import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf

/-! The omitted phase divisor over each parameter component is finite
free, including the case of degree zero and fibres with multiple roots. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Equation
variable {R : Type} [CommRing R] [IsDomain R]

/-- Inverting the generic leading coefficient gives the original root
algebra a power basis even when the original equation was not monic. -/
theorem phasePolynomial_localizedBasis (g : Polynomial R) (nz : g ≠ 0) :
    let T := Localization.Away g.leadingCoeff
    Nonempty (Module.Basis (Fin g.natDegree) T (AdjoinRoot (g.map (algebraMap R T)))) := by
  let T := Localization.Away g.leadingCoeff
  let : IsDomain T := Localization.Away.isDomain (Polynomial.leadingCoeff_ne_zero.mpr nz)
  let φ := algebraMap R T
  let f := g.map φ
  have lu := IsLocalization.Away.algebraMap_isUnit (S:=T) g.leadingCoeff
  have ge : f.natDegree = g.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ lu.ne_zero
  have fe : f.leadingCoeff = φ g.leadingCoeff := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ lu.ne_zero
  let a := lu.unit
  let h := f * Polynomial.C (↑a⁻¹ : T)
  have mon : h.Monic := Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one (by rw [fe]; exact a.val_inv)
  have deg : h.natDegree = g.natDegree := (Polynomial.natDegree_mul_C_eq_of_mul_eq_one a.inv_val).trans ge
  have ideals : Ideal.span ({h} : Set (Polynomial T)) = Ideal.span ({f} : Set (Polynomial T)) :=
    Ideal.span_singleton_mul_right_unit (a⁻¹.isUnit.map Polynomial.C) f
  let e : AdjoinRoot h ≃ₐ[T] AdjoinRoot f := Ideal.quotientEquivAlgOfEq T ideals
  exact ⟨((AdjoinRoot.powerBasisAux' mon).reindex (finCongr deg)).map e.toLinearEquiv⟩
end Equation

section Geometry
variable {K : Type} [Field K] {p : ℕ} (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))

abbrev componentPhaseBoundaryPolynomial : Polynomial (Poly K p ⧸ Q.asIdeal) :=
  (lastPhasePolynomial d).map (Ideal.Quotient.mk Q.asIdeal)

def phaseBoundaryLeadingEquation : Poly K p :=
  (lastPhasePolynomial d).coeff (componentPhaseBoundaryPolynomial Q d).natDegree

/-- This parameter equation is a bounded representative of the leading
coefficient. On its principal open the full divisor, with multiplicities,
is finite free of its original generic degree. -/
theorem phaseBoundary_leadingEquation (live : d ∉ (phaseCylinderPrime Q).asIdeal) :
    let g := componentPhaseBoundaryPolynomial Q d
    let h := phaseBoundaryLeadingEquation Q d
    let T := Localization.Away g.leadingCoeff
    h ∉ Q.asIdeal ∧ h.totalDegree ≤ d.totalDegree ∧ g.natDegree ≤ d.totalDegree ∧
      Ideal.Quotient.mk Q.asIdeal h = g.leadingCoeff ∧
        Nonempty (Module.Basis (Fin g.natDegree) T (AdjoinRoot (g.map (algebraMap _ T)))) := by
  let g := componentPhaseBoundaryPolynomial Q d
  have nz : g ≠ 0 := fun bad ↦ live (Ideal.mem_bot.mpr bad)
  have coeff : Ideal.Quotient.mk Q.asIdeal (phaseBoundaryLeadingEquation Q d) = g.leadingCoeff :=
    (Polynomial.coeff_map ..).symm
  have off : phaseBoundaryLeadingEquation Q d ∉ Q.asIdeal := fun bad ↦
    (Polynomial.leadingCoeff_ne_zero.mpr nz) (coeff.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr bad))
  have ne : phaseBoundaryLeadingEquation Q d ≠ 0 := fun bad ↦ off (bad ▸ Q.asIdeal.zero_mem)
  have lim := (totalDegree_coeff_finSuccEquiv_add_le (rename (finRotate (p+1)) d) g.natDegree ne).trans
    (totalDegree_rename_le (finRotate (p+1)) d)
  exact ⟨off,(Nat.le_add_right _ _).trans lim,(Nat.le_add_left _ _).trans lim,coeff,phasePolynomial_localizedBasis g nz⟩
end Geometry

/-- Every bounded family uses a single finite flat boundary of bounded
rank above a dense cut of each original parameter component. Off that
divisor the signed compact image of every cell is locally constant in
each degree for arbitrary characters over arbitrary finite binary algebras. -/
theorem boundedPhase_uniformResidualFiniteFlatBoundary (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ d : Poly (Alg k) (p+1),
          let h := phaseBoundaryLeadingEquation Q d
          let g := componentPhaseBoundaryPolynomial Q d
          let T := Localization.Away g.leadingCoeff
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧
            d.totalDegree ≤ N ∧ g.natDegree ≤ N ∧ Ideal.Quotient.mk Q.asIdeal h = g.leadingCoeff ∧
            Nonempty (Module.Basis (Fin g.natDegree) T (AdjoinRoot (g.map (algebraMap _ T)))) ∧
            ∀ a ∈ s.2,∀ (Λ : Type) [CommRing Λ] [Finite Λ], (ZMod 2 →+* Λ) →
              integralPhaseProjectionSignedLisseOn p n s a Λ θ (phaseCylinderPrime Q) d := by
  obtain ⟨N,all⟩ := boundedPhase_uniformResidualPhaseProjectionCut b
  refine ⟨N,fun k _ _ p n A size odd ↦ ?_⟩
  obtain ⟨s,θ,parts,cuts⟩ := all k p n A size odd
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨d,nd,deg,_,loc⟩ := cuts (phaseCylinderPrime Q)
  obtain ⟨nh,hd,md,coeff,basis⟩ := phaseBoundary_leadingEquation Q d nd
  exact ⟨d,nh,hd.trans deg,principalCut_complexity _ (hd.trans deg),deg,md.trans deg,coeff,basis,loc⟩

end DimensionGrowth.Fourier
