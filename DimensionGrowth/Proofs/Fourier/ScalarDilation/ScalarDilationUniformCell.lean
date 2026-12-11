/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationIntegralCell
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPrescribedOriginalIntegrals
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryMonodromy

/-! Before the scale varies, specialize the original cell at any closed
geometric parameter. Every nonzero element of its residue field remains a
unit on the new base. The characteristic bound precedes all cell data. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every cell of bounded format has a lisse compact signed integral, over
any smooth integral domain carrying a varying unit scale, after its
original parameters are specialized at a closed point. -/
theorem largePrime_scaledOriginalCells (b F : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ), p+n ≤ b → p₀ < ringChar k →
      ∀ (s : IntegralPatternFormat F) (a : Finset (Fin s.1.val))
        (θ : IntegralPatternRing (p+n+2) F s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)),
        Q.asIdeal.IsMaximal → ∀ (S : Type) [CommRing S] [IsDomain S] [Algebra (Alg k) S] [Algebra.Smooth (Alg k) S]
          [Algebra k S] (β : (Poly (Alg k) p ⧸ Q.asIdeal) →+* S) (c : Sˣ),
          scaledOriginalCellLisse (k:=k) s a θ Q β c := by
  classical
  let I := Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat F) × Finset (Fin s.1.val))
  let d (x : I) := (integralSignedCell_fieldUniformKummerCut x.2.2.1 x.2.2.2
    (integralSignedGraphWeightIndex x.1 x.2.1) (integralSignedGraphPhaseIndices x.1 x.2.1)
    (ZMod 2) (integralProjectedCellCompactification _ _ _ _ _)).choose
  let z (x : I) := (cellStalkBound x.1 x.2.1 x.2.2.1 x.2.2.2 (integralSignedGraphPhaseIndices x.1 x.2.1)).choose
  let m := Finset.univ.sup d
  let N := Finset.univ.sup z
  refine ⟨max 2 (max m N),fun k _ _ p n arity large s a θ Q maximal S _ _ _ _ _ β c ↦ ?_⟩
  let x : I := (⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a⟩)
  obtain ⟨g,live,degree,_,cut⟩ := (integralSignedCell_fieldUniformKummerCut s a
    (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n) (ZMod 2)
    (integralProjectedCellCompactification p n s a (integralSignedGraphPhaseIndices p n))).choose_spec
    (Alg k) θ (phaseCylinderPrime Q)
  have dg : g.totalDegree ≤ m := degree.trans (Finset.le_sup (f:=d) (Finset.mem_univ x))
  have fact : (m.factorial : k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr (by omega)
  have good : (m.factorial : Alg k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (Alg k))]
    simpa only [map_zero] using (algebraMap k (Alg k)).injective.ne fact
  obtain ⟨u,un,_,_,same⟩ := (phaseBoundary_uniformReducedEtaleCut m).choose_spec (Alg k) p Q g dg live good
  obtain ⟨v,vn,_,closed⟩ := (integralCellClosedRoot_uniformCut p n s a m).choose_spec (Alg k) θ Q g dg live
  let : Field (Poly (Alg k) p ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have unit : IsUnit (β (Ideal.Quotient.mk Q.asIdeal (u*v))) := IsUnit.map β <| isUnit_iff_ne_zero.mpr
    (fun eq ↦ Q.isPrime.mul_notMem un vn (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  exact scaledOriginalCellLisse_of_marking s a θ Q β c g (u*v) unit
    (hasReducedPhaseBoundary_of_dvd same (_root_.map_dvd _ (dvd_mul_right u v)))
    (integralCellClosedRootLisse_of_dvd closed (dvd_mul_left v u)) cut (z x)
    (cellStalkBound p n s a (integralSignedGraphPhaseIndices p n)).choose_spec
    ((Finset.le_sup (f:=z) (Finset.mem_univ x)).trans_lt (by omega : N < ringChar k)) (by omega)
end DimensionGrowth.Fourier
