/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualMarkedNormalization
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformClosedPhaseBoundary

/-! Uniform marked normalization for the projected cells of the original
bounded signed graph, including pullback along the additive parameter.
The degree estimate precedes the residue field and the test scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b)
  (a : Finset (Fin s.1.val))
local notation "j₀" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "T₀" => integralSignedCellRing s (p+n+2) a (j₀)
local notation "u₀" => integralSignedCellCoordinate s (p+n+2) a (j₀) (j₀)
local notation "et₀" => (integralSignedCell_quadraticCover s (p+n+2) a (j₀)).1
local notation "J₀" => integralProjectedCellCompactification p n s a (idx)
local notation "π₀" => integralSignedCellProjection s a (j₀) (idx)
local notation "sp" t:arg => Spec.map (CommRingCat.ofHom t)

/-- Test the actual projected cohomology on arbitrary connected
relative opens, including opens of higher-dimensional total schemes.
The regularity assumption is made on the marked divisor. -/
def integralProjectionMarkedNormalizationOn (θ : IntegralPatternRing (p+n+2) b s →+* Alg k)
    (P : PrimeSpectrum (Poly (Alg k) (p+1))) (d : Poly (Alg k) (p+1)) (N : ℕ) : Prop :=
  ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (_base : X ⟶ Spec (.of k)) (D : X.IdealSheafData),
    Stacks.Divisors.IsEffectiveCartierDivisor D →
    (∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z)) →
    let W := Scheme.Opens.toScheme (D.support.compl : X.Opens)
    ∀ [IsReduced W] [ConnectedSpace W] (c : W ⟶ Spec (.of (Poly (Alg k) (p+1)))),
    (∀ z : W, P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T₀))) (f : Z ⟶ W)
      (sq : IsPullback t f (π₀) (c ≫ sp (MvPolynomial.map (σ:=Fin (p+1)) θ))) (i : ℤ) (x : GeometricPoint W),
      let H := PhasePair.relativeCompactCohomology (ZMod 2) f ((J₀).baseChange sq)
        ((etaleModuleInverseImage.{0,0} (ZMod 2) t).obj (finiteKummerCoefficient (u₀) (et₀) (ZMod 2))) i
      ∃ loc : zmodFiniteTypeLocallyConstant 2 W H, residualMarkedNormalization D x H loc N

/-- All formats, cells, cohomological degrees, test pullbacks and
relative compactifications use the same threshold and factorial bound.
The polynomial cut on the retained coordinates also has bounded degree. -/
theorem boundedPhase_uniformMarkedNormalization (b : ℕ) :
    ∃ M : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → M < ringChar k →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) (p+1)), ∃ d : Poly (Alg k) (p+1),
          d ∉ P.asIdeal ∧ d.totalDegree ≤ M ∧
          ∀ a ∈ s.2, integralPhaseProjectionTameOn p n s a θ P d ∧
            integralProjectionMarkedNormalizationOn p n s a θ P d M := by
  obtain ⟨m,cuts⟩ := boundedPhase_uniformKummerProjectionCut b 1 integralSignedGraphPhaseIndices (ZMod 2)
  obtain ⟨N,bound⟩ := boundedPhase_binaryStalksBound b 1 integralSignedGraphPhaseIndices
  let M := max 2 (max m N)
  refine ⟨M,fun k _ _ p n A size large ↦ ?_⟩
  obtain ⟨s,θ,parts,cut⟩ := cuts k p n A size (by dsimp [M] at large; omega)
  refine ⟨s,θ,parts,fun P ↦ ?_⟩
  obtain ⟨d,live,deg,_,lisse⟩ := cut P
  refine ⟨d,live,deg.trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro a ha
  refine ⟨integralPhaseProjectionTameOn_of_bound p n s a N ((le_max_right m N).trans_lt
    ((le_max_right 2 (max m N)).trans_lt large)) (bound p n size.1.1 s a) θ P d (lisse a ha),?_⟩
  intro X _ base D cart reg W _ _ c inside Z t f sq i x
  have loc := lisse a ha W c inside Z t f sq i
  have lim := (bound p n size.1.1 s a W Z _ t f sq i x).2
  exact ⟨loc,residualMarkedNormalization_of_stalkBound D x _ loc k base cart reg M
    (lim.trans ((le_max_right ..).trans (le_max_right ..))) large⟩

/-- The same two equations on the original relative phase line serve
simultaneously for the closed-root excision, geometric inertia and the
relative normalization of the untwisted monodromy kernel cover. -/
theorem boundedPhase_uniformMarkedRootBoundary (b : ℕ) :
    ∃ M N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → M < ringChar k →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ (h : Poly (Alg k) p) (d : Poly (Alg k) (p+1)),
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧
          d ∉ (phaseCylinderPrime Q).asIdeal ∧ d.totalDegree ≤ M ∧
          hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h) ∧
          ∀ a ∈ s.2, integralPhaseProjectionTameOn p n s a θ (phaseCylinderPrime Q) d ∧
            integralProjectionMarkedNormalizationOn p n s a θ (phaseCylinderPrime Q) d M ∧
            integralCellClosedRootLisse p n s a θ Q d h := by
  obtain ⟨M,openCut⟩ := boundedPhase_uniformMarkedNormalization b
  obtain ⟨N,reduced⟩ := phaseBoundary_uniformReducedEtaleCut M
  obtain ⟨C,closed⟩ := uniformClosedCellCuts b M
  refine ⟨M,N+C,fun k _ _ p n A size large ↦ ?_⟩
  obtain ⟨s,θ,parts,cut⟩ := openCut k p n A size large
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨d,live,deg,on⟩ := cut (phaseCylinderPrime Q)
  have fact : (M.factorial:k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr large.not_ge
  have good : (M.factorial:Alg k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (Alg k))]
    simpa only [map_zero] using (algebraMap k (Alg k)).injective.ne fact
  obtain ⟨u,un,ud,_,model⟩ := reduced (Alg k) p Q d deg live good
  obtain ⟨v,vn,vd,boundary⟩ := closed (Alg k) p n size.1.1 s θ Q d deg live
  have lim := (totalDegree_mul u v).trans (Nat.add_le_add ud vd)
  refine ⟨u*v,d,Q.isPrime.mul_notMem un vn,lim,principalCut_complexity _ lim,live,deg,
    hasReducedPhaseBoundary_of_dvd model (_root_.map_dvd _ (dvd_mul_right u v)),fun a ha ↦ ?_⟩
  exact ⟨(on a ha).1,(on a ha).2,integralCellClosedRootLisse_of_dvd (boundary a ha) (dvd_mul_left v u)⟩

end DimensionGrowth.Fourier
