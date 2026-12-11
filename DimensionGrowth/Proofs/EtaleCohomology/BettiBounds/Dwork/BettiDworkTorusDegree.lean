/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusRationality
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalModes
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkAlgebraicSpectrum

/-! Adolphson–Sperber's degree bound for every pure additive torus phase
over a finite field. The normalized determinant has algebraic reciprocal
roots and poles, and the simplex controls the difference of their counts. -/
@[expose] public noncomputable section
open PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkOriginalTorus_comparison {k J : Type} [Field k] [Fintype k] [Fintype J]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (f : MvPolynomial J k) {D : ℕ} (pos : 0<D) (fd : f.totalDegree≤D) :
    letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    ToricFredholmComparison (torusExtensionTrace ψ f none) (ringChar k) (Fintype.card k) (Fintype.card J) D := by
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  let q := Fintype.card k
  let d := Fintype.card J
  let v := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure ℚ) (M:=ℂ)).toRingHom
  let u := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure ℚ) (M:=PadicComplex p)).toRingHom
  let j := dworkResidueEmbedding k p
  obtain ⟨b,γ,_,norm,_,source⟩ := dworkTorus_fredholm (J:=J) ψ nt v u j
  obtain ⟨A,hv,det⟩ := source f
  let G := dworkBaseMultiplier p j b γ f
  let F := PowerSeries.mk (dworkFredholmCoeff q G)
  obtain ⟨ρ,r,s,bound⟩ := dworkBaseMultiplier_decay p j b γ norm f
  have entire : DworkEntireUnit F := dworkFredholm_entireUnit Fintype.one_lt_card r s bound
  have mero := dworkMeromorphicUnit_discs (entire.meromorphic.iterate (q:PadicComplex p) d)
  change (dworkDelta (q:PadicComplex p))^[d] F = dworkTraceL (fun n ↦ if Even d then -u (A n) else u (A n)) at det
  rw [det] at mero
  have rat := dworkOriginalTorus_rational p ψ nt f v u A hv (decide (Even d)) (by simpa using mero)
  obtain ⟨r,t,a,c,eq⟩ := dworkRationalSeries_modes rat (dworkTraceL_constant _)
  have moved := congrArg (PowerSeries.map u) eq
  simp only [map_mul,dworkTraceL_map,dworkRootFactors_map] at moved
  apply dworkTorus_comparison_of_spectrum d rfl ψ f pos fd j v u b γ norm A hv det
  refine ⟨r,t,a,c,?_⟩
  change (dworkDelta (q:PadicComplex p))^[d] F * _=_
  rw [det]
  simpa only [decide_eq_true_eq,apply_ite u,map_neg] using moved

theorem dworkPureTorus_degree {k J : Type} [Field k] [Fintype k] [Fintype J]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (f : MvPolynomial J k) {D : ℕ} (pos : 0<D) (fd : f.totalDegree≤D) :
    PhaseEulerDegreeBound (torusExtensionTrace ψ f none) (D^Fintype.card J) := by
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  exact toricEulerDegree_of_fredholm pos (dworkOriginalTorus_comparison ψ nt f pos fd)

theorem dworkNonseparatedPureTorusDegrees (d : ℕ) (hd : 2≤d) : NonseparatedPureTorusDegrees d := by
  apply pureToricDegrees_of_fredholm hd
  intro k _ _ ψ nt _ D pos _ J _ card f fd _
  exact card ▸ dworkOriginalTorus_comparison ψ nt f pos fd

end DimensionGrowth.BettiPhaseGraph
