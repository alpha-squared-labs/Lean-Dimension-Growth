/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientArithmeticSections
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticHyperplaneRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSignedRanksCurve

/-! The original graph-rank claim reduces to a one-step rank inequality
on actual finite-field compact groups in complementary degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.EtaleCohomology MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard multiplierRing_nontrivial Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsAlgClosure L (Alg k)] {m n : ℕ}
local notation "Ω" => Alg k
local notation "idx" => (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv
variable {D : ℕ} (pos : 0 < m) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (large : D*2 < ringChar k)
  (cuts : ArithmeticHyperplaneRanks ι ψ odd D)
/-- Both coordinate charts in ambient dimension one satisfy the same bound. -/
theorem ambientCurve_coordinateBound (e : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (large : (e+1)*2 < ringChar k) : AmbientCoordinateBound ι ψ L 1 0 e (4*(e+1)+4) := by
  intro n hn
  obtain rfl : n = 0 := by omega
  exact ⟨ambientAffine_curveSum ι ψ L odd nt (e+1) large,
    fun v ↦ ambientSigned_curveSum ι ψ L v odd nt (e+1) large⟩

include pos nt large cuts in
theorem ambientAffine_of_hyperplaneRanks :
    AmbientAdditiveChartBound ι ψ L (m:=m) (n:=n) 1 D (3*(2*(D*2+1))^(m+n)) := by
  intro _ P deg
  let s : FinitePhaseSection k D (m+n) :=
    {field := L, phase := rename (idx) P, degree := (totalDegree_rename_le _ _).trans deg, character := .additive}
  obtain ⟨J,all⟩ := ambientAffine_topRanks ι ψ L odd P
  refine ⟨J,fun ds ↦ s.bound ι ψ odd nt large cuts (by omega) _ ?_ ?_ ds⟩
  · intro q hq
    have : LocallyOfFiniteType (multiplierSpec (multiplierGround (multiplierChartAlgebra (L:=L) (1:Poly Ω m)) n)) :=
      multiplierGroundSpec_finiteType n _
    have := multiplierChartGround_finiteType (L:=L) (1:Poly Ω m)
    by_cases out : q < 0 ∨ 2*((m+n:ℕ):ℤ) < q
    · exact (ambientSectionRank_outside ι ψ L 1 odd _ J q out).1
    rw [← show (q.toNat:ℤ)=q by omega]
    exact (ambientSectionRank_below ι ψ L 1 odd _ J q.toNat (by omega)).1
  · intro i le
    rw [← show ((2*(m+n)-i : ℕ):ℤ)=2*((m+n:ℕ):ℤ)-i by omega]
    exact all _

include pos nt large cuts in
theorem ambientSigned_of_hyperplaneRanks (v : Fin m) :
    AmbientSignedChartBound ι ψ L (n:=n) (X v) D (3*(2*(D*2+1))^(m+n)) := by
  intro _ P deg
  let w := (idx) (Sum.inr v)
  let A := signedCoordinateRing L w
  let x := parameterBasepoint L ((signedCoordinatePoints (M:=L) w L) ⟨fun _ ↦ 1,one_ne_zero⟩).toRingHom
  have : SmoothOfRelativeDimension (m+n) (Spec.algebraMap L A) := signedCoordinate_smooth L w
  let jc : CompactificationOf (Over.mk (Spec.algebraMap L A)) := IsCofiltered.nonempty.some
  let s : FinitePhaseSection k D (m+n) :=
    {field := L, phase := rename (idx) P, degree := (totalDegree_rename_le _ _).trans deg, character := .signed w x jc}
  obtain ⟨J,all⟩ := ambientSigned_topRanks ι ψ L v odd P x jc
  refine ⟨J,fun et ds ↦ s.bound ι ψ odd nt large cuts (by omega) _ ?_ ?_ ds⟩
  · intro q hq
    have := multiplierGroundSpec_finiteType n (multiplierChartAlgebra (L:=L) (X v : Poly Ω m))
    have := multiplierChartGround_finiteType (L:=L) (X v : Poly Ω m)
    by_cases out : q < 0 ∨ 2*((m+n:ℕ):ℤ) < q
    · exact (ambientSectionRank_outside ι ψ L (X v) odd _ J q out).2 _
    rw [← show (q.toNat:ℤ)=q by omega]
    exact (ambientSectionRank_below ι ψ L (X v) odd _ J q.toNat (by omega)).2 et
  · intro i le
    rw [← show ((2*(m+n)-i : ℕ):ℤ)=2*((m+n:ℕ):ℤ)-i by omega]
    exact all et _

end DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

theorem uniformBetti_of_hyperplaneRanks (seed : EtaleData) (ι : Coeff →+* ℂ)
    (cuts : ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ) (e : ℕ) (odd : ringChar k ≠ 2),
      ψ ≠ 1 → (e+1)*2 < ringChar k → ArithmeticHyperplaneRanks ι ψ odd (e+1)) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_ambientCoordinateBounds
  intro m r e pos
  let b := 2*((e+1)*2+1)
  refine ⟨3*b^(m+r),(e+1)*2,?_⟩
  intro k _ _ ψ large odd nt L _ _ n hn
  have : IsAlgClosure L (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) (A:=Alg k) L⟩
  have cap : 3*b^(m+n) ≤ 3*b^(m+r) := Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by dsimp [b]; omega) (Nat.add_le_add_left hn m))
  constructor
  · intro _ P deg
    obtain ⟨J,h⟩ := ambientAffine_of_hyperplaneRanks ι ψ L pos odd nt large (cuts k ψ e odd nt large) P deg
    exact ⟨J,fun ds ↦ (h ds).trans cap⟩
  · intro v _ P deg
    obtain ⟨J,h⟩ := ambientSigned_of_hyperplaneRanks ι ψ L pos odd nt large (cuts k ψ e odd nt large) v P deg
    exact ⟨J,fun et ds ↦ (h et ds).trans cap⟩

end DimensionGrowth
