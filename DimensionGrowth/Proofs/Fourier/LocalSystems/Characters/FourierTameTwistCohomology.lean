/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPolynomialTwistSwan
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! Top compact cohomology after an Artin–Schreier twist of a tame stalk. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module Stacks.EtaleCohomology Stacks.GroupCohomology
open scoped WithZero Classical
namespace DimensionGrowth.Fourier

open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

section Curve
variable {K S V : Type} [Field K] [Field S] [Finite S] [AddCommGroup V] [Module S V]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {τ : Representation S (GeometricGroup K) V} (A : GenericCurveLocalSystem K j τ)
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "x₀" => curveGeometricGenericPoint K j
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (x₀) S
local notation "monodromy" => (D).functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩

/-- A single nonidentity scalar in the geometric image kills the
coinvariants of the represented local system, in every rank. -/
theorem GenericCurveLocalSystem.coinvariants_of_scalar
    (g : GeometricGroup K) (a : S) (ne : a ≠ 1) (scalar : ∀ v, τ g v = a • v) :
    Subsingleton (Stacks.Trace.coinvariants (finiteTypeContinuousModuleRepresentation S _ (monodromy))) := by
  let q := Stacks.Trace.coinvariantsMk (finiteTypeContinuousModuleRepresentation S _ (monodromy))
  let f := q.comp A.linearFibre.toLinearMap
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨v, rfl⟩ := (Submodule.mkQ_surjective _).comp A.linearFibre.surjective y
  have eq : f (τ g v) = f v := by
    change q (A.linearFibre (τ g v)) = q (A.linearFibre v)
    rw [A.linearEquivariant]
    apply Stacks.Trace.coinvariantsMk_group_action
  rw [scalar, map_smul] at eq
  exact (smul_eq_zero.mp (show (a-1) • f v = 0 by rw [sub_smul, one_smul, eq, sub_self])).resolve_left
    (sub_ne_zero.mpr ne)

/-- A nontrivial wild twist of a tame generic stalk has vanishing
second compact cohomology on the original punctured line. -/
theorem GenericCurveLocalSystem.compactTwo_of_wildTwist [CharP S 2] [IsAlgClosed K] [NeZero (2 : K)]
    [Finite (punctures K j)] (ρ : Representation S (GeometricGroup K) V)
    (χ : GeometricGroup K →* Sˣ) (twist : ∀ g v, τ g v = (χ g : S) • ρ g v)
    (O : ValuationSubring (GenericPoint K))
    (tame : ∀ t : ℝ, 0 < t → upperAt (RatFunc K) O t ≤ ρ.ker)
    (wild : coefficientSwan O (characterLine χ) ≠ 0) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  obtain ⟨t,g,pos,hg,ne⟩ := exists_wildCharacter_of_swan_ne_zero O χ wild
  apply A.compactTwo_of_coinvariants
  apply A.coinvariants_of_scalar g (χ g) (fun e ↦ ne (Units.ext e))
  intro v
  rw [twist, show ρ g = 1 from tame t pos hg]
  rfl

/-- For positive degree prime to the characteristic the absolute
conductor calculation verifies wildness at every prolongation of infinity. -/
theorem GenericCurveLocalSystem.compactTwo_of_polynomialTwist [CharP S 2] [IsAlgClosed K]
    [NeZero (2 : K)] [Finite (punctures K j)] {k : Type} [Field k] [Fintype k] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (ψ : AddChar k S) (nt : ψ ≠ 1)
    (P : Polynomial K) (pos : 0 < P.natDegree) (cop : p.Coprime P.natDegree) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v)
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring)
    (tame : ∀ t : ℝ, 0 < t → upperAt (RatFunc K) O t ≤ ρ.ker) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  apply A.compactTwo_of_wildTwist ρ _ twist O tame
  rw [polynomialCharacterSwan_eq_degree ψ nt P pos cop root O above]
  exact Nat.cast_ne_zero.mpr pos.ne'

/-- On a fixed open curve, GOS gives a first compact rank which only
depends on the pole order of the polynomial and the untwisted finite
conductors. In particular every nonzero linear frequency has the same rank. -/
theorem GenericCurveLocalSystem.firstRank_of_polynomialTwist [CharP S 2] [IsAlgClosed K]
    [NeZero (2 : K)] [Fintype (punctures K j)] {k : Type} [Field k] [Fintype k] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (ψ : AddChar k S) (nt : ψ ≠ 1)
    (P : Polynomial K) (pos : 0 < P.natDegree) (cop : p.Coprime P.natDegree) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v)
    (coord : punctures K j → Point K 2) (inf : punctures K j) (hinf : coord inf = kloostermanInfinity K)
    (O : punctures K j → ValuationSubring (GenericPoint K))
    (above : ∀ x, (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) =
      (FixedSquareEllipticOpen.parameterPlace (coord x)).valuationSubring)
    (tame : ∀ x, coord x = kloostermanInfinity K → ∀ t : ℝ, 0 < t → upperAt (RatFunc K) (O x) t ≤ ρ.ker)
    (gos : A.eulerPoincare O) :
    (finrank S ((fourierCompactModuleFunctor j S 1).obj A.F) : ℝ) =
      (finrank S V : ℝ) * (Nat.card (punctures K j) - 2) +
      ∑ x, (if coord x = kloostermanInfinity K then (finrank S V : ℝ) * P.natDegree
        else (coefficientSwan (O x) ρ).toReal) := by
  classical
  have atPole (x : punctures K j) (hx : coord x = kloostermanInfinity K) :
      (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring := by
    simpa only [hx, FixedSquareEllipticOpen.parameterPlace_atInfinity] using above x
  have := EtaleCompactSections.ParameterProjectiveLine.lineIntegral K
  have hzero : Subsingleton ((fourierCompactModuleFunctor j S 0).obj A.F) :=
    compactDegreeZero j ⟨inf.val, j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j inf.val, inf.property⟩
      A.F (Deligne.smallModule_locallyConstant_of_lift U S A.F _ (Iso.refl _) A.lisse)
  have htwo := A.compactTwo_of_polynomialTwist ψ nt P pos cop root ρ twist (O inf) (atPole inf hinf) (tame inf hinf)
  have localSum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun x _ ↦
    show (coefficientSwan (O x) τ).toReal = (if coord x = kloostermanInfinity K then
      (finrank S V : ℝ) * P.natDegree else (coefficientSwan (O x) ρ).toReal) by
    split_ifs with h
    · rw [coefficientSwan_twist_of_tame (O x) ρ τ _ twist (tame x h),
        polynomialCharacterSwan_eq_degree ψ nt P pos cop root (O x) (atPole x h)]
      simp
    · rw [polynomialTwist_swan_at_finite ψ P root ρ τ twist (FixedSquareEllipticOpen.parameterPlace (coord x))
        (fun hv ↦ h ((FixedSquareEllipticOpen.parameterPlace_isInfinity _).mp hv)) (O x) (above x)])
  unfold GenericCurveLocalSystem.eulerPoincare GenericCurveLocalSystem.compactEuler moduleCurveEuler at gos
  push_cast at gos
  rw [Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor j S 0).obj A.F),
    Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor j S 2).obj A.F), localSum] at gos
  push_cast at gos
  linarith

end Curve
end DimensionGrowth.Fourier
