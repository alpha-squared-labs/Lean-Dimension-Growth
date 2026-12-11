/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientCoordinateBound
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTraceFlag

/-! Apply the arithmetic Euler bounds and the geometric flag argument
to the actual additive and signed ambient compact rank systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m n : ℕ}
local notation "Ω" => Alg k
local notation "O" => ↥(characterOrder ι ψ)
local notation "embed" => ι.comp (characterCoefficientField ι ψ).val.toRingHom
local notation "base" A:arg => Spec (CommRingCat.of A)
local notation "up" A:arg => sheafCompose (base A).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
section Chart
variable (h : Poly (Alg k) m)
local notation "chart" => multiplierChartAlgebra (L := L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away h)
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) (W := chart) (multiplierChartGround (L := L) h)
local notation "phase" p:arg => (orderTraceDiagram ι ψ L (multiplierAmbientEvaluation (chart) (l)
  (MvPolynomial.map (algebraMap L Ω) p)) ⋙ up (Aₙ))

/-- A flag computes the compact ranks of the given untwisted polynomial. -/
def AdditiveSectionFlags (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L), p.totalDegree ≤ D →
    ∃ jx : CompactificationOf (Over.mk ((pr) ≫ (g))), Nonempty (SectionTraceFlag ψ L (embed) (m+n) D false
      (fun q ↦ multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) jx q (phase p)))

/-- The same geometric inputs for a section of the single coordinate open
with the actual Kummer factor over the common character order. -/
def SignedSectionFlags (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L), p.totalDegree ≤ D →
    ∃ jx : CompactificationOf (Over.mk ((pr) ≫ (g))),
      ∀ et : Algebra.Etale (chart) (KummerSign.Cover ((l) h)),
        let N := (up (chart)).obj (KummerSign.signSheaf ((l) h) et (O))
        Nonempty (SectionTraceFlag ψ L (embed) (m+n) D true (fun q ↦
          multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) jx q
            ((phase p) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N))))

end Chart

theorem ambientCoordinateBound_of_sectionFlags (higher : ∀ d, 2 ≤ d → HigherAffineEulerDegrees d) (r e : ℕ)
    (pos : 0 < m) (large : e+1 < ringChar k) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (flags : ∀ n ≤ r, AdditiveSectionFlags ι ψ L (m := m) (n := n) 1 (e+1) ∧
      ∀ j : Fin m, SignedSectionFlags ι ψ L (n := n) (X j) (e+1)) :
    AmbientCoordinateBound ι ψ L m r e (3*(e+4)^(m+r)) := by
  apply ambientCoordinateBound_of_katzPowers
  · intro n le _ p deg
    obtain ⟨jx,⟨flag⟩⟩ := (flags n le).1 p deg
    exact ⟨jx,fun ds ↦ flag.bound (fun d hd _ ↦ higher d hd) (by omega) (by omega) large odd nt ds⟩
  · intro n le j _ p deg
    obtain ⟨jx,all⟩ := (flags n le).2 j p deg
    refine ⟨jx,fun et ds ↦ ?_⟩
    obtain ⟨flag⟩ := all et
    exact flag.bound (fun d hd _ ↦ higher d hd) (by omega) (by omega) large odd nt ds

end DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- The uniform compact Betti bound uses geometric restriction and trace data on the flags, and
the arithmetic bound on the degree of the L-function in dimensions at least two. The
characteristic threshold and rank bounds are uniform. -/
theorem uniformBetti_of_sectionFlags (seed : EtaleData) (ι : Coeff →+* ℂ)
    (inputs : (∀ d, 2 ≤ d → HigherAffineEulerDegrees d) ∧
      ∀ (m n e : ℕ), 0 < m → ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      e+1 < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        AdditiveSectionFlags ι ψ L (m := m) (n := n) 1 (e+1) ∧
          ∀ j : Fin m, SignedSectionFlags ι ψ L (n := n) (MvPolynomial.X j) (e+1)) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  obtain ⟨higher, flags⟩ := inputs
  apply uniformBetti_of_ambientCoordinateBounds
  intro m r e pos
  refine ⟨3*(e+4)^(m+r),e+1,?_⟩
  intro k _ _ ψ large odd nt L _ _
  exact ambientCoordinateBound_of_sectionFlags ι ψ L higher r e pos large odd nt
    (fun n _ ↦ flags m n e pos k ψ large odd nt L)

end DimensionGrowth
