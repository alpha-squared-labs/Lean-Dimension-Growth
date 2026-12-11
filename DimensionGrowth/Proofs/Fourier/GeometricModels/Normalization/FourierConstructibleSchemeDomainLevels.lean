/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomainCharts
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleInterior
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverFibre

/-! Finite-level regular-character sheaves and their leading compact groups
on the prescribed constructible Fourier fibre, in a single proper model. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {p n m e N b : ℕ}
variable (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
    (dim : affineDim (T.domain z) = ↑(e+1))
local notation "κ" => Alg k
local notation "S₀" => T.domain z
local notation "P₀" => T.phasePolynomial z w
local notation "A₀" => fourierComponentRing (S₀)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) (S₀)) (P₀)
local notation "J₀" => {C | topComponent (S₀) C (e+1)}
local notation "D₀" => T.constructibleSchemeDomain size z
local notation "L" a:arg => levelSheaf (r₀) (finiteEtale_fibre k (A₀) (r₀)).1 a

/-- A family of actual finite-precision sheaves on the original closure:
exact geometric stalks inside the constructible domain, zero off it, and the
compact groups of this same family in the fixed proper model. -/
def Twists.constructiblePhaseTopLevels
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀)) : Prop :=
  letI := fourierAmbientRing_nontrivial dim
  letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  ∃ H : ∀ a : ℕ, Sheaf (Spec (.of (A₀))).smallEtaleTopology (ModuleCat.{0} (Level k a)),
    (∀ a, FourierConstructibleStalks (D₀) (L a) (H a)) ∧
    (FourierFiniteTypeDimensionBound (κ) e → ∀ a q, 2*e ≤ q →
      Nonempty (compactCohomology M.base.j (H a) (q+2) ≃+ compactCohomology M.base.j (L a) (q+2))) ∧
    (FourierFiniteTypeDimensionBound (κ) e → FourierStacksExtTopDegree (κ) (e+1) → ∀ a,
      Nonempty (compactCohomology M.base.j (H a) (2*(e+1)) ≃+ ((J₀) → ZMod (2^a))))

/-- The same charts, regular sheaves, and compactification suffice at every
precision. The finite-level conclusions retain the original phase. -/
theorem Twists.constructiblePhaseTopLevels_of_charts
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData (S₀) C.val (P₀) (e+1) N C.property.2.1 (y C) (t C) (g C))
    (actual : ∀ C, FourierAmbientChartCohomology (P := P₀) (y := y C) (g := g C) dim C.property M)
    (large : 2^Nat.card (J₀) < ringChar k) : T.constructiblePhaseTopLevels size z w dim M := by
  let := fourierAmbientRing_nontrivial dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  choose H stalk groups using fun a : ℕ ↦ (fourierOriginalConstructible_leadingGroups dim y t g charts)
    (T.constructibleSchemeDomain_isConstructible size z)
    (fun C ↦ (charts C).range_subset_schemeDomain dim C (T.baseFibre_complexity size z)) (L a)
  have ann (a : ℕ) : ((2^a : ℕ) : Level k a) = 0 := by
    simpa only [map_natCast,map_zero] using
      congrArg (algebraMap (ZMod (2^a)) (Level k a)) (ZMod.natCast_self (2^a))
  have compare (bound : FourierFiniteTypeDimensionBound (κ) e) (a q : ℕ) (high : 2*e ≤ q) :=
    groups a M.base.j M.base.p bound (2^a) (pow_pos (by decide : (0 : ℕ) < 2) a) (ann a) q high
  refine ⟨H,stalk,compare,?_⟩
  intro bound degree a
  have top := (fourierAmbientClosure_phaseTop dim M y t g charts actual bound degree large).1 a
  have cmp := compare bound a (2*e) le_rfl
  rw [← Nat.mul_succ] at cmp
  exact ⟨cmp.some.trans top.some⟩

/-- Above a bound depending only on the prescribed size, the original
constructible Fourier fibre and its specified phase have one common proper
model carrying the finite-level leading-group calculation. -/
theorem fourier_uniformOriginalConstructiblePhaseTopLevels (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m) (size : T.size b), ∀ z w (e : ℕ),
        ∀ dim : affineDim (T.domain z) = ↑(e+1), w ∉ T.levelExceptions (e+1) z →
        let S := T.domain z
        let P := T.phasePolynomial z w
        let I := {C | topComponent S C (e+1)}
        ∃ M : FourierAmbientCoverModel (k := k) (K := Alg k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P),
        ∃ (y : I → Fin (e+1) → Poly (Alg k) n) (t : I → Fin (e+1)) (g : I → Poly (Alg k) (e+1)),
          FourierPhaseSchemeBoundary S dim y g ∧
          (∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C) ∧
            FourierPhaseAxisSections C.val P (y C) (t C) (g C) ∧
            FourierAmbientChartCohomology (P := P) (y := y C) (g := g C) dim C.property M) ∧
          T.constructiblePhaseTopLevels size z w dim M := by
  obtain ⟨N,charts⟩ := fourier_uniformOriginalAmbientCover b
  obtain ⟨B,card⟩ := Twists.fourierTopComponentThreshold b
  refine ⟨max N B,?_⟩
  intro k _ _ high p n m T size z w e dim out S P I
  obtain ⟨M,y,t,g,bound,data⟩ := charts k ((le_max_left ..).trans_lt high) p n m T size z w e dim out
  refine ⟨M,y,t,g,bound,?_,T.constructiblePhaseTopLevels_of_charts size z w dim M y t g (fun C ↦ (data C).1)
    (fun C ↦ (data C).2.2) (card k ((le_max_right ..).trans_lt high) p n m T size z (e+1) dim)⟩
  intro C
  obtain ⟨chart,axis,actual⟩ := data C
  obtain ⟨mark,coords,ng,ind,finite,degree,rest⟩ := chart
  exact ⟨⟨mark,coords,ng,ind,finite,degree.trans (le_max_left ..),rest⟩,axis,actual⟩

end DimensionGrowth
