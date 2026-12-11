/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicPhase
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleFunctor

/-! A single additive cut functor realizes the prescribed constructible
Fourier fibre on the integral group-ring coefficient diagram. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m e N b : ℕ}
  (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
  (dim : affineDim (T.domain z) = ↑(e+1))
local notation "κ" => Alg k
local notation "S₀" => T.domain z
local notation "P₀" => T.phasePolynomial z w
local notation "A₀" => fourierComponentRing (S₀)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) (S₀)) (P₀)
local notation "J₀" => {C | topComponent (S₀) C (e+1)}
local notation "V₀" => Spec (.of (A₀))
local notation "m₀" => ModuleCat.{0} (Integral k)
local notation "D₀" => T.constructibleSchemeDomain size z

/-- A single cut functor gives the actual stalks, all the transition maps,
one cyclic top group per top-dimensional component at each precision, and
vanishing of each nontrivial complex specialization of the resulting limit. -/
def Twists.constructiblePhaseAdicTop (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀)) : Prop :=
  ∃ D : Sheaf (V₀).smallEtaleTopology (m₀) ⥤ Sheaf (V₀).smallEtaleTopology (m₀), D.Additive ∧
    (∀ F, FourierConstructibleStalks (D₀) F (D.obj F)) ∧
    (FourierFiniteTypeDimensionBound (κ) e → FourierStacksExtTopDegree (κ) (e+1) →
      let tower := fourierAmbientCutCompactDiagram (P := P₀) dim M D (2*(e+1))
      (∀ a : ℕ, Nonempty (tower.obj ⟨a⟩ ≃+ ((J₀) → ZMod (2^a)))) ∧
      ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
        IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit tower)))

theorem Twists.constructiblePhaseAdicTop_of_charts
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData (S₀) C.val (P₀) (e+1) N C.property.2.1 (y C) (t C) (g C))
    (actual : ∀ C, FourierAmbientChartCohomology (P := P₀) (y := y C) (g := g C) dim C.property M)
    (large : 2^Nat.card (J₀) < ringChar k) : T.constructiblePhaseAdicTop size z w dim M := by
  let v C := fourierChartInClosure dim C (y C) (g C)
  obtain ⟨O,_,_,_,_,_,rangeO⟩ := (fourierPhaseCharts_closedBoundary dim y t g charts).openUnion
  have cover : (O : Set (V₀)) = ⋃ C, Set.range (v C) := by rwa [← Scheme.Opens.range_ι]
  have inside : (O : Set (V₀)) ⊆ (D₀) := by
    rw [cover]
    exact Set.iUnion_subset fun C ↦ (charts C).range_subset_schemeDomain dim C (T.baseFibre_complexity size z)
  obtain ⟨D,add,cut⟩ := fourierConstructibleFunctor_interior (R := Integral k)
    (T.constructibleSchemeDomain_isConstructible size z) O inside
  refine ⟨D,add,fun F ↦ (cut F).1,?_⟩
  intro bound degree
  apply fourierAmbientCutCompact_phaseTop dim M y t g charts actual D _ large bound degree
  intro a C
  let E := (fourierAmbientIntegralLevels dim (P₀)).obj ⟨a⟩
  have on : Set.range (v C) ⊆ (O : Set (V₀)) := by
    rw [cover]
    exact fun _ h ↦ Set.mem_iUnion.mpr ⟨C,h⟩
  exact ⟨fourierRestriction_insideOpen (v C) O on ((cut E).2.some)⟩

/-- Uniform in the family and its phase: in one characteristic range choose
the same proper model and charts for the constructible Fourier fibre, and
specialize the inverse limit with its original functorial reductions. -/
theorem fourier_uniformOriginalConstructibleAdicTop (b : ℕ) :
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
          T.constructiblePhaseAdicTop size z w dim M := by
  obtain ⟨N,charts⟩ := fourier_uniformOriginalAmbientCover b
  obtain ⟨B,card⟩ := Twists.fourierTopComponentThreshold b
  refine ⟨max N B,?_⟩
  intro k _ _ high p n m T size z w e dim out S P I
  obtain ⟨M,y,t,g,bound,data⟩ := charts k ((le_max_left ..).trans_lt high) p n m T size z w e dim out
  refine ⟨M,y,t,g,bound,?_,T.constructiblePhaseAdicTop_of_charts size z w dim M y t g (fun C ↦ (data C).1)
    (fun C ↦ (data C).2.2) (card k ((le_max_right ..).trans_lt high) p n m T size z (e+1) dim)⟩
  intro C
  obtain ⟨chart,axis,actual⟩ := data C
  obtain ⟨mark,coords,ng,ind,finite,deg,rest⟩ := chart
  exact ⟨⟨mark,coords,ng,ind,finite,deg.trans (le_max_left ..),rest⟩,axis,actual⟩

end DimensionGrowth
