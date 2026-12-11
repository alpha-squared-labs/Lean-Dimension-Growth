/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantChartPoints
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioProjectiveCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseGraph
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! The reduced joint graph of the public determinant-pencil ratio fibre
is the affine closure of the same six regular functions on its Cartesian chart. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
variable {k : Type} [Field k] (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (U κ : Alg k) (nz : U ≠ 0) (c : Bool)
local notation "Ω" => Alg k
local notation "S₀" => ratioTorusSource U c
local notation "D₀" => (pencilPolynomial P).det
local notation "N₀" => pencilNumerator P ν l
local notation "d₁" => MvPolynomial.map (algebraMap (Alg k) (S₀)) (D₀)
local notation "B₁" => Localization.Away (d₁)
local notation "j₁" => algebraMap (Poly (S₀) 2) (B₁)
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c
local notation "val₁" => chartFraction (d₁) (C (lambda U c : S₀) * MvPolynomial.map (algebraMap (Alg k) (S₀)) (N₀)) +
  (j₁) (C (algebraMap (Alg k) (S₀) (-κ) * rho U c))
local notation "G" => graph ((orig).domain 0) ((orig).value 0) ((orig).unit 0)

/-- Evaluation retains the original ordering of all four spatial and ratio
coordinates and the two coordinates of the signed phase. -/
def determinantGraphCoordinates : Fin 6 → (B₁) :=
  ![(j₁) (X 0),(j₁) (X 1),algebraMap (S₀) (B₁) (rho U c),if c then algebraMap (S₀) (B₁) (lambda U c : S₀) else 0,(val₁),(j₁) (d₁)]

local notation "coords" => determinantGraphCoordinates P ν l U κ c

theorem determinantGraph_point (f : (B₁) →ₐ[Ω] Ω) :
    let z := determinantRatioPointEquiv P ν l U κ nz c f
    f ∘ (coords) = sectionPoint ((orig).value 0) ((orig).unit 0) z.val := by
  let z := determinantRatioPointEquiv P ν l U κ nz c f
  have eq := determinantRatioPoint_phase_unit P ν l U κ nz c z
  rw [show (determinantRatioPointEquiv P ν l U κ nz c).symm z = f from Equiv.symm_apply_apply ..] at eq
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · cases c with
    | false => exact map_zero f
    | true => rfl
  · exact eq.1
  · exact eq.2

include nz

/-- The original signed graph is the range of the geometric points of
the actual affine pencil chart in its six given coordinates. -/
theorem determinantGraph_points : (G) = Set.range (fun f : (B₁) →ₐ[Ω] Ω ↦ f ∘ (coords)) := by
  ext y
  constructor
  · intro hy
    let z : (orig).domain 0 := ⟨front (m:=4) (n:=2) y,hy.1⟩
    let e := determinantRatioPointEquiv P ν l U κ nz c
    refine ⟨e.symm z,(determinantGraph_point P ν l U κ nz c _).trans ?_⟩
    change sectionPoint _ _ (e (e.symm z)).val = y
    rw [Equiv.apply_symm_apply]
    exact section_front _ _ _ hy
  · rintro ⟨f,rfl⟩
    change f ∘ (coords) ∈ (G)
    rw [determinantGraph_point P ν l U κ nz c f]
    exact section_mem _ _ _ _ (determinantRatioPointEquiv P ν l U κ nz c f).property

/-- In odd characteristic the kernel of evaluation in the actual chart
algebra is the vanishing ideal of the public joint graph. -/
theorem determinantGraph_vanishingIdeal (odd : (2:Ω) ≠ 0) :
    vanishingIdeal (Alg k) (G) = RingHom.ker (aeval (coords)).toRingHom := by
  let := ratioTorusSource_domain U nz odd c
  have : Algebra.FiniteType Ω (RatioChart.Chart (denom U c)) :=
    Algebra.FiniteType.trans (S:=Polynomial Ω) inferInstance inferInstance
  have : Algebra.FiniteType Ω (S₀) := Algebra.FiniteType.equiv inferInstance (coordinates U nz c).symm
  have : Algebra.FiniteType Ω (Poly (S₀) 2) := Algebra.FiniteType.trans (S:=S₀) inferInstance inferInstance
  have : Algebra.FiniteType Ω (B₁) := Algebra.FiniteType.trans (S:=Poly (S₀) 2) inferInstance inferInstance
  ext F
  have evaluate (f : (B₁) →ₐ[Ω] Ω) : f (aeval (coords) F) = eval (f ∘ (coords)) F := by
    rw [←AlgHom.comp_apply,comp_aeval,aeval_eq_eval]; rfl
  rw [determinantGraph_points P ν l U κ nz c]
  constructor
  · intro all
    apply TauCeti.eq_of_forall_algHom_apply_eq (k:=Ω) (K:=Ω)
    intro f
    change f (aeval (coords) F) = f 0
    rw [evaluate,map_zero]
    exact all _ ⟨f,rfl⟩
  · intro h y hy
    obtain ⟨f,rfl⟩ := hy
    change eval (f ∘ (coords)) F = 0
    rw [←evaluate,show aeval (coords) F = 0 from h,map_zero]
end DimensionGrowth.RatioLeray
