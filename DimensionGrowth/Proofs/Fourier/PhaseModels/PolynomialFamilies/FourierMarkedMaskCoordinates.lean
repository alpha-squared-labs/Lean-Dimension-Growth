/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalGraphAmbientChart
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalParameterOrderCut
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees

/-! On the actual marked chart the morphisms of each full mask preserve
all ambient polynomials and the two prescribed coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiIncidenceBaseChange
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b p n : ℕ} (s : IntegralPatternFormat b) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "B₀" => IntegralPatternRing (p+n+2) b s
local notation "L" => (Poly K p ⧸ Q.asIdeal)
local notation "S₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "q" => Ideal.Quotient.mk Q.asIdeal
local notation "η" => algebraMap (L) (S₀)
local notation "α" => originalComponentParameterMap s θ Q h
local notation "M₀" => originalGraphAmbientMap (n+2) (α)
local notation "w" => (1 : Fin 2).natAdd n
local notation "X₀" => markedChartRing (S₀) (w)
local notation "loc" => algebraMap (Poly (S₀) (n+2)) (X₀)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "W" => originalSignedGraphWeightOpen p n s
local notation "in₀" => markedChartOpen (S₀) (w)
local notation "str" => markedChartStructure (S₀) (w)

/-- The universal joint polynomial has exactly its specified reduction in
the actual coordinates of the localized parameter component. -/
theorem markedMask_polynomial (f : Poly (B₀) (p+n+2)) :
    (M₀) f = MvPolynomial.map (η) (MvPolynomial.map (q) (jointAsFibre K p (n+2) (MvPolynomial.map θ f))) := by
  rw [← jointAsFibre_map (p:=p) (n:=n+2) θ f,map_map,map_map]
  rfl

variable (a : Finset (Fin s.1.val))
local notation "cell" => originalParameterCellRing s a θ Q h
local notation "src" => originalParameterCellInclusion s a θ Q h
local notation "val₀" => integralSignedGraphWeightIndex p n
local notation "rc" => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (val₀))
local notation "base" => (originalParameterCellMap s a θ Q h).comp (Polynomial.C : S₀ →+* Polynomial (S₀))
local notation "coord" i:arg => (src) (integralSignedCellCoordinate s (p+n+2) a (val₀) i)
local notation "fibreCoord" i:arg => (loc) (X ((i : Fin 2).natAdd n))
/-- This is the ring map underlying the given mask immersion. Its action
on the localized base and the phase and sign coordinates is prescribed. -/
theorem markedMask_coordinates (c : Spec (.of (X₀)) ⟶ (W).toScheme)
  (ambient : c ≫ (W).ι = (in₀) ≫ sp (M₀))
  (v : Spec (cell) ⟶ Spec (.of (X₀)))
  (inclusion : v ≫ c ≫ (W).ι = (sp (src)) ≫ sp (rc))
  (projection : v ≫ (str) = sp (base)) :
    ∃ φ : (X₀) →+* (cell), sp φ = v ∧
      (∀ a : (S₀), φ ((loc) (C a)) = (base) a) ∧
      ∀ i : Fin 2, φ (fibreCoord i) = coord (i.natAdd (p+n)) := by
  let φ := (Spec.preimage v).hom
  have fac : sp φ = v := Spec.map_preimage _
  have proj := projection
  rw [←fac,markedChartStructure,markedChartOpen,Spec.algebraMap,Spec.algebraMap,←Spec.map_comp,←Spec.map_comp] at proj
  have inc := inclusion
  rw [ambient,←fac,markedChartOpen,Spec.algebraMap,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp] at inc
  refine ⟨φ,fac,fun t ↦ congrArg (fun g ↦ CommRingCat.Hom.hom g t) (Spec.map_injective proj),fun i ↦ ?_⟩
  let x := (X (i.natAdd (p+n)) : Poly (B₀) (p+n+2))
  have same := congrArg (fun g ↦ CommRingCat.Hom.hom g x) (Spec.map_injective inc)
  change φ ((loc) ((M₀) x)) = coord (i.natAdd (p+n)) at same
  have shift : (i.natAdd n).natAdd p = i.natAdd (p+n) := by apply Fin.ext; simp [Nat.add_assoc]
  have eq : (M₀) x = X (i.natAdd n) := by
    dsimp only [x]
    rw [←shift]
    simp [originalGraphAmbientMap,jointAsFibre,-Fin.natAdd_eq_addNat]
  rwa [eq] at same

end DimensionGrowth.Fourier
