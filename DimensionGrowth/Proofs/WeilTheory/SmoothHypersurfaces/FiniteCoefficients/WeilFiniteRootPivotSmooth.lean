/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootPivotIso
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootReducedModel
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothBoundaryDivisor

/-! All canonical boundary intersections on the finite-root pivot chart
of the original modified compactification are smooth. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem smoothOfCompMono {X S B : Scheme} (f : X ⟶ S) (i : S ⟶ B) [Mono i] (h : Smooth (f ≫ i)) :
    Smooth f := by
  have sq : IsPullback (𝟙 X) f (f ≫ i) i := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P:=@Smooth) sq h

private theorem smoothPairTransport {X Y S B : Scheme.{0}} (e : X ≅ Y) (h : X ⟶ B) (f : Y ⟶ S)
    (i : S ⟶ B) [Mono i] (U : Y.Opens) (V : X.Opens)
    (overEq : e.hom ≫ f ≫ i = h) (marked : e.hom ⁻¹ᵁ U = V)
    (sm : Smooth h) (divisor : Smooth ((Scheme.IdealSheafData.vanishingIdeal V.compl).subschemeι ≫ h)) :
    Smooth f ∧ Smooth ((Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι ≫ f) := by
  have eq : e.inv ≫ h = f ≫ i := by rw [←overEq,e.inv_hom_id_assoc]
  have marked' : e.inv ⁻¹ᵁ V = U := by rw [←marked,←Scheme.Hom.comp_preimage,e.inv_hom_id]; rfl
  have ideal := Scheme.IdealSheafData.comap_vanishingIdeal_of_etale e.inv V.compl U.compl (by
    change _ = (e.inv ⁻¹ᵁ V).carrierᶜ; rw [marked']; rfl)
  constructor
  · apply smoothOfCompMono f i
    rw [←eq]
    infer_instance
  · apply smoothOfCompMono _ i
    have pulled := smoothClosed_on_open (Scheme.IdealSheafData.vanishingIdeal V.compl) h e.inv
    rw [ideal,eq] at pulled
    simpa only [Category.assoc] using pulled

variable (k : Type) [Field k] [Fintype k] (m b : ℕ) (a : Fin (m+1))
local notation "R₀" => CoeffRing k (m+1) (b+1)
local notation "F₀" => universalPhase k (m+1) (b+1)
local notation "A₀" => Poly (R₀) (m+2)
local notation "G₀" => finiteRootEquation a (F₀) (b+1) (Fintype.card k-1)
local notation "s₀" => Fin.succ (0 : Fin (m+1))
local notation "z₀" => (X (s₀) : A₀)
local notation "B₀" => parameterOpen k m b
local notation "M₀" => universalModifiedCompactification k m b
local notation "W₀" => universalBoundaryPivot k m b a 0
local notation "U₀" => (W₀).ι ⁻¹ᵁ (M₀).immersion.opensRange
local notation "f₀" => (W₀).ι ≫ (M₀).toBase

/-- The finite-root chart and the actual reduced complement of the
affine interior are smooth over Deligne's parameter open. -/
theorem finiteRootPivot_smooth_pair :
    Smooth (f₀) ∧ Smooth ((Scheme.IdealSheafData.vanishingIdeal (U₀).compl).subschemeι ≫ (f₀)) := by
  obtain ⟨e,overEq,inside⟩ := finiteRootPivotIso k m b a
  apply smoothPairTransport e _ (f₀) (B₀).ι (U₀) _
  · simpa only [Category.assoc] using overEq
  · simpa only [Scheme.Hom.comp_preimage] using inside
  · exact finiteRootQuotientSmooth k m b a
  · exact finiteRootReducedSmoothOfQuotients (G₀) (z₀) (B₀) (finiteRootBoundaryQuotientSmooth k m b a)

/-- This discharges root chart zero for every nonzero spatial pivot in
the boundary descent theorem. -/
theorem finiteRootPivot_smoothBoundarySums : smoothBoundarySums (U₀) (f₀) := by
  obtain ⟨ambient,divisor⟩ := finiteRootPivot_smooth_pair k m b a
  have : Smooth (Spec.algebraMap k (R₀)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  exact smoothBoundarySums_of_smooth_complement (U₀) (f₀) ((B₀).ι ≫ Spec.algebraMap k (R₀)) divisor

/-- At the public boundary test only the reciprocal root charts now remain. -/
theorem universalBoundarySmooth_of_reciprocalPivots
    (reciprocal : ∀ c : Fin (m+1), let W := universalBoundaryPivot k m b c 1
      smoothBoundarySums (W.ι ⁻¹ᵁ (M₀).immersion.opensRange) (W.ι ≫ (M₀).toBase)) :
    universalBoundarySmooth k m b := by
  apply universalBoundarySmooth_of_pivotSums
  intro c j
  fin_cases j
  · exact finiteRootPivot_smoothBoundarySums k m b c
  · exact reciprocal c

end DimensionGrowth.WeilDeformation
