/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedCellMaskGeometry

/-! Place each parameter pushout in the same relative affine graph with the
weight inverted. Its immersion has exactly the prescribed polynomial mask. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "bigRing" => Poly (rows) (p+n+2)
local notation "big" => Spec (.of (bigRing))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "baseRing" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "caseMap" => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (weight))
local notation "inc" => sp (caseMap)
local notation "T₀" => originalParameterCellRing s a θ Q h
local notation "src" => originalParameterCellInclusion s a θ Q h
local notation "g₀" => originalParameterCellMap s a θ Q h
local notation "base" => (g₀).comp (Polynomial.C : baseRing →+* Polynomial (baseRing))
local notation "α" => originalComponentParameterMap s θ Q h
local notation "proj" => sp (rename (R:=rows) (keep)).toRingHom
local notation "row" i:arg => integralPatternTest s (p+n+2) i

/-- The universal affine graph before imposing a mask, with the sign
coordinate and two invertible. -/
def originalSignedGraphWeightOpen (p n : ℕ) (s : IntegralPatternFormat b) :
    (Spec (.of (Poly (IntegralPatternRing (p+n+2) b s) (p+n+2)))).Opens :=
  PrimeSpectrum.basicOpen (2 * X (integralSignedGraphWeightIndex p n))
local notation "O" => originalSignedGraphWeightOpen p n s

/-- The full-mask inclusion into an actual parameter pullback of the weight
open. The morphism to the base is the original parameter projection. -/
theorem originalParameterCell_maskInclusion {Y : Scheme.{0}} (c : Y ⟶ (O).toScheme)
    (f : Y ⟶ Spec (.of (baseRing))) (square : IsPullback c f ((O).ι ≫ proj) (sp (α))) :
    ∃ e : Spec (T₀) ⟶ Y,
      e ≫ c ≫ (O).ι = (sp (src)) ≫ inc ∧ e ≫ f = sp (base) ∧ IsImmersion e ∧
      Set.range e = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ ((c ≫ (O).ι) y).asIdeal} := by
  let i₀ := inc
  have sub : Set.range i₀ ⊆ Set.range (O).ι := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    obtain ⟨two,w,_⟩ := (integralSignedCell_coordinateRange s a (weight) x).mp hx
    exact x.isPrime.mul_notMem two w
  let l := IsOpenImmersion.lift (O).ι i₀ sub
  have li : l ≫ (O).ι = i₀ := IsOpenImmersion.lift_fac _ _ _
  let lower := originalParameterCell_parameterSquare s a θ Q h
  have cmp : i₀ ≫ proj = integralSignedCellProjection s a (weight) (keep) := by rw [← Spec.map_comp]; rfl
  have cap : ((sp (src)) ≫ l) ≫ (O).ι ≫ proj = (sp (base)) ≫ sp (α) := by
    rw [Category.assoc,←Category.assoc l,li,cmp]
    rw [show sp (base) = (sp (g₀)) ≫ Spec.algebraMap (baseRing) (Polynomial (baseRing)) by rw [Spec.algebraMap,← Spec.map_comp]; rfl]
    exact lower.w
  let e := square.lift ((sp (src)) ≫ l) (sp (base)) cap
  have ec : e ≫ c = (sp (src)) ≫ l := square.lift_fst _ _ _
  have ef : e ≫ f = sp (base) := square.lift_snd _ _ _
  have smaller : IsPullback (sp (src)) e l c := by
    apply IsPullback.of_bot _ ec.symm square
    rw [ef,←Category.assoc l,li,cmp,show sp (base) = (sp (g₀)) ≫ Spec.algebraMap (baseRing) (Polynomial (baseRing)) by
      rw [Spec.algebraMap,←Spec.map_comp]; rfl]
    exact lower
  have upper : IsPullback (𝟙 _) l i₀ (O).ι := IsPullback.of_horiz_isIso_mono ⟨by simpa using li.symm⟩
  have total : IsPullback (sp (src)) e i₀ (c ≫ (O).ι) := by
    simpa only [Category.comp_id] using smaller.paste_horiz upper
  have units (z : Y) : (2 : bigRing) ∉ ((c ≫ (O).ι) z).asIdeal ∧ X (weight) ∉ ((c ≫ (O).ι) z).asIdeal := by
    have hit := (c z).property
    change 2 * X (weight) ∉ ((c ≫ (O).ι) z).asIdeal at hit
    exact ⟨fun bad ↦ hit (Ideal.mul_mem_right _ _ bad),fun bad ↦ hit (Ideal.mul_mem_left _ _ bad)⟩
  refine ⟨e,?_,ef,integralSignedCell_pullbackMask s a (weight) (c ≫ (O).ι) (sp (src)) e total units⟩
  rw [←Category.assoc,ec,Category.assoc,li]

end DimensionGrowth.Fourier
