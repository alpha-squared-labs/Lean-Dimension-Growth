/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationRawCell
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedMaskCoordinates

/-! The raw cell in the marked affine graph after arbitrary base change
of the parameter ring. The phase and the unit are its prescribed coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    {S : Type} [CommRing S] (α : Poly (IntegralPatternRing (p+n+2) b s) p →+* S)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "wgt" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "m" => n+2
local notation "w" => (1 : Fin 2).natAdd n
local notation "chart" => markedChartRing S (w)
local notation "raw" => scaledRawCellRing s a α
local notation "t" => scaledRawCellInclusion s a α
local notation "g" => scaledRawCellLine s a α
local notation "toBase" => (g).comp (Polynomial.C : S →+* Polynomial S)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "inc" => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (wgt))
local notation "M" => originalGraphAmbientMap (n+2) α
local notation "A" => Poly S (n+2)
local notation "j" => markedChartOpen S (w)
local notation "π" => markedChartStructure S (w)
local notation "row" i:arg => integralPatternTest s (p+n+2) i
local notation "loc" => algebraMap (A) (chart)
local notation "coord" i:arg => (t) (integralSignedCellCoordinate s (p+n+2) a (wgt) (Fin.natAdd (p+n) i))

/-- The cell on the marked graph is an immersion of the actual pushout.
Its range and coordinate ring map describe the entire cell, including at
nonclosed points. -/
theorem scaledRawCell_mask (two : IsUnit (2 : S)) :
    ∃ φ : (chart) →+* (raw), IsImmersion (sp φ) ∧ (sp φ) ≫ (π) = sp (toBase) ∧
      (∀ x : S, φ ((loc) (C x)) = (toBase) x) ∧
      (∀ i : Fin 2, φ ((loc) (X (i.natAdd n))) = coord i) ∧
      Set.range (sp φ) = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ (((j) ≫ sp (M)) y).asIdeal} := by
  let P : Spec (.of (Poly (rows) (p+n+2))) ⟶ Spec (.of (Poly (rows) p)) :=
    sp (rename (R:=rows) (Fin.castAdd (n+2) : Fin p → Fin (p+(n+2)))).toRingHom
  have big : IsPullback (sp (M)) (Spec.algebraMap S (A)) P (sp α) := originalGraphAmbient_square (n+2) α
  have lower := scaledRawCell_baseSquare s a α
  have cmp : (sp (inc)) ≫ P = integralSignedCellProjection s a (wgt) (keep) := by rw [←Spec.map_comp]; rfl
  have eq : ((sp (t)) ≫ sp (inc)) ≫ P = sp (toBase) ≫ sp α := by rw [Category.assoc,cmp]; exact lower.w
  let v := big.lift ((sp (t)) ≫ sp (inc)) (sp (toBase)) eq
  have left : v ≫ sp (M) = sp (t) ≫ sp (inc) := big.lift_fst ..
  have right : v ≫ Spec.algebraMap S (A) = sp (toBase) := big.lift_snd ..
  have sq : IsPullback (sp (t)) v (sp (inc)) (sp (M)) := by
    apply IsPullback.of_bot _ left.symm big
    rwa [right,cmp]
  let v₀ := (Spec.preimage v).hom
  have fac : sp v₀ = v := Spec.map_preimage _
  have val (i : Fin 2) : v₀ (X (i.natAdd n)) = coord i := by
    have h := left
    rw [←fac,←Spec.map_comp,←Spec.map_comp] at h
    let y := (X (i.natAdd (p+n)) : Poly (rows) (p+n+2))
    have same := congrArg (fun map₀ ↦ CommRingCat.Hom.hom map₀ y) (Spec.map_injective h)
    change v₀ ((M) y) = coord i at same
    have shift : (i.natAdd n).natAdd p = i.natAdd (p+n) := by apply Fin.ext; simp [Nat.add_assoc]
    have get : (M) y = X (i.natAdd n) := by
      dsimp only [y]; rw [←shift]; simp [originalGraphAmbientMap,jointAsFibre,-Fin.natAdd_eq_addNat]
    rwa [get] at same
  have unit : IsUnit (v₀ (X (w))) := by rw [val]; exact (integralSignedCell_units s (p+n+2) a (wgt)).2.map (t)
  let φ : (chart) →+* (raw) := IsLocalization.Away.lift (X (w)) unit
  have down : sp φ ≫ (j) = v := by
    rw [markedChartOpen,Spec.algebraMap,←Spec.map_comp,←fac]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsLocalization.Away.lift_comp _ unit))
  have sq' : IsPullback (sp (t)) (sp φ) (sp (inc)) ((j) ≫ sp (M)) := by
    have leftSq : IsPullback (𝟙 _) (sp φ) v (j) := IsPullback.of_horiz_isIso_mono ⟨by simpa using down.symm⟩
    simpa only [Category.id_comp] using leftSq.paste_horiz sq
  have wr : sp φ ≫ (π) = sp (toBase) := by rw [markedChartStructure,←Category.assoc,down,right]
  have prime (x : Spec (.of (chart))) : (2 : Poly (rows) (p+n+2)) ∉ (((j) ≫ sp (M)) x).asIdeal ∧
      X (wgt) ∉ (((j) ≫ sp (M)) x).asIdeal := by
    have two' : IsUnit (2 : chart) := by simpa only [map_ofNat] using (two.map (C : S →+* A)).map (loc)
    have shift : (w).natAdd p = (wgt) := by apply Fin.ext; simp [integralSignedGraphWeightIndex,Nat.add_assoc]
    constructor
    · change (loc) ((M) 2) ∉ x.asIdeal
      simpa only [map_ofNat] using x.asIdeal.notMem_of_isUnit two'
    · change (loc) ((M) (X (wgt))) ∉ x.asIdeal
      rw [←shift]
      simpa [originalGraphAmbientMap,jointAsFibre,-Fin.natAdd_eq_addNat] using
        x.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S:=chart) (X (w)))
  obtain ⟨immers,range⟩ := integralSignedCell_pullbackMask s a (wgt) _ _ _ sq' prime
  refine ⟨φ,immers,wr,?_,fun i ↦ (IsLocalization.Away.lift_eq _ unit _).trans (val i),range⟩
  intro x
  rw [IsLocalization.Away.lift_eq]
  have h := right
  rw [←fac,Spec.algebraMap,←Spec.map_comp] at h
  exact congrArg (fun map₀ ↦ CommRingCat.Hom.hom map₀ x) (Spec.map_injective h)
end DimensionGrowth.Fourier
