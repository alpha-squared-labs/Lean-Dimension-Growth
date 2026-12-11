/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationMaskSelector
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationRawOrder
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOriginalMaskCohomology

/-! The signed tower on the fixed graph, with the phase multiplied by a
unit of the new parameter algebra. Each selected compact row is lisse on
the whole base after the original parameters are specialized. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph BettiIncidenceBaseChange Deligne KummerSign EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (s : IntegralPatternFormat b)
    (θ : IntegralPatternRing (p+n+2) b s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
    {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra k S] (β : (Poly (Alg k) p ⧸ Q.asIdeal) →+* S) (c : Sˣ)
    (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "α" => β.comp ((Ideal.Quotient.mk Q.asIdeal).comp (MvPolynomial.map θ))
local notation "M₀" => originalGraphAmbientMap (n+2) (α)
local notation "wgt" => integralSignedGraphWeightIndex p n
local notation "indexW" => ((1 : Fin 2).natAdd n)
local notation "indexR" => ((0 : Fin 2).natAdd n)
local notation "chart" => markedChartRing S (indexW)
local notation "loc" => algebraMap (Poly S (n+2)) (chart)
local notation "coord" i:arg => (loc) (X i)
local notation "mark" => markedChartOpen S (indexW)
local notation "f" => markedChartStructure S (indexW)
local notation "Y" => Spec (.of S)
local notation "X₀" => Spec (.of (chart))
local notation "row" i:arg => integralPatternTest s (p+n+2) i
local notation "tr" => (T.pull (componentSelectorFibreMap (n+2) β)).pull (mark)
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "r" => (loc) (C (c:S)) * coord (indexR)
local notation "u" => coord (indexW)
local notation "raw" a:arg => scaledRawCellRing s a (α)
local notation "incl" a:arg => scaledRawCellInclusion s a (α)
local notation "g₀" a:arg => scaledRawCellLine s a (α)
local notation "base" a:arg => (g₀ a).comp (Polynomial.C : S →+* Polynomial S)
local notation "weight" a:arg => (incl a) (integralSignedCellCoordinate s (p+n+2) a (wgt) (wgt))
local notation "value" a:arg => (g₀ a) (Polynomial.C (c:S)*Polynomial.X)
variable [Algebra k (markedChartRing S ((1 : Fin 2).natAdd n))]
    [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)

/-- The same relative selector, sign, projection and compactification
compute every row on the scaled constant graph. The characteristic
bound needed for the raw cells is independent of the mask. -/
theorem scaledMarkedGraph_lisseRows (tree : ComponentGraphSelector A s θ Q D T)
    (ground : ∀ x : k, algebraMap k (chart) x = (loc) (C (algebraMap k S x))) (odd : ringChar k ≠ 2)
    (cell : ∀ a, scaledOriginalCellLisse (k:=k) s a θ Q β c)
    (et : Algebra.Etale (chart) (Cover (u))) (J : CompactificationOf (Over.mk (f))) (i : ℤ) (d : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (O) (Y).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (O) (f) J ((selectedOrderDiagram (r) (u) (tr) ι ψ et).obj d) i) := by
  classical
  have : IsDomain (chart) := Localization.Away.isDomain (MvPolynomial.X_ne_zero (indexW))
  have : IsNoetherianRing (chart) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  let F := (selectedOrderDiagram (r) (u) (tr) ι ψ et).obj d
  let whole := PhasePair.relativeCompactCohomology (O) (f) J F i
  let U (i : Fin s.1.val) := ((mark) ≫ sp (M₀)) ⁻¹ᵁ PrimeSpectrum.basicOpen (row i)
  apply isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageIdIso.{0,0} (O) (Y)).app whole)
  apply lisseCompact_of_cells (O) (𝟙 (Y)) s.1.val (f) J ((DerivedCategory.Plus.singleFunctor _ 0).obj F) U _ i
  apply lisseCompactOnCells_of_fullMasks (O) (𝟙 (Y)) _ (f) J U F _ (Iso.refl _)
  intro choices V _ v _ image w fac C L iso q
  let a := Finset.univ.filter (fun j ↦ choices j = false)
  have two : IsUnit (2 : S) := by simpa only [map_ofNat] using ((Ring.two_ne_zero odd).isUnit.map (algebraMap k S))
  obtain ⟨φ,imm,proj,sc,coordEq,range⟩ := scaledRawCell_mask s a (α) two
  have same : Set.range v = Set.range (sp φ) := by
    rw [image,range]
    ext y
    change (∀ j, row j ∉ (((mark) ≫ sp (M₀)) y).asIdeal ↔ choices j = true) ↔
      ∀ j, j ∈ a ↔ row j ∈ (((mark) ≫ sp (M₀)) y).asIdeal
    apply forall_congr'
    intro j
    cases h : choices j <;> simp [a,h]
  obtain ⟨e,ev,fin,univ⟩ := reducedSignedLeaf_finiteHomeomorphism (sp φ) v same
  have wp : w = e ≫ sp (base a) := by rw [←proj,←Category.assoc,ev,fac]
  have := integralSignedCellProjection_finitePresentation s a (wgt) (integralSignedGraphParameterIndex p n)
  have ft : LocallyOfFiniteType (sp (base a)) := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType)
    (scaledRawCell_baseSquare s a (α)) inferInstance
  let j₀ := (hasCompactification_of_compactSpace_quasiSeparatedSpace (sp (base a))).choose
  let G := (etaleModuleInverseImage.{0,0} (O) (sp φ)).obj F
  let sing := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) (Spec (raw a))) 0
  let H := sing ⋙ derivedLowerShriek.{0,0} (sp (base a)) j₀ (O) ⋙ DerivedCategory.Plus.homologyFunctor _ q
  have kill := coefficientAnnihilator_map (etaleModuleInverseImage.{0,0} (O) (sp φ) ⋙ sing)
    (selectedOrderDiagram_exponent (r) (u) (tr) ι ψ et d)
  have tors := isTorsionPlus_of_nsmul_id_eq_zero (sing.obj G) (2^(d.unop+1)) (pow_pos (by decide) _) kill
  let comparison := reducedSignedMask_compactIso (O) e v (sp φ) ev (sp (base a)) j₀ w wp C F tors L iso q
  apply Katz.finiteTypeLisse_inverseImage
  apply isFiniteTypeLocallyConstant_congr _ _ comparison
  have vanish (zero : IsZero G) : IsFiniteTypeLocallyConstant (O) (Y).smallEtaleTopology (H.obj G) :=
    isFiniteTypeLocallyConstant_congr _ _ (H.map_isZero zero).isoZero.symm (isFiniteTypeLocallyConstant_zero _ _)
  cases subsingleton_or_nontrivial (raw a) with
  | inl empty =>
    have : IsEmpty (Spec (raw a)) := inferInstanceAs (IsEmpty (PrimeSpectrum (raw a)))
    exact vanish (isZero_etaleModules_of_isEmpty (O) _ G)
  | inr live =>
    let := scaledRawCellAlgebra (k:=k) s a (α)
    have : IsLocallyNoetherian (Spec (raw a)) := LocallyOfFiniteType.isLocallyNoetherian (sp (base a))
    have : IsNoetherian (Spec (raw a)) := ⟨⟩
    let et' := (cover_finiteEtale (weight a) ((integralSignedCell_units s (p+n+2) a (wgt)).2.map (incl a))
      (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (wgt)).1.map (incl a))).1
    have ph : φ (r) = value a := by rw [map_mul,sc,coordEq,map_mul,scaledRawCell_phase]; rfl
    have field (b : k) : φ (algebraMap k (chart) b) = algebraMap k (raw a) b := (ground b) ▸ sc _
    have tests := scaledCell_selectorDecisions A s θ Q D β T tree a (sp φ) range
    rcases selectedOrderDiagram_maskPullback φ field (r) (u) (value a) (weight a) ph (coordEq 1)
      et et' (tr) ι ψ odd tests with yes | no
    · exact isFiniteTypeLocallyConstant_congr _ _ (H.mapIso (yes.2 d).some.symm)
        (scaledRawCell_orderRows s a θ Q β c ι ψ (cell a) odd j₀ d.unop q)
    · exact vanish (no.2 d)
end DimensionGrowth.Fourier
