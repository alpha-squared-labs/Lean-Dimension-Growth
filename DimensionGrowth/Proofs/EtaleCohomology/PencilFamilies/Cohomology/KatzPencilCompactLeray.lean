/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzAffineChartCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteParameterGraph
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCompactCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneFiniteProperModel
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilCohomologicalDimension
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCompact

/-! Compact Leray on separately chosen relative and absolute models of
the affine phase. The diagonal criterion is applied to the coefficient
of the chosen character before passing to its inverse limit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleBaseChange EtaleLinearHom EndpointOrthogonality
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K))
    (C : TauCeti.Compactification f) (D : TauCeti.Compactification g)
    (M : TauCeti.Compactification (f ≫ g)) {R : Type} [CommRing R]
    {J : Type*} [Category* J] (T : J ⥤ ModSheaf X R)
    (ann : ∀ a, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj a) = 0)
local notation "H" j:arg d:arg => fourierCompactModuleFunctor j R d
local notation "inner" q:arg => chartCompactHigherImage C R q

include ann in
theorem compactLeray_diagonal (i : ℕ) (a : J)
    (diagonal : ∀ q ≤ i, IsZero ((H D.j (i-q)).obj ((inner q).obj (T.obj a)))) :
    IsZero ((H M.j i).obj (T.obj a)) := by
  obtain ⟨V,cmp⟩ := parameterGraphHigher f g C D M T ann properCurveBaseChange
  let N := absoluteParameterModel f g D V
  let F := (extensionByZero V.j R).obj (T.obj a)
  let P := push V.p R
  let S := push D.p R
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} R)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) V.p
  have : P.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange V.p).sheafAdjunctionContinuous (ModuleCat.{0} R) _ _)
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  have zero : IsZero (Φ.obj (((P ⋙ S).rightDerived i).obj F)) := by
    apply fourierCompositeCohomology_zero_after_exact
    intro q hq
    let step := (S.rightDerived (i-q)) ⋙ Φ
    let eq := step.mapIso ((cmp q).some.app a)
    exact ((diagonal q hq).of_iso ((compactModulePoint D R (i-q)).app _).symm).of_iso eq
  let cp := Functor.rightDerivedIsoOfNatIso (thickeningPushComp R V.p D.p _ rfl) i
  let model := (compactModels_of_baseChange M N T ann (fun p _ ↦ properBaseChange_of_curves properCurveBaseChange p)
    (fun p _ ↦ properBaseChange_of_curves properCurveBaseChange p) i).some
  exact ((zero.of_iso (Φ.mapIso (cp.app F)).symm).of_iso ((compactModulePoint N R i).app _)).of_iso (model.app a)

open EtaleCompactSections.ParameterProjectiveLine MvPolynomial BettiPhaseGraph EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
open scoped EtaleCompactSections.BoundaryCoefficients

variable {k : Type} [Field k] [Fintype k] {n : ℕ}
    (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
local notation "Ω" => Alg k
local notation "J₀" => affineChartIdeal (geometric Q) (geometric F)
local notation "A₀" => Poly Ω n ⧸ J₀
local notation "v₀" => extendVec (algebraMap k Ω) v
local notation "π₀" => Ideal.Quotient.mk J₀
local notation "l" => geometric (linForm v)
local notation "X₀" => Spec (.of A₀)
local notation "L₀" => Spec (.of (Polynomial Ω))
local notation "g₀" => Spec.algebraMap Ω (Polynomial Ω)

abbrev affineChartPhaseMap : X₀ ⟶ L₀ :=
  Spec.map (CommRingCat.ofHom ((π₀).comp (Polynomial.eval₂RingHom MvPolynomial.C (linForm v₀))))
local notation "f₀" => affineChartPhaseMap Q F v

omit [Fintype k] in
theorem affineChartPhaseMap_over : (f₀) ≫ (g₀) = Spec.algebraMap Ω A₀ := by
  unfold affineChartPhaseMap Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun z ↦ congrArg (π₀) (Polynomial.eval₂_C ..)

/-- Compactify the actual phase morphism by the homogeneous pencil. -/
def affineChartPencilModel : TauCeti.Compactification (f₀) :=
  TauCeti.Compactification.ofHom
    (ProjectivePencil.affineChartOpenImmersion (geometric Q) (geometric F) v₀ (hq.map _) (hf.map _))
    (ProjectivePencil.quadricCubic (geometric Q) (geometric F) v₀ (hq.map _) (hf.map _)).projection
    (ProjectivePencil.affineChartOpenImmersion_phase ..)

local notation "C₀" => affineChartPencilModel Q F v hq hf
local notation "Λ" => Integral k
variable [Nontrivial (Poly (Alg k) n ⧸ affineChartIdeal (geometric Q) (geometric F))]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "ρ" => (characterOrderMap ι ψ).toRingHom
local notation "L" => fourierIntegralLevelDiagram (k := k) ((π₀) l)
local notation "extO" => extendCoeff X₀ (ρ)

def pencilOrderPhaseTower : ℕᵒᵖ ⥤ ModSheaf X₀ O :=
  letI := ((algebraMap Ω A₀).comp (algebraMap k Ω)).toAlgebra
  (L) ⋙ (extO)
local notation "T₀" => pencilOrderPhaseTower Q F v ι ψ
local notation "inner₀" q:arg => chartCompactHigherImage (C₀) O q

/-- For the original pencil only parameter degrees zero, one and two can
contribute. Vanishing on the indicated diagonal at each character-order
precision suffices for vanishing of the module in the Katz cutoff. -/
theorem pencilChartCompact_of_orderDiagonal (pt : (pencilChartDomain Q F).Nonempty)
    (odd : ringChar k ≠ 2) (d : ℕ)
    (rows : ∀ (a : ℕᵒᵖ) (q : ℕ), q ≤ d → d-q ≤ 2 →
      IsZero ((fourierCompactModuleFunctor (parameterLineChart Ω) O (d-q)).obj
        ((inner₀ q).obj ((T₀).obj a)))) :
    IsZero (pencilChartCompact Q F v hq hf odd ι ψ d) := by
  let := ((algebraMap Ω A₀).comp (algebraMap k Ω)).toAlgebra
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero (R := k) odd)⟩
  have : IsProper (lineBase Ω) := lineProper Ω
  let D := TauCeti.Compactification.ofHom (parameterLineChart Ω) (lineBase Ω) (chart_over Ω)
  let A := (finiteTypeAffine_hasCompactification Ω A₀).some
  let M := TauCeti.Compactification.ofHom A.j A.p (A.obj.ι_π.trans (affineChartPhaseMap_over Q F v).symm)
  have : (extO).IsLeftAdjoint := (coeffAdj X₀ (ρ)).isLeftAdjoint
  have : PreservesBinaryBiproducts (extO) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extO).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have ann (a : ℕᵒᵖ) : (2^a.unop : ℕ) • 𝟙 ((T₀).obj a) = 0 :=
    coefficientAnnihilator_map (extO) (fourierIntegralLevelDiagram_annihilator (k := k) ((π₀) l) a.unop)
  have kill (a : ℕᵒᵖ) : IsZero ((fourierCompactModuleFunctor A.j O d).obj ((T₀).obj a)) := by
    apply compactLeray_diagonal (f₀) (g₀) (C₀) D M (T₀) (fun a ↦ ⟨_,pow_pos (by decide : 0 < 2) _,ann a⟩)
    intro q le
    by_cases low : d-q ≤ 2
    · exact rows a q le low
    let G := (inner₀ q).obj ((T₀).obj a)
    let E₁ := extensionByZero (C₀).j O
    let E₂ := extensionByZero (parameterLineChart Ω) O
    have extendAdd {V W : Scheme.{0}} (j : V ⟶ W) [IsOpenImmersion j] :
        (extensionByZero j O).Additive := by
      have : (extensionByZero j O).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
      have : PreservesBinaryBiproducts (extensionByZero j O) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
      exact Functor.additive_of_preservesBinaryBiproducts _
    have := extendAdd (C₀).j
    have := extendAdd (parameterLineChart Ω)
    have annG := coefficientAnnihilator_map E₂ (coefficientAnnihilator_map ((push (C₀).p O).rightDerived q)
      (coefficientAnnihilator_map E₁ (ann a)))
    let Z := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) Ω)
    have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (lineBase Ω)
    have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian (lineBase Ω) }
    exact ModuleCat.isZero_iff_subsingleton.mpr (fourierModuleCohomology_zero_of_annihilator (E₂.obj G)
      (fourierSeparableCurve_binaryPowerBound (lineBase Ω) (lineDimension Ω).le a.unop) annG (by omega))
  let total :=  fourierCompactModuleFunctor A.j (Λ) d
  let H' := fourierCompactModuleFunctor A.j O d
  obtain ⟨s,hs⟩ := characterOrder_linearSection ι ψ odd
  let split := Functor.isoWhiskerLeft (L) (splitCompactExtensionIso (ρ) A.j d s hs)
  have zero : IsZero (limit ((T₀) ⋙ H')) := isZero_limit_of_forall_isZero _ kill
  let move := characterOrderLimitIso ι ψ odd ((L) ⋙ total)
  let scalar := ModuleCat.extendScalars (characterOrder ι ψ).val.toRingHom
  let cmp := (pencilChartCompact_onAffine Q F v hq hf pt A odd ι ψ d).some ≪≫ move ≪≫
    scalar.mapIso (lim.mapIso split.symm)
  exact (scalar.map_isZero zero).of_iso cmp

end DimensionGrowth.Katz
