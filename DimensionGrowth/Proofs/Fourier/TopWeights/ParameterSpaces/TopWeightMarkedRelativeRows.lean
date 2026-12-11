/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedGraphSpectrum
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralCompactFibreDiagram
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphTower

/-! Actual relative compact cohomology of the arithmetic signed graph
and the selected order tower, specialized as sheaves over the whole
arithmetic fibre base. All maps are natural in the coefficient precision. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k S B : Type} [Field k] [Fintype k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
    {m : ℕ} (v w : Fin m) [Nontrivial (markedChartRing S w)]
    (T : OpenClosedCut (Spec (.of (Poly S m))))
    (et : Algebra.Etale (markedChartRing S w) (Cover (algebraMap (Poly S m) (markedChartRing S w) (X w))))
local notation "Λ" => Integral k
local notation "chart" F:arg => markedChartRing F w
local notation "coord" F:arg j:arg => algebraMap (Poly F m) (chart F) (X j)
local notation "sel" F:arg tree:arg => (tree).pull (markedChartOpen F w)
local notation "gnd" F:arg => ((algebraMap F (chart F)).comp (algebraMap k F)).toAlgebra
local notation "π" F:arg => markedChartStructure F w
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "up" F:arg => sheafCompose (Spec (.of (chart F))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "D" t:arg e:arg => selectedMarkedCoordinateDiagram (k:=k) v w t e

theorem selectedMarkedCoordinateDiagram_exponent (d : ℕᵒᵖ) :
    2^d.unop • 𝟙 (((D T et)).obj d) = 0 := by
  let := gnd S
  exact coefficientAnnihilator_map (tensorCoefficientRight (signSheaf (coord S w) et (Λ)) ⋙ (sel S T).selector (Λ))
    (fourierIntegralLevelDiagram_annihilator (k:=k) (coord S v) d.unop)

variable (φ : S →+* B) (base : ∀ c, φ (algebraMap k S c) = algebraMap k B c)
    [Nontrivial (markedChartRing B w)] [IsNoetherian (Spec (.of (markedChartRing B w)))]
    (U : OpenClosedCut (Spec (.of (Poly B m))))
    (et' : Algebra.Etale (markedChartRing B w) (Cover (algebraMap (Poly B m) (markedChartRing B w) (X w))))
    (fibre : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))) = U)
    (J : CompactificationOf (Over.mk (markedChartStructure S w)))
local notation "f₀" => markedChartBaseChange w φ
local notation "sq" => markedChartBaseChange_isPullback w φ
local notation "pb" R:arg g:arg => etaleModuleInverseImage.{0,0} R g

include base fibre in
/-- Base change of the universal integral higher compact direct image,
with its full signed coefficient and the actual fibre compactification. -/
def selectedMarkedCompactRows_baseChange (i : ℤ) :
    (((D T et) ⋙ (up S)) ⋙ lowerShriekHomology (Λ) (π S) J i) ⋙ (pb (Λ) (sp φ)) ≅
      ((D U et') ⋙ (up B)) ⋙ lowerShriekHomology (Λ) (π B) (J.baseChange (sq)) i := by
  let L := (D T et) ⋙ (up S)
  let L' := (D U et') ⋙ (up B)
  let e : L ⋙ (pb (Λ) (sp (f₀))) ≅ L' :=
    Functor.isoWhiskerLeft (D T et) (liftedModuleInverseImage (Λ) (sp (f₀))) ≪≫
      Functor.isoWhiskerRight (markedSignedTower_specializationIso w φ T U base v et et' fibre) (up B)
  have tors (d : ℕᵒᵖ) := EndpointOrthogonality.liftedSingle_torsion (Λ) _ ((D T et).obj d) (2^d.unop)
    (pow_pos (by decide) _) (selectedMarkedCoordinateDiagram_exponent v w T et d)
  exact integralCompactDiagram_baseChange (Λ) J (sq) L tors i ≪≫
    Functor.isoWhiskerRight e (multiplierCompactDegree (Λ) (π B) (J.baseChange (sq)) i) ≪≫
    Functor.isoWhiskerLeft L' (lowerShriekHomologyIsoSingle (Λ) (π B) (J.baseChange (sq)) i).symm

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" F:arg V:arg e:arg =>
  @selectedOrderDiagram k _ _ (chart F) _ _ (gnd F) (coord F v) (coord F w) (sel F V) ι ψ e

include base fibre odd in
/-- The corresponding proper base change for the original character
order, at every positive precision and with all its transition maps. -/
def selectedMarkedOrderRows_baseChange (i : ℤ) :
    ((row S T et) ⋙ lowerShriekHomology (O) (π S) J i) ⋙ (pb (O) (sp φ)) ≅
      (row B U et') ⋙ lowerShriekHomology (O) (π B) (J.baseChange (sq)) i := by
  let := gnd S
  let := gnd B
  have value (j : Fin m) : (f₀) (coord S j) = coord B j := by
    rw [markedChartBaseChange,principalChartMap_apply,map_X]
  have comm (c : k) : (f₀) (algebraMap k (chart S) c) = algebraMap k (chart B) c := by
    change (f₀) (algebraMap (Poly S m) _ (C (algebraMap k S c))) = algebraMap (Poly B m) _ (C (algebraMap k B c))
    rw [markedChartBaseChange,principalChartMap_apply,map_C,base]
  let compare := ScalarDilation.graphSelectedTower_baseChange (f₀) comm (coord S v) (coord S w)
    (coord B v) (coord B w) (value v) (value w) et et' (sel S T) ι ψ odd
  have tree := markedSelector_specialization w φ T U fibre
  rw [tree] at compare
  exact integralCompactDiagram_baseChange (O) J (sq) (row S T et) (selectedOrderDiagram_torsion _ _ _ ι ψ et) i ≪≫
    Functor.isoWhiskerRight compare (multiplierCompactDegree (O) (π B) (J.baseChange (sq)) i) ≪≫
    Functor.isoWhiskerLeft (row B U et') (lowerShriekHomologyIsoSingle (O) (π B) (J.baseChange (sq)) i).symm

end DimensionGrowth.Deligne
