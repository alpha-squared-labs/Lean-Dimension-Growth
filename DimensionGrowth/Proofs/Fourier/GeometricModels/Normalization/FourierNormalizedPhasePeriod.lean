/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalPhaseDeckSpace
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalPhaseDeckSpace
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveRationalTateTrace
import TauCeti.AlgebraicGeometry.Normalization.Basic

/-! The actual inverse translation on the completed additive cover has
period dividing the characteristic, both geometrically and on its Jacobian. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    (r : A) (et : Algebra.Etale A (Cover k r))
local notation "V" => ArtinSchreierTwist.siteObject k r et
local notation "a₀" a:arg => coverDeckSchemeIso (V) (siteDeckIso r et a).symm
variable {X : Scheme.{0}} (j : Spec (.of A) ⟶ X)
local notation "p₀" => Spec.algebraMap A (Cover k r)
local notation "f" => (p₀) ≫ j
variable [QuasiCompact (Spec.algebraMap A (Cover k r) ≫ j)] [QuasiSeparated (Spec.algebraMap A (Cover k r) ≫ j)]

omit [QuasiCompact (Spec.algebraMap A (Cover k r) ≫ j)] [QuasiSeparated (Spec.algebraMap A (Cover k r) ≫ j)] in
private theorem phaseInverseDeckOver (a : k) : (a₀ a).hom ≫ (f) = (f) := by
  have hw : (a₀ a).hom ≫ (p₀) = (p₀) := MorphismProperty.Over.w (siteDeckIso r et a).inv
  rw [← Category.assoc,hw]

/-- The inverse deck translation on the relative normalization, with its
canonical extension across all the deleted points. -/
def normalizedPhaseDeck (a : k) : (f).normalization ≅ (f).normalization :=
  relativeNormalizationDeck (f) (a₀ a) (phaseInverseDeckOver r et j a)

private theorem normalizedPhaseDeck_zero : (normalizedPhaseDeck r et j 0).hom = 𝟙 _ := by
  let F := Scheme.Etale.forget (Spec (.of A)) ⋙ Over.forget _
  have h : (a₀ (0 : k)).hom = 𝟙 _ := by
    change F.map (siteDeck k r et (-0)) = 𝟙 _
    rw [neg_zero,siteDeck_zero,CategoryTheory.Functor.map_id]
  change (f).normalizationMap (f) _ _ = 𝟙 _
  simp only [h]
  exact Scheme.Hom.normalizationMap_id (f)

private theorem normalizedPhaseDeck_add (a b : k) : (normalizedPhaseDeck r et j a).hom ≫
    (normalizedPhaseDeck r et j b).hom = (normalizedPhaseDeck r et j (a+b)).hom := by
  let F := Scheme.Etale.forget (Spec (.of A)) ⋙ Over.forget _
  have h : (a₀ a).hom ≫ (a₀ b).hom = (a₀ (a+b)).hom := by
    change F.map (siteDeck k r et (-a)) ≫ F.map (siteDeck k r et (-b)) = F.map (siteDeck k r et (-(a+b)))
    rw [← CategoryTheory.Functor.map_comp,siteDeck_comp_add,neg_add]
  change (f).normalizationMap (f) _ _ ≫ (f).normalizationMap (f) _ _ = (f).normalizationMap (f) _ _
  rw [Scheme.Hom.normalizationMap_comp]
  congr 1

/-- Translation by any geometric deck parameter has period dividing the
residue characteristic on the entire normalized curve. -/
theorem normalizedPhaseDeck_pow (a : k) :
    (CategoryTheory.End.of (normalizedPhaseDeck r et j a).hom) ^ ringChar k = 1 := by
  let δ (x : k) := CategoryTheory.End.of (normalizedPhaseDeck r et j x).hom
  have all (m : ℕ) : δ a ^ m = δ (m • a) := by
    induction m with
    | zero => rw [zero_smul,pow_zero]; exact CategoryTheory.End.ext (normalizedPhaseDeck_zero r et j).symm
    | succ m ih =>
      rw [pow_succ',ih,succ_nsmul]
      exact CategoryTheory.End.ext (normalizedPhaseDeck_add r et j (m • a) a)
  change δ a ^ ringChar k = 1
  rw [all,nsmul_eq_mul,CharP.cast_eq_zero k (ringChar k),zero_mul]
  exact CategoryTheory.End.ext (normalizedPhaseDeck_zero r et j)

variable {K : Type} [Field K] (π : X ⟶ Spec (.of K))
local notation "g" => (f).fromNormalization ≫ π
variable [IsCurve K ((Spec.algebraMap A (Cover k r) ≫ j).fromNormalization ≫ π)]
    [IsProper ((Spec.algebraMap A (Cover k r) ≫ j).fromNormalization ≫ π)]
    (dim : topologicalKrullDim (Spec.algebraMap A (Cover k r) ≫ j).normalization ≤ 1)

omit [IsCurve K ((Spec.algebraMap A (Cover k r) ≫ j).fromNormalization ≫ π)] [IsProper ((Spec.algebraMap A (Cover k r) ≫ j).fromNormalization ≫ π)] in
theorem normalizedPhaseDeck_over (a : k) : (normalizedPhaseDeck r et j a).hom ≫ (g) = (g) := by
  change (f).normalizationMap (f) _ _ ≫ (f).fromNormalization ≫ π = _
  rw [← Category.assoc,Scheme.Hom.normalizationMap_fromNormalization]

/-- The operator acting on the actual Jacobian Tate lattice of the
compactification has period dividing the characteristic. -/
theorem normalizedPhaseTate_pow (a : k) (ℓ : ℕ) [Fact ℓ.Prime] :
    (Stacks.AbelianGroup.tateModuleMap ℓ (CurveGraph.picardDegreeZeroPullback (g) dim
      (normalizedPhaseDeck r et j a).hom (normalizedPhaseDeck_over r et j π a))) ^ ringChar k = 1 :=
  jacobianTateMap_pow_eq_one (g) dim _ _ ℓ (normalizedPhaseDeck_pow r et j a)

end DimensionGrowth.Fourier
