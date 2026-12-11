/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldAffineCurve
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLimitChartCohomology

/-! Strict localizations of an affine coordinate chart whose generic fibre
is an affine curve over a geometric function field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k E Ω R : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field E] [Algebra (RatFunc k) E]
    [Algebra.IsAlgebraic (RatFunc k) E] [Field Ω] [IsSepClosed Ω] [CommRing R]
    {Z X : Scheme.{0}} [IsAffine Z] (p : Z ⟶ Spec (.of E)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim Z ≤ 1) (g : Z ⟶ X) [IsAffineHom g] (t : Spec (.of Ω) ⟶ X)
local notation "c₀" => (Over.pullback g).mapCone (EtaleBaseChange.chartOverCone t)
local notation "M" => ModuleCat.{0} R
local notation "sec" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))
section Limit
variable {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ Z.Etale)
    (c : Cone (D ⋙ Scheme.Etale.forget Z))
include p in
/-- A uniform bound for affine étale charts of dimension at most d over E
persists on their cofiltered limit, for coefficients pulled back from Z. -/
theorem fourierField_etaleLimit_of_affineBound (d b : ℕ) (dimZ : topologicalKrullDim Z ≤ d)
    [aff : ∀ i, IsAffine (D.obj i).left] (lim : IsLimit c)
    (F : Sheaf Z.smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : b < q)
    (bound : ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f],
      topologicalKrullDim Y ≤ d → FourierAnnihilatorBound Y (2^a) b) :
    IsZero (((sec c.pt.left).rightDerived q).obj ((arithmeticPullback c.pt.hom M).obj F)) := by
  apply EtaleField.etaleLimitCohomology_zero D c lim F q
  intro i
  let V := D.obj i
  have : IsAffine V.left := aff i
  have : IsAffine ((𝟭 Scheme).obj V.left) := aff i
  have : LocallyQuasiFinite V.hom := EtaleField.etaleQuasiFinite V.hom
  have h := bound (V.hom ≫ p)
    ((quasiFinite_dimension_le V.hom).trans dimZ)
  let P := arithmeticPullback V.hom M
  have van := fourierModuleCohomology_zero_of_annihilator (P.obj F) h (coefficientAnnihilator_map P ann) high
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections (P.obj F) q).addCommGroupIsoToAddEquiv.injective.subsingleton

include p dim k in
/-- The affine curve bound persists on a cofiltered limit of affine étale charts. -/
theorem fourierFunctionField_etaleLimit [aff : ∀ i, IsAffine (D.obj i).left] (lim : IsLimit c)
    (F : Sheaf Z.smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero (((sec c.pt.left).rightDerived q).obj ((arithmeticPullback c.pt.hom M).obj F)) := by
  exact fourierField_etaleLimit_of_affineBound p D c 1 2 dim lim F a q ann high
    (fun f _ h ↦ fourierFunctionField_affineCurveBound k E f h a)
end Limit

include p dim k in
/-- After strict localization at any geometric point of the target, an affine
function-field curve still has zero pulled-back binary cohomology above two. -/
theorem fourierFunctionField_strictFibre (F : Sheaf Z.smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : 2 < q) : IsZero (((sec (c₀).pt.left).rightDerived q).obj
      ((arithmeticPullback (c₀).pt.hom M).obj F)) := by
  let D := chartEtaleDiagram t ⋙ etaleBaseChange g
  have aff (i : smallPointedChart t) : IsAffine (D.obj i).left :=
    inferInstanceAs (IsAffine ((strictFibreDiagram t g).obj i))
  exact fourierFunctionField_etaleLimit (k := k) p dim D (c₀)
    (isLimitOfPreserves _ (EtaleBaseChange.chartOverIsLimit t)) F a q ann high
end DimensionGrowth
