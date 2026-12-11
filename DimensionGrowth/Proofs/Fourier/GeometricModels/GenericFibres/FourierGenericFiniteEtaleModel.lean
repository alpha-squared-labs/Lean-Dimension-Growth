/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFiniteEtaleLisse
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFinitePushRank
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierGenericFiniteRankStrata
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialLisse
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzFiniteCharacterField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImage

/-! A geometric realization of the finite-rank strata on a finite étale chart.
The sheaf is the finite direct image of the signed character coefficient.
Its stalk rank agrees with the shared geometric realization whenever the
chart identifies the parameter fibre with the lifts of the geometric point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k A R Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [Field Λ] [Finite Λ] (q : R →+* Λ) (u : A)
    (et : Algebra.Etale A (KummerSign.Cover u)) (r : A) (χ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) {Y : B.Scheme}
    (π : B.obj _ hA ⟶ Y) [IsFinite (B.inclusion.map π)] [Etale (B.inclusion.map π)]
local notation "M" => ModuleCat.{1} Λ
local notation "X" => B.obj _ hA
local notation "E" => SmallEtale.sheafEquiv B (Spec (.of A)) hA (M)
local notation "F" => finiteEtaleSignedCoefficient q u et r χ
local notation "G" => (E).inverse.obj (F)
local notation "P" => (B.smallPushforward π (M)).obj (G)
local notation "wk" => SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B Λ
local instance : HasLimitsOfSize.{0,0} (M) := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} (M) := hasColimitsOfSizeOfUnivLE _

omit [Etale (B.inclusion.map π)] in
/-- The finite signed direct image has one dimension per geometric lift even
at ramified parameters. The sheaf and its stalkwise line are specified. -/
theorem finiteSignedModel_rank (unit : IsUnit u) (two : IsUnit (2:A))
    (y : GeometricPoint Y.obj) : EtaleStalkRank.rank B Y Λ (P) y =
      Nat.card {g : y.source ⟶ (Spec (.of A)) // g ≫ B.inclusion.map π = y.hom} := by
  apply finitePush_rank_eq_lifts
  intro g
  let s := geometricPointLift (B.inclusion.map π) y g
  let Φ := Scheme.pointSmallEtale s.hom
  let a := ((sheafEquivCompSheafFiberIso.{0,1,0} B (X) Λ s).app (G)).symm ≪≫
    (Φ.sheafFiber (A:=M)).mapIso ((E).counitIso.app (F))
  exact ⟨a.toLinearEquiv.trans (finiteEtaleSignedCoefficient_stalkLine q u et r χ unit two s).some⟩

omit [Finite Λ] in
/-- On a finite étale chart the signed direct image with this rank formula
is locally constant of finite type. -/
theorem finiteEtaleSignedModel (unit : IsUnit u) (two : IsUnit (2:A)) :
    @Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ _ _ _
      (SmallEtale.topology B Y.obj Y.property) (wk Y) (P) := by
  let := wk
  apply isFiniteTypeLocallyConstant_smallPushforward_of_isFinite_of_etale
  exact (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (X) Λ _).mpr
    (finiteEtaleSignedCoefficient_lisse q u et r χ unit two)

omit [Finite Λ] [IsFinite (B.inclusion.map π)] [Etale (B.inclusion.map π)] in
/-- A finite universal-homeomorphism factor before the finite étale
cover gives the same geometric model on the original parameter stratum. -/
theorem finiteRadicialEtaleSignedModel (unit : IsUnit u) (two : IsUnit (2:A))
    {Z : Scheme.{0}} (rad : Spec (.of A) ⟶ Z) [UniversalHomeomorphism rad]
    (cover : Z ⟶ Y.obj) [IsFinite cover] [Etale cover] (factor : B.inclusion.map π = rad ≫ cover) :
    @Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ _ _ _
      (SmallEtale.topology B Y.obj Y.property) (wk Y) (P) := by
  let := wk
  apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B Y Λ _).mp
  let t := (SmallEtale.sheafEquivFunctorPushforwardBaseChangeIso B π (M)).app (G)
  apply Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ t.symm
  change Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ Y.obj.smallEtaleTopology
    ((etaleModuleDirectImage.{0,0} Λ (B.inclusion.map π)).obj ((E).functor.obj (G)))
  rw [factor]
  apply radicialEtaleDirectImage_lisse
  exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ ((E).counitIso.app (F)).symm
    (finiteEtaleSignedCoefficient_lisse q u et r χ unit two)

omit [Etale (B.inclusion.map π)] in
/-- The comparison to the shared characteristic-zero compact rank requires
only the chart's geometric-point correspondence. It follows from the finite
stalk formula for the signed sheaf and the point-count formula for the
chosen characteristic-zero realization. -/
theorem finiteSignedModel_geometricRank (unit : IsUnit u) (two : IsUnit (2:A))
    (base : EtaleData) (ι : Coeff →+* ℂ) {p n b : ℕ} (phase : Phase k p n) (size : phase.bounded b)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (y : GeometricPoint Y.obj)
    (chart : {g : y.source ⟶ (Spec (.of A)) // g ≫ B.inclusion.map π = y.hom} ≃ phase.domain z) :
    (base.withGeometricRanks ι).rank phase ψ z 0 = EtaleStalkRank.rank B Y Λ (P) y := by
  let := finite_geometricPointLifts (B.inclusion.map π) y
  let : Finite (phase.domain z) := Finite.of_equiv _ chart
  rw [geometricRanks_finiteFibre_zero base ι phase size z (Set.toFinite _) odd ψ,
    finiteSignedModel_rank q u et r χ B hA π unit two y]
  exact (Nat.card_congr chart).symm

section Residue

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (c : Katz.FiniteCharacterResidue ι ψ)
local notation "coeff" => finiteEtaleSignedCoefficient c.reduction u et r c.character
local notation "resModule" => ModuleCat.{1} c.S
local notation "resInput" => (SmallEtale.sheafEquiv B (Spec (.of A)) hA (resModule)).inverse.obj (coeff)
local notation "resOutput" => (B.smallPushforward π (resModule)).obj (resInput)

omit [Etale (B.inclusion.map π)] in
/-- Specialization at the finite characteristic-two residue field of the
original complex character. The same signed sheaf gives local constancy
and the comparison with the chosen rational geometric rank on this chart. -/
theorem residualSignedModel_comparison (unit : IsUnit u) (odd : ringChar k ≠ 2)
    {Z : Scheme.{0}} (rad : Spec (.of A) ⟶ Z) [UniversalHomeomorphism rad]
    (cover : Z ⟶ Y.obj) [IsFinite cover] [Etale cover] (factor : B.inclusion.map π = rad ≫ cover)
    (base : EtaleData) {p n b : ℕ} (phase : Phase k p n) (size : phase.bounded b) :
    @Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant c.S _ _ _ (SmallEtale.topology B Y.obj Y.property)
        (SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B c.S Y) (resOutput) ∧
      ∀ (z : Vec (Alg k) p) (y : GeometricPoint Y.obj),
        ({g : y.source ⟶ (Spec (.of A)) // g ≫ B.inclusion.map π = y.hom} ≃ phase.domain z) →
        (base.withGeometricRanks ι).rank phase ψ z 0 = EtaleStalkRank.rank B Y c.S (resOutput) y := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  exact ⟨finiteRadicialEtaleSignedModel c.reduction u et r c.character B hA π unit two rad cover factor,
    finiteSignedModel_geometricRank c.reduction u et r c.character B hA π unit two base ι phase size odd ψ⟩
end Residue

end DimensionGrowth.Fourier
