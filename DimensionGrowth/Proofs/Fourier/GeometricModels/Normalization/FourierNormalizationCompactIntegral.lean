/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationMarkedCurve
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothProperBoundary
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOnePullbackRamification

/-! Compact cohomology of the actual finite tame cover, including
the contribution of every removed point in its compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open DimensionGrowth.WeilDeformation
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] [sn : IsNoetherianRing S] [red : _root_.IsReduced S]
  (k : Type) [Field k] [alg : Algebra k S]
  {X : Scheme.{0}} [xn : IsNoetherian X] (p : X ⟶ Spec (.of S)) [pr : IsProper p]
  (D : X.IdealSheafData) (coords : normalizationMarkedLineCoordinates p D)
  (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
  (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
  {Y : Scheme.{0}} (f : Y ⟶ (D.support.compl : X.Opens)) [fi : IsFinite f] [fe : Etale f]
local notation "j₀" => Scheme.Opens.ι (D.support.compl : X.Opens)
variable (tame : Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne (Scheme.Opens.ι (D.support.compl : X.Opens)) f)
include k alg red xn pr fi fe cart reg coords tame

omit sn in
/-- The normalization compactifies the given cover by two smooth
proper pieces over the base, the ambient curve and its reduced
boundary. This gives an input to the compact cohomology localization
triangle with the original covering scheme as its open part. -/
theorem normalizationMarkedCurve_strata : SmoothProperStrata (Spec (.of S)) (f ≫ (j₀) ≫ p) := by
  have : IsLocallyNoetherian X := xn.toIsLocallyNoetherian
  let F := f ≫ (j₀)
  have : QuasiCompact F := by dsimp only [F]; infer_instance
  have : IsSeparated f := IsSeparated.of_isAffineHom f
  have : QuasiSeparated f := IsSeparated.instQuasiSeparated f
  have : QuasiSeparated F := quasiSeparated_comp f (j₀)
  let π := F.fromNormalization
  let B := (D.comap π).radical
  have geo := normalizationMarkedCurve_relative k p D coords cart reg f tame
  have sm : Smooth (π ≫ p) := geo.1
  have et : Etale (B.subschemeι ≫ π ≫ p) := geo.2
  have fin : IsFinite π :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).mp
      (TameCovers.isFiniteLocallyFree_fromNormalization
        (fun T h ↦ Stacks.FundamentalGroup.pulledBackCover_isTamelyRamifiedInCodimensionOne T h)
        D cart reg f tame)).1
  have : IsProper π := inferInstance
  have prop : IsProper (π ≫ p) := inferInstance
  have : LocallyOfFiniteType (π ≫ p) := prop.toLocallyOfFiniteType
  have : IsSeparated (π ≫ p) := prop.toIsSeparated
  have sq := TameCovers.isPullback_toNormalization_ι D f
  have ou : IsOpenImmersion F.toNormalization :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) sq.flip inferInstance
  have qc : QuasiCompact F.toNormalization :=
    MorphismProperty.of_isPullback (P:=@QuasiCompact) sq.flip inferInstance
  have hr : Set.range F.toNormalization=π ⁻¹' Set.range (j₀) := by
    rw [←Scheme.Pullback.range_fst]
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨sq.isoPullback.hom v,by rw [←Scheme.Hom.comp_apply,sq.isoPullback_hom_fst]⟩
    · rintro ⟨v,rfl⟩
      exact ⟨sq.isoPullback.inv v,by rw [←Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]⟩
  have complement : Set.range F.toNormalization.base=(Set.range B.subschemeι.base)ᶜ := by
    rw [hr,Scheme.Opens.range_ι,B.range_subschemeι]
    simp only [B,Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
    rfl
  have strata := SmoothProperStrata.removeClosed (π ≫ p) F.toNormalization B.subschemeι complement
    (.smoothProper _) (.smoothProper _)
  rwa [←Category.assoc,F.toNormalization_fromNormalization,Category.assoc] at strata

include sn in
/-- All compact cohomology sheaves of a finite constant module on
the actual tame cover are locally constant of finite type, for any
compactification of its original map and any invertible exponent. -/
theorem normalizationMarkedCurve_constantCompact (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k))
    (M : ModuleCat.{1} (ZMod N)) (fg : ModuleCat.isFG (ZMod N) M)
    (j : CompactificationOf (Over.mk (f ≫ (j₀) ≫ p))) (i : ℤ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (Spec (.of S)).smallEtaleTopology (ZMod N)
      (PhasePair.relativeCompactCohomology (ZMod N) (f ≫ (j₀) ≫ p) j
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{1} (ZMod N))).obj M) i) :=
  compactLisseOfSmoothProperStrata k (Spec.algebraMap k S) N invert M fg
    (normalizationMarkedCurve_strata k p D coords cart reg f tame) j i

end DimensionGrowth.Fourier
