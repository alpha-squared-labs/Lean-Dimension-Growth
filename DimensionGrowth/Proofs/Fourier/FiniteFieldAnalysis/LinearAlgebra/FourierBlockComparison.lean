/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockCharts

/-! Coordinate induction for the canonical compact-to-ordinary comparison
on affine Fourier space with a countable normal integral parameter algebra. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "V" n:arg S:arg => MvPolynomial (Fin n) S
local notation "W" n:arg S:arg => V n (V n S)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "cmp" f:arg j:arg => derivedLowerShriekToDirectImage.{0,0} Λ f j
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "Dplus" S:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of S)))

/-- The comparison for a proper morphism is invertible for every
compactification and bounded-below finite-coefficient input. -/
theorem coordinateComparison_proper {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsProper f]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) :
    IsIso ((cmp f j).app K) := by
  let j₀ := CompactificationOf.ofProper f
  let u := (etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ (𝟙 X)).app K
  have : IsIso u := coordinatePullback_reflectsIso Λ (Iso.refl X) u (openComparison_restrict Λ (𝟙 X) K)
  have : IsIso ((cmp f j₀).app K) := by
    change IsIso ((etaleModuleDerivedDirectImage.{0,0} Λ f).map u ≫ (etaleModuleDerivedDirectImageComp _ _ _ _ _).inv.app K)
    infer_instance
  let M : (isTorsionPlus.{0,0} Λ X).FullSubcategory := ⟨K,isTorsionPlus_of_finite Λ X K⟩
  have eq := NatTrans.congr_app (derivedLowerShriekCompactificationIsoUniv_hom_comp_toDirectImage Λ j j₀) M
  change (derivedLowerShriekCompactificationIsoUniv f j j₀ Λ).hom.app M ≫
    (cmp f j₀).app K = (cmp f j).app K at eq
  rw [← eq]
  infer_instance

variable (k : Type) [Field k] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (unit : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
local notation "G" R:arg m:arg => blockIntegrand k R m Λ ψ B o
local notation "H" D:arg => coordinateIntegrand k Λ ψ B o D
local notation "b" => blockProjection
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "q" => blockLineProjection

private abbrev firstIntegral (D : Type) [CommRing D] [Algebra k D] (K : Dplus (Polynomial D)) :=
  (Cpt (q D) (frequencyProjective_compactification D)).obj ((H D).obj K)

set_option maxHeartbeats 1000000 in
include unit sum in
/-- For every affine vector dimension, the actual canonical comparison on
the polynomial dot-product integrand is invertible at all frequencies. -/
theorem blockCompactToStar (m : ℕ) (R : Type) [CommRing R] [Algebra k R]
    [IsDomain R] [IsIntegrallyClosed R] [Countable R] (j : CompactificationOf (Over.mk (b R m)))
    (K : Dplus (V m R)) : IsIso ((cmp (b R m) j).app ((G R m).obj K)) := by
  induction m generalizing R with
  | zero =>
    have : IsIso (b R 0) := vectorZeroProjection_isIso (V 0 R)
    exact coordinateComparison_proper Λ _ _ _
  | succ m ih =>
    let D := V m R
    let E := W m R
    let A := Polynomial R
    have : IsIntegrallyClosed D := block_normal R m
    have : IsIntegrallyClosed E := block_normal D m
    have : Countable D := block_countable R m
    have : Countable E := block_countable D m
    have : Countable A := Cardinal.mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
    let z := blockReorderScheme R m
    let g := z.inv ≫ b A m
    have : LocallyOfFiniteType (b A m) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (z.inv ≫ b A m))
    have : IsSeparated g := inferInstanceAs (IsSeparated (z.inv ≫ b A m))
    have : QuasiCompact g := quasiCompact_of_compactSpace g
    let jg : CompactificationOf (Over.mk g) := IsCofiltered.nonempty.some
    let sq : IsPullback z.hom (b A m) g (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [g]⟩
    let split := (MvPolynomial.finSuccEquiv R m).restrictScalars k
    let K' := (P (sp split.toAlgHom)).obj K
    let jc := frequencyProjective_compactification D
    let L : Dplus (Polynomial D) := firstIntegral Λ k ψ B o D K'
    let φ := blockInput k R m
    let rem := (T (Polynomial.C (blockPair R m))).obj ((P (sp (Polynomial.mapAlgHom φ))).obj L)
    have residual : IsIso ((cmp g jg).app rem) := by
      apply compactToStar_of_coordinateIso Λ (Iso.refl _) z.hom sq jg
      apply (NatTrans.isIso_app_iff_of_iso _ (blockIntegrand_remaining k R m Λ ψ B o L)).2
      exact ih A (jg.baseChange sq) _
    let whole := blockProjection_splitSquare R m
    apply compactToStar_of_coordinateIso Λ _ _ whole j
    apply (NatTrans.isIso_app_iff_of_iso _ (blockIntegrand_split k R m Λ ψ B o K)).2
    exact coordinateIntegral_composite_of_remaining φ Λ ψ B o jc K' unit sum (blockPair R m) g jg (j.baseChange whole) residual

end DimensionGrowth.Fourier
