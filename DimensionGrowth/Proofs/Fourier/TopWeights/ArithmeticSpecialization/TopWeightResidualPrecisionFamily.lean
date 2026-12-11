/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightLisseResidualStalk
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightLerayFiniteLevels

/-! A finite family of bounded-exponent lisse generators for every
precision of a family of actual coefficient diagrams. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
variable {X : Scheme.{0}} {I : Type*}

/-- Each precision of the original diagrams lies in the extension closure
of one finite family of finite type locally constant residual sheaves. -/
@[expose] def ResiduallyGeneratedPrecisionFamily (R : Type) [CommRing R] (m : ℕ) (D : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} R X) : Prop :=
  let P := ftlcProperty X R
  ∃ lc : ∀ i t, P ((D i).obj t), ∃ (N : ℕ) (T : Fin N → P.FullSubcategory),
    (∀ j, m • 𝟙 (T j).obj = 0) ∧
      ∀ (Q : ObjectProperty P.FullSubcategory) [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderExtensions],
        (∀ j, Q (T j)) → ∀ i t, Q (⟨(D i).obj t,lc i t⟩ : P.FullSubcategory)

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  [IrreducibleSpace X] (unib : IsGeometricallyUnibranch X) (x : GeometricPoint X)
local notation "O" => ↥(characterOrder ι ψ)

include unib in
/-- The common residual bound on the generators gives finite stalks
of the entire original family at every precision and every mark. -/
theorem finiteLissePrecision_of_residualFamily (D : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X)
    (a : ℕ) (h : ResiduallyGeneratedPrecisionFamily (O) (2^a) D) (i : I) : FiniteLissePrecisionAt ι ψ x (D i) := by
  obtain ⟨lc,N,T,ann,gen⟩ := h
  let P := ftlcProperty X (O)
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have : Finite ((O) ⧸ Ideal.span ({((2^a : ℕ) : O)} : Set (O))) := by
    simpa only [characterOrderLevel,Nat.cast_pow,Nat.cast_ofNat,Ideal.span_singleton_pow] using characterOrderLevel_finite ι ψ a
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits P.ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits P.ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  let F := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))
  have : AB5OfSize.{0,0} (ModuleCat.{1} (O)) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} (O)
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits ((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))))
  let G := P.ι ⋙ F ⋙ forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1}
  let Q := AddCommGrpCat.isFinite.inverseImage G
  have : Q.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage _ _
  exact ⟨lc i,gen Q (fun j ↦ finite_lisse_stalk_of_annihilator (O) unib x (T j) (2^a) (ann j)) i⟩

end DimensionGrowth.Deligne
