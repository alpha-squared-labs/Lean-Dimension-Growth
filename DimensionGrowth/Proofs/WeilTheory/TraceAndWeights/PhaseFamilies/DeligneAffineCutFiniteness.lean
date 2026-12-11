/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCutFiniteness
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistGeometricCompact

/-! The finite-level groups on any finite cut of an affine signed unit
chart over a finite field are finite, for every compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra F A] [Algebra.FiniteType F A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:Ω)) (et : Algebra.Etale A (Cover u))
    (J : CompactificationOf (Over.mk (Spec.algebraMap F A)))
local notation "Λ" => Integral k
local notation "f" => Spec.algebraMap F A
local notation "X" => Spec (.of A)
local notation "up" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "D" => signedTower (k:=k) r u et

include unit two in
theorem affineSignedCutLevel_finite (T : OpenClosedCut (X)) (i : ℤ) (n : ℕᵒᵖ) :
    Finite ((((D) ⋙ T.selector (Λ) ⋙ (up)) ⋙ compactSupportSheafCohomology (Λ) (f) J Ω i).obj n) := by
  let B := Ω ⊗[F] A
  let h := (Algebra.TensorProduct.includeRight : A →ₐ[F] B).toRingHom
  let g := Spec.map (CommRingCat.ofHom h)
  let w := affineGeometricCompactOpen F Ω A J
  let b := pullback.snd J.toBase (specAlgebraMap F Ω)
  have factor : w ≫ b = Spec.algebraMap Ω B := by
    dsimp only [w,b,affineGeometricCompactOpen]
    rw [IsPullback.lift_snd]
  let := (h.comp (algebraMap k A)).toAlgebra
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Ω B
  have : IsNoetherian (Spec (.of B)) := isNoetherian_Spec.mpr inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω B) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω B))
  have sep : IsSeparated (w ≫ b) := factor ▸ inferInstanceAs (IsSeparated (Spec.algebraMap Ω B))
  have ft : LocallyOfFiniteType (w ≫ b) := factor ▸ inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap Ω B))
  have qc : QuasiCompact (w ≫ b) := factor ▸ inferInstanceAs (QuasiCompact (Spec.algebraMap Ω B))
  have ub := unit.map h
  have tb : IsUnit (2:B) := by simpa only [map_ofNat] using two.map (algebraMap Ω B)
  let s := (cover_finiteEtale (h u) ub tb).1
  exact stacksSignedCutLevel_finite (f) J h (fun _ ↦ rfl) w (affineGeometricCompactOpen_square F Ω A J)
    r u et s ub two _ _ (T.selectorBaseChange g (Λ)) ((T.pull g).selector_finite (Λ)) i n

end DimensionGrowth.Deligne
