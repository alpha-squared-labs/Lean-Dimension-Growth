/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioIntegralBinaryTop
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioIntegralCoverTopTrace
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioResidualSignUnit
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCharacterOrderTop
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingModels
import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopDimension
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! Top degree of the original signed tower for a smooth integral affine
phase whose full finite-field additive cover is integral. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.RatioLeray
open EllipticArtinSchreier EtaleCompactSections BettiPhaseGraph DimensionGrowth.Fourier ArtinSchreierTwist
attribute [local instance] Sheaf.monoidalCategory
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "red" => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1)

private theorem firstTwo : (2:Λ) = 0 := by
  change (red) (2:O) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem firstField (c : Katz.FiniteCharacterResidue ι ψ) (odd : ringChar k ≠ 2) : IsField (Λ) := by
  let e := c.orderLevelResidueEquiv odd 0
  have eq : Ideal.span ({(2:Λ)} : Set (Λ)) = ⊥ := by rw [firstTwo,Ideal.span_singleton_zero]
  let e' : ((Λ) ⧸ (⊥ : Ideal (Λ))) ≃+* c.S := eq ▸ e
  exact ((RingEquiv.quotientBot (Λ)).symm.trans e').toMulEquiv.isField (Field.toIsField c.S)

/-- The actual rational rank vanishes in degree twice the positive
relative dimension, at every nontrivial character and every choice of
compactification. The invertible Kummer function may vary on the chart. -/
theorem smoothSigned_topRank_of_integralCover {K A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Algebra k K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] [Algebra k A]
    [IsNormal (Spec (.of A))] (r u : A) (unit : IsUnit u) (et : Algebra.Etale A (KummerSign.Cover u))
    [IsDomain (Cover k r)] (e : ℕ) [SmoothOfRelativeDimension (e+1) (Spec.algebraMap K A)]
    (C : TauCeti.Compactification (Spec.algebraMap K A)) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    compactTowerRank C.j (signedTower (k:=k) r u et) ι ψ (2*(e+1)) = 0 := by
  let _ : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := Katz.finiteCharacterResidue ι ψ
  let _ : Field (Λ) := (firstField ι ψ c odd).toField
  let _ : Finite (Λ) := characterOrderLevel_finite ι ψ 1
  let _ : CharP (Λ) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (firstTwo ι ψ)
  let χ := orderTraceCharacterLevel ι ψ k 1
  let V := Spec (.of A)
  let phase := characterSheaf r (finiteEtale_fibre k A r).1 χ
  let q := 2*(e+1)
  let f := Spec.algebraMap K A
  let π := Spec.algebraMap A (Cover k r)
  have : Etale π := (siteObject k r (finiteEtale_fibre k A r).1).prop
  have : SmoothOfRelativeDimension (e+1) (π ≫ f) := SmoothOfRelativeDimension.etale_comp _ _ _
  have da := fourierSmoothIntegral_dimension f (e+1)
  have db := fourierSmoothIntegral_dimension (π ≫ f) (e+1)
  obtain ⟨M,W,i,g,oi,fg,sq⟩ := fourierPhase_finiteCoverCompactification (k:=k) (K:=K) r
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let _ : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  let _ : IsNoetherianRing (Cover k r) := Algebra.FiniteType.isNoetherianRing A (Cover k r)
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  have : QuasiCompact M.j := quasiCompact_of_noetherianSpace_source M.j
  have z := integralCover_characterZero_of_binaryTop r M.j i g sq q
    (integralChart_compactBinaryTop M.j M.p e da) (integralChart_compactBinaryTop i (g ≫ M.p) e db)
    odd (Λ) χ (c.orderLevelCharacter_nontrivial odd nt 0)
  let T := (Functor.const (Discrete Unit)).obj phase
  let cmp := (EndpointOrthogonality.compactModels_of_baseChange C M T (fun _ ↦ ⟨2,by decide,by
    ext W x
    change 2 • x = 0
    rw [← Nat.cast_smul_eq_nsmul (Λ),Nat.cast_ofNat,firstTwo,zero_smul]⟩)
    (fun h _ ↦ Marmon.proper_torsionBaseChange h) (fun h _ ↦ Marmon.proper_torsionBaseChange h) q).some
  have plain : IsZero ((fourierCompactModuleFunctor C.j (Λ) q).obj phase) := z.of_iso (cmp.app ⟨()⟩)
  have two : IsUnit (2:K) := (NeZero.ne (2:K)).isUnit
  obtain ⟨remove⟩ := signedResidual_smallAdditive (k:=k) (K:=K) (red) u unit two et (firstTwo ι ψ) r χ
  by_contra live
  exact compactSignedRank_finiteResidual ι ψ r u et C.j q odd K two unit live
    (plain.of_iso ((fourierCompactModuleFunctor C.j (Λ) q).mapIso remove))

end DimensionGrowth.RatioLeray
