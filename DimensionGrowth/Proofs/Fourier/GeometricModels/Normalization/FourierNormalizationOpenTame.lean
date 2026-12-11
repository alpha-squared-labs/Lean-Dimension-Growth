/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationAffineLine
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularComplementFacts
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOneIso
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOnePullbackRamification
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.RegularDivisor

/-! Restrict the original tame cover to the affine coordinate opens of
the compactified line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.FundamentalGroup
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tameness on an open chart follows from the original tame cover.
Open embeddings preserve the local rings of the codimension one
points. The displayed pullbacks may be any presentations. -/
theorem normalizationOpen_restrictTame {X W : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian W]
    (D : X.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
    {Y : Scheme.{0}} (f : Y ⟶ (D.support.compl : X.Opens)) [IsFinite f] [Etale f]
    (tame : IsTamelyRamifiedInCodimensionOne (Scheme.Opens.ι (D.support.compl : X.Opens)) f)
    (w : W ⟶ X) [IsOpenImmersion w] {U V : Scheme.{0}} (j : U ⟶ W) (a : U ⟶ (D.support.compl : X.Opens))
    (sq : IsPullback a j (Scheme.Opens.ι (D.support.compl : X.Opens)) w)
    (b : V ⟶ U) (c : V ⟶ Y) (bc : IsPullback c b f a) :
    IsTamelyRamifiedInCodimensionOne j b := by
  let O : X.Opens := D.support.compl
  have den : Dense (O:Set X) := dense_of_isSchemeTheoreticallyDense _
    (Stacks.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor D cart)
  have image : Set.range (pullback.fst w O.ι)=w ⁻¹' (O:Set X) := by
    rw [Scheme.Pullback.range_fst,Scheme.Opens.range_ι]
  have regular (x : X) (hx : x ∉ O) : IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_isEffectiveCartierDivisor_of_stalk D cart x
      (Classical.not_not.mp hx) (reg _)
  have sw (z : W) : IsIso (w.stalkMap z) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstanceAs (IsOpenImmersion w))).2 z
  let setup : CodimensionOnePullbackSetup := {
    X := X, X' := W, g := w, U := O, Y := Y, f := f
    locallyNoetherian_X := inferInstance, locallyNoetherian_X' := inferInstance
    finite_f := inferInstance, etale_f := inferInstance
    dense_U := by change Dense (Set.range O.ι); rwa [Scheme.Opens.range_ι]
    dense_U' := by change Dense (Set.range (pullback.fst w O.ι)); rw [image]; exact den.preimage w.isOpenEmbedding.isOpenMap
    dvr_X := fun Z hz ↦ Abhyankar.exists_isDiscreteValuationRing_stalk_genericPoint Z (regular _ hz)
    dvr_X' := fun Z hz ↦ by
      rw [image] at hz
      exact Abhyankar.exists_isDiscreteValuationRing_stalk_genericPoint Z
        ((isRegularLocalRing_stalk_iff_of_isOpenImmersion w _).mpr (regular _ hz))
    maps_boundary := fun Z hz ↦ by
      rw [image] at hz
      have e := (asIso (w.stalkMap Z.genericPoint)).commRingCatIsoToRingEquiv
      have dim : ringKrullDim (W.presheaf.stalk Z.genericPoint)=1 := by
        rw [ringKrullDim_stalk_eq_coheight,Z.coheight_genericPoint]
        rfl
      obtain ⟨P,hP⟩ := exists_primeDivisor_genericPoint_eq (w Z.genericPoint) ((ringKrullDim_eq_of_ringEquiv e).trans dim)
      exact ⟨P,by rw [hP]; exact hz,hP.symm⟩ }
  exact isTamelyRamifiedInCodimensionOne_of_isPullback
    (fun T h ↦ pulledBackCover_isTamelyRamifiedInCodimensionOne T h) setup tame j a sq b c bc

end DimensionGrowth.Fourier
