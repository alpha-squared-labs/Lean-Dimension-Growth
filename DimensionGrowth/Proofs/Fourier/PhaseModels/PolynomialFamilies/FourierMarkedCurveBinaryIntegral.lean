/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameSylowDescent
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationCompactIntegral
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantPullback.InverseImageFiniteTypeLocallyConstant

/-! Compact cohomology of binary local systems on the marked relative curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The constant-coefficient comparison for the normalization and the
bounded tame Sylow intermediate give local constancy for the original
binary local system in every compact degree. Only its own stalk enters
the characteristic bound. -/
theorem markedCurveBinaryIntegral_lisse {R : Type} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    (k : Type) [Field k] [Fintype k] [Algebra k R] (odd : ringChar k ≠ 2)
    {X : Scheme.{0}} [IsNoetherian X] (p : X ⟶ Spec (.of R)) [IsProper p]
    (D : X.IdealSheafData) (coords : normalizationMarkedLineCoordinates p D)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
    [ConnectedSpace (Scheme.Opens.toScheme (X:=X) (D.support.compl : X.Opens))]
    (x : GeometricPoint (Scheme.Opens.toScheme (X:=X) (D.support.compl : X.Opens)))
    (F : EtaleModules.{0,0} (ZMod 2) (Scheme.Opens.toScheme (X:=X) (D.support.compl : X.Opens)))
    (loc : zmodFiniteTypeLocallyConstant 2 _ F)
    (large : Nat.card (binaryCompactStalk x F) < ringChar k)
    (j : CompactificationOf (Over.mk ((Scheme.Opens.ι (X:=X) (D.support.compl : X.Opens)) ≫ p))) :
    ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) (Spec (.of R)).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) ((Scheme.Opens.ι (X:=X) (D.support.compl : X.Opens)) ≫ p) j F i) := by
  let W : X.Opens := D.support.compl
  have : TopologicalSpace.NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact W.ι := quasiCompact_of_noetherianSpace_source _
  have prime := CharP.char_is_prime k (ringChar k)
  have cop := (Nat.coprime_primes Nat.prime_two prime).mpr odd.symm
  apply residualCompactLisse_of_tameSylowCovers W k (p ≫ Spec.algebraMap k R) x F loc (W.ι ≫ p) j _ le_rfl large
  intro T _ d _ _ _ tame
  have : IsFinite T.hom := T.prop.1
  have : Etale T.hom := T.prop.2
  let J : CompactificationOf (Over.mk (T.hom ≫ W.ι ≫ p)) := Nonempty.some IsCofiltered.nonempty
  let M := ModuleCat.of (ZMod 2) (ULift.{1} (ZMod 2))
  have fg : ModuleCat.isFG (ZMod 2) M := (ModuleCat.isFG_iff _).mpr
    (Module.Finite.equiv (ULift.moduleEquiv (R:=ZMod 2) (M:=ZMod 2)).symm)
  exact ⟨J,fun i ↦ normalizationMarkedCurve_constantCompact k p D coords cart reg T.hom tame 2 cop M fg J i⟩


/-- The marked curve may be a separately constructed model. The sheaf,
compactification, geometric point and stalk-size bound all refer to the
original source of the integral. -/
theorem markedCurveBinaryIntegral_lisse_of_sourceIso {R : Type} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    (k : Type) [Field k] [Fintype k] [Algebra k R] (odd : ringChar k ≠ 2)
    {X V : Scheme.{0}} [IsNoetherian X] (p : X ⟶ Spec (.of R)) [IsProper p]
    (D : X.IdealSheafData) (coords : normalizationMarkedLineCoordinates p D)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z))
    [ConnectedSpace V] (e : V ≅ Scheme.Opens.toScheme (X:=X) (D.support.compl : X.Opens))
    (f : V ⟶ Spec (.of R)) (eq : e.hom ≫ (Scheme.Opens.ι (X:=X) (D.support.compl : X.Opens)) ≫ p = f)
    (x : GeometricPoint V) (F : EtaleModules.{0,0} (ZMod 2) V) (loc : zmodFiniteTypeLocallyConstant 2 V F)
    (large : Nat.card (binaryCompactStalk x F) < ringChar k) (j : CompactificationOf (Over.mk f)) :
    ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) (Spec (.of R)).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) f j F i) := by
  subst f
  let W : X.Opens := D.support.compl
  have : TopologicalSpace.NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact W.ι := quasiCompact_of_noetherianSpace_source _
  have : ConnectedSpace W.toScheme := e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let x' := x.map e.hom
  let G := (etaleModuleInverseImage.{0,0} (ZMod 2) e.inv).obj F
  have loc' : IsFiniteTypeLocallyConstant (ZMod 2) W.toScheme.smallEtaleTopology G :=
    isFiniteTypeLocallyConstant_sheafPullback V.smallEtaleTopology W.toScheme.smallEtaleTopology (ZMod 2)
      (smallEtaleBaseChange e.inv) (CoverPreserving.of_isContinuous _ _ _) F loc
  have point : x'.map e.inv = x := by
    change (x.map e.hom).map e.inv = x
    rw [←GeometricPoint.map_comp, e.hom_inv_id]
    cases x
    simp [GeometricPoint.map]
  have stalk := ((etaleModuleStalkPullbackIso (ZMod 2) e.inv x'.hom).app F).toLinearEquiv.toEquiv
  have bound : Nat.card (binaryCompactStalk x' G) < ringChar k :=
    (Nat.card_congr stalk).trans_lt (show Nat.card (binaryCompactStalk (x'.map e.inv) F) < ringChar k by rwa [point])
  let sq : IsPullback e.inv (W.ι ≫ p) (e.hom ≫ W.ι ≫ p) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have marked := markedCurveBinaryIntegral_lisse k odd p D coords cart reg x' G loc' bound (j.baseChange sq)
  intro i
  let c := PhasePair.relativeCompactBaseChangeIso (ZMod 2) j sq F i ≪≫
    (etaleModuleInverseImageIdIso.{0,0} (ZMod 2) (Spec (.of R))).app _
  exact isFiniteTypeLocallyConstant_congr _ _ c (marked i)

end DimensionGrowth.Fourier
