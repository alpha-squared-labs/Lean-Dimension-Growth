/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualTorsorDescent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactLisseDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatTransSingle

/-! The untwisted additive-torsor criterion for the actual compact integral of
a bounded complex on the punctured phase curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (χ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    {A : Type} [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    {U V S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S] (h : U ⟶ Spec (.of A))
    (f : U ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (e : V ⟶ U) (a : V ⟶ Spec (.of (Stacks.ArtinSchreier.Ring k r)))
    (sq : IsPullback a e (coverHom k A r) h) (J : CompactificationOf (Over.mk (e ≫ f)))
local notation "I" w:arg => etaleModuleInverseImage.{0,0} Λ w
local notation "Sh" X:arg => EtaleModules.{0,0} Λ X
local notation "H" X:arg n:arg => DerivedCategory.Plus.homologyFunctor (Sh X) n
local notation "N" => (I h).obj (affineFourierPhase k Λ χ B o r)
local notation "lisse" => IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology

omit [IsNoetherianRing Λ] [Nontrivial A] in
/-- Pullback of the phase line from the affine phase coordinate is an exact twist. -/
theorem residualOpenPhase_exact : IsExactTensorRight Λ (N) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ h
    (isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)))
local notation "T" => etaleModuleDerivedTensorRight Λ (N) (residualOpenPhase_exact k Λ χ B o r h)

include sq in
/-- It suffices on the full additive cover to control the untwisted compact
images of the finitely many ordinary layers. This yields all cohomology sheaves
of the original twisted compact integral, with the extension data of K intact. -/
theorem residualTwistedComplexLisse_of_additiveCover (ρ : ZMod 2 →+* Λ) (odd : ringChar k ≠ 2)
    (K : DerivedCategory.Plus (Sh U)) (lo : ℤ) (n : ℕ) (bot : K.IsGE lo) (top : K.IsLE (lo+(n:ℤ)))
    (on : ∀ q : ℤ, lo ≤ q → q ≤ lo+(n:ℤ) → ∀ i : ℤ,
      lisse (PhasePair.relativeCompactCohomology Λ (e ≫ f) J ((I e).obj ((H U q).obj K)) i)) :
    ∀ i : ℤ, lisse ((H S i).obj ((derivedLowerShriek.{0,0} f j Λ).obj ((T).obj K))) := by
  let ex := residualOpenPhase_exact k Λ χ B o r h
  have := ex.1
  have := ex.2.1
  have := ex.2.2
  let push := derivedLowerShriek.{0,0} f j Λ
  let twist := tensorRight (N)
  let F := twist.mapDerivedCategoryPlus ⋙ push
  apply compactLisse_of_single_homologies Λ F K lo n bot top
  intro q l u i
  let M := (H U q).obj K
  have lc := residualTwistLisse_of_additiveCover k Λ χ B o r h f j e a sq J M ρ odd i (on q l u i)
  let z := (H S i).mapIso (push.mapIso (twist.mapDerivedCategoryPlusObjSingleIso M))
  exact isFiniteTypeLocallyConstant_congr _ _ z.symm lc

end DimensionGrowth.Fourier
