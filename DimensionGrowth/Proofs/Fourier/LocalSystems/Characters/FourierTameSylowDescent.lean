/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameIntermediate
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualSylowCover
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactSylowDescent
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleStabilizerHom
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage

/-! Trace and rank-one dévissage on the bounded tame intermediate of the
coefficient kernel. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
  Stacks.FundamentalGroup
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (W : X.Opens) [ConnectedSpace W.toScheme]
    (k : Type) [Field k] [Fintype k] (b : X ⟶ Spec (.of k)) (x : GeometricPoint W.toScheme)
    (F : EtaleModules.{0,0} (ZMod 2) W.toScheme) (loc : zmodFiniteTypeLocallyConstant 2 W.toScheme F)
local notation "size" => Nat.card (binaryCompactStalk x F)

include b loc in
/-- The connected intermediate of odd degree is tame at all boundary
divisors of the specified compactification. The bound uses the single
original stalk, before any additive twist or extension of coefficients. -/
theorem residualBinary_exists_tameSylowCover (large : (size) < ringChar k) :
    ∃ (T : FiniteEtaleOver W.toScheme) (d : ℕ), ConnectedSpace T.left ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank T.hom d ∧ ¬ 2 ∣ d ∧ d ∣ (size).factorial ∧
      IsTamelyRamifiedInCodimensionOne W.ι T.hom ∧
      ∃ Z : RelSeries (ConstantRankOneStep.{0} 2 ((smallEtalePullbackZMod.{0} 2 T.hom).obj F)),
        IsZero (Subobject.underlying.obj Z.head) ∧ IsIso Z.last.arrow := by
  obtain ⟨T,t,d,conn,rank,odd,dvd,sub,flag⟩ := residualBinary_exists_boundedSylowCover x F loc
  obtain ⟨Y,y,gal,ker,_,tame⟩ := residualBinary_kernelCover_tame W k b x F loc large
  have : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y inferInstance
  obtain ⟨u,_⟩ := exists_hom_finiteEtaleOver_of_stabilizer_le x Y T y t
    (exists_smul_eq_of_connectedSpace_left Y y) (fun g hg ↦ sub (ker ▸ (show g ∈ MulAction.stabilizer _ y from hg)))
  have : IsFinite u.left := isFinite_hom_left u
  have : Etale u.left := etale_hom_left u
  have : Surjective u.left := surjective_of_finiteEtale_of_connectedSpace u.left
  refine ⟨T,d,conn,rank,odd,dvd,tameInCodimensionOne_of_finiteEtaleDomination W.ι T.hom u.left ?_,flag⟩
  rwa [MorphismProperty.Over.w u]

variable {S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
  (f : W.toScheme ⟶ S) [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
  (j : CompactificationOf (Over.mk f))

include b loc in
/-- One constant binary compact image test on bounded, tame, odd-degree
intermediates suffices for all compact images of a lisse binary coefficient. -/
theorem residualCompactLisse_of_tameSylowCovers (N : ℕ) (small : (size) ≤ N) (large : N < ringChar k)
    (on : ∀ (T : FiniteEtaleOver W.toScheme) [ConnectedSpace T.left] (d : ℕ)
      [Stacks.Morphisms.IsFiniteLocallyFreeOfRank T.hom d], ¬ 2 ∣ d → d ∣ N.factorial →
      IsTamelyRamifiedInCodimensionOne W.ι T.hom →
      ∃ J : CompactificationOf (Over.mk (T.hom ≫ f)), ∀ i : ℤ,
        IsFiniteTypeLocallyConstant (ZMod 2) S.smallEtaleTopology
          (PhasePair.relativeCompactCohomology (ZMod 2) (T.hom ≫ f) J (constantZMod.{0} 2 T.left) i)) :
    ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) S.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) f j F i) := by
  obtain ⟨T,d,conn,rank,odd,dvd,tame,Z,zero,last⟩ :=
    residualBinary_exists_tameSylowCover W k b x F loc (small.trans_lt large)
  obtain ⟨J,good⟩ := on T d odd (dvd.trans (Nat.factorial_dvd_factorial small)) tame
  have : IsFinite T.hom := T.prop.1
  have : Etale T.hom := T.prop.2
  have unit : IsUnit (d : ZMod 2) := isUnit_iff_ne_zero.mpr (fun eq ↦ odd ((ZMod.natCast_eq_zero_iff d 2).mp eq))
  let D := derivedLowerShriek.{0,0} (T.hom ≫ f) J (ZMod 2)
  have allDeg := compactLisse_of_constantRankOneFlag 2 D good _ Z zero last
  exact fun i ↦ residualCompactLisse_of_cover f j T.hom d unit J F i (allDeg i)

end DimensionGrowth.Fourier
