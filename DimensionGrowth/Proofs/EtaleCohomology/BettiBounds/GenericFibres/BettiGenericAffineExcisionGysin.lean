/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionArtin
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionHyperplane
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionCompactGysin
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionDerived
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

/-! High-degree compact Gysin surjectivity for a smooth section admitting
the geometric reverse exchange with its normalized projective hyperplane. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
open BettiIncidenceBaseChange Stacks.ProjectiveCohomology
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" Λ:arg Y:arg => EtaleModules.{0,0} Λ Y
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "D" Λ:arg f:arg => etaleModuleDerivedDirectImage.{0,0} Λ f
local notation "I" Λ:arg f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "U" Λ:arg T:arg => etaleModuleForgetAb.{0,0} Λ T
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "A" f:arg => (smallEtalePushforwardAb f).rightDerivedFunctorPlus
local notation "B" f:arg => (extensionByZero.{0,0} f).mapDerivedCategoryPlus
local notation "W" u:arg => (incidenceComplement (projectiveIncidence u)).toScheme

/-- The ordinary cohomological dimension of the complement of the actual
closed incidence, including the geometric generic incidence. -/
theorem incidenceComplement_binaryVanishing {k : Type} [Field k] [IsSepClosed k] [NeZero (2:k)]
    {n : ℕ} (u : Fin n → k) (a : ℕ) : binarySheafBound (W u) a n := by
  have : IsAffine (W u) := projectiveIncidenceComplement_isAffine u
  let j := (incidenceComplement (projectiveIncidence u)).ι
  apply geometricAffine_excisionBound (j ≫ projModelToSpec k n) n _ a
  exact j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans (by
    simpa using Stacks.ProjectiveSpace.topologicalKrullDim_le k (Fin (n+1)))

/-- Surjectivity in each degree above the ambient cohomological dimension
for the compact Gysin morphism of this divisor and this module sheaf. -/
theorem exists_epi_hyperplaneGysin {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {X V Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (b : V ⟶ X) [IsOpenImmersion b]
    (hbi : Set.range b.base = (Set.range i.base)ᶜ) (p : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] (c : CompactificationOf (Over.mk p)) (cZ : CompactificationOf (Over.mk (i ≫ p)))
    (u : Fin (d+1) → k) (h : W u ⟶ c.space) (t : V ⟶ W u) [IsOpenImmersion t]
    (a : ℕ) (F : M (ZMod (2^a)) X)
    (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod (2^a)) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod (2^a)) E ∧ Module.Finite (ZMod (2^a)) E) F)
    (exchange : let L := (etaleModuleRestriction.{0,0} (ZMod (2^a)) b).obj F
      (B c.immersion).obj ((A b).obj ((S).obj ((U (ZMod (2^a)) V).obj L))) ≅
        (A h).obj ((S).obj ((extensionByZero.{0,0} t).obj ((U (ZMod (2^a)) V).obj L)))) :
    let Λ := ZMod (2^a)
    let L := (I Λ i).obj F
    ∃ σ : Ext ((etaleModuleDirectImage.{0,0} Λ i).obj L) F 2,
      ∀ (tor : isTorsionPlus Λ Z ((S).obj L)) (q : ℕ), d+1 < q+2 →
        Epi (relativeGysinMap Λ i p c cZ tor σ (q:ℤ)) := by
  have unit : IsUnit ((2^a:ℕ):k) := by push_cast; exact (isUnit_iff_ne_zero.mpr (NeZero.ne (2:k))).pow _
  obtain ⟨σ,epi⟩ := exists_epi_relativeGysinMap i b hbi p d (2^a) unit F hf p c cZ
  refine ⟨σ,fun tor q high ↦ epi tor q ?_⟩
  have z := affineExcision_of_reverseExchange p c b h t a (d+1) (incidenceComplement_binaryVanishing u a)
    _ exchange (q+2) high
  simpa only [Nat.cast_add,Nat.cast_ofNat,add_comm] using z

end DimensionGrowth.BettiPhaseGraph.GenericFlag
