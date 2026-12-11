/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSignedTower
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PunctualSectionsCompactSupport

/-! Restriction of a selected diagram to any closed subscheme containing its support. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph Deligne EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (c : Z ⟶ X) [IsClosedImmersion c]
variable (T : OpenClosedCut X) (support : T.support ⊆ Set.range c.base)
variable (R : Type) [CommRing R]
local notation "lift" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} R)
local notation "F₀" => T.selector R ⋙ (lift X)

include support in
/-- The adjunction unit recovers every selected coefficient, naturally in the
coefficient sheaf, from its restriction to the closed subscheme. -/
def selectedClosedRestrictionIso : (F₀) ≅
    ((F₀) ⋙ etaleModuleInverseImage.{0,0} R c) ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R c := by
  let U : X.Opens := ⟨(Set.range c.base)ᶜ,c.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have ranges : Set.range U.ι.base = (Set.range c.base)ᶜ := U.range_ι
  have empty : (T.pull U.ι).support = ∅ := by
    rw [OpenClosedCut.support_pull]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have outside : U.ι x ∈ (Set.range c.base)ᶜ := ranges ▸ Set.mem_range_self x
    exact outside (support hx)
  let L := (lift U.toScheme)
  let adj := etaleModuleInverseImageAdj.{0,0} R c
  have iso (A : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) : IsIso (adj.unit.app ((F₀).obj A)) := by
    apply isIso_closedPart_unit_of_isZero_inverseImage R U.ι c ranges
    let s := (T.selectorBaseChange U.ι R).app A
    let y := (arithmeticPullback U.ι (ModuleCat.{0} R)).obj A
    have z : IsZero (((T.pull U.ι).selector R).obj y) := by
      apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' U.toScheme).jointlyReflectIsomorphisms
        (ModuleCat.{0} R)).isZero_iff).mpr
      rintro ⟨_,⟨x⟩⟩
      apply (((T.pull U.ι).selector_stalks R y) _ (geometricPoint x)).2
      simp [empty]
    exact (L.map_isZero z).of_iso ((liftedModuleInverseImage R U.ι).app ((T.selector R).obj A) ≪≫ L.mapIso s)
  exact NatIso.ofComponents (fun A ↦ asIso (adj.unit.app ((F₀).obj A))) (fun h ↦ adj.unit.naturality ((F₀).map h))

end DimensionGrowth.Fourier
