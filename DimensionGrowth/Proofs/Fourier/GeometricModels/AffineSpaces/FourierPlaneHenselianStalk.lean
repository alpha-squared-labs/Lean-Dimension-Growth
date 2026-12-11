/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneProperClosedFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsModuleSections

/-! For finite models of the relative projective line the stalk test for
the affine plane reduces to the first two closed-fibre groups of injectives. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange Stacks.EtaleCohomology Stacks.Cohomology.ZModSheaf
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed
variable (k : Type) [Field k] [NeZero (2 : k)]
variable {V : Scheme.{0}} (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k)))
local notation "h" => t ≫ (projectiveLine (Polynomial k) ↘ Spec (CommRingCat.of (Polynomial k)))
local notation "Rₛ" => etaleCartierRingGerm s
local notation "b" => (chartOverCone s).pt.hom
local notation "Y" => pullback (b) (h)
local notation "p" => pullback.fst (b) (h)
local notation "i₀" => closedFibreInclusion (Rₛ) (p)
local notation "M" => ModuleCat.{0} (ZMod 2)

/-- Only these two degrees of the restrictions of injective module sheaves
are needed. The coefficient category is the one used in Stacks 0A3S. -/
def FourierPlaneClosedInjectiveLow : Prop :=
  ∀ (I : SheafOfModules.{1} (zmodRingSheaf.{1} (Y).smallEtaleTopology (2^1))), Injective I →
    ∀ q ∈ ({1,2} : Finset ℕ), Subsingleton (Sheaf.H.{1}
      ((etaleAbelianInverseImage.{0,0} (i₀)).obj ((SheafOfModules.toSheaf _).obj I)) q)

/-- For a finite proper model the two closed-fibre groups suffice for
vanishing in all degrees above two at the specified geometric point. -/
theorem fourierFiniteProperModel_stalk_zero_of_closedInjectiveLow
    (low : FourierPlaneClosedInjectiveLow k t s)
    (F : Sheaf V.smallEtaleTopology M) (q : ℕ) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (((push (h) (ZMod 2)).rightDerived q).obj F)) := by
  let H := (arithmeticPullback (pullback.snd (b) (h)) M).obj F
  let A := sheafCompose (Y).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  let L := sheafCompose (Y).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  have : A.Additive := A.additive_of_preserves_binary_products
  have : L.Additive := L.additive_of_preserves_binary_products
  let G := L.obj (A.obj H)
  have ann : 2^1 • 𝟙 G = 0 := by
    simpa using coefficientAnnihilator_map L (coefficientAnnihilator_map A (coefficientAnnihilator_of_ring H (ZMod.natCast_self 2)))
  have comparison := fourierFiniteProperModel_henselianComparison k t (Rₛ) (b) 1 (fun I inj n hn ↦ low I inj n hn) q G ann
  have target := fourierFiniteProperModel_closedRestrictionTarget k t (Rₛ) (b) 1 q high G ann
  have : Subsingleton (Sheaf.H.{1} G q) := comparison.1.subsingleton
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian H) q) := (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian H) q).injective.subsingleton
  apply IsZero.of_iso _ (strictFibre_qcqsHigherStalk s (h) F q)
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- For the original plane it suffices to check the two injective groups
at closed parameter points, on finite surjective proper models. -/
theorem fourierPlane_closedFiniteProperInjective_of_closedInjectiveLow
    (low : ∀ {W : Scheme.{0}} (u : W ⟶ projectiveLine (Polynomial k)) [IsFinite u] [Surjective u]
      (z : Spec (.of (Polynomial k))), IsClosed ({z} : Set (Spec (.of (Polynomial k)))) →
        FourierPlaneClosedInjectiveLow k u (geometricPoint z)) :
    FourierPlaneClosedFiniteProperInjective k := by
  intro W u _ _ z closed
  have hz := fourierFiniteProperModel_stalk_zero_of_closedInjectiveLow k u (geometricPoint z) (low u z closed)
    ((constantSheaf W.smallEtaleTopology M).obj (ModuleCat.of (ZMod 2) (ZMod 2))) 3 (by decide)
  exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩

end DimensionGrowth
