/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject

/-! From Stacks 0GJP at a geometric point to positive nearby stalk vanishing.
The coefficients of the local acyclicity statement are the lifted underlying
abelian sheaf of the original coefficient module. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
local notation "Ab₁" => AddCommGrpCat.{1}

variable (B : BigEtaleSite.{0}) {X T : Scheme.{0}} (hX : B.Contains X) (hT : B.Contains T) (f : X ⟶ T)
  (x : GeometricPoint X) (t : GeometricPoint (strictHenselization B T hT (x.map f)))
local notation "milnor" => vanishingCyclesFibre B hX hT f x t
local notation "projM" => vanishingCyclesFibreToSource B hX hT f x t
local notation "oneSheaf" F:arg => (DerivedCategory.singleFunctor _ 0).obj F

/-- On the actual variety of vanishing cycles, the degree-q comparison induced
by local acyclicity identifies ordinary derived sections with the cohomology
of the original stalk placed in degree zero. -/
def milnorCohomologyIso_of_locallyAcyclicAt (F : Sheaf X.smallEtaleTopology Ab₁)
    (localAcyclic : IsLocallyAcyclicAt B hX hT f (oneSheaf F) x) (q : ℕ) :
    ((Sheaf.Γ (milnor).smallEtaleTopology Ab₁).rightDerived q).obj ((smallEtalePullbackAb (projM)).obj F) ≅
      (DerivedCategory.homologyFunctor Ab₁ (q : ℤ)).obj (oneSheaf ((smallEtaleStalkAb x.hom).obj F)) := by
  let H := DerivedCategory.homologyFunctor Ab₁ (q : ℤ)
  let G := smallEtaleDerivedGlobalSections (milnor)
  let α := (vanishingCyclesFibreMap B hX hT f x t).app (oneSheaf F)
  have : IsIso α := localAcyclic t
  let cmp := H.mapIso (G.mapIso (((smallEtalePullbackAb (projM)).mapDerivedCategorySingleFunctor 0).app F)) ≪≫
    Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso (Sheaf.Γ (milnor).smallEtaleTopology Ab₁)
      G (smallEtaleDerivedGlobalSectionsUnit (milnor))
      (Stacks.DerivedFunctor.exists_quasiIso_isKInjective.{1,2}) ((smallEtalePullbackAb (projM)).obj F) q
  exact cmp.symm ≪≫ H.mapIso (asIso α).symm ≪≫ H.mapIso (((smallEtaleStalkAb x.hom).mapDerivedCategorySingleFunctor 0).app F)

/-- Positive ordinary cohomology of the Milnor fibre vanishes. -/
theorem milnor_positive_zero_of_locallyAcyclicAt (F : Sheaf X.smallEtaleTopology Ab₁)
    (localAcyclic : IsLocallyAcyclicAt B hX hT f (oneSheaf F) x) (q : ℕ) (pos : 0 < q) :
    IsZero (((Sheaf.Γ (milnor).smallEtaleTopology Ab₁).rightDerived q).obj ((smallEtalePullbackAb (projM)).obj F)) :=
  (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor Ab₁ 0).obj ((smallEtaleStalkAb x.hom).obj F))
    0 (q : ℤ) (by exact_mod_cast pos)).of_iso (milnorCohomologyIso_of_locallyAcyclicAt B hX hT f x t F localAcyclic q)

/-- In degree zero the same comparison gives the original coefficient stalk. -/
def milnorZeroIso_of_locallyAcyclicAt (F : Sheaf X.smallEtaleTopology Ab₁)
    (localAcyclic : IsLocallyAcyclicAt B hX hT f (oneSheaf F) x) :
    ((Sheaf.Γ (milnor).smallEtaleTopology Ab₁).rightDerived 0).obj ((smallEtalePullbackAb (projM)).obj F) ≅
      (smallEtaleStalkAb x.hom).obj F :=
  milnorCohomologyIso_of_locallyAcyclicAt B hX hT f x t F localAcyclic 0 ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso Ab₁ 0).app _

section Member
variable {R : Type} [CommRing R] {Z U : Scheme.{0}} (i : Z ⟶ X) (z : GeometricPoint Z)
  (t : GeometricPoint (strictHenselization B T hT ((z.map i).map f)))
  (v : U ⟶ t.source) (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  (sq : IsPullback v j (t.hom ≫ strictHenselizationToBase B T hT ((z.map i).map f)) f)
local notation "M" => ModuleCat.{0} R
local notation "coeffAb" F:arg => (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (underlyingAbelian F)

include sq in
/-- On a base identified with its strict localization, local acyclicity of the
actual lifted coefficient sheaf implies positive nearby stalk vanishing on the
given geometric member square. -/
theorem nearbyStalk_positive_zero_of_locallyAcyclicAt
    [Mono (strictHenselizationToBase B T hT ((z.map i).map f))]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (localAcyclic : IsLocallyAcyclicAt B hX hT f (oneSheaf (coeffAb F)) (z.map i)) (q : ℕ) (pos : 0 < q) :
    IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((nearby (R := R) j i F).homology (q : ℤ))) := by
  let m := vanishingFibreToMember B hX hT f (z.map i) t v j sq
  let e := nearbyVanishingFibreOverIso B hX hT f (z.map i) t v j sq
  have w : m ≫ j = vanishingCyclesFibreToSource B hX hT f (z.map i) t := by
    exact vanishingFibreToMember_comp B hX hT f (z.map i) t v j sq
  have zero := milnor_positive_zero_of_locallyAcyclicAt B hX hT f (z.map i) t (coeffAb F) localAcyclic q pos
  rw [← w] at zero
  have := AddCommGrpCat.isZero_iff_subsingleton.mp zero
  exact ModuleCat.isZero_iff_subsingleton.mpr (nearbyStalk_modelAbelianCohomology j i F z.hom m e q).injective.subsingleton
end Member

end DimensionGrowth.EtaleNearbyCycles
