/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseCompactFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.GeometricFibreStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafStalkLinear
public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFibre

/-! Transport of finite-coefficient geometric fibres on the connected
parameter scheme of Weil I (8.10). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] [Finite Λ]
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale S Λ

/-- The geometric fibre written in the same module universe as compact
cohomology, evaluated using a morphism from a separably closed field. -/
def geometricSections {S : Scheme.{0}} (x : GeometricPoint S) (G : EtaleModules.{0,0} Λ S) :=
  (etaleModuleGlobalSections.{0,0} Λ (Spec (.of x.residueField))).obj
    ((etaleModuleInverseImage.{0,0} Λ x.hom).obj G)

def geometricSectionsStalkIso {S : Scheme.{0}} (x : GeometricPoint S) (G : EtaleModules.{0,0} Λ S) :
    geometricSections Λ x G ≅ (Scheme.pointSmallEtale x.hom).sheafFiber.obj G :=
  (etaleModuleInverseImageGlobalSectionsIsoSheafFiber.{0,0} Λ x.residueField x.hom).app G ≪≫
    ((Scheme.pointSmallEtale x.hom).uliftPresheafFiberIso (A := ModuleCat.{1} Λ)).app G.obj

/-- A finite-type locally constant module sheaf has linearly isomorphic
fibres at any two geometric points of a connected scheme. -/
def lisseGeometricSectionsIso {S : Scheme.{0}} [ConnectedSpace S] (x y : GeometricPoint S)
    (G : EtaleModules.{0,0} Λ S) (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology G) :
    geometricSections Λ x G ≅ geometricSections Λ y G := by
  let B := BigEtaleSite.ofSet ({S} : Set Scheme.{0})
  have hS : B.Contains S := BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)
  let U := B.obj S hS
  let E := SmallEtale.sheafEquiv B S hS (ModuleCat.{1} Λ)
  let M := E.inverse.obj G
  have hM := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B U Λ G).2 lisse
  let V : ObjectProperty.FullSubcategory (Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ (SmallEtale.topology B S hS)) := ⟨M,hM⟩
  let iso (z : GeometricPoint S) (p : finiteEtaleFiberFunctor z ≅ finiteEtaleFiberFunctor x) :=
    geometricSectionsStalkIso Λ z G ≪≫ (Scheme.pointSmallEtale z.hom).sheafFiber.mapIso (E.counitIso.app G).symm ≪≫
      (sheafEquivCompSheafFiberIso.{0,1,0} B U Λ z).app M ≪≫
      (finiteTypeLocallyConstantStalkLinearEquiv B U x Λ p V).toModuleIso
  exact iso x (Iso.refl _) ≪≫ (iso y (nonempty_finiteEtaleFiberFunctorIso S y x).some).symm

end DimensionGrowth.WeilDeformation
