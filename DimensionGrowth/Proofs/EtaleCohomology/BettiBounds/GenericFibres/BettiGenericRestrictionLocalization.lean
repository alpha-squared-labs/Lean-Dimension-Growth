/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionGysinCone
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionClosedDetection
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedAdjunctionUnitFullyFaithful
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import Mathlib.CategoryTheory.Adjunction.Triple

/-! Localization of the Gysin triangle at the complementary open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.EtaleCohomology Stacks.TopTruncationExt Stacks.DerivedFunctor
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" Λ:arg Y:arg => EtaleModules.{0,0} Λ Y
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "res" Λ:arg j:arg => etaleModuleRestriction.{0,0} Λ j
local notation "D" Λ:arg j:arg => etaleModuleDirectImage.{0,0} Λ j
local notation "I" Λ:arg j:arg => etaleModuleInverseImage.{0,0} Λ j
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q

variable (Λ : Type) [CommRing Λ] {X U Z : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

private theorem openDerivedCounit :
    IsIso ((etaleModuleRestrictionDirectImageAdj.{0,0} Λ j).rightDerivedFunctorPlus.counit) := by
  let e := (etaleModuleExtensionByZeroAdj.{0,0} Λ j).rightDerivedFunctorPlus
  let r := (etaleModuleRestrictionDirectImageAdj.{0,0} Λ j).rightDerivedFunctorPlus
  let tr : Adjunction.Triple _ _ _ := ⟨e,r⟩
  apply tr.isIso_unit_iff_isIso_counit.1
  exact (etaleModuleExtensionByZeroAdj.{0,0} Λ j).isIso_rightDerivedFunctorPlus_unit
    (fun A _ ↦ (res Λ j).rightAcyclic_of_exact _)

variable (i : Z ⟶ X) [IsClosedImmersion i] (hij : Set.range j.base = (Set.range i.base)ᶜ)

include hij

omit [IsClosedImmersion i] in
private theorem restrictClosedSingleZero (G : M Λ Z) :
    IsZero ((res Λ j).rightDerivedFunctorPlus.obj ((S).obj ((D Λ i).obj G))) :=
  ((S).map_isZero (isZero_etaleModuleRestriction_etaleModuleDirectImage Λ i j hij G)).of_iso
    ((exactSingleFunctorRightDerivedPlusIso (res Λ j) 0).app _).symm

/-- A complex right orthogonal to all shifted sheaves from the closed
subset is the derived direct image of its own restriction to the open. -/
theorem openUnitIso_of_closedOrthogonal (K : DerivedCategory.Plus (M Λ X))
    (hc : ∀ (G : M Λ Z) (n : ℤ), Subsingleton ((S).obj ((D Λ i).obj G) ⟶ K⟦n⟧)) :
    IsIso ((etaleModuleRestrictionDirectImageAdj.{0,0} Λ j).rightDerivedFunctorPlus.unit.app K) := by
  let L := (res Λ j).rightDerivedFunctorPlus
  let R := (D Λ j).rightDerivedFunctorPlus
  let adj := (etaleModuleRestrictionDirectImageAdj.{0,0} Λ j).rightDerivedFunctorPlus
  let η := adj.unit.app K
  obtain ⟨Y,u,v,dist⟩ := distinguished_cocone_triangle η
  let T := Triangle.mk η u v
  have : IsIso adj.counit := openDerivedCounit Λ j
  have : IsIso (L.map η) := by
    have : IsIso (L.map η ≫ adj.counit.app (L.obj K)) := by
      rw [show L.map η ≫ adj.counit.app (L.obj K) = 𝟙 _ from adj.left_triangle_components K]
      infer_instance
    exact (isIso_comp_right_iff _ _).1 this
  have zL : IsZero (L.obj Y) :=
    (Triangle.isZero₃_iff_isIso₁ (L.mapTriangle.obj T) (L.map_distinguished T dist)).2 ‹IsIso (L.map η)›
  have hR (G : M Λ Z) (n : ℤ) : Subsingleton ((S).obj ((D Λ i).obj G) ⟶ (R.obj (L.obj K))⟦n⟧) := by
    let W := (S).obj ((D Λ i).obj G)
    let e := Iso.homCongr (Iso.refl W) ((R.commShiftIso n).symm.app (L.obj K))
    apply e.subsingleton_congr.mpr
    apply (adj.homEquiv W ((L.obj K)⟦n⟧)).subsingleton_congr.mp
    exact ⟨fun f g ↦ (restrictClosedSingleZero Λ j i hij G).eq_of_src f g⟩
  have tests (G : M Λ Z) (n : ℤ) : Subsingleton ((S).obj ((D Λ i).obj G) ⟶ Y⟦n⟧) :=
    subsingleton_shifted_cone_of_bijective _ T dist (fun m ↦
      ⟨fun _ _ _ ↦ (hc G m).elim _ _, fun _ ↦ ⟨0,(hR G m).elim _ _⟩⟩) n
  apply (Triangle.isZero₃_iff_isIso₁ T dist).1
  apply isZero_of_open_and_closed_tests Λ i j hij Y
  · intro q
    let e := (H q).mapIso ((res Λ j).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app Y) ≪≫
      (derivedHomologyIso (res Λ j) q).app Y.obj
    exact ((H q).map_isZero zL).of_iso (((etaleModuleInverseImageRestrictionIso Λ j).app _) ≪≫ e.symm)
  · intro q G
    let W := (S).obj ((D Λ i).obj G)
    let e := ((DerivedCategory.Plus.singleFunctors (M Λ X)).shiftIso (-q) q 0 (by omega)).app ((D Λ i).obj G)
    let a := (shiftEquiv' (DerivedCategory.Plus (M Λ X)) (-q) q (neg_add_cancel q)).toAdjunction
    exact (Iso.homCongr e (Iso.refl Y)).subsingleton_congr.mp
      ((a.homEquiv W Y).subsingleton_congr.mpr (tests G q))

/-- Localization for a smooth divisor with finite locally constant mod-two
coefficients. The open term is the actual derived direct image on the
geometric fibre, and the first arrow is induced by a degree-two Gysin class. -/
theorem exists_smoothDivisorGysinTriangleModulus (N : ℕ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hN : IsUnit (N:Ω))
    (p : X ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : M (ZMod N) X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod N) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod N) E ∧ Module.Finite (ZMod N) E) F) :
    let A := (D (ZMod N) i).obj ((I (ZMod N) i).obj F)
    let V := ((D (ZMod N) j).rightDerivedFunctorPlus.obj ((S).obj ((res (ZMod N) j).obj F)))⟦(2:ℤ)⟧
    ∃ (σ : Ext A F 2) (u : ((S).obj F)⟦(2:ℤ)⟧ ⟶ V) (v : V ⟶ ((S).obj A)⟦(1:ℤ)⟧),
      Triangle.mk (extPlus σ) u v ∈ distTriang _ := by
  let L := (res (ZMod N) j).rightDerivedFunctorPlus
  let R := (D (ZMod N) j).rightDerivedFunctorPlus
  let adj := (etaleModuleRestrictionDirectImageAdj.{0,0} (ZMod N) j).rightDerivedFunctorPlus
  obtain ⟨σ,hσ⟩ := exists_smoothDivisorGysinConeModulus N hN i p d F hf
  obtain ⟨K,u,v,dist⟩ := distinguished_cocone_triangle (extPlus σ)
  let T := Triangle.mk (extPlus σ) u v
  have : IsIso (adj.unit.app K) := openUnitIso_of_closedOrthogonal _ j i hij K (hσ K u v dist)
  have : IsIso (L.map u) :=
    (Triangle.isZero₁_iff_isIso₂ (L.mapTriangle.obj T) (L.map_distinguished T dist)).1
      (restrictClosedSingleZero _ j i hij _)
  let c := asIso (adj.unit.app K) ≪≫ R.mapIso ((asIso (L.map u)).symm ≪≫
    (L.commShiftIso (2:ℤ)).app _ ≪≫ (shiftFunctor _ (2:ℤ)).mapIso
      ((exactSingleFunctorRightDerivedPlusIso (res (ZMod N) j) 0).app F).symm) ≪≫
    (R.commShiftIso (2:ℤ)).app _
  refine ⟨σ, u ≫ c.hom, c.inv ≫ v, isomorphic_distinguished T dist _ ?_⟩
  let T' := Triangle.mk (extPlus σ) (u ≫ c.hom) (c.inv ≫ v)
  exact (Triangle.isoMk T T' (Iso.refl _) (Iso.refl _) c (by simp [T,T']) (by simp [T,T'])
    (by simp [T,T'])).symm

/-- The residue-field specialization. -/
theorem exists_smoothDivisorGysinTriangle {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    (p : X ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (F : M (ZMod 2) X) (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 2) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod 2) E ∧ Module.Finite (ZMod 2) E) F) :
    let A := (D (ZMod 2) i).obj ((I (ZMod 2) i).obj F)
    let V := ((D (ZMod 2) j).rightDerivedFunctorPlus.obj ((S).obj ((res (ZMod 2) j).obj F)))⟦(2:ℤ)⟧
    ∃ (σ : Ext A F 2) (u : ((S).obj F)⟦(2:ℤ)⟧ ⟶ V) (v : V ⟶ ((S).obj A)⟦(1:ℤ)⟧),
      Triangle.mk (extPlus σ) u v ∈ distTriang _ :=
  exists_smoothDivisorGysinTriangleModulus j i hij 2 (NeZero.ne (2:Ω)).isUnit p d F hf

end DimensionGrowth.BettiPhaseGraph.GenericFlag
