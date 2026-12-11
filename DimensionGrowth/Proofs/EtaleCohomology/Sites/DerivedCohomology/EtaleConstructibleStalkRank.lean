/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StalkLocus
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.CoefficientHypotheses
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The ranks of the geometric stalks of one constructible coefficient
sheaf on a quasi-compact quasi-separated parameter scheme take finitely
many values. This also applies to parameter schemes over the integers.
On a connected lisse stratum the rank is constant. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Set
namespace DimensionGrowth.EtaleStalkRank
set_option quotPrecheck false

private theorem bounded_of_constructible_fibres {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] [QuasiSober X] [PrespectralSpace X]
    (f : X → ℕ) (fibres : ∀ n, IsConstructible {x | f x = n}) : ∃ D, ∀ x, f x ≤ D := by
  let V (n : ℕ) : Set (WithConstructibleTopology X) := {x | f (WithTopology.ofTopology x) = n}
  have op (n : ℕ) : IsOpen (V n) := by
    rw [WithConstructibleTopology.isOpen_iff]
    change IsOpen[constructibleTopology X] {x | f x = n}
    rw [constructibleTopology_eq_generateFrom_isConstructible]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (fibres n)
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover V op fun x _ ↦
    mem_iUnion.mpr ⟨f (WithTopology.ofTopology x),rfl⟩
  refine ⟨s.sup id,fun x ↦ ?_⟩
  obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp (cover (mem_univ (WithTopology.toTopology _ x)))
  exact (show f x = n from hx) ▸ Finset.le_sup (f := id) hn

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (Λ : Type) [Field Λ]
local notation "Sh" => Sheaf (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} Λ)
local notation "wk" => SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B Λ
local notation "adj" => SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat.{0,0,0} B Λ

private instance : PreservesFilteredColimitsOfSize.{1,1} (forget (ModuleCat.{1} Λ)) := by
  let : PreservesColimits (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  exact comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})

/-- Dimension over the coefficient field of the stalk at this geometric point. -/
def rank (F : Sh) (x : GeometricPoint X.obj) : ℕ :=
  Module.finrank Λ (etaleStalk B X.obj X.property x F.obj : ModuleCat.{1} Λ)

private theorem samePoint (F : Sh) {x y : GeometricPoint X.obj} (h : x.hom default = y.hom default) :
    rank B X Λ F x = rank B X Λ F y :=
  ((etaleStalkPresheafFunctorIsoOfEqBase B X.obj X.property h (ModuleCat.{1} Λ)).app F.obj).toLinearEquiv.finrank_eq

private theorem canonicalLocus (F : Sh) (n : ℕ) :
    {x : X.obj | rank B X Λ F (GeometricPoint.ofPoint _ x) = n} =
      {x : X.obj | ∃ t : GeometricPoint X.obj, t.LiesOver x ∧ rank B X Λ F t = n} := by
  ext x
  constructor
  · intro h
    exact ⟨_,GeometricPoint.ofPoint_liesOver _ x,h⟩
  · rintro ⟨t,p,h⟩
    exact (samePoint B X Λ F ((GeometricPoint.ofPoint_liesOver _ x).trans p.symm)).trans h

private theorem locallyConstant {C : Type*} [Category C] (J : GrothendieckTopology C)
    [∀ V : C, HasWeakSheafify (J.over V) (ModuleCat.{1} Λ)]
    (F : Sheaf J (ModuleCat.{1} Λ)) (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ J F) :
    Stacks.ConstantSheaf.IsLocallyConstant J F := by
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨I,V,f,cover,h⟩ := hF U
  refine ⟨I,V,f,cover,fun i ↦ ?_⟩
  obtain ⟨W,_,iso⟩ := h i
  exact ⟨⟨W,iso⟩⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private instance (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property) :
    ((SmallEtale.topology B Y.obj Y.property).over V).WEqualsLocallyBijective (ModuleCat.{1} Λ) :=
  Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0,1,0,0} _ Λ

/-- One bound on all geometric stalks of a constructible field-coefficient
sheaf, including stalks in different residue characteristics. -/
theorem uniform [CompactSpace X.obj] [QuasiSeparatedSpace X.obj] (F : Sh)
    (hF : @IsConstructibleModuleSheaf.{0,1,0} B X Λ _ adj wk F) : ∃ D, ∀ x, rank B X Λ F x ≤ D := by
  let := wk
  let := adj
  obtain ⟨s,hs⟩ := (isConstructibleModuleSheaf_iff_exists_stratification.{1,0,0} B X Λ F).mp hF
  have strata := fun i ↦ locallyConstant Λ _ _ (hs i)
  have fibres (n : ℕ) : IsConstructible {x : X.obj | rank B X Λ F (GeometricPoint.ofPoint _ x) = n} := by
    rw [canonicalLocus]
    exact isConstructible_setOf_exists_geometricPoint_property_etaleStalk.{0,2,1,1} B X F ⟨s,strata⟩
      (fun M ↦ Module.finrank Λ M = n) (fun e ↦ (e.toLinearEquiv.finrank_eq).congr_left)
  obtain ⟨D,bound⟩ := bounded_of_constructible_fibres _ fibres
  exact ⟨D,fun x ↦ (samePoint B X Λ F (GeometricPoint.ofPoint_liesOver _ (x.hom default)).symm).le.trans (bound _)⟩

/-- On a preconnected parameter scheme any pair of geometric stalks of
a locally constant sheaf has equal dimension. -/
theorem eq_of_lisse [PreconnectedSpace X.obj] (F : Sh)
    (lisse : @Stacks.ConstantSheaf.IsLocallyConstant _ _ (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{1} Λ) _ (wk X) F)
    (x y : GeometricPoint X.obj) : rank B X Λ F x = rank B X Λ F y := by
  let := wk X
  let n := rank B X Λ F x
  let U := {z : X.obj | ∃ t : GeometricPoint X.obj, t.LiesOver z ∧ rank B X Λ F t = n}
  have clopen : IsClopen U := isClopen_setOf_exists_geometricPoint_property_etaleStalk.{0,2,1,1} B X.obj X.property F lisse
    (fun M ↦ Module.finrank Λ M = n) (fun e ↦ e.toLinearEquiv.finrank_eq.congr_left)
  have full := clopen.eq_univ ⟨x.hom default,x,rfl,rfl⟩
  obtain ⟨t,ht,hr⟩ : y.hom default ∈ U := full ▸ mem_univ _
  exact hr.symm.trans (samePoint B X Λ F ht)

end DimensionGrowth.EtaleStalkRank
