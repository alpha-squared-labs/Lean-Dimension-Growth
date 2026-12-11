/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseFiniteLevels
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricTraceFormula
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicTowerFinite
import Mathlib.RingTheory.TensorProduct.Finite

/-! Finiteness on the actual small geometric coefficient tower from reduction modulo ℓ. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize

section Small
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (ℓ n : ℕ) [Fact ℓ.Prime]
  (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "T" => arithmeticPullback (πk) AddCommGrpCat.{0} ⋙
  Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology n
local notation "E" => extensionByZero j.immersion ℤ_[ℓ]
local notation "L" => ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]
local notation "Q" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])

/-- The geometric compact groups before taking the inverse limit. Index zero is precision ℓ. -/
abbrev smallGeometricCompactDiagram : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] :=
  S ⋙ (E) ⋙ realizedLinearFunctor ℤ_[ℓ] (T)
end Small

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]


variable (F : LAdicSheaf B X ℓ)
  (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
    LAdicSheaf.padicTower B X ℓ F)

variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  (f : X.obj ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (d : ℕ)

include e in
/-- Changing coefficient universes preserves the annihilator at each precision. -/
theorem smallPadicTower_level_annihilator (i : ℕᵒᵖ) :
    ℓ ^ (i.unop+1) • 𝟙 (S.obj i) = 0 := by
  let J := sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ])
  apply J.map_injective
  rw [J.map_nsmul, J.map_id, J.map_zero]
  let a := (e.app i).hom
  apply (cancel_mono a).mp
  rw [zero_comp, Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id a,
    ← Preadditive.comp_nsmul, padicTower_level_annihilator B X ℓ F i.unop, comp_zero]

include e in
/-- Compact cohomology after geometric base change is killed by the coefficient precision
in every degree, for any small model of the original ℓ-adic tower. -/
theorem smallGeometricCompactLevel_annihilator (i : ℕᵒᵖ)
    (x : (smallGeometricCompactDiagram Ω f j ℓ d S).obj i) : ℓ ^ (i.unop+1) • x = 0 := by
  let π := fieldBaseChangeProj (Over.mk j.toBase) Ω
  let T := arithmeticPullback π AddCommGrpCat.{0} ⋙
    Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology d
  let H := extensionByZero j.immersion ℤ_[ℓ] ⋙ realizedLinearFunctor ℤ_[ℓ] T
  have : (extensionByZero j.immersion ℤ_[ℓ]).Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  have : H.Additive := by dsimp only [H]; infer_instance
  have h := H.congr_map (smallPadicTower_level_annihilator B X ℓ F S e i)
  rw [H.map_nsmul, H.map_id, H.map_zero] at h
  exact ConcreteCategory.congr_hom h x

local notation "D" => smallGeometricCompactDiagram Ω f j ℓ d S

include e in
/-- Finiteness at precision ℓ and division in the integral reduction kernel suffice
for finite-dimensionality of the actual rational compact cohomology group. -/
theorem smallGeometricCompact_finite_of_firstReduction
    [Finite ((D).obj (op 0))]
    (divide : ∀ x : ↑(limit (D)), limit.π (D) (op 0) x = 0 → ∃ y : ↑(limit (D)), ℓ • y = x) :
    FiniteDimensional ℚ_[ℓ] (smallGeometricCompactRational Ω f j ℓ d S) := by
  have : Module.Finite ℤ_[ℓ] ↑(limit (D)) := adicTower_finite_of_firstReduction ℓ (D)
    (smallGeometricCompactLevel_annihilator B X ℓ F S e Ω f j d) divide
  have : Module.Finite ℤ_[ℓ] (ULift.{1,0} ↑(limit (D))) := Module.Finite.equiv ULift.moduleEquiv.symm
  exact inferInstanceAs (Module.Finite ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (ULift.{1,0} ↑(limit (D)))))

end DimensionGrowth.Deligne
