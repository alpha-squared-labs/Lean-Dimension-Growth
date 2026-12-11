/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionSupport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneLargeRepresentationReductions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRingUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveStatementsFilteredColimit
import Mathlib.RingTheory.Flat.Localization

/-! A single residue-coefficient relative vanishing statement for a fixed
hyperplane suffices at all precisions of the actual representation tower.
The argument uses its short exact coefficient sequences. The same choice
of hyperplane therefore works simultaneously at all dyadic levels. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
attribute [local instance] Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
variable {C : Type*} [Category* C] [Abelian C] {X V : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
  (J : C ⥤ Sheaf X.smallEtaleTopology Ab) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  (D : ℕᵒᵖ ⥤ C) {ℓ : ℕ} (steps : Deligne.HasFirstCoefficientReductions ℓ D)
local notation "rel" => J ⋙ etaleRestriction.{0,0} j ⋙ extensionByZero.{0,0} j

include steps in
theorem relativeVanishing_allPrecisions (q : ℕ)
    (first : Subsingleton (Sheaf.H.{1} ((rel).obj (D.obj (op 0))) q)) (a : ℕ) :
    Subsingleton (Sheaf.H.{1} ((rel).obj (D.obj (op a))) q) := by
  induction a with
  | zero => exact first
  | succ a ih =>
    obtain ⟨u,_,_,z,short⟩ := steps a
    have ex := short.map_of_exact (rel)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v,hv⟩ := Sheaf.H.longSequence_exact₂ ex x (first.elim _ 0)
    exact hv.symm.trans ((congrArg (Sheaf.H.map ((rel).map u) q) (ih.elim v 0)).trans (map_zero _))

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
include steps ranges in
theorem restriction_allPrecisions (d : ℕ)
    (first : ∀ q ≤ d, Subsingleton (Sheaf.H.{1} ((rel).obj (D.obj (op 0))) q)) (a q : ℕ) (hq : q ≤ d) :
    let m := etaleCohomologyRestrictionMap.{0,0,1} i (J.obj (D.obj (op a))) q
    Function.Injective m ∧ (q < d → Function.Bijective m) := by
  have vanish := fun t (ht : t ≤ d) ↦ relativeVanishing_allPrecisions j J D steps t (first t ht) a
  obtain ⟨inj, surj⟩ := Marmon.closedRestriction_of_compactVanishing i j ranges _ q (vanish q hq)
  exact ⟨inj, fun h ↦ ⟨inj, surj (vanish _ (by omega))⟩⟩

include steps ranges in
/-- The maps on the inverse limits of the actual finite cohomology groups
are injective through the critical degree and bijective below it. -/
theorem restriction_limit (d : ℕ)
    (first : ∀ q ≤ d, Subsingleton (Sheaf.H.{1} ((rel).obj (D.obj (op 0))) q)) (q : ℕ) (hq : q ≤ d) :
    let m := lim.map (Functor.whiskerLeft (D ⋙ J) (etaleCohomologyRestrictionNatTrans i q))
    Function.Injective m ∧ (q < d → Function.Bijective m) := by
  let u := Functor.whiskerLeft (D ⋙ J) (etaleCohomologyRestrictionNatTrans i q)
  have levels := fun a ↦ restriction_allPrecisions j J D steps i ranges d first a q hq
  have : ∀ a, Mono (u.app a) := fun a ↦ (AddCommGrpCat.mono_iff_injective _).mpr (levels a.unop).1
  have : Mono u := NatTrans.mono_of_mono_app u
  refine ⟨(AddCommGrpCat.mono_iff_injective (lim.map u)).mp inferInstance, fun h ↦ ?_⟩
  have : IsIso u := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun a ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ((levels a.unop).2 h)
  exact ConcreteCategory.bijective_of_isIso (lim.map u)

include steps ranges in
theorem restriction_rationalized (d : ℕ)
    (first : ∀ q ≤ d, Subsingleton (Sheaf.H.{1} ((rel).obj (D.obj (op 0))) q)) (q : ℕ) (hq : q ≤ d) :
    let m := lim.map (Functor.whiskerLeft (D ⋙ J) (etaleCohomologyRestrictionNatTrans i q))
    Function.Injective (m.hom.toIntLinearMap.baseChange ℚ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (restriction_limit j J D steps i ranges d first q hq).1

section Representation
variable (B : BigEtaleSite.{0}) (T : B.Scheme) (p : ℕ) [Fact p.Prime]
  [∀ (n : ℕ) (S U : B.Scheme) (f : U ⟶ S), ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (p^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B U.obj U.property)).IsRightAdjoint]
  [∀ (n : ℕ) (S : B.Scheme) (V : SmallEtale B S.obj S.property), HasWeakSheafify
      ((SmallEtale.topology B S.obj S.property).over V) (ModuleCat.{1} (ZMod (p^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (p^(n+1))))]
  [IsNoetherian T.obj] [ConnectedSpace T.obj] (x : GeometricPoint T.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup T.obj x →* Matrix.GeneralLinearGroup (Fin r) ℚ_[p]) (cont : Continuous ρ)
  (g : X ⟶ T.obj)
local notation "D₀" => LAdicSheaf.padicTower B T p (LAdicSheaf.representationSheaf B T x ρ cont)
local notation "G" => etaleModuleInverseImage.{0,0} ℤ_[p] g ⋙ etaleModuleForgetAb.{0,0} ℤ_[p] X
local notation "F" a => (G).obj ((D₀).obj (op a))

include ranges in
/-- Apply the one-level criterion on the geometric base change of the actual
integral lattice chosen for a continuous rational representation. -/
theorem representationRestriction_allPrecisions (d : ℕ)
    (first : ∀ q ≤ d, Subsingleton (Sheaf.H.{1}
      ((extensionByZero.{0,0} j).obj ((etaleRestriction.{0,0} j).obj (F 0))) q))
    (a q : ℕ) (hq : q ≤ d) :
    let m := etaleCohomologyRestrictionMap.{0,0,1} i (F a) q
    Function.Injective m ∧ (q < d → Function.Bijective m) :=
  restriction_allPrecisions j (G) (D₀) (Deligne.representationPadicTower_firstReductions B T p x ρ cont)
    i ranges d first a q hq

end Representation
end DimensionGrowth.BettiPhaseGraph
