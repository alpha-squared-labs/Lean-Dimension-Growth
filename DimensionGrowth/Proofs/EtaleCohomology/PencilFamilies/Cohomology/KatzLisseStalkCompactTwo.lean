/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkAction
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank

/-! Vanishing of top compact cohomology tested on the actual small étale
stalk. No auxiliary lisse realization or identification of linear stalks
is part of the hypothesis. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Katz
open DimensionGrowth.Fourier EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S K : Type} [Field S] [Finite S] [CharP S 2] [Field K]
  {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
  (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (lc : ftlcProperty U S (liftedResidualSystem F))
local notation "x₀" => curveGeometricGenericPoint K j
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (x₀) S
local notation "M" => (D).functor.obj ⟨liftedResidualSystem F, lc⟩
local notation "σ" => curveGenericMonodromy K j
local notation "Ω" => AlgebraicClosure (RatFunc K)
local notation "src" t:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv t)).op

include lc in
/-- A geometric generic source automorphism with only zero fixed on the
small module stalk forces the top compact group of the given sheaf to vanish. -/
theorem lisseCompactTwo_of_fixedStalk [IsAlgClosed K] [NeZero (2 : K)] [Finite (punctures K j)]
    (t : Gal((Ω)/(RatFunc K))) (fixed : ∀ v,
      (smallEtalePointHom U (⟨(src t).hom,sourceAut_fixesCurveGenericPoint K j t⟩ :
        GeometricPoint.Hom (x₀) (x₀))).sheafFiber.app F v = v → v = 0) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj F) := by
  let T := finiteTypeContinuousModuleRepresentation S _ (M)
  let V := (M).obj.obj.obj.V
  have : Module.Finite S V := (M).property
  have : Small.{0} V := Module.Finite.small S V
  let e := Shrink.linearEquiv S V
  let ρ := (e.symm.conjRingEquiv.toMonoidHom.comp T).comp (σ).toMonoidHom
  let A : GenericCurveLocalSystem K j ρ :=
    ⟨F, lc, e, fun g v ↦ e.apply_symm_apply _⟩
  let g := t.restrictNormal (GenericPoint K)
  have unique (v w : Shrink.{0} V) (hv : ρ g v = v) (hw : ρ g w = w) : v = w := by
    apply A.stalkEquiv.injective
    exact (fixed _ (((A.stalkEquiv_galois t v).symm).trans (congrArg A.stalkEquiv hv))).trans
      (fixed _ (((A.stalkEquiv_galois t w).symm).trans (congrArg A.stalkEquiv hw))).symm
  have : Finite V := Module.finite_of_finite S
  have : Finite (Shrink.{0} V) := Finite.of_equiv V (equivShrink V)
  let d := ρ g - 1
  have inj : Function.Injective d := LinearMap.ker_eq_bot.mp
    ((LinearMap.ker_eq_bot').mpr fun v hv ↦ unique v 0 (sub_eq_zero.mp hv) (map_zero _))
  have surj : Function.Surjective d := Finite.surjective_of_injective inj
  apply A.compactTwo_of_coinvariants
  apply subsingleton_of_forall_eq 0
  intro y
  let q := Stacks.Trace.coinvariantsMk T
  obtain ⟨x,rfl⟩ := (Submodule.mkQ_surjective _).comp e.surjective y
  obtain ⟨v,rfl⟩ := surj x
  change q (e (ρ g v - v)) = 0
  rw [map_sub,map_sub,sub_eq_zero,A.linearEquivariant]
  exact Stacks.Trace.coinvariantsMk_group_action _ _ _

end DimensionGrowth.Katz
