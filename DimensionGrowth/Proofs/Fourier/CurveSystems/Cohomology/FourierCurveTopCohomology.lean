/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteTypeContinuousModuleCoinvariants

/-! Constant quotients of the geometric stalk of a residual local
system on the punctured line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
local instance curveTopEtaleModulesEnoughInjectives (S : Type) [Ring S] (Y : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} S Y) :=
  etaleModules_enoughInjectives.{0,0} S Y

variable {S K : Type} [Field S] [Finite S] [Field K]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
    (A : GenericCurveLocalSystem K j ρ)
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "x₀" => curveGeometricGenericPoint K j
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (x₀) S
local notation "monodromy" => (D).functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩
local notation "N" => (monodromy).obj.obj.obj
local notation "represented" => (representationSheaf (B) (X) (x₀) S).obj (monodromy)

/-- A nontrivial irreducible generic representation has no nonzero
constant quotient of the fibre of its actual small étale local system. -/
theorem GenericCurveLocalSystem.subsingleton_constantQuotient (simple : ρ.IsIrreducible)
    (nontrivial : ∃ g, ρ g ≠ 1) {V : Type*} [AddCommGroup V] [Module S V]
    (q : (N).V →ₗ[S] V) (surj : Function.Surjective q)
    (fixed : ∀ g v, q (((N).ρ g).asHom.hom v) = q v) : Subsingleton V := by
  let p := q.comp A.linearFibre.toLinearMap
  have inv (g v) : p (ρ g v) = p v := by
    change q (A.linearFibre (ρ g v)) = q (A.linearFibre v)
    rw [A.linearEquivariant, fixed]
  let m := p.intertwiningMap_of_isIntertwiningMap ρ
    (Representation.trivial S (GeometricGroup K) V) inv
  rcases Representation.IsIrreducible.injective_or_eq_zero m with inject | zero
  · obtain ⟨g, hg⟩ := nontrivial
    exact False.elim (hg (LinearMap.ext fun v ↦ inject (inv g v)))
  · have onto : Function.Surjective p := surj.comp A.linearFibre.surjective
    refine ⟨fun v w ↦ ?_⟩
    obtain ⟨a,rfl⟩ := onto v
    obtain ⟨b,rfl⟩ := onto w
    change m a = m b
    rw [zero]
    rfl

/-- The small-site sheaf attached to the monodromy module of the
actual residual system is its original lifted module sheaf. -/
@[no_expose] def GenericCurveLocalSystem.representationSheafIso :
    (represented) ≅ liftedResidualSystem A.F := by
  let L := sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{0,1} S)
  let undo (F : EtaleModules.{0,0} S U) : L.obj F ≅ F := ObjectProperty.isoMk _
    (NatIso.ofComponents (fun V ↦ (ULift.moduleEquiv.{0} (R := S) (M := F.obj.obj V)).toModuleIso)
      (fun _ ↦ rfl))
  exact (representationSheafIsoEtaleSite (B) (X) (x₀) S).app (monodromy) ≪≫
    (ObjectProperty.ι _ ⋙ L).mapIso (((D).unitIso.app ⟨liftedResidualSystem A.F,A.lisse⟩).symm) ≪≫ undo _

/-- In every degree the compact groups of the small system are
computed by the derived sections of its represented sheaf extended
by zero on this projective line. -/
@[no_expose] def GenericCurveLocalSystem.compactRepresentationEquiv (i : ℕ) :
    ((fourierCompactModuleFunctor j S i).obj A.F) ≃+
      (((etaleModuleGlobalSections.{0,0} S (binaryProjectiveLine K)).rightDerivedPlus (i : ℤ)).obj
        ((etaleModuleExtensionByZero.{0,0} S j).obj (represented))) := by
  let Γ := etaleModuleGlobalSections.{0,0} S (binaryProjectiveLine K)
  let J := etaleModuleExtensionByZero.{0,0} S j
  exact (compactCurveDirectImageEquiv j S A.F i).trans
    (((Stacks.DerivedIndexing.rightDerivedIso Γ i).app (J.obj (liftedResidualSystem A.F)) ≪≫
      (Γ.rightDerivedPlus (i : ℤ)).mapIso (J.mapIso A.representationSheafIso.symm)).toLinearEquiv.toAddEquiv)

/-- The geometric coinvariants appearing on the right side of
Stacks 03VK vanish for every nontrivial irreducible residual factor. -/
theorem GenericCurveLocalSystem.geometricCoinvariants_of_irreducible (simple : ρ.IsIrreducible)
    (nontrivial : ∃ g, ρ g ≠ 1) :
    Subsingleton (Stacks.Trace.coinvariants (finiteTypeContinuousModuleRepresentation S _ (monodromy))) :=
  A.subsingleton_constantQuotient simple nontrivial (Stacks.Trace.coinvariantsMk _)
    (Submodule.mkQ_surjective _) (Stacks.Trace.coinvariantsMk_group_action _)

end DimensionGrowth.Fourier
