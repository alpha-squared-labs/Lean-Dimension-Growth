/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionCyclic
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionDualCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantPullback.InverseImageFiniteTypeLocallyConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel

/-! Transposing the actual ordinary pullback on the dual coefficients gives a
surjection from the compact group of a section onto the ambient compact group
in complementary degrees. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] compactDualHasExt compactDualHasSheafify cyclicCompactRestrictionSliceSheafify HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 5000
variable (m : ℕ) [NeZero m]
local notation "Λ" => ZMod (2^m)
local notation "line" U:arg => constantModuleSheaf (Λ) (Scheme.smallEtaleTopology U)
local notation "J" j:arg => etaleModuleExtensionByZero.{0,0} (Λ) (CompactificationOf.immersion j)
local notation "Ab" X:arg => etaleModuleUnderlyingAbelian X (Λ)
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {X Y : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [IsAffine X] [IsAffine Y]
    (i : Y ⟶ X) (d : ℕ) (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension (d+1) f] [SmoothOfRelativeDimension d (i ≫ f)]
    (jX : CompactificationOf (Over.mk f)) (jY : CompactificationOf (Over.mk (i ≫ f)))
    (F G : EtaleModules.{0,0} (ZMod (2^m)) X)
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (2^m)) X.smallEtaleTopology F)
    [ExactPairing F G]
local notation "pull" => etaleModuleInverseImage.{0,0} (Λ) i

include lisse in
theorem cyclicCompactSurjection_of_dualRestriction (q : ℕ) (low : q ≤ d)
    (weak : Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i ((Ab X).obj G) q)) :
    ∃ t : Ext (line jY.space) ((J jY).obj ((pull).obj F)) (2*d-q) →+
        Ext (line jX.space) ((J jX).obj F) (2*(d+1)-q), Function.Surjective t := by
  have hY : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) Y.smallEtaleTopology ((pull).obj F) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_sheafPullback X.smallEtaleTopology Y.smallEtaleTopology (Λ)
      (Stacks.EtaleCohomology.smallEtaleBaseChange i) (CoverPreserving.of_isContinuous _ _ _) F lisse
  let : ExactPairing ((pull).obj F) ((pull).obj G) := ExactPairing.map (pull) F G
  obtain ⟨a⟩ := smoothAffineCyclicCompactDual (d+1) f jX m F lisse q (by omega)
  obtain ⟨b⟩ := smoothAffineCyclicCompactDual d (i ≫ f) jY m ((pull).obj F) hY q (by omega)
  obtain ⟨c⟩ := ordinaryExt_dualCoefficients F G q
  obtain ⟨e⟩ := ordinaryExt_dualCoefficients ((pull).obj F) ((pull).obj G) q
  let u := etaleCohomologyRestrictionMap.{0,0,1} i ((Ab X).obj G) q
  let v := ((Sheaf.functorH.{1} Y.smallEtaleTopology q).mapIso
    ((etaleModuleUnderlyingAbelianInverseImageIso (Λ) i).app G)).addCommGroupIsoToAddEquiv
  let r := e.symm.toAddMonoidHom.comp (v.toAddMonoidHom.comp (u.comp c.toAddMonoidHom))
  have hr : Function.Injective r := e.symm.injective.comp (v.injective.comp (weak.comp c.injective))
  let transpose : (Ext ((pull).obj F) (line Y) q →+ Λ) →+ (Ext F (line X) q →+ Λ) :=
    { toFun := fun z ↦ z.comp r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have surj : Function.Surjective transpose := by
    intro z
    apply Ext.exists_comp_eq_of_ker_le (fun H φ ↦ Ext.exists_extend_zmodPow H φ) r z
    intro y hy
    have eq : y = 0 := hr (hy.trans (map_zero r).symm)
    exact eq ▸ map_zero z
  exact ⟨a.symm.toAddMonoidHom.comp (transpose.comp b.toAddMonoidHom),
    a.symm.surjective.comp (surj.comp b.surjective)⟩

end DimensionGrowth.BettiPhaseGraph
