/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryTameness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationPrimeToP.GaloisCoverOfOpenNormal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.GaloisCoverTame
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FirstVanishing.GaloisObjectCover

/-! The actual finite monodromy kernel cover of a residual binary
sheaf is tame on any ambient compactification in large characteristic.
The degree comes from the sheaf before twisting. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open Stacks.FundamentalGroup
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U : Scheme.{0}} [ConnectedSpace U] (x : GeometricPoint U)
  (H : EtaleModules.{0,0} (ZMod 2) U) (loc : zmodFiniteTypeLocallyConstant 2 U H)
local notation "Γ₀" => EtaleFundamentalGroup U x
local notation "V₀" => (finiteEtaleFiberFunctor x).obj (residualBinaryCover H loc)
local notation "ρ₀" => residualBinaryPointAction H loc x

/-- A connected Galois object with stabilizer exactly the kernel of
the represented coefficient sheaf, and degree dividing the factorial
of its geometric stalk cardinality. Works on the whole relative open. -/
theorem residualBinary_kernelCover :
    ∃ (Y : FiniteEtaleOver U) (y : (finiteEtaleFiberFunctor x).obj Y),
      PreGaloisCategory.IsGalois Y ∧ MulAction.stabilizer (Γ₀) y = (ρ₀).ker ∧
        Nat.card (Aut Y) ∣ (Nat.card (binaryCompactStalk x H)).factorial := by
  classical
  have : Finite (V₀) := finite_finiteEtaleFiber x (residualBinaryCover H loc)
  have op (v : (V₀)) : IsOpen {g : (Γ₀) | g • v=v} := by
    let : TopologicalSpace (V₀) := ⊥
    have : DiscreteTopology (V₀) := ⟨rfl⟩
    exact @Continuous.isOpen_preimage _ _ (functorAutomorphismTopology _) ⊥ _
      (continuous_componentEmbedding_apply (finiteEtaleFiberFunctor x) (residualBinaryCover H loc) v) {v} trivial
  have eq : ((ρ₀).ker : Set (Γ₀)) = ⋂ v : (V₀), {g : (Γ₀) | g • v=v} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact Equiv.ext_iff
  have ho : IsOpen ((ρ₀).ker : Set (Γ₀)) := eq ▸ isOpen_iInter_of_finite op
  obtain ⟨Y,y,gal,card,stab⟩ := EtaleFundamentalGroup.exists_isGalois_card_fiber_eq_index_stabilizer_eq_of_isOpen
    x (ρ₀).ker inferInstance ho
  let := gal
  refine ⟨Y,y,gal,stab,?_⟩
  rw [EtaleFundamentalGroup.card_aut_eq_card_fiber_of_isGalois x Y,card,Subgroup.index_ker,
    Nat.card_congr (residualBinaryCoverStalk H loc x),← Nat.card_perm]
  exact (ρ₀).range.card_subgroup_dvd_card

variable {X : Scheme.{0}} (W : X.Opens) [ConnectedSpace W.toScheme]
  (k : Type) [Field k] [Fintype k] (base : X ⟶ Spec (.of k)) (u : GeometricPoint W.toScheme)
  (F : EtaleModules.{0,0} (ZMod 2) W.toScheme) (lisse : zmodFiniteTypeLocallyConstant 2 W.toScheme F)

include base in
/-- On the relative phase line (and after any choice of connected
pullback), the coefficient kernel cover meets the actual codimension-one
hypothesis of Stacks 0EYG, including horizontal boundary points. -/
theorem residualBinary_kernelCover_tame (large : Nat.card (binaryCompactStalk u F) < ringChar k) :
    ∃ (Y : FiniteEtaleOver W.toScheme) (y : (finiteEtaleFiberFunctor u).obj Y),
      PreGaloisCategory.IsGalois Y ∧
        MulAction.stabilizer (EtaleFundamentalGroup W.toScheme u) y =
          (residualBinaryPointAction F lisse u).ker ∧
        Nat.card (Aut Y) ∣ (Nat.card (binaryCompactStalk u F)).factorial ∧
        IsTamelyRamifiedInCodimensionOne W.ι Y.hom := by
  obtain ⟨Y,y,gal,stab,div⟩ := residualBinary_kernelCover u F lisse
  let := gal
  have good : ((Nat.card (binaryCompactStalk u F)).factorial:k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr large.not_ge
  have ord : IsUnit (Nat.card (Aut Y):k) := isUnit_of_dvd_unit
    (_root_.map_dvd (Nat.castRingHom k) div) (isUnit_iff_ne_zero.mpr good)
  have inv (z : X) : IsUnit (Nat.card (Aut Y):X.residueField z) := by
    let φ := (Spec.preimage (X.fromSpecResidueField z ≫ base)).hom
    simpa only [map_natCast] using ord.map φ
  exact ⟨Y,y,gal,stab,div,isTamelyRamifiedInCodimensionOne_of_finiteEtaleGaloisCover W (Aut Y) inv
    (FiniteEtaleGaloisCover.ofIsGalois Y)⟩

end DimensionGrowth.Fourier
