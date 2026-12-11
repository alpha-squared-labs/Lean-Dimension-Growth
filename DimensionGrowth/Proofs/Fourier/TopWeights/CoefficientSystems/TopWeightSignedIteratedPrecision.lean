/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIteratedPrecisionOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedCompactOpen
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion

/-! The actual Artin–Schreier–Kummer coefficient, with its original
character order, yields finite lisse iterated rows on a common generic
open for all pairs of degrees. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.ConstantSheaf Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
  (unit : IsUnit u) (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
  {M Y : B.Scheme} [IsNoetherian M.obj] [IsReduced M.obj] [IrreducibleSpace M.obj]
  [IsNoetherian Y.obj] [IsReduced Y.obj]
  (p : Spec (.of A) ⟶ M.obj) [IsSeparated p] [LocallyOfFinitePresentation p] [QuasiCompact p]
  (J : CompactificationOf (Over.mk p))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)
local notation "row" p:arg J:arg i:arg => lowerShriekHomology (O) (p) (J) (i)
local notation "doubleRow" j:arg h:arg L:arg U:arg i:arg s:arg =>
  (((D) ⋙ row p J i ⋙ pull j) ⋙ row h L s) ⋙ pull (U).ι

include unit odd hA in
/-- The intermediate open works for every chart mapping into it. The
final open supports the original iterated integral diagram with finite
stalks, simultaneously for all arithmetic marks and both degrees. -/
theorem signedIteratedCompactRows_finiteLisse {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : M.obj.Opens, (V : Set M.obj).Nonempty ∧ ∀ (W : B.Scheme) [IrreducibleSpace W.obj],
      IsGeometricallyUnibranch W.obj → ∀ (_ : GeometricPoint W.obj) (j : W.obj ⟶ M.obj),
      Set.range j.base ⊆ (V : Set M.obj) → ∀ (h : W.obj ⟶ Y.obj) [IsSeparated h]
      [LocallyOfFinitePresentation h] [QuasiCompact h] (L : CompactificationOf (Over.mk h)),
      ∃ Z : Y.obj.Opens, η ∈ Z ∧ ∀ U : Y.obj.Opens, U ≤ Z → ∀ [IrreducibleSpace U.toScheme],
        IsGeometricallyUnibranch U.toScheme → ∀ (x : GeometricPoint U.toScheme) (i s : ℤ),
          FiniteLissePrecisionAt ι ψ x (doubleRow j h L U i s) := by
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have : Finite ((O) ⧸ Ideal.span ({((2 : ℕ) : O)} : Set (O))) := by
    simpa only [characterOrderLevel,pow_one,Nat.cast_ofNat] using characterOrderLevel_finite ι ψ 1
  let F (n : ℕ) := (D).obj (op n)
  let b (n : ℕ) : F (n+1) ⟶ F n := (D).map (homOfLE n.le_succ).op
  have seq (n : ℕ) : ∃ (a : F 0 ⟶ F (n+1)) (w : a ≫ b n = 0), (ShortComplex.mk a (b n) w).ShortExact :=
    signedPrecisionDiagram_successor ι ψ u et r unit odd (n+1)
  choose a w ex using seq
  have kill (t : ℕᵒᵖ) : (2^(t.unop+1) : ℕ) • 𝟙 ((D).obj t) = 0 :=
    selectedOrderDiagram_exponent r u OpenClosedCut.retain ι ψ et t
  have residual : (2 : ℕ) • 𝟙 (F 0) = 0 := kill (op 0)
  obtain ⟨V,mem,first⟩ := signedCompactOrder_genericLisse ι ψ r u et B hA M p J unit odd
  refine ⟨V,mem,fun W _ unib x j inside h _ _ _ L ↦ ?_⟩
  obtain ⟨Z,hZ,good⟩ := iteratedCompactRows_commonOpen (O) B h L unib x p J j F a b w ex 2 (by decide) residual
    (fun n q ↦ first j inside q (op n)) generic
  refine ⟨Z,hZ,fun U sub _ uni y i s ↦ finiteLissePrecision_of_dyadicExponents ι ψ uni y _ (fun t ↦ good U sub t.unop i s) ?_⟩
  intro t
  let G := (row p J i ⋙ pull j) ⋙ row h L s ⋙ pull U.ι
  exact ⟨t.unop+1,coefficientAnnihilator_map G (kill t)⟩

end DimensionGrowth.Deligne
