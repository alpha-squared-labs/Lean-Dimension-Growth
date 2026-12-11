/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierFilteredCurve
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierFilteredCurve
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
import StacksFrontier.CategoryTheory.Sites.SheafComposeColimits

/-! Additivity of the compact Euler characteristic on the original
finite coefficient modules on an open of the geometric projective line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open Stacks.EtaleCohomology EtaleCompactSections EtaleSiteComparison ParameterProjectiveLine
open Stacks.Cohomology.CoefficientLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local notation "liftAb" => AddCommGrpCat.uliftFunctor.{1,0}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
local instance (Y : Scheme.{0}) : Y.smallEtaleTopology.HasSheafCompose liftAb where
  isSheaf _ h := Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
local instance (Y : Scheme.{0}) : Y.smallEtaleTopology.PreservesSheafification liftAb :=
  (smallEtaleCoefficientLiftProperties Y).1

variable {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j] {S : Type} [Field S]
local notation "M" => ModuleCat.{0} S

/-- The alternating sum of the compact ranks in curve degrees over
the coefficient field of the sheaf. -/
def moduleCurveEuler (F : Sheaf U.smallEtaleTopology M) : ℤ :=
  (finrank S ((fourierCompactModuleFunctor j S 0).obj F) : ℤ) -
    finrank S ((fourierCompactModuleFunctor j S 1).obj F) + finrank S ((fourierCompactModuleFunctor j S 2).obj F)

private theorem moduleCurveEuler_binary [Finite S] (F : Sheaf U.smallEtaleTopology M)
    (finite : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj F)) :
    curveBinaryEuler ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj (liftedCurveAbelian F)) =
      moduleCurveEuler j F * binaryLength S := by
  let G := (Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj (liftedCurveAbelian F)
  have eq (d : ℕ) (hd : d ≤ 2) :
      binaryLength (Sheaf.H.{1} G d) = (finrank S ((fourierCompactModuleFunctor j S d).obj F) : ℤ) * binaryLength S := by
    let V := (fourierCompactModuleFunctor j S d).obj F
    let e : V ≃ Sheaf.H.{1} G d := liftedCurveCompact j F d
    have : Finite V := finite d hd
    exact (binaryLength_congr e).symm.trans (binaryLength_module S V)
  unfold curveBinaryEuler moduleCurveEuler
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide)]
  ring

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (u : U ⟶ binaryProjectiveLine K)
    [IsOpenImmersion u] [Finite S] [CharP S 2]

/-- The compact Euler characteristic is additive in a short exact
sequence of residual module sheaves on the same punctured line.
Finiteness of the two ends implies finiteness of the middle groups. -/
theorem moduleCurveEuler_shortExact (T : ShortComplex (Sheaf U.smallEtaleTopology M)) (hs : T.ShortExact)
    (left : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor u S d).obj T.X₁))
    (right : ∀ d ≤ 2, Finite ((fourierCompactModuleFunctor u S d).obj T.X₃)) :
    (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor u S d).obj T.X₂)) ∧
      moduleCurveEuler u T.X₂ = moduleCurveEuler u T.X₁ + moduleCurveEuler u T.X₃ := by
  let V := forget₂ M AddCommGrpCat.{0}
  let D := sheafCompose U.smallEtaleTopology V
  let L := sheafCompose U.smallEtaleTopology liftAb
  let E := Stacks.EtaleCohomology.extensionByZero.{0,0} u
  let W := ((T.map D).map L).map E
  have : V.IsLeftAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{0} (Int.castRingHom S) ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).IsLeftAdjoint)
  have : V.IsRightAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{0} (Int.castRingHom S) ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).IsRightAdjoint)
  have : PreservesFiniteColimits D := ⟨fun I _ _ ↦ preservesColimitsOfShape_sheafCompose U.smallEtaleTopology V I⟩
  have : PreservesFiniteLimits L := uliftSheafCompose_preservesFiniteLimits.{0,1} _
  have : PreservesFiniteColimits L := uliftSheafCompose_preservesFiniteColimits.{0,1} _
  have := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} u
  have exactW : W.ShortExact := ((hs.map_of_exact D).map_of_exact L).map_of_exact E
  have finite₁ (d : ℕ) (hd : d ≤ 2) : Finite (Sheaf.H.{1} W.X₁ d) := by
    let e : ((fourierCompactModuleFunctor u S d).obj T.X₁) ≃ Sheaf.H.{1} W.X₁ d := liftedCurveCompact u T.X₁ d
    exact @Finite.of_injective _ _ (left d hd) e.symm e.symm.injective
  have finite₃ (d : ℕ) (hd : d ≤ 2) : Finite (Sheaf.H.{1} W.X₃ d) := by
    let e : ((fourierCompactModuleFunctor u S d).obj T.X₃) ≃ Sheaf.H.{1} W.X₃ d := liftedCurveCompact u T.X₃ d
    exact @Finite.of_injective _ _ (right d hd) e.symm e.symm.injective
  have finite₂ (d : ℕ) (hd : d ≤ 2) : Finite ((fourierCompactModuleFunctor u S d).obj T.X₂) := by
    have : Finite (Sheaf.H.{1} W.X₁ d) := finite₁ d hd
    have : Finite (Sheaf.H.{1} W.X₃ d) := finite₃ d hd
    let e : ((fourierCompactModuleFunctor u S d).obj T.X₂) ≃ Sheaf.H.{1} W.X₂ d := liftedCurveCompact u T.X₂ d
    exact @Finite.of_injective _ _ (curveCohomology_finite_of_shortExact W exactW d) e e.injective
  have : IsProper (lineBase K) := lineProper K
  have dim := u.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (lineDimension K)
  have : Subsingleton (compactCohomology u T.X₁ 3) := fourierCompactCohomology_above_dimension u (lineBase K)
    T.X₁ (a := 1) (coefficientAnnihilator_of_ring _ (by simpa only [pow_one] using CharP.cast_eq_zero S 2)) dim (by decide)
  have high : Subsingleton (Sheaf.H.{1} W.X₁ 3) := (liftedCurveCompact u T.X₁ 3).symm.injective.subsingleton
  have eq := curveBinaryEuler_shortExact W exactW finite₁ finite₃ high
  change curveBinaryEuler (E.obj (liftedCurveAbelian T.X₂)) =
    curveBinaryEuler (E.obj (liftedCurveAbelian T.X₁)) + curveBinaryEuler (E.obj (liftedCurveAbelian T.X₃)) at eq
  rw [moduleCurveEuler_binary u T.X₂ finite₂, moduleCurveEuler_binary u T.X₁ left,
    moduleCurveEuler_binary u T.X₃ right, ← add_mul] at eq
  exact ⟨finite₂, mul_right_cancel₀ (binaryLength_field_pos S).ne' eq⟩

end DimensionGrowth.Fourier
