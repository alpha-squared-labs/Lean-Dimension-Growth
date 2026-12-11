/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioBoundaryFamilyRegular
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut

/-! The original canonical fibre selector on its whole locally closed
source, including the entire exceptional plane. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.RatioBoundaryExample
open Deligne EndpointOrthogonality CurveMarkedIdeal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem exterior_empty (Y : Scheme.{0}) : schemeSupportExterior (∅ : Set Y) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  change (closure (∅ : Set Y))ᶜ = Set.univ
  rw [closure_empty,Set.compl_empty]
private theorem exterior_univ (Y : Scheme.{0}) : schemeSupportExterior (Set.univ : Set Y) = ⊥ := by
  apply TopologicalSpace.Opens.ext
  change (closure (Set.univ : Set Y))ᶜ = ∅
  rw [closure_univ,Set.compl_univ]

/-- This same full tree can be imposed on the total source. It pulls to
the full canonical tree along every fibre projection, including closed ones. -/
theorem fullTree_pull {X Y : Scheme.{0}} (g : X ⟶ Y) (d : ℕ) :
    (schemeSupportCut (Set.univ : Set Y) d).pull g = schemeSupportCut (Set.univ : Set X) d := by
  have zero (d : ℕ) : (schemeSupportCut (∅ : Set Y) d).pull g = schemeSupportCut (∅ : Set X) d := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [schemeSupportCut,closure_empty,Set.sdiff_self,Set.empty_inter,OpenClosedCut.pull,
        exterior_empty,Scheme.Hom.preimage_top,ih]
  cases d with
  | zero => rfl
  | succ d => simp only [schemeSupportCut,closure_univ,Set.sdiff_self,closure_empty,Set.univ_inter,
      OpenClosedCut.pull,exterior_empty,exterior_univ,Scheme.Hom.preimage_top,Scheme.Hom.preimage_bot,zero]

variable {k : Type} [Field k]
local notation "A" => Spec (.of (Poly (Alg k) 2))

/-- The ordinary fibre is the standard principal open, and the special
fibre is the whole plane. -/
def fibreOpen (z : Vec (Alg k) 1) : (A).Opens :=
  if z 0 = 1 then ⊤ else PrimeSpectrum.basicOpen (X (0 : Fin 2))

theorem fibreOpen_points (z : Vec (Alg k) 1) (nz : z 0 ≠ 0) (x : Vec (Alg k) 2) :
    parameterPoint (aeval x) ∈ fibreOpen z ↔ x ∈ (family k).domain z := by
  by_cases one : z 0 = 1
  · simp [fibreOpen,one,family]
  · rw [fibreOpen,ite_eq_right one]
    change (aeval x (X (0 : Fin 2) : Poly (Alg k) 2) ≠ 0) ↔
      (z 0 ≠ 0 ∧ (x 0 ≠ 0 ∨ z 0 = 1))
    simp [nz,one]

/-- Restricting to each actual fibre open identifies every node of the
prescribed original-coordinate tree with a fixed tree at the same depth. -/
theorem fibreOpen_canonicalSelector (z : Vec (Alg k) 1) (nz : z 0 ≠ 0) (d : ℕ) :
    (canonicalSupportCut (Alg k) ((family k).domain z) d).pull (fibreOpen z).ι =
      schemeSupportCut (Set.univ : Set (fibreOpen z).toScheme) d := by
  let U := fibreOpen z
  have cons : IsConstructible (U : Set (A)) :=
    (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible U.isOpen
  rw [canonicalSupportCut_eq_scheme _ _ cons (fibreOpen_points z nz)]
  rw [schemeSupportCut_pull _ (fibreOpen z).ι.isOpenEmbedding.isOpenMap]
  congr 1
  exact Set.eq_univ_of_forall (fun x ↦ x.property)

end DimensionGrowth.RatioBoundaryExample
