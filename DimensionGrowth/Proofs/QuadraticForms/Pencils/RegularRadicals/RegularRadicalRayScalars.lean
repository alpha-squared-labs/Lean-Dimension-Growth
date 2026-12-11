/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScalars

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayPartition
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! At a fixed deleted direction, retain the three nonzero scalar tests and
both original endpoint opens when changing to the scale U and ratio r. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

/-- The simultaneous maximal-rank and common-output condition of the count for pencils regular
modulo the common radical is a homogeneous punctured open of the normal plane. -/
def regularEndpointOpen (P : Pencil k N) : MaskedRay.EndpointOpen k :=
  ⟨regularDirection P,regularDirection_zero P,fun t _ nz ↦ regularDirection_smul P t nz⟩

def rayEnds (P : Pencil k N) (p : Vec k 2) (r : k) (v : Vec k 2) : Prop :=
  MaskedRay.rayEnds (regularEndpointOpen P) p r v

def fixedDeletedRay (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N) (q : Vec k 2)
    (h w : Vec k (N+2)) (u : k) : ℂ :=
  MaskedRay.fixedDeletedRay ψ F (regularEndpointOpen P) q h w u

theorem maskedDeletedOneRay_regular (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N)
    (γ : Point k 2) (h w : Vec k (N+2)) :
    MaskedRay.deletedOneRay ψ F (regularEndpointOpen P) γ h w=deletedOneRay ψ F P γ h w := by
  unfold MaskedRay.deletedOneRay deletedOneRay
  rw [show (regularEndpointOpen P).mask=P.regularRadicalMask from regularDirection_mask P]

theorem deletedOneRay_eq_fixed [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (F : Poly k (N+2))
    (hom : F.IsHomogeneous 3) (P : Pencil k N) (γ : Point k 2) (h w : Vec k (N+2)) :
    deletedOneRay ψ F P γ h w=(Fintype.card k:ℂ)⁻¹^2 * ∑ u : k,if u=0 then 0 else fixedDeletedRay ψ F P γ.rep h w u := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay] using MaskedRay.deletedOneRay_eq_fixed ψ F hom (regularEndpointOpen P) γ h w

end DimensionGrowth.RegularRadical
