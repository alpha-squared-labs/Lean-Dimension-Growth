/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionFieldFunctor
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericFieldOperations

/-! Elliptic addition on the full finite torsion algebra of the pencil.
The sum of the two universal points over every generic residue field
defines an algebra map on the generic fibre. It extends uniquely over
the normal base. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i = 1)
  (smooth : (curve a b c).IsElliptic) (n : ℕ)
local notation "B" => fullAlgebra a b c i half smooth n
local notation "W" => curve a b c
local notation "E" => fieldLayer a b c i half smooth

omit [Nontrivial R] in
include half in
theorem twoNeZeroAbove (L : Type) [Field L] [Algebra R L] : NeZero (2:L) := by
  refine ⟨fun h ↦ ?_⟩
  have eq := congrArg (algebraMap R L) half
  simp only [map_mul,map_ofNat,map_one,h,zero_mul] at eq
  exact zero_ne_one eq

variable (L : Type) [Field L] [Algebra R L]

/-- Use the tensor-product projections for the two input points. -/
def fieldSum (p : B ⊗[R] B →ₐ[R] L) : B →ₐ[R] L :=
  letI := twoNeZeroAbove i half L
  (E L n).symm ((E L n) (p.comp Algebra.TensorProduct.includeLeft) +
    (E L n) (p.comp Algebra.TensorProduct.includeRight))

theorem fieldSum_spec (p : B ⊗[R] B →ₐ[R] L) :
    letI := twoNeZeroAbove i half L
    (E L n) (fieldSum a b c i half smooth n L p) =
      (E L n) (p.comp Algebra.TensorProduct.includeLeft) + (E L n) (p.comp Algebra.TensorProduct.includeRight) :=
  letI := twoNeZeroAbove i half L
  (E L n).apply_symm_apply _

variable {L} {M : Type} [Field M] [Algebra R M]

theorem fieldSum_natural (g : L →ₐ[R] M) (p : B ⊗[R] B →ₐ[R] L) :
    fieldSum a b c i half smooth n M (g.comp p) = g.comp (fieldSum a b c i half smooth n L p) := by
  let := twoNeZeroAbove i half L
  let := twoNeZeroAbove i half M
  let m := Affine.Point.map (W' := W) g
  let l := p.comp Algebra.TensorProduct.includeLeft
  let r := p.comp Algebra.TensorProduct.includeRight
  apply (E M n).injective
  apply Subtype.ext
  refine (congrArg Subtype.val (fieldSum_spec a b c i half smooth n M (g.comp p))).trans ?_
  change ((E M n) (g.comp l)).val + ((E M n) (g.comp r)).val = _
  have h (u : B →ₐ[R] L) : ((E M n) (g.comp u)).val = m ((E L n u).val) :=
    fieldLayer_natural a b c i half smooth g n u
  rw [h l,h r,← map_add]
  exact (congrArg m (congrArg Subtype.val (fieldSum_spec a b c i half smooth n L p)).symm).trans (h _).symm

variable (K : Type) [Field K] [Algebra R K] [IsIntegrallyClosedIn R K]

/-- The coaddition has codomain the tensor square over the original open.
Its evaluation agrees with elliptic addition for every generic field point. -/
theorem coaddition_unique :
    ∃! f : B →ₐ[R] B ⊗[R] B, ∀ (L : Type) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      (x : B ⊗[R] B →ₐ[R] L), x.comp f = fieldSum a b c i half smooth n L x := by
  have : Algebra.Etale R (B ⊗[R] B) := Algebra.Etale.comp R B _
  have : Module.Finite R (B ⊗[R] B) := Module.Finite.trans B _
  exact genericFieldOperation_unique (K := K) (fieldSum a b c i half smooth n)
    (fun g x ↦ fieldSum_natural a b c i half smooth n g x)

def coaddition : B →ₐ[R] B ⊗[R] B := (coaddition_unique a b c i half smooth n K).exists.choose

theorem coaddition_generic (L : Type) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (x y : B →ₐ[R] L) :
    letI := twoNeZeroAbove i half L
    (E L n) ((Algebra.TensorProduct.productMap x y).comp (coaddition a b c i half smooth n K)) =
      (E L n) x + (E L n) y := by
  let := twoNeZeroAbove i half L
  have h := (coaddition_unique a b c i half smooth n K).exists.choose_spec L (Algebra.TensorProduct.productMap x y)
  exact (congrArg (E L n) h).trans (by simpa only [Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right] using fieldSum_spec a b c i half smooth n L (Algebra.TensorProduct.productMap x y))

end DimensionGrowth.EllipticHalving
