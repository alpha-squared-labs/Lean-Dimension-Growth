/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisCritical
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The deepest critical support for the nonzero binary residual consists
of two fixed coordinate subspaces of codimension eight in the joined
displacement and frequency variables. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.SixOutputPureAxis
variable {k : Type} [Field k]

def binaryCoordinateIndices (w : Bool) : Fin 8 → Fin 20 :=
  ![1,5,6,7,8,9,18,if w then 3 else 0]

def binaryProjection (k : Type) [Field k] (w : Bool) : Vec k 20 →ₗ[k] Vec k 8 :=
  LinearMap.funLeft k k (binaryCoordinateIndices w)

/-- The two branches have P=0 and W=0 respectively. Both require p_y=0,
five zero normal frequencies and zero tangent frequency on the axis. -/
def binaryFlatSupport (k : Type) [Field k] : Set (Vec k 20) :=
  ((binaryProjection k false).ker : Set _) ∪ ((binaryProjection k true).ker : Set _)

theorem binaryFlatSupport_bounds : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k],
    complexity (binaryFlatSupport k) b ∧ codimAtLeast (binaryFlatSupport k) 8 := by
  refine ⟨84,?_⟩
  intro k _ _
  have cut (w : Bool) : codimAtLeast ((binaryProjection k w).ker : Set (Vec k 20)) 8 := by
    have onto : Function.Surjective (binaryProjection k w) :=
      LinearMap.funLeft_surjective_of_injective k k _ (show Function.Injective (binaryCoordinateIndices w) from by cases w <;> decide)
    have point : codimAtLeast ({0} : Set (Vec k 8)) 8 := Or.inr ⟨le_rfl,
      affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
    exact codimAtLeast_surjectivePreimage (binaryProjection k w) onto point
  exact ⟨complexity_union_add (quadricZeroCentre_linearSpace_complexity _) (quadricZeroCentre_linearSpace_complexity _),
    codimAtLeast_union (cut false) (cut true)⟩

private theorem projection_vanishes (p : Vec k 4) (V : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 1=0) (hl : l 2=0) (w : Bool) (last : (if w then p 3 else p 0)=0) :
    binaryProjection k w (Fin.append (Fin.append p (plane V 0)) (Fin.append d l))=0 := by
  funext i
  cases w <;> fin_cases i <;> first | exact hp | exact hl | exact last | rfl

theorem binary_flat_mem (p : Vec k 4) (V : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 1=0) (hl : l 2=0) (cross : p 0*p 3=0) :
    Fin.append (Fin.append p (plane V 0)) (Fin.append d l)∈binaryFlatSupport k := by
  rcases mul_eq_zero.mp cross with h|h
  · exact Or.inl (projection_vanishes p V d l hp hl false h)
  · exact Or.inr (projection_vanishes p V d l hp hl true h)

theorem binary_flat_extend {E : Type} [Field E] (φ : k →+* E) (p : Vec k 4) (V : k) (d : Vec k 6) (l : Vec k 4)
    (hp : p 1=0) (hl : l 2=0) (cross : p 0*p 3=0) :
    extendVec φ (Fin.append (Fin.append p (plane V 0)) (Fin.append d l))∈binaryFlatSupport E := by
  let x := Fin.append (Fin.append p (plane V 0)) (Fin.append d l)
  have transfer (w : Bool) (q : binaryProjection k w x=0) : binaryProjection E w (extendVec φ x)=0 := by
    funext i
    exact (congrArg φ (congrFun q i)).trans (map_zero φ)
  exact (binary_flat_mem p V d l hp hl cross).imp (transfer false) (transfer true)

end DimensionGrowth.SixOutputPureAxis
