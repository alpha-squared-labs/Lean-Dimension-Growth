/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! All projective heights in the original field when three original
coordinate entries give a basis of binary quadratic outputs. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] {m : ℕ}

/-- After permuting original coordinates there are three free
coefficients. The onto binary linear map on the other coordinates and
the basis of binary quadrics may both depend arbitrarily on F. -/
def frame (F : Poly k ((m+3)+3)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin ((m+3)+3))) (L : Vec k (m+3) →ₗ[k] Vec k 2)
    (Q : Fin 3 → Poly k 2) (G : Vec k (m+3) → k),Function.Surjective L ∧
    (∀ i,(Q i).IsHomogeneous 2) ∧ LinearIndependent k Q ∧ ∀ y a,
      eval (Fin.append y a ∘ σ.symm) F=(fun i ↦ eval (L y) (Q i)) ⬝ᵥ a+G y

theorem zeroBox_bound (K : Type) [Field K] [NumberField K] (m : ℕ) (ε : ℝ) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (F : Poly K ((m+3)+3)) (B : ℝ),frame F → 1≤B →
      CardBound (zeroBox F B) (C*B^((m:ℝ)+4+ε)) := by
  obtain ⟨C,pc,count⟩ := solutions_bound K m ε ep
  refine ⟨C,pc,?_⟩
  rintro F B ⟨σ,L,Q,G,sur,quad,ind,read⟩ big
  let f (x : Vec K ((m+3)+3)) := (front (n:=3) (x ∘ σ),back (m:=m+3) (x ∘ σ))
  let join (z : Vec K (m+3) × Vec K 3) := Fin.append z.1 z.2 ∘ σ.symm
  have left (x) : join (f x)=x := by
    change Fin.append (front (x ∘ σ)) (back (x ∘ σ)) ∘ σ.symm=x
    rw [show Fin.append (front (n:=3) (x ∘ σ)) (back (m:=m+3) (x ∘ σ))=x ∘ σ from Fin.append_castAdd_natAdd]
    exact funext fun i ↦ congrArg x (σ.apply_symm_apply i)
  have bound := count L sur Q quad ind G B big
  have maps : Set.MapsTo f (zeroBox F B) (solutions (fun y i ↦ eval (L y) (Q i)) G B) := by
    rintro x ⟨hx,zero⟩
    have small {j : ℕ} (b : Fin j → Fin ((m+3)+3)) : x ∘ b∈integralBox K j B :=
      ⟨fun i ↦ hx.1 (b i),fun i ↦ hx.2 (b i)⟩
    refine ⟨small _,small _,?_⟩
    exact (read (f x).1 (f x).2).symm.trans (by change eval (join (f x)) F=0;rwa [left])
  have inj := (Function.LeftInverse.injective left).injOn (s:=zeroBox F B)
  exact ⟨Set.Finite.of_injOn maps inj bound.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps inj bound.1)).trans bound.2⟩

/-- All heights over every fixed number field. The constant is uniform
in the two normal linear forms, the three output rows, the residual, the
coordinate positions and every original vertex. -/
theorem allHeights (K : Type) [Field K] [NumberField K] (m : ℕ) :
    withEpsilon K ((m+3)+3) (fun F _ ↦ frame F) := by
  let e := LinearEquiv.refl K (Vec K ((m+3)+3))
  obtain ⟨R,unit,project⟩ := projectiveBoxInCoordinates e
  intro ε ep
  obtain ⟨C,pc,count⟩ := zeroBox_bound K m ε ep
  let d := (m:ℝ)+4+ε
  have r := zero_lt_one.trans_le unit
  refine ⟨C*R^d,by positivity,?_⟩
  intro F geo B big shape
  have one : 1≤B := by linarith
  have cut := count F (R*B) shape (one_le_mul_of_one_le_of_one_le unit one)
  have points := project F geo.1 B one
  rw [show linearPullback e.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (cut.2.trans_eq ?_)⟩
  have dim : (((m+3)+3:ℕ):ℝ)-2+ε=d := by dsimp only [d];push_cast;ring
  rw [dim,Real.mul_rpow r.le (zero_le_one.trans one),mul_assoc]

end DimensionGrowth.BinaryOutputCoordinates
