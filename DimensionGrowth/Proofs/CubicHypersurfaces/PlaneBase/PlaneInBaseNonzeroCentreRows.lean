/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroExtensionTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroBlockTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The count with a plane in the base, nonzero centre on the marked open of the original
eight-variable cubic. The two possible residual widths have uniform
constants before the cubic, field and additive character are chosen. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem planeBase_nonzeroCentreRows (top : Claim.topDegreeTwists) :
    ∃ (p₀ b : ℕ) (A : ℝ), 0 < A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ F : Poly k 8, F.IsHomogeneous 3 → singularCodim F 3 →
        (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∃ Y : Dual k (Vec k 8),
        (∀ x, x ∈ baseSpace Y.ker ↔ (hessian (geometric F) x).rank ≤ 5) ∧
        ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | Y x ≠ 0}
          (fun h x b r ↦ b*r*(b+r) ≠ 0 ∧ Y (x+(r/(b+r)) • h) ≠ 0) (front z) (back z))
          [(7/2,0),(4,2)] b A := by
  let d (m : ℕ) := 6-2*m
  choose size bounded using fun m ↦ PlaneBaseNonzero.bounded m (d m)
  choose p b A pos est using fun m ↦ planeBase_nonzeroTwistRows top
    (PlaneBaseNonzero.Base m (d m)) (PlaneBaseNonzero.Fibre m) ((m+1)+(m+1)) (size m) (by omega)
  refine ⟨max 3 (max (p 2) (p 3)),16 + max (b 2) (b 3),max (A 2) (A 3),
    (pos 2).trans_le (le_max_left ..),?_⟩
  intro k _ _ large F hom cod shape
  have tame : 3 < ringChar k := (le_max_left ..).trans_lt large
  obtain ⟨m,C,G,Y,e,branch,hC,_,_,sym,unit,read,marked,_,block⟩ :=
    planeBase_nonzeroBlockFrame F tame hom cod shape
  let P := linearPullback (LinearMap.funLeft k k Fin.succ) C
  have hp : P.IsHomogeneous 3 := homogeneous_linearPullback _ hC
  have limits : p m < ringChar k ∧ b m ≤ max (b 2) (b 3) ∧ A m ≤ max (A 2) (A 3) := by
    rcases branch with rfl | rfl
    · exact ⟨(le_max_left ..).trans_lt ((le_max_right ..).trans_lt large),le_max_left ..,le_max_left ..⟩
    · exact ⟨(le_max_right ..).trans_lt ((le_max_right ..).trans_lt large),le_max_right ..,le_max_right ..⟩
  obtain ⟨dim,finite⟩ := PlaneBaseNonzero.twistGeometry G P hp
  refine ⟨Y,marked,?_⟩
  intro ψ nt
  let T := PlaneBaseNonzero.twists G P
  let R := extensionSum T.family (Algebra.ofId k (Alg k)) ψ
  have small := est m k limits.1 T ψ nt rfl (bounded m k G P hp) finite dim
  have eq := planeBase_nonzeroOriginalRows (a:=3-m) F G P e sym unit (by omega) (by omega)
    block ψ nt (by omega) R (A m) small (PlaneBaseNonzero.extensionTrace G P ψ)
  dsimp only at eq
  simp only [←read] at eq
  have centre (h x : Vec k 8) (b r : k) (live : b*r*(b+r) ≠ 0) :
      b*Y x + r*Y (x+h) ≠ 0 ↔ Y (x+(r/(b+r)) • h) ≠ 0 := by
    have nonzero : b+r ≠ 0 := right_ne_zero_of_mul live
    have scale : b*Y x + r*Y (x+h) = (b+r)*Y (x+(r/(b+r)) • h) := by
      simp only [map_add,map_smul,smul_eq_mul]
      field_simp
      ring
    rw [scale]
    exact ⟨right_ne_zero_of_mul, mul_ne_zero nonzero⟩
  have same : (fun h x b r ↦ b*r*(b+r) ≠ 0 ∧ b*Y x+r*Y (x+h) ≠ 0) =
      (fun h x b r ↦ b*r*(b+r) ≠ 0 ∧ Y (x+(r/(b+r)) • h) ≠ 0) := by
    funext h x b r
    exact propext (and_congr_right (centre h x b r))
  rw [same] at eq
  obtain ⟨S,geo,cover⟩ := eq
  refine ⟨S,fun a ha ↦ ⟨((geo a ha).1.enlarge (by omega)),(geo a ha).2⟩,?_⟩
  intro z
  obtain ⟨a,ha,hit,bound⟩ := cover z
  have q : 0 ≤ residueSize k := Nat.cast_nonneg _
  exact ⟨a,ha,hit,bound.trans (mul_le_mul_of_nonneg_right limits.2.2 (Real.rpow_nonneg q _))⟩

end DimensionGrowth
