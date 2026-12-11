/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveGrid
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDirectionDivisor
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport

/-! An active rank direction survives scalar extension. Along that very
direction the two scales one and two cannot both solve the tangent equation
in characteristic above three, for any translated geometric frequency. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] {N r : ℕ}

theorem activeDirection_baseChange (P : Pencil k N) (I : Fin r ↪ Fin N) (q : Vec k 2)
    (rk : (P.matrix q).rank=r) (nd : ((P.matrix q).submatrix I I).det≠0) (nz : eta P q≠0) :
    let ι := algebraMap k (Alg k)
    let Q := P.mapCoefficients ι
    let v := extendVec ι q
    (Q.matrix v).rank=r ∧ ((Q.matrix v).submatrix I I).det≠0 ∧ eta Q v≠0 := by
  intro ι Q v
  have mat := matrix_map_direction P ι q
  have rank : (Q.matrix v).rank=r := by rw [mat,matrixRank_map,rk]
  have minor : ((Q.matrix v).submatrix I I).det≠0 := by
    rw [mat,show ((P.matrix q).map ι).submatrix I I=((P.matrix q).submatrix I I).map ι from rfl]
    change (ι.mapMatrix ((P.matrix q).submatrix I I)).det≠0
    rw [←RingHom.map_det]
    exact (map_ne_zero ι).mpr nd
  refine ⟨rank,minor,?_⟩
  have size := baseSpace_finrank (rayFrequencySpace P q)
  rw [baseSpace_rayFrequency] at size
  intro zero
  have g := rayFrequencySpace_finrank Q v
  have f := rayFrequencySpace_finrank P q
  rw [ite_eq_left (show radicalRestriction _ _=0 from zero),rank] at g
  rw [ite_eq_right (show radicalRestriction _ _≠0 from nz),rk] at f
  change finrank (Alg k) (rayFrequencySpace Q v)=finrank k (rayFrequencySpace P q) at size
  omega

theorem activeDirection_incompatibleScale [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) (I : Fin r ↪ Fin N)
    (q : Vec k 2) (rk : (P.matrix q).rank=r) (nd : ((P.matrix q).submatrix I I).det≠0)
    (active : eta P q≠0) (σ : k) (ns : σ≠0) (ν : Vec k N) :
    ∃ t : Vec k 2,(P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0 ∧
      σ • (fun i ↦ eval t (P.b i))+ν∉(P.matrix t).mulVecLin.range := by
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  have scale (c : k) (nc : c≠0) :
      (P.matrix (c • q)).rank=r ∧ ((P.matrix (c • q)).submatrix I I).det≠0 := by
    rw [P.matrix_smul,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nc),rk]
    rw [show (c • P.matrix q).submatrix I I=c • (P.matrix q).submatrix I I from rfl,det_smul]
    exact ⟨rfl,mul_ne_zero (pow_ne_zero _ nc) nd⟩
  have insol : ∃ c : k,c≠0 ∧ (σ*c^2) • eta P q+radicalRestriction A ν≠0 := by
    by_contra! all
    have one := all 1 one_ne_zero
    have two := all 2 (NeZero.ne (2:k))
    have eq := smul_left_injective k active (add_right_cancel (two.trans one.symm))
    have sq := mul_left_cancel₀ ns eq
    have three : (3:k)=0 := by linear_combination sq
    exact NeZero.ne (3:k) three
  obtain ⟨c,nc,miss⟩ := insol
  obtain ⟨rank,minor⟩ := scale c nc
  refine ⟨c • q,rank,minor,?_⟩
  rintro ⟨x,hx⟩
  change (P.matrix (c • q))*ᵥx=σ • (fun i ↦ eval (c • q) (P.b i))+ν at hx
  rw [P.matrix_smul,smul_mulVec,show (fun i ↦ eval (c • q) (P.b i))=c^2 • b from funext fun i ↦ (P.bquad i).eval_smul _ _,smul_smul] at hx
  have mem : (σ*c^2) • b+ν∈A.mulVecLin.range := ⟨c • x,by change A *ᵥ (c • x)=_;rwa [mulVec_smul]⟩
  have vanish := (radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mpr mem
  apply miss
  change (σ*c^2) • radicalRestriction A b+radicalRestriction A ν=0
  simpa only [map_add,map_smul] using vanish

end DimensionGrowth.MovingRadical
