/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilDirectionBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilBadRay
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryRadialScalars

/-! The full scalar sum on a binary plane over its own finite field.
The displacement is the second source basis vector. The projective ray
in that direction is kept separately, including its origin. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def binaryPencilValue (A B P : Vec k 2) (s y : k) : Vec k 2 :=
  s^2 • A+(s*y) • B+y^2 • P

def binaryPencilPointTerm (ψ : AddChar k ℂ) (A B P M c : Vec k 2) (w l s y b r : k) : ℂ :=
  if b*r*(b+r)≠0 ∧ b • binaryPencilValue A B P s y+r • binaryPencilValue A B P s (y+1)=M
    then ψ (r*dot c (binaryPencilValue A B P s (y+1))+(w*s+l*y)) else 0

def binaryPencilPlaneSum [Fintype k] (ψ : AddChar k ℂ) (A B P M c : Vec k 2) (w l : k) : ℂ :=
  ∑ s : k, ∑ y : k, ∑ b : k, ∑ r : k,binaryPencilPointTerm ψ A B P M c w l s y b r

private theorem ray_values (A B P : Vec k 2) (s t : k) :
    binaryPencilValue A B P s (s*t)=s^2 • binaryPencilDirection A B P t ∧
      binaryPencilValue A B P s (s*t+1)=
        binaryPencilRayValue (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t) P s := by
  constructor <;> funext i <;> simp [binaryPencilValue,binaryPencilDirection,binaryPencilRayValue,binaryPencilDirectionPolar] <;> ring

private theorem affineRayTerm (ψ : AddChar k ℂ) (A B P M c : Vec k 2) (w l s t b r : k) :
    (if s=0 then 0 else binaryPencilPointTerm ψ A B P M c w l s (s*t) b r)=
      binaryPencilVectorRayTerm ψ (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t) P M c (w+l*t) s b r := by
  by_cases zero : s=0
  · simp [zero,binaryPencilVectorRayTerm]
  simp only [binaryPencilPointTerm,binaryPencilVectorRayTerm,(ray_values A B P s t).1,(ray_values A B P s t).2,
    show w*s+l*(s*t)=(w+l*t)*s by ring,ite_eq_right zero]
  simp [zero]

private theorem axisBound [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (A B P M c : Vec k 2)
    (w l : k) (np : P≠0) (radial : ∀ a : k,M=a • P → dot c P≠0 ∨ l≠0) :
    ‖∑ y : k,∑ b : k,∑ r : k,binaryPencilPointTerm ψ A B P M c w l 0 y b r‖≤10*residueSize k := by
  have axis (y : k) : binaryPencilValue A B P 0 y=y^2 • P := by simp [binaryPencilValue]
  by_cases on : ∃ a : k,M=a • P
  · obtain ⟨a,eq⟩ := on
    have point (y b r : k) : binaryPencilPointTerm ψ A B P M c w l 0 y b r=
        if b*r*(b+r)≠0 ∧ b*y^2+r*(y+1)^2=a then ψ (r*(y+1)^2*dot c P+y*l) else 0 := by
      have co : b • binaryPencilValue A B P 0 y+r • binaryPencilValue A B P 0 (y+1)=M ↔ b*y^2+r*(y+1)^2=a := by
        rw [axis,axis,eq,smul_smul,smul_smul,←add_smul,(smul_left_injective k np).eq_iff]
      have pair : dot c (binaryPencilValue A B P 0 (y+1))=(y+1)^2*dot c P := by
        rw [axis]; exact dotProduct_smul ..
      simp only [binaryPencilPointTerm,co,pair,mul_zero,zero_add,←mul_assoc,mul_comm l y]
    have sum (y : k) : (∑ b : k,∑ r : k,binaryPencilPointTerm ψ A B P M c w l 0 y b r)=
        sixTernaryRadialSlice ψ (-a) (dot c P) l y := by
      rw [Finset.sum_comm]
      simp only [point,sixTernaryRadialSlice,neg_neg]
    simp_rw [sum]
    exact sixTernary_radialScalarSum ψ nt _ _ _ (radial a eq)
  · have vanish (y b r : k) : binaryPencilPointTerm ψ A B P M c w l 0 y b r=0 := by
      apply ite_eq_right
      intro h
      apply on
      exact ⟨b*y^2+r*(y+1)^2,by simpa only [axis,smul_smul,←add_smul] using h.2.symm⟩
    simp only [vanish,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

/-- Uniform O(q^{3/2}) for the unnormalized binary scalar sum,
including all three nonzero scalar conditions and both zero endpoints.
The binary pencil may split only over a quadratic extension. -/
theorem binaryPencil_planeBound [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (A B P M c : Vec k 2) (w l : k) (span : binaryPencilSpans A B P)
    (free : ∀ s y : k,s≠0 ∨ y≠0 → binaryPencilValue A B P s y≠0) (nm : M≠0) (nc : c≠0)
    (radial : ∀ a : k,M=a • P → dot c P≠0 ∨ l≠0) :
    ‖binaryPencilPlaneSum ψ A B P M c w l‖≤residueSize k*(2*Real.sqrt (residueSize k)+26) := by
  let q := residueSize k
  let U (t : k) := binaryPencilDirection A B P t
  let V (t : k) := binaryPencilDirectionPolar B P t
  let X (s y b r : k) := binaryPencilPointTerm ψ A B P M c w l s y b r
  let axis := ∑ y : k,∑ b : k,∑ r : k,X 0 y b r
  let ray (t : k) := ∑ s : k,∑ b : k,∑ r : k,binaryPencilVectorRayTerm ψ (U t) (V t) P M c (w+l*t) s b r
  have np : P≠0 := by simpa [binaryPencilValue] using free 0 1 (Or.inr one_ne_zero)
  have axes : ‖axis‖≤10*q := axisBound ψ nt A B P M c w l np radial
  have total : binaryPencilPlaneSum ψ A B P M c w l=axis+∑ t,ray t := by
    let S (s : k) := ∑ y : k,∑ b : k,∑ r : k,X s y b r
    have per (s : k) : S s=(if s=0 then axis else 0)+
        ∑ t : k,∑ b : k,∑ r : k,binaryPencilVectorRayTerm ψ (U t) (V t) P M c (w+l*t) s b r := by
      by_cases zero : s=0
      · simp [zero,axis,S,binaryPencilVectorRayTerm]
      rw [ite_eq_right zero,zero_add]
      change (∑ y : k,∑ b : k,∑ r : k,X s y b r)=_
      rw [←Equiv.sum_comp (Equiv.mulLeft₀ s zero) (fun y ↦ ∑ b : k,∑ r : k,X s y b r)]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro r _
      exact (ite_eq_right zero).symm.trans (affineRayTerm ψ A B P M c w l s t b r)
    change (∑ s,S s)=axis+_
    simp_rw [per]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),Finset.sum_comm]
  obtain ⟨bad,card,good⟩ := binaryPencil_directionBudget A B P M c span nm nc
  have unit (t : k) : U t≠0 := by simpa [U,binaryPencilValue,binaryPencilDirection] using free 1 t (Or.inl one_ne_zero)
  have bound (t : k) : ‖ray t‖≤(if t∈bad then 2*q else 0)+(2*Real.sqrt q+4) := by
    by_cases hit : t∈bad
    · have rough : ‖ray t‖≤2*q := binaryPencil_vectorBadRay ψ (U t) (V t) P M c _ (unit t)
        (binaryPencil_directionTransverse A B P span t (unit t))
      simp only [hit,ite_true]
      linarith [Real.sqrt_nonneg q]
    obtain ⟨wr,freq,twist⟩ := good t hit
    have noBase (s : k) : binaryPencilRayValue (U t) (V t) P s≠0 := by
      rw [show binaryPencilRayValue (U t) (V t) P s=binaryPencilValue A B P s (s*t+1) from (ray_values A B P s t).2.symm]
      apply free
      by_cases zero : s=0
      · simp [zero]
      · exact Or.inl zero
    simpa only [hit,ite_false,zero_add] using binaryPencil_vectorGoodRay ψ nt odd (U t) (V t) P M c _ wr freq twist noBase
  rw [total]
  apply (norm_add_le ..).trans
  have cardR : (bad.card:ℝ)≤6 := by exact_mod_cast card
  have err : (bad.card:ℝ)*(2*q)≤6*(2*q) := mul_le_mul_of_nonneg_right cardR (by dsimp [q,residueSize]; positivity)
  have estimated : ‖∑ t,ray t‖≤(bad.card:ℝ)*(2*q)+q*(2*Real.sqrt q+4) :=
    (norm_sum_le ..).trans ((Finset.sum_le_sum (fun t _ ↦ bound t)).trans_eq (by
      simp [Finset.sum_add_distrib,nsmul_eq_mul,q,residueSize,mul_add]))
  change _≤q*(2*Real.sqrt q+26)
  linarith

end DimensionGrowth
