/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOriginal
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! Physical high-support rows in any dimension with the standard
marked coordinate. The global fixed-pair exponent may be strictly
larger than the ordinary cohomological cutoff. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem quadricPhysical_regularRows_of_bound (projection : Claim.projectScalarStrata) (m j : ℕ)
    (pos : 0<j) (top : j≤2*(m+3)) (β : ℝ) (K : ℝ) (nn : 0≤K)
    (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((m+3:ℕ):ℝ)-16)
    (exc : 6*β-(j-(m+3):ℕ)≤5*((m+3:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let n := m+3
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ F : Poly k n,F.IsHomogeneous 3 → ∀ ψ : AddChar k ℂ,ψ≠1 →
      (∀ (h w : Vec k n) (s : Vec k 2),‖quadricPhysicalPair F ψ h w s‖≤K*residueSize k^β) →
      fitsFifth (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | x ((0:Fin 3).natAdd m)≠0}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*x ((0:Fin 3).natAdd m)+r*(x+h) ((0:Fin 3).natAdd m)≠0)
        (front z) (back z)) A b := by
  intro n
  obtain ⟨b,p,A,high⟩ := quadricPhysicalPair_highSupport m j pos top
  let C := max K (A:ℝ)
  have nc : 0≤C := nn.trans (le_max_left ..)
  obtain ⟨R,d,nr,project⟩ := scalarPlaneAverage_fitsFifth projection n b (j-(m+3)) (by dsimp [n];omega)
    ((j-1:ℕ)/2:ℝ) β C nc ord exc
  refine ⟨R,d,p,nr,?_⟩
  intro k _ _ char F hom ψ nt bound
  obtain ⟨S,cx,cod,off⟩ := high k char F hom ψ nt
  let T (z : Vec k (n+n)) := quadricPhysicalPair F ψ (front z) (back z)
  have each (z a) : ‖T z a‖≤C*residueSize k^β :=
    (bound _ _ a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have rows := project k S T cx cod (fun z ↦ average_norm_le _ _ ((sum_le_sum
    (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize]))) (fun z a ↦ (each z a).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one jump) nc))
    (fun z a miss ↦ (off z a miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  apply (congrArg (fun V : Vec k (n+n) → ℂ ↦ fitsFifth V R d) ?_).mpr rows
  funext z
  rw [show scalarPlaneAverage (T z)=_ from quadricPhysical_regularAverage F ψ (front z) (back z)]
  unfold quadricRegularCentreScalarPiece
  rw [show Fin.append (front (m:=m) (front (n:=n) z)) (back (front z))=front z from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=m) (back (m:=n) z)) (back (back z))=back z from Fin.append_castAdd_natAdd]
  rfl

end DimensionGrowth
