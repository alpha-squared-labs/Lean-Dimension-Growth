/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.Tactic

/-! Both original shifted masks, the actual three output equations and
the full centre phase are equivariant under simultaneous binary frames.
This reindexes the centre sum on an arbitrary rational projective ray. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightRayFrame
open MovingEightPair
variable {k : Type} [Field k]

private theorem back_val (N W : Vec k 2 ≃ₗ[k] Vec k 2) (y : Vec k 8) :
    back (m:=3) (ambient N W y)=tailFrame N W (back (m:=3) y) :=
  funext (Fin.append_right (headFrame N (front (m:=3) (n:=5) y)) (tailFrame N W (back (m:=3) (n:=5) y)))

private theorem dot_head (l : Vec k 8) (a : Vec k 3) :
    dot l (Fin.append a (0 : Vec k 5))=dot (front (n:=5) l) a := by
  rw [dot_append (s:=3) (b:=5),show dot (back (m:=3) (n:=5) l) 0=0 from dotProduct_zero _,add_zero]

theorem front_frequency (N W : Vec k 2 ≃ₗ[k] Vec k 2) (l : Vec k 8) :
    front (n:=5) (transpose (ambient N W) l)=(outputsFrame N).symm (front (n:=5) l) := by
  apply (dotProductEquiv k (Fin 3)).injective
  apply LinearMap.ext; intro a
  change dot _ a=dot _ a
  rw [←dot_head,transpose_dot,show ambient N W (Fin.append a (0 : Vec k 5))=
    Fin.append (headFrame N a) 0 from (block_append ..).trans (by rw [map_zero]),dot_head]
  rw [show dot (front (n:=5) l) (headFrame N a)=dot (headFrame N a) (front (n:=5) l) from dotProduct_comm ..,
    headFrame,transpose_dot]
  exact dotProduct_comm .. 

theorem gradient_frequency {n : ℕ} (e : Vec k n ≃ₗ[k] Vec k n) (F : Poly k n) (h : Vec k n) :
    gradientAt (linearPullback e.toLinearMap F) h=transpose e (gradientAt F (e h)) := by
  funext i
  have pair := transpose_dot e (gradientAt F (e h)) (Pi.single i 1)
  change (transpose e (gradientAt F (e h))) ⬝ᵥ (Pi.single i 1)=_ at pair
  rw [dotProduct_single_one] at pair
  rw [gradientAt_linearPullback,pair]
  simp only [dot,LinearMap.toMatrix'_apply]
  rfl

theorem compatible_iff (N W : Vec k 2 ≃ₗ[k] Vec k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u r : k) (y : Vec k 5) :
    compatible b H (ambient N W h) l u r (tailFrame N W y) ↔
      compatible (movingOutput N b) (baseForm N H) h (transpose (ambient N W) l) u r y := by
  simp only [compatible,back_val,output_val,front_frequency,←map_smul,←map_add]
  rw [←(outputsFrame N).injective.eq_iff (b:= -((outputsFrame N).symm (front (n:=5) l))),
    map_neg,LinearEquiv.apply_symm_apply]

theorem phase_val (N W : Vec k 2 ≃ₗ[k] Vec k 2) (F : Poly k 8) (P : Pencil k 2) (h l : Vec k 8)
    (u r : k) (y : Vec k 5) :
    phase F P (ambient N W h) l u r (tailFrame N W y) =
      phase (linearPullback (ambient N W).toLinearMap F) (pencil N W P) h (transpose (ambient N W) l) u r y := by
  let e := ambient N W
  have tail : e (Fin.append (0 : Vec k 3) y)=Fin.append 0 (tailFrame N W y) := (block_append ..).trans (by rw [map_zero])
  simp only [phase,remainder_val,eval_linearPullback,LinearEquiv.coe_toLinearMap,gradient_frequency,←map_smul,←map_add,
    transpose_dot]
  rw [tail]

theorem two_masks (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (H : Poly k 2)
    (h : Vec k 8) (r : k) (y : Vec k 5) :
    (onOpen P H (tailFrame N W y-r • back (m:=3) (ambient N W h)) ∧
      onOpen P H (tailFrame N W y+(1-r) • back (m:=3) (ambient N W h))) ↔
      (onOpen (pencil N W P) (baseForm N H) (y-r • back (m:=3) h) ∧
        onOpen (pencil N W P) (baseForm N H) (y+(1-r) • back (m:=3) h)) := by
  rw [back_val,←map_smul,←map_sub,←map_smul,←map_add,onOpen_iff,onOpen_iff]

theorem onRay_iff_first (N : Vec k 2 ≃ₗ[k] Vec k 2) (γ : Point k 2) (adapt : N ![1,0]=γ.rep) (v : Vec k 2) :
    onRay γ (N v) ↔ onRay (firstDirection k) v := by
  simp only [onRay,γ.submodule_eq,firstDirection,Projectivization.submodule_mk,Submodule.mem_span_singleton,
    ←adapt,←map_smul,N.injective.eq_iff]
  exact and_congr_left' (not_congr N.map_eq_zero_iff)

theorem centreTerm_val (N W : Vec k 2 ≃ₗ[k] Vec k 2) (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u r : k) (y : Vec k 5) :
    centreTerm ψ F P b H (ambient N W h) l u r (tailFrame N W y) =
      centreTerm ψ (linearPullback (ambient N W).toLinearMap F) (pencil N W P) (movingOutput N b) (baseForm N H)
        h (transpose (ambient N W) l) u r y := by
  simp only [centreTerm,compatible_iff,phase_val]
  exact if_congr (and_congr (two_masks N W P H h r y) Iff.rfl) rfl rfl

variable [Fintype k]

/-- The original one-ray term equals the previously bounded first-coordinate
slice in the adapted frame, with shift transported by the inverse and
frequency by the transpose. -/
theorem oneRaySum_eq (N W : Vec k 2 ≃ₗ[k] Vec k 2) (γ : Point k 2) (adapt : N ![1,0]=γ.rep)
    (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) :
    oneRaySum ψ F P b H h l γ =
      MovingEightSingularDirection.raySlicedSum ψ (linearPullback (ambient N W).toLinearMap F) (pencil N W P)
        (movingOutput N b) (baseForm N H) ((ambient N W).symm h) (transpose (ambient N W) l) := by
  rw [←oneRaySum_first,oneRaySum,oneRaySum]
  congr 1
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro r _
  rw [←(tailFrame N W).toEquiv.sum_comp]
  apply sum_congr rfl; intro y _
  simp only [LinearEquiv.coe_toEquiv,normal_tail,onRay_iff_first N γ adapt]
  split_ifs
  · simpa using centreTerm_val N W ψ F P b H ((ambient N W).symm h) l u r y
  · rfl

end DimensionGrowth.MovingEightRayFrame
