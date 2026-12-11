/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRaySupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularStrata
import Mathlib.Tactic

/-! Scalar extension of the displacement, frequency and two phase equations
on a singular ray. The rank-two phase matrix may be transported separately
from the pencil. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.MovingEightRaySupports
open MovingEightSingularDirection MovingEightFreeRay
open MovingEightPair (extendPencil)
open MovingEightZeroCentre (weights)
variable {k K : Type} [Field k] [Field K] (ι : k →+* K)

private theorem axis_eval (f : Poly k 2) : eval ![1,0] (MvPolynomial.map ι f)=ι (eval ![1,0] f) := by
  rw [MvPolynomial.map_eval]
  have axis : ι ∘ (![1,0] : Vec k 2)=![1,0] := by funext i; fin_cases i <;> simp
  rw [axis]

private theorem axis_eval₂ (f : Poly k 2) : eval₂ ι ![1,0] f=ι (eval ![1,0] f) := by simpa using axis_eval ι f

theorem ray_extend (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) :
    ray rad (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H)=extendVec ι (ray rad P b H) := by
  funext i; fin_cases i <;> cases rad <;> simp [ray,extendVec,extendPencil,axis_eval₂]

private theorem project_extend (rad : Bool) (v : Vec k 8) : project rad (extendVec ι v)=extendVec ι (project rad v) := by
  funext i; fin_cases i <;> cases rad <;> simp [project,extendVec]

private theorem displacement_extend (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h : Vec k 8) :
    displacement rad (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H) (extendVec ι h)=
      extendVec ι (displacement rad P b H h) := by
  have mapped (i : Fin 8) : weights (extendPencil ι P) (fun j ↦ MvPolynomial.map ι (b j)) (MvPolynomial.map ι H) i =
      MvPolynomial.map ι (weights P b H i) := by fin_cases i <;> simp [weights,extendPencil,map_rename]
  unfold displacement
  simp_rw [mapped]
  change project rad (fun i ↦ eval (ι ∘ h) (MvPolynomial.map ι _)) = _
  simp_rw [←MvPolynomial.map_eval]
  exact project_extend ..

theorem exceptional_extend (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 16)
    (inside : z∈exceptional rad P b H) : extendVec ι z∈exceptional rad (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H) := by
  obtain ⟨⟨a,A⟩,d,D⟩ := inside
  refine ⟨⟨ι a,?_⟩,ι d,?_⟩
  · change project rad (extendVec ι (back (m:=8) z)) = _
    rw [project_extend,ray_extend,A]
    funext i; simp [extendVec]
  · change displacement _ _ _ _ (extendVec ι (front (n:=8) z)) = _
    rw [displacement_extend,ray_extend,D]
    funext i; simp [extendVec]

theorem joint_extend (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 16)
    (inside : z∈MovingEightFreeRay.joint rad P b H) : extendVec ι z∈MovingEightFreeRay.joint rad (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H) := by
  obtain ⟨nz,A,D⟩ := inside
  refine ⟨(map_ne_zero ι).mpr nz,?_,?_⟩
  · change project rad (extendVec ι (back (m:=8) z)) = _
    rw [project_extend,A]; funext i; simp [extendVec]
  · change displacement _ _ _ _ (extendVec ι (front (n:=8) z)) = _
    rw [displacement_extend,D]; funext i; simp [extendVec]

theorem deep_extend (J : Mat k 2) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 16)
    (inside : z∈deep J P b H) : extendVec ι z∈deep (J.map ι) (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H) := by
  obtain ⟨basic,lin,inv⟩ := inside
  refine ⟨joint_extend ι false P b H z basic,?_,?_⟩
  · simpa [extendVec,back,pencilTwist,xFrequency,dot,mulVec,dotProduct,Fin.sum_univ_two,axis_eval₂,extendPencil,map_ofNat] using congrArg ι lin
  · simpa [extendVec,back,xFrequency,quad,dot,mulVec,dotProduct,Fin.sum_univ_two,map_ofNat] using congrArg ι inv

theorem regular_extend (P : Pencil k 2) (reg : P.regular) : (extendPencil ι P).regular := by
  obtain ⟨t,nz⟩ := reg
  refine ⟨extendVec ι t,?_⟩
  have eq : (extendPencil ι P).matrix (extendVec ι t)=(P.matrix t).map ι := by
    ext i j; simp [Pencil.matrix,extendPencil,extendVec]
  rw [eq,Matrix.det_fin_two]; simpa [Matrix.det_fin_two] using (map_ne_zero ι).mpr nz

end DimensionGrowth.MovingEightRaySupports
