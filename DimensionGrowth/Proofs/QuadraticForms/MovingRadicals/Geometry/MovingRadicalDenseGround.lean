/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalVaryingAverage
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseJoint
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The coefficient comparison gives the displacement and covector
conditions on the original finite-field grid, using lifts of the two
binary outputs under their actual rank-six tangent matrices. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [NeZero (2:k)]

theorem denseGround_support (P : Pencil k 7) (I : Fin 6 ↪ Fin 7) (F : Poly k 9) (keep : Vec k 2 → Prop)
    (chart : ∀ t,keep t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0)
    (van : ∀ t,keep t → eta P t=0) (s t : Vec k 2) (hs : keep s) (ht : keep t) :
    let V := curveFrequencySpace P keep
    ∃ (a b : Vec k 7),V≤(P.matrix s).mulVecLin.range ∧ ∀ z : Vec k 18,
      front (n:=2) (gradientAt F (front (m:=9) (n:=9) z))∈V → front (m:=7) (n:=2) (back (m:=9) (n:=9) z)∈V →
      densePhysical (principalPencil P I) I F z → z∈denseJoint F V (P.matrix s) I a b s t := by
  intro V
  have output (q) (hq : keep q) := (radicalRestriction_zero_iff (P.matrix q) ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp (van q hq)
  have sub (q) (hq : keep q) : V≤(P.matrix q).mulVecLin.range := by
    have piece : rayFrequencySpace P q=(P.matrix q).mulVecLin.range :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr (output q hq))
    rw [←piece];exact iInf_le (fun u : {q // keep q} ↦ rayFrequencySpace P u.val) ⟨q,hq⟩
  obtain ⟨a,ha⟩ := output s hs
  obtain ⟨b,hb⟩ := output t ht
  refine ⟨a,b,sub s hs,?_⟩
  intro z Dmem vmem dense
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  let g := gradientAt F h
  let v := front (m:=7) (n:=2) w
  let D := front (m:=7) (n:=2) g
  let l := back (m:=7) (n:=2) w
  let e := back (m:=7) (n:=2) g
  let Q := principalPencil P I
  have cut (q) (on : keep q) (c : Vec k 7) (lift : (P.matrix q)*ᵥc=fun i ↦ eval q (P.b i)) :
      dot e q-dot c D/2=0 ∧ dot l q-dot c v/2=0 ∧ eval w (denseFrequencyQuadric I ((P.matrix q).submatrix I I))=0 := by
    obtain ⟨y,hy⟩ := sub q on vmem
    obtain ⟨d,hd⟩ := sub q on Dmem
    obtain ⟨lin,inv⟩ := liftedRayCoefficients P I q (chart q on).1 (chart q on).2 v l c y lift hy
    have slope := (liftedRayCoefficients P I q (chart q on).1 (chart q on).2 D e c d lift hd).1
    have test := dense q
    have unit : (2:k)*(Q.matrix q).det≠0 := mul_ne_zero (NeZero.ne _) (chart q on).2
    refine ⟨(mul_eq_zero.mp (slope.symm.trans test.2.1)).resolve_left unit,
      (mul_eq_zero.mp (lin.symm.trans test.1)).resolve_left unit,?_⟩
    rw [denseFrequencyQuadric_eval]
    exact (rayCoefficient_values Q (v ∘ I) l q).2.symm.trans test.2.2
  have sCut := cut s hs a ha
  have tCut := cut t ht b hb
  have pol (q : Vec k 2) (c : Vec k 7) (killed : dot e q-dot c D/2=0) : eval h (polar F (Fin.append ((-(2:k)⁻¹) • c) q))=0 := by
    rw [eval_polar_eq_dot_gradient,show dot (Fin.append ((-(2:k)⁻¹) • c) q) (gradientAt F h)=dot (gradientAt F h) (Fin.append ((-(2:k)⁻¹) • c) q) from dotProduct_comm ..]
    change dot g (Fin.append ((-(2:k)⁻¹) • c) q)=0
    rw [dot_append (s:=7) (b:=2)]
    change D ⬝ᵥ (-(2:k)⁻¹ • c)+dot e q=0
    rw [dotProduct_smul,dotProduct_comm D c]
    change (-(2:k)⁻¹)*(c ⬝ᵥ D)+dot e q=0
    change dot e q-(c ⬝ᵥ D)/2=0 at killed
    linear_combination killed
  exact ⟨pol s a sCut.1,pol t b tCut.1,⟨(mem_freeRayFrequencySpace V s a true w).mpr ⟨vmem,fun _ ↦ sCut.2.1⟩,
    (mem_freeRayFrequencySpace V t b true w).mpr ⟨vmem,fun _ ↦ tCut.2.1⟩⟩,sCut.2.2⟩

end DimensionGrowth.MovingRadical
