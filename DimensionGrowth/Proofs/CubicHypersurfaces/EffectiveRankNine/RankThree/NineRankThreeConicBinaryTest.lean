/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicClearedTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatFrame

/-! Every quadratic condition on the binary displacement is represented
by a single ground radical polar. Full sweeps make its frequency
condition automatic on its zero set. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical
variable {k : Type} [Field k] {M : Mat k 6} {B : Fin 6 → Poly k 3}

def QuadricConicFrame.binaryLift (V : QuadricConicFrame M B) : Vec k 2 →ₗ[k] Vec k 3 :=
  V.coordinates.symm.toLinearMap.comp flagTailLift

theorem QuadricConicFrame.binaryLift_apply (V : QuadricConicFrame M B) (r : Vec k 2) :
    V.binaryLift r=V.coordinates.symm (Fin.cons 0 r) := by
  apply congrArg V.coordinates.symm
  exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

def QuadricConicFrame.testAxis (V : QuadricConicFrame M B) (d : Vec k 3) : M.mulVecLin.ker :=
  d 0 • V.axes 0+d 1 • V.axes 1+d 2 • V.axes 2

theorem QuadricConicFrame.testAxis_eval (V : QuadricConicFrame M B) (d : Vec k 3) (t : Vec k 3) :
    eval t (quadricRadicalOutputMap M B (V.testAxis d))=d ⬝ᵥ veronese (Fin.tail (V.coordinates t)) := by
  simp only [QuadricConicFrame.testAxis,map_add,map_smul,smul_eq_C_mul,map_mul,eval_C,V.output,dotProduct,Fin.sum_univ_three]

theorem QuadricConicFrame.testAxis_free (V : QuadricConicFrame M B) (d : Vec k 3) (v : Vec k 6) (p : Vec k 3)
    (sweep : V.freeSweep v p) (nz : Fin.tail (V.coordinates p)≠0) (test : d ⬝ᵥ veronese (Fin.tail (V.coordinates p))=0) :
    (V.testAxis d).val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B (V.testAxis d))=0 := by
  obtain ⟨a,eq⟩ := (quadricConic_fullLine_iff (V.frequency v) _ nz).mp sweep
  refine ⟨?_,(V.testAxis_eval d p).trans test⟩
  have value : (V.testAxis d).val ⬝ᵥ v=d ⬝ᵥ V.frequency v := by
    change (d 0 • (V.axes 0).val+d 1 • (V.axes 1).val+d 2 • (V.axes 2).val) ⬝ᵥ v=_
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact (Fin.sum_univ_three (fun i ↦ d i*V.frequency v i)).symm
  rw [value,eq,dotProduct_smul,test,smul_zero]

theorem QuadricConicFrame.testAxis_ne (V : QuadricConicFrame M B) (d : Vec k 3) (some : ∃ r,d ⬝ᵥ veronese r≠0) :
    V.testAxis d≠0 := by
  rintro z
  obtain ⟨r,live⟩ := some
  have h := V.testAxis_eval d (V.coordinates.symm (Fin.cons 0 r))
  rw [z,map_zero,map_zero,V.coordinates.apply_symm_apply,Fin.tail_cons] at h
  exact live h.symm

theorem quadricConic_binaryFormCoefficients (G : Vec k 2 →ₗ[k] Vec k 2 →ₗ[k] k) :
    ∃ d : Vec k 3,∀ r : Vec k 2,G r r=d ⬝ᵥ veronese r := by
  let e : Vec k 2 := ![1,0]
  let f : Vec k 2 := ![0,1]
  refine ⟨![G e e,G e f+G f e,G f f],?_⟩
  intro r
  have rep : r=r 0 • e+r 1 • f := by funext i;fin_cases i <;> simp [e,f]
  conv_lhs => rw [rep]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    dotProduct,Fin.sum_univ_three,veronese,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change _=G e e*r 0^2+(G e f+G f e)*(r 0*r 1)+G f f*r 1^2
  ring

end DimensionGrowth
