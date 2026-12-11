/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourProjectedLevels

/-! The remaining projection in the count for a maximal linear singular component omits precisely the radical
coordinate of a ternary rank-two conic. In the two mixed factors the
first normal coordinate stays visible. -/
public noncomputable section
open Module Matrix Submodule
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K] [NeZero (2:K)]

private theorem radicalCoordinates (A : Mat K 3) (sym : A.IsSymm) (d : Vec K 5)
    (dead : relationPolar A d=0) :
    d 0=0 ∧ d 1=0 ∧ A*ᵥFin.tail (Fin.tail d)=0 := by
  let z := Fin.tail (Fin.tail d)
  have stop (v : Vec K 5) : relationPolar A d v=0 := DFunLike.congr_fun dead v
  have null : dot z (0 : Vec K 3)=0 := dotProduct_zero _
  have d₁ : d 1=0 := by
    let v : Vec K 5 := Fin.cons 1 (0 : Vec K 4)
    have h := stop v
    change 1*d 1+d 0*0-2*dot z (A*ᵥFin.tail (Fin.tail v))=0 at h
    simpa only [show Fin.tail (Fin.tail v)=0 from rfl,mulVec_zero,null,mul_zero,one_mul,add_zero,sub_zero] using h
  have d₀ : d 0=0 := by
    let v : Vec K 5 := Fin.cons 0 (Fin.cons 1 (0 : Vec K 3) : Vec K 4)
    have h := stop v
    change 0*d 1+d 0*1-2*dot z (A*ᵥFin.tail (Fin.tail v))=0 at h
    simpa only [show Fin.tail (Fin.tail v)=0 from rfl,mulVec_zero,null,mul_zero,mul_one,zero_mul,zero_add,sub_zero] using h
  have test (w : Vec K 3) : w ⬝ᵥ (A*ᵥz)=0 := by
    let v : Vec K 5 := Fin.cons 0 (Fin.cons 0 w : Vec K 4)
    have h := stop v
    change 0*d 1+d 0*0-2*(z ⬝ᵥ (A*ᵥw))=0 at h
    rw [zero_mul,mul_zero,add_zero,zero_sub,neg_eq_zero,sym.dotProduct_mulVec_comm] at h
    exact (mul_eq_zero.mp h).resolve_left (NeZero.ne _)
  exact ⟨d₀,d₁,funext fun i ↦ (single_one_dotProduct i _).symm.trans (test (Pi.single i 1))⟩

/-- For the projection direction with zero image polar, the marked
ternary conic has rank two and its radical generates precisely the
missing mixed coordinate. -/
theorem radicalProjection (A : Mat K 3) (sym : A.IsSymm) (rank : 2≤A.rank) (d : Vec K 5)
    (nd : d≠0) (dead : relationPolar A d=0) :
    ∃ z : Vec K 3,z≠0 ∧ d=Fin.cons 0 (Fin.cons 0 z : Vec K 4) ∧
      A.rank=2 ∧ A.mulVecLin.ker=K ∙ z := by
  obtain ⟨d₀,d₁,rad⟩ := radicalCoordinates A sym d dead
  let z := Fin.tail (Fin.tail d)
  have last : Fin.cons 0 z=Fin.tail d := by
    have first : (Fin.tail d) 0=0 := d₁
    exact first ▸ Fin.cons_self_tail (Fin.tail d)
  have shape : d=Fin.cons 0 (Fin.cons 0 z : Vec K 4) := by
    rw [last,←d₀,Fin.cons_self_tail]
  have nz : z≠0 := by
    intro zero
    apply nd
    rw [shape,zero]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  have sub : K ∙ z≤A.mulVecLin.ker := (Submodule.span_singleton_le_iff_mem ..).mpr rad
  have one := Submodule.finrank_mono sub
  rw [finrank_span_singleton nz] at one
  have total := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at total
  have rk : A.rank=2 := by omega
  have nul : finrank K A.mulVecLin.ker=1 := by omega
  refine ⟨z,nz,shape,rk,(Submodule.eq_of_le_of_finrank_le sub ?_).symm⟩
  rw [nul,finrank_span_singleton nz]

end DimensionGrowth.PlaneConicFour
