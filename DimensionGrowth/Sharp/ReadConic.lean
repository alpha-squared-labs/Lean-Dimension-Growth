/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowParameters
public import DimensionGrowth.Sharp.ChowLift
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n r δ d : ℕ}

theorem indexGrid : ∃ r : ℕ, Nonempty (Fin (r+1) ≃ ConicTestGrid) := by
  let r := Fintype.card ConicTestGrid - 1
  have h : 0 < Fintype.card ConicTestGrid := Fintype.card_pos
  exact ⟨r,⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold r; omega)⟩⟩

def represented (e : Fin (r+1) ≃ ConicTestGrid) (p : Point K (r+1)) (C : PlaneCurve (Alg K)) :=
  ∃ a : Alg K, a ≠ 0 ∧ extendVec (algebraMap K (Alg K)) p.rep = a • C.grid e

def readConic (e : Fin (r+1) ≃ ConicTestGrid) (p : Point K (r+1)) :=
  {x | ∃ C : PlaneCurve (Alg K), represented e p C ∧ x ∈ C.pts}

theorem readOfRep {e : Fin (r+1) ≃ ConicTestGrid} {p : Point K (r+1)} {C : PlaneCurve (Alg K)}
    (h : represented e p C) : readConic e p = C.pts := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨C,h,hx⟩
  obtain ⟨a,na,ea⟩ := h
  rintro x ⟨D,⟨b,nb,eb⟩,hx⟩
  have eq : D.grid e = (b⁻¹*a) • C.grid e := by
    rw [← smul_smul,← ea,eb,inv_smul_smul₀ nb]
  rwa [← D.gridRecover C (mul_ne_zero (inv_ne_zero nb) na) eq]

theorem pointOfSignal {e : Fin (r+1) ≃ ConicTestGrid}
    {v : Vec K (r+1)} {C : PlaneCurve (Alg K)} {a : Alg K} (na : a ≠ 0)
    (h : extendVec (algebraMap K (Alg K)) v = a • C.grid e) :
    ∃ p : Point K (r+1), p.mulHeight = Height.mulHeight v ∧ represented e p C := by
  let ι := algebraMap K (Alg K)
  have nv : v ≠ 0 := by
    rintro rfl
    have z : extendVec ι (0 : Vec K (r+1)) = 0 := funext fun _ ↦ ι.map_zero
    exact smul_ne_zero na (C.gridNZ e) (h.symm.trans z)
  let p := Projectivization.mk K v nv
  obtain ⟨c,scale⟩ := Projectivization.exists_smul_eq_mk_rep K v nv
  refine ⟨p,Projectivization.mulHeight_mk nv,ι c*a,mul_ne_zero ((map_ne_zero ι).mpr c.ne_zero) na,?_⟩
  rw [←smul_smul,←h]
  change extendVec ι p.rep = _
  change (c:K) • v = p.rep at scale
  rw [← scale]
  funext i
  exact ι.map_mul _ _

theorem inParams {e : Fin (r+1) ≃ ConicTestGrid} {p : Point K (r+1)} {C : PlaneCurve (Alg K)}
    {F P : Poly (Alg K) 4} (h : represented e p C)
    (on : ∀ z ∈ C.pts, eval z F = 0) (out : C.pts ∉ familyCut F P) :
    p ∈ validParams K F P e := by
  obtain ⟨a,ne,eq⟩ := h
  have notall : ¬ ∀ z ∈ C.pts, eval z P = 0 := fun bad ↦ out ⟨⟨⟨C,rfl⟩,on⟩,bad⟩
  push Not at notall
  obtain ⟨x,hx,nz⟩ := notall
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
  exact ⟨i,Or.inr ⟨(map_ne_zero (algebraMap K (Alg K))).mpr hi,x,nz,C,hx,on,a,ne,eq⟩⟩

end DimensionGrowth.SharpTest

