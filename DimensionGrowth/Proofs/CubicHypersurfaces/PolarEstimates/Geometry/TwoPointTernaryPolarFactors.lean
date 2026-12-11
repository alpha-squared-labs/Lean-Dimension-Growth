/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareTwoPointPolars

/-! A linear space of singular ternary quadrics with two marked rational
zeros has a common ground-field linear factor, including pencils. -/
public noncomputable section
open Matrix Module
namespace DimensionGrowth

private theorem twoPoint_singularCoefficients {k : Type} [Field k] [CharZero k]
    (V : Submodule k (Vec k 4))
    (sing : ∀ v∈V, v 0*(2*v 1*v 2-v 0*v 3)=0) :
    ∃ l : Vec k 3 →ₗ[k] k, l≠0 ∧ ∀ v∈V, ∀ x, l x=0 →
      2*v 0*x 0*x 2+2*v 1*x 0*x 1+2*v 2*x 1*x 2+v 3*x 1^2=0 := by
  let c (i : Fin 3) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) i
  by_cases zero : ∀ v∈V,v 0=0
  · refine ⟨c 1,fun h ↦ one_ne_zero (show (1:k)=0 from by simpa [c] using DFunLike.congr_fun h (Pi.single 1 1)),?_⟩
    intro v hv x hx
    change x 1=0 at hx
    simp [hx,zero v hv]
  push Not at zero
  obtain ⟨a,ha,na⟩ := zero
  let q (v : Vec k 4) := 2*v 1*v 2-v 0*v 3
  have all (v) (hv : v∈V) : q v=0 := by
    by_cases nz : v 0≠0
    · exact (mul_eq_zero.mp (sing v hv)).resolve_left nz
    have z := not_ne_iff.mp nz
    have plus := (mul_eq_zero.mp (sing (a+v) (V.add_mem ha hv))).resolve_left (by simpa [z] using na)
    have minus := (mul_eq_zero.mp (sing (a-v) (V.sub_mem ha hv))).resolve_left (by simpa [z] using na)
    simp only [Pi.add_apply,Pi.sub_apply] at plus minus
    dsimp [q]
    linear_combination (plus+minus)/2-(mul_eq_zero.mp (sing a ha)).resolve_left na
  have cross (v) (hv : v∈V) :
      2*(a 1*v 2+v 1*a 2)-a 0*v 3-v 0*a 3=0 := by
    have sum := all (a+v) (V.add_mem ha hv)
    simp only [q,Pi.add_apply] at sum
    linear_combination sum-all a ha-all v hv
  let p (i : Fin 4) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) i
  let f (i : Fin 4) := a 0 • p i-a i • p 0
  have cover : (V : Set (Vec k 4))⊆((f 1).ker : Set _)∪((f 2).ker : Set _) := by
    intro v hv
    change a 0*v 1-a 1*v 0=0 ∨ a 0*v 2-a 2*v 0=0
    apply mul_eq_zero.mp
    linear_combination (a 0)^2/2*(all v hv)+(v 0)^2/2*(all a ha)-(v 0)*(a 0)/2*cross v hv
  rcases AddSubgroupClass.subset_union.mp cover with left | right
  · refine ⟨a 0 • c 2+a 1 • c 1,fun h ↦ na (by simpa [c] using DFunLike.congr_fun h (Pi.single 2 1)),?_⟩
    intro v hv x hx
    change a 0*x 2+a 1*x 1=0 at hx
    have b : a 0*v 1-a 1*v 0=0 := left hv
    have d : a 0*v 3-2*a 1*v 2=0 := by
      apply mul_left_cancel₀ na
      rw [mul_zero]
      linear_combination -a 0*cross v hv+2*a 2*b+v 0*(all a ha)
    apply mul_left_cancel₀ na
    rw [mul_zero]
    linear_combination (2*v 0*x 0+2*v 2*x 1)*hx+2*x 0*x 1*b+(x 1)^2*d
  · refine ⟨a 0 • c 0+a 2 • c 1,fun h ↦ na (by simpa [c] using DFunLike.congr_fun h (Pi.single 0 1)),?_⟩
    intro v hv x hx
    change a 0*x 0+a 2*x 1=0 at hx
    have b : a 0*v 2-a 2*v 0=0 := right hv
    have d : a 0*v 3-2*a 2*v 1=0 := by
      apply mul_left_cancel₀ na
      rw [mul_zero]
      linear_combination -a 0*cross v hv+2*a 1*b+v 0*(all a ha)
    apply mul_left_cancel₀ na
    rw [mul_zero]
    linear_combination (2*v 0*x 2+2*v 1*x 1)*hx+2*x 2*x 1*b+(x 1)^2*d

/-- The determinant locus in the four coefficients is proper.
On its linear component the middle coordinate is a factor; on its
quadratic component one of the two binary factors is fixed. -/
theorem twoPoint_singularTernary_factor {k : Type} [Field k] [CharZero k]
    (W : Submodule k (Mat k 3)) (sym : ∀ M∈W,M.IsSymm)
    (ends : ∀ M∈W,M 0 0=0 ∧ M 2 2=0) (sing : ∀ M∈W,M.det=0) :
    finrank k W≤3 ∧ ∃ l : Vec k 3 →ₗ[k] k, l≠0 ∧
      ∀ M∈W, ∀ x,l x=0 → x ⬝ᵥ (M *ᵥ x)=0 := by
  let e (i j : Fin 3) := Matrix.entryLinearMap k k i j
  let L : Mat k 3 →ₗ[k] Vec k 4 := LinearMap.pi ![e 0 2,e 0 1,e 1 2,e 1 1]
  let f := L.comp W.subtype
  have v (M : Mat k 3) : L M=![M 0 2,M 0 1,M 1 2,M 1 1] := by
    funext j
    fin_cases j <;> rfl
  have inj : Function.Injective f := by
    intro M N eq
    change L M.val=L N.val at eq
    rw [v,v] at eq
    have a := congrFun eq 0
    have b := congrFun eq 1
    have c := congrFun eq 2
    have d := congrFun eq 3
    dsimp at a b c d
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | assumption
      | exact (ends _ M.property).1.trans (ends _ N.property).1.symm
      | exact (ends _ M.property).2.trans (ends _ N.property).2.symm
      | rw [(sym _ M.property).apply,(sym _ N.property).apply]; assumption
  have det (a) (ha : a∈f.range) : a 0*(2*a 1*a 2-a 0*a 3)=0 := by
    obtain ⟨M,rfl⟩ := ha
    change (L M.val) 0*(2*(L M.val) 1*(L M.val) 2-(L M.val) 0*(L M.val) 3)=0
    rw [v]
    have z := sing _ M.property
    rw [det_fin_three,(ends _ M.property).1,(ends _ M.property).2,
      (sym _ M.property).apply 0 1,(sym _ M.property).apply 0 2,(sym _ M.property).apply 1 2] at z
    dsimp
    linear_combination z
  have proper : f.range≠⊤ := by
    intro h
    have z := det ![1,0,0,1] (h ▸ Submodule.mem_top)
    norm_num at z
  have cap := Submodule.finrank_lt_finrank_of_lt proper.lt_top
  rw [LinearMap.finrank_range_of_inj inj,finrank_top,finrank_fin_fun] at cap
  obtain ⟨l,nl,factor⟩ := twoPoint_singularCoefficients f.range det
  refine ⟨by omega,l,nl,?_⟩
  intro M hM x hx
  have z := factor _ (f.mem_range_self ⟨M,hM⟩) x hx
  change 2*(L M) 0*x 0*x 2+2*(L M) 1*x 0*x 1+2*(L M) 2*x 1*x 2+(L M) 3*x 1^2=0 at z
  rw [v] at z
  dsimp at z
  simp only [dotProduct,mulVec,Fin.sum_univ_three,(ends M hM).1,(ends M hM).2,
    (sym M hM).apply 0 1,(sym M hM).apply 0 2,(sym M hM).apply 1 2]
  linear_combination z

end DimensionGrowth
