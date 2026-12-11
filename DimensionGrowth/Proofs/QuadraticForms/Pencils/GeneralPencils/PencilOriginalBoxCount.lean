/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilProjectionDivisor
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Count the saturated pencil slice in nine original integral
coordinates. With seven coordinates fixed, a normal value determines
the point. On exceptional parameters one original coordinate suffices
for the free direction, regardless of its slope or height. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem pencilOriginalBoxEstimate_proof (K : Type) [Field K] [NumberField K] : pencilOriginalBoxEstimate K := by
  classical
  intro A hA η hη
  obtain ⟨P,hP,tests⟩ := pencilProjection_divisorTest K A hA
  obtain ⟨c,hc,divisors⟩ := integralFieldDivisors K P η hP hη
  obtain ⟨D,hD,grids⟩ := rectangularFibre_count K 7 3
  let N := max 1 c
  have nu : 1 ≤ N := le_max_left ..
  have cp := zero_lt_one.trans_le hD
  refine ⟨D*N,mul_pos cp (zero_lt_one.trans_le nu),?_⟩
  intro R hR Z sur rows Y t data
  let X := {x ∈ integralBox K 9 R | Z x ∈ pencilSlopeSlice Y t}
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  by_cases nonempty : X.Nonempty
  swap
  · change CardBound X _
    rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  obtain ⟨σ,δ,a,b,nd,hd,ab,_,za,_,zb,free⟩ := pencilProjection_frame Z sur
    (Real.one_le_rpow ru (zero_le_one.trans hA)) rows
  obtain ⟨E,ne,deg,ev,div⟩ := tests R Z Y t hR sur rows data σ δ a b nd hd ab free nonempty
  let π := pencilFreeCoordinates (k := K) σ
  let v := t • a + b
  obtain ⟨j,nj⟩ : ∃ j : Fin 9, v j ≠ 0 := by
    by_contra! zero
    have eq : v = 0 := funext zero
    have val : Z v 1 = 0 := by rw [eq,map_zero]; rfl
    simp [v,map_add,map_smul,za,zb,nd] at val
  let f (x : Vec K 9) : Vec K 8 := Fin.cons (x j) (π x)
  let p (w) := pencilProjection Z δ a b (pencilFreeLift σ w)
  have identity (x) (hx : x ∈ X) (i) : δ*x i = p (π x) i + Z x 1*v i := by
    have slope : Z x 0 = t*Z x 1 := (div_eq_iff hx.2.2.1).mp hx.2.2.2
    rw [show p (π x) = pencilProjection Z δ a b x from (free x).symm,pencilProjection_apply]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v,Pi.add_apply,slope]
    ring
  have recover {x y} (hx : x ∈ X) (hy : y ∈ X) (same : π x = π y) (normal : Z x 1 = Z y 1) : x = y := by
    funext i
    apply mul_left_cancel₀ nd
    rw [identity x hx,identity y hy,same,normal]
  have inject : X.InjOn f := by
    intro x hx y hy eq
    have middle : π x = π y := congrArg Fin.tail eq
    have coord : x j = y j := congrFun eq 0
    apply recover hx hy middle
    apply mul_right_cancel₀ nj
    apply add_left_cancel (a := p (π y) j)
    calc
      _ = δ*x j := by rw [← middle,identity x hx]
      _ = δ*y j := by rw [coord]
      _ = _ := identity y hy j
  let T := fun _ : Fin 8 ↦ R
  let S := f '' X
  have box : S ⊆ rectBox T := by
    rintro _ ⟨x,hx,rfl⟩ i
    cases i using Fin.cases with
    | zero => exact ⟨hx.1.1 j,hx.1.2 j⟩
    | succ h => exact ⟨hx.1.1 _,hx.1.2 _⟩
  let V := N*R^η
  have many := grids S T R V ru (one_le_mul_of_one_le_of_one_le nu (Real.one_le_rpow ru hη.le)) (fun _ ↦ le_rfl)
    box E ne deg (by
    intro w hw nw
    have inside : w ∈ integralBox K 7 R := ⟨fun i ↦ (hw i).1,fun i ↦ (hw i).2⟩
    have bound := divisors R hR (eval w E) nw (ev w inside)
    let fibre := {l : K | Fin.cons l w ∈ S}
    let lift (u : K) : Vec K 9 := if h : Fin.cons u w ∈ S then h.choose else 0
    have spec (u) (hu : u ∈ fibre) : lift u ∈ X ∧ lift u j = u ∧ π (lift u) = w := by
      have h : Fin.cons u w ∈ S := hu
      rw [show lift u = h.choose by simp [lift,h]]
      exact ⟨h.choose_spec.1,congrFun h.choose_spec.2 0,congrArg Fin.tail h.choose_spec.2⟩
    let g (u : K) := Z (lift u) 1
    have maps : Set.MapsTo g fibre {l | l ≠ 0 ∧ HouseBound l (R^P) ∧ IsIntegral ℤ (eval w E/l)} := by
      intro u hu
      obtain ⟨mem,_,same⟩ := spec u hu
      obtain ⟨size,quot⟩ := div (lift u) mem
      exact ⟨mem.2.2.1,size,by simpa only [show pencilFreeCoordinates σ (lift u) = w from same] using quot⟩
    have inj : fibre.InjOn g := by
      intro u hu v hv equ
      obtain ⟨ux,uj,uw⟩ := spec u hu
      obtain ⟨vx,vj,vw⟩ := spec v hv
      exact uj.symm.trans ((congrFun (recover ux vx (uw.trans vw.symm) equ) j).trans vj)
    refine ⟨Set.Finite.of_injOn maps inj bound.1,((Nat.cast_le.mpr
      (Set.ncard_le_ncard_of_injOn g maps inj bound.1)).trans bound.2).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg rp.le _))
  have maps : Set.MapsTo f X S := fun x hx ↦ ⟨x,hx,rfl⟩
  refine ⟨Set.Finite.of_injOn maps inject many.1,((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn f maps inject many.1)).trans many.2).trans_eq ?_⟩
  simp only [T,Fin.prod_const,V,Real.rpow_add rp,Real.rpow_ofNat]
  field_simp

theorem fourCoordinateDivisorEstimate_proof (K : Type) [Field K] [NumberField K] : fourCoordinateDivisorEstimate K :=
  fourCoordinateDivisorEstimate_of_originalBox (pencilOriginalBoxEstimate_proof K)

end DimensionGrowth
