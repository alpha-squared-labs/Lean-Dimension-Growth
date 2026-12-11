/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRadicalWitness
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilTangentRadical
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRadicalTrace
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeNonvertex
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree

/-! The active normal derivatives used in the regular quotient count in eight effective variables. Testing a
maximal-rank member at height O(J_A) suffices for the final exponents.
In the rank-one case the relative position of its kernel and the
distinguished hyperplane determines which height is bounded. -/

public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

private theorem activePolar_kernelBound (K : Type) [Field K] [NumberField K] (n j r : ℕ)
    (hn : 0<n) (hj : 0<j) (hr : 0<r) :
    ∃ D≥(1:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      finrank K A=j → A≤pencilTangentRadical F S → (∃ u∈A, r≤(hessian F u).rank) →
      (∀ u∈A, (hessian F u).rank≤r) →
      ∃ L : Submodule K (Vec K n), S≤L ∧ finrank K L+r=n ∧
        planeHeight L^2≤D*(coeffHeight F*planeHeight A)^r := by
  obtain ⟨c,hc,find⟩ := shortHessian_rankWitness K n j r hj hr
  obtain ⟨p,hp,polarSize⟩ := cubicPolar_coefficientHeight K n hn
  obtain ⟨e,he,quadSize⟩ := quadratic_kernelHeight K n r hr
  let m := max 1 p*c
  have hm : 1≤m := one_le_mul_of_one_le_of_one_le (le_max_left ..) hc
  refine ⟨e*m^r,one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hm),?_⟩
  intro F S A hom dim rad existsRank upper
  obtain ⟨u,hu,high,small⟩ := find F A hom dim existsRank
  let Q := polar F u
  let M := hessian F u
  have qr : quadricHessian K n Q=M := cubicHessianMap_apply hom u
  have hmax := high.antisymm' (upper u hu)
  have nul := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,show M.rank=r from hmax,Nat.add_comm] at nul
  refine ⟨M.mulVecLin.ker,fun x hx ↦ (cubicHessian_mul_swap hom u x).trans
    (((mem_pencilTangentRadical ..).mp (rad hu)).2 x hx),nul,?_⟩
  have hQ : coeffHeight Q≤m*(coeffHeight F*planeHeight A) := calc
    _ ≤ p*coeffHeight F*mulHeight u := polarSize F u hom
    _ ≤ max 1 p*coeffHeight F*(c*planeHeight A) := mul_le_mul (mul_le_mul_of_nonneg_right
      (le_max_right ..) (mulHeight_pos _).le) small (mulHeight_pos _).le
      (mul_nonneg (zero_le_one.trans (le_max_left ..)) (mulHeight_pos _).le)
    _ = _ := by dsimp only [m]; ring
  have cost := quadSize Q (cubicPolar_homogeneous hom u) (qr ▸ hmax)
  rw [qr] at cost
  exact cost.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeight_pos _).le hQ r)
    (zero_le_one.trans he)).trans_eq (by rw [mul_pow,mul_assoc]))

/-- The three alternatives needed for the height of the final
difference space. In quotient rank four only the first can occur. -/
theorem sixActive_polarHeightAlternatives (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (large : 10≤n) (size : b=4 ∨ b=5) :
    ∃ D≥(1:ℝ), ∀ (F : Poly K n) (S A H : Submodule K (Vec K n)), F.IsHomogeneous 3 → effective F=8 →
      finrank K S+2=n → finrank K A+b=finrank K S → A≤pencilTangentRadical F S →
      S≤H → finrank K H+1=n →
      planeHeight S≤D*coeffHeight F*planeHeight A ∨ b=5 ∧
        (planeHeight H^2≤D*coeffHeight F*planeHeight A ∨
         planeHeight S^2≤D*coeffHeight F*planeHeight A*planeHeight H^2) := by
  let j := n-(b+2)
  have pos : 0<j := by dsimp [j]; omega
  obtain ⟨c,hc,one⟩ := activePolar_kernelBound K n j 1 (by omega) pos (by decide)
  obtain ⟨d,hd,two⟩ := activePolar_kernelBound K n j 2 (by omega) pos (by decide)
  let q := ((2*n).factorial:ℝ)^finrank ℚ K
  have hq : 1≤q := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)
  let D := max d (q^2*c)
  have dc : c≤D := (le_mul_of_one_le_left (zero_le_one.trans hc) (one_le_pow₀ hq)).trans (le_max_right ..)
  refine ⟨D,hd.trans (le_max_left ..),?_⟩
  intro F S A H hom eff sd ad rad sh dh
  have dim : finrank K A=j := by dsimp [j]; omega
  have cap (u : Vec K n) (hu : u∈A) : (hessian F u).rank≤2 := by
    have sub : S≤(hessian F u).mulVecLin.ker := fun x hx ↦ (cubicHessian_mul_swap hom u x).trans
      (((mem_pencilTangentRadical ..).mp (rad hu)).2 x hx)
    have rr := (hessian F u).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at rr
    have cap_of_nullity {r d f N : ℕ} (rank : r+f=N) (subspace : d≤f) (size : d+2=N) : r≤2 := by omega
    exact cap_of_nullity rr (Submodule.finrank_mono sub) sd
  let T := coeffHeight F*planeHeight A
  have tp : 0≤T := mul_nonneg (mulHeight_pos _).le (mulHeight_pos _).le
  by_cases high : ∃ u∈A, 2≤(hessian F u).rank
  · obtain ⟨L,sub,ld,cost⟩ := two F S A hom dim rad high cap
    have eq : S=L := Submodule.eq_of_le_of_finrank_le sub (by omega)
    rw [←eq] at cost
    have budget : d*T^2≤(D*T)^2 := by
      rw [mul_pow D T]
      exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans
        (le_self_pow₀ (hd.trans (le_max_left ..)) (by decide : 2≠0))) (sq_nonneg T)
    exact Or.inl ((le_of_pow_le_pow_left₀ (by decide : 2≠0)
      (mul_nonneg (zero_le_one.trans (hd.trans (le_max_left ..))) tp) (cost.trans budget)).trans_eq (mul_assoc ..).symm)
  have five : b=5 := size.resolve_left fun four ↦ high (normalFlag_radical_rankTwo hom A (by omega))
  have active : ∃ u∈A, 1≤(hessian F u).rank := by
    by_contra! none
    have sub : A≤kernelSpace F := fun u hu ↦ Submodule.subset_span
      ((cubicHessianRank_zero_iff_vertex F hom u).mp (by have h := none u hu; omega))
    have de := Submodule.finrank_mono sub
    have ve : effective F+finrank K (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]; exact (vertex_kernel_rank F).2
    omega
  obtain ⟨L,sl,ld,cost⟩ := one F S A hom dim rad active (fun u hu ↦ by
    have h : ¬2≤(hessian F u).rank := fun hh ↦ high ⟨u,hu,hh⟩
    omega)
  rw [pow_one] at cost
  refine Or.inr ⟨five,?_⟩
  by_cases same : L=H
  · rw [←same]
    exact Or.inl (cost.trans ((mul_le_mul_of_nonneg_right dc tp).trans_eq (mul_assoc ..).symm))
  have inf : S=L ⊓ H := Submodule.eq_of_le_of_finrank_le (le_inf sl sh) (by
    have ne : L ⊓ H≠L := fun h ↦ same (Submodule.eq_of_le_of_finrank_le (inf_eq_left.mp h) (by omega))
    have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left : L ⊓ H≤L) ne)
    omega)
  have plane := planeHeight_inf_mul_sup L H
  rw [←inf] at plane
  have bound := (le_mul_of_one_le_right (mulHeight_pos _).le (one_le_mulHeight _)).trans plane
  have squared := pow_le_pow_left₀ (show 0≤planeHeight S from (mulHeight_pos _).le) bound 2
  refine Or.inr (squared.trans ?_)
  change (q*(planeHeight L*planeHeight H))^2≤_
  calc
    _ = q^2*planeHeight L^2*planeHeight H^2 := by ring
    _ ≤ q^2*(c*T)*planeHeight H^2 := by gcongr
    _ = (q^2*c)*T*planeHeight H^2 := by ring
    _ ≤ D*coeffHeight F*planeHeight A*planeHeight H^2 := by
      rw [mul_assoc D]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) tp) (sq_nonneg _)

end DimensionGrowth
