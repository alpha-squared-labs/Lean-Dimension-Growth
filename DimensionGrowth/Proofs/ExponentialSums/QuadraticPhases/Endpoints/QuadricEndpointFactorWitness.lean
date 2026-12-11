/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorTests

/-! Every genuine exceptional normal occurs on one of the integer charts,
with its original coordinates and its prescribed pivot. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.EndpointFactorFrame

theorem ofFlag {K : Type} [Field K] [CharZero K] {n s : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S H 4) (size : finrank (Alg K) S = s)
    (seven : s = 7) (w : Vec (Alg K) n) (i : Fin n) (pivot : w i = 1)
    (factor : ∀ a ∈ A, ∀ x : Vec (Alg K) n, w ⬝ᵥ x = 0 → eval x (polar (geometric F) a) = 0) :
    ∃ (c : Chart n s) (z : Slots n s → Alg K), normal z = w ∧
      (∀ t, test (geometric F) c i z t = 0) ∧ nonvanish c z ≠ 0 := by
  obtain ⟨j,y,M,Q,tests,mr,rk,ker,span⟩ := flagFrame_of_normalFlag_withSpan (hom.map _) flag size
  let G := Mᵀ * Q * M
  obtain ⟨B,br,null⟩ := basis_of_rank M Q (by rw [rk,seven])
  let N := M*B
  have s' := present mr br null (by rw [rk,seven])
  have ⟨_,f⟩ := flagFrame_to_normalFlag (geometric F) (hom.map _) M Q y tests mr.ge
  have nf : normalFlag (geometric F) (restrictedMatrixRadical Q S) S H 4 := by simpa only [ker,span,rk] using f
  obtain ⟨j₀,common⟩ := normalFlags_commonTransverseMatrix F hom H flag.2.2.1
  have commonA : restrictedMatrixRadical Q S = A := (common _ _ _ nf).trans (common _ _ _ flag).symm
  have allA : N.mulVecLin.range = A := by rw [show N = _ from rfl,s',span,commonA]
  obtain ⟨u,v,big⟩ := (flagFrame_rank_iff_minor M s).mp mr.ge
  obtain ⟨p,q,small⟩ := (flagFrame_rank_iff_minor G 3).mp (by change 3 ≤ (Mᵀ*Q*M).rank; omega)
  obtain ⟨p',q',large⟩ := (flagFrame_rank_iff_minor G 4).mp rk.ge
  obtain ⟨u',v',three⟩ := (flagFrame_rank_iff_minor B 3).mp br.ge
  let c : Chart n s := (⟨j,(u,v),(p,q)⟩,(p',q'),(u',v'))
  let z := pack (flagFrameTuple y M Q) w B
  obtain ⟨ey,em,eq⟩ := flagFrameTuple_read y M Q
  have readF : frame z = flagFrameTuple y M Q := rfl
  have readB : kernelFrame z = B := rfl
  have readW : normal z = w := rfl
  refine ⟨c,z,readW,?_,?_⟩
  · rintro (t|(_|(⟨a,b⟩|⟨b,g⟩)))
    · apply (flagTestValue_iff _ _ _).mpr
      simpa only [readF,ey,em,eq,c,geometric] using tests
    · simpa only [test,Sum.elim_inr,Sum.elim_inl,readW,sub_eq_zero] using pivot
    · change ((flagBasisEntries (frame z))ᵀ * flagQuadricEntries (frame z) *
        flagBasisEntries (frame z) * kernelFrame z) a b = 0
      rw [readF,em,eq,readB,null];rfl
    · change polarValue _ ((flagBasisEntries (frame z)*kernelFrame z).col b) (projected (normal z) i (fun j ↦ ((g j).val : Alg K))) = 0
      rw [readF,em,readB,readW]
      apply (grid_iff (hom.map _) (N.col b) w i pivot).mpr
      apply factor
      rw [←allA,N.range_mulVecLin]
      exact Submodule.subset_span (Set.mem_range_self b)
  · simp only [nonvanish,flagRankValue,readF,em,eq,readB]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero big small) large) three

end DimensionGrowth.EndpointFactorFrame
