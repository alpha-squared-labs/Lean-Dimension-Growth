/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Restore the actual complementary weight on a bounded affine graph
by completing it in its own original coordinates at the same prime. -/

public noncomputable section
open NumberField Module Matrix
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- A sheared tail weight can be retained when all linear twists of the
head sum are bounded by X. The physical graph and the tail support are
in the indicated box, so equality modulo J implies equality over O_K. -/
theorem boundedGraph_weightedSum (K : Type) [Field K] [NumberField K] (s : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) :
    ∃ C ≥ (0:ℝ), ∀ (J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)] (_good : J≠⊥),
      ∀ (B t : ℝ) (ht : 0<t), 1≤B → B≤(J.absNorm:ℝ) → t^(finrank ℚ K)=B →
      letI := Ideal.Quotient.field J
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (m : ℕ) (A X : ℝ), 1≤A → 0≤X →
      2^(finrank ℚ K)*(A*B)<(J.absNorm:ℝ) →
      ∀ (h : Vec (𝓞 K) s) (head : Vec (𝓞 K) m → ℂ), (Function.support head).Finite →
      ∀ (point : Vec (𝓞 K) m → Vec (𝓞 K) s) (offset : Vec (𝓞 K ⧸ J) s)
        (L : Vec (𝓞 K ⧸ J) m →ₗ[𝓞 K ⧸ J] Vec (𝓞 K ⧸ J) s),
        let red := Ideal.Quotient.mk J
        (∀ x,red ∘ point x = offset+L (red ∘ x)) →
        (∀ x,head x≠0 → ∀ i,integralWidth (point x i:K) (A*B)) →
        (∀ z,shiftProduct b w t ht h z≠0 → ∀ i,integralWidth (z i:K) (A*B)) →
        (∀ l : Vec (𝓞 K ⧸ J) m, ‖∑' x,head x*ψ (dot l (red ∘ x))‖≤X) →
        ‖∑' x,head x*shiftProduct b w t ht h (point x)‖ ≤ C*X := by
  obtain ⟨c,cp,complete⟩ := incompleteSum_of_completeFT s b w
  refine ⟨c,cp,?_⟩
  intro J _ _ good B t ht bo bq vol
  let _ := Ideal.Quotient.field J
  intro ψ nontriv m A X ao xp room h head finite point offset L red reduced within tail twists
  let k := 𝓞 K ⧸ J
  let S := finite.toFinset
  have sx (x : Vec (𝓞 K) m) : x∈S ↔ head x≠0 := finite.mem_toFinset
  let W := shiftProduct b w t ht h
  let G (y : Vec k s) := ∑ x∈S,if red ∘ point x = y then head x else 0
  have push (test : Vec k s → ℂ) :
      ∑ y : Vec k s,G y*test y = ∑ x∈S,head x*test (red ∘ point x) := by
    simp only [G,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [ite_mul]
  have ft (v : Vec k s) : ‖singleFT ψ G v‖≤X := by
    let D := (dotProductEquiv k (Fin s) v).comp L
    let l := (dotProductEquiv k (Fin m)).symm D
    have linear (y : Vec k m) : dot v (L y)=dot l y := by
      change D y=(dotProductEquiv k (Fin m) l) y
      rw [LinearEquiv.apply_symm_apply]
    have phase (x : Vec (𝓞 K) m) :
        ψ (dot v (red ∘ point x))=ψ (dot v offset)*ψ (dot l (red ∘ x)) := by
      rw [reduced]
      change ψ (v ⬝ᵥ (offset+L (red ∘ x)))=_
      rw [dotProduct_add,AddChar.map_add_eq_mul]
      exact congrArg (_*·) (congrArg ψ (linear _))
    have identity : singleFT ψ G v = ψ (dot v offset)*∑' x,head x*ψ (dot l (red ∘ x)) := by
      rw [singleFT,push,tsum_eq_sum (s:=S),Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro x _
        rw [phase]; ring
      · intro x hx
        rw [not_not.mp (mt (sx x).mpr hx),zero_mul]
    rw [identity,norm_mul,AddChar.norm_apply,one_mul]
    exact twists l
  obtain ⟨T,grid,_⟩ := cutoffGrid (K:=K) s bo ao
  have inj (x : Vec (𝓞 K) m) (hx : x∈S) (z : Vec (𝓞 K) s) (hz : z∈T)
      (he : red ∘ point x=red ∘ z) : point x=z := by
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0
        (mul_nonneg (zero_le_one.trans ao) (zero_le_one.trans bo))
        (by rw [Ideal.isCoprime_iff_sup_eq,top_sup_eq]) (by simpa using room)
    · exact ⟨Submodule.mem_top,(within x ((sx x).mp hx)) i⟩
    · exact ⟨Submodule.mem_top,(grid z).mp hz i⟩
    · exact congrFun he i
  have exterior (z : Vec (𝓞 K) s) (out : z∉T) : W z=0 := by
    by_contra nz
    exact out ((grid z).mpr (tail z nz))
  have original : (∑' z,W z*G (red ∘ z)) = ∑' x,head x*W (point x) := by
    rw [tsum_eq_sum (s:=T) (fun z out ↦ by rw [exterior z out,zero_mul]),
      tsum_eq_sum (s:=S) (fun x out ↦ by rw [not_not.mp (mt (sx x).mpr out),zero_mul])]
    simp only [G,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    have same (z : Vec (𝓞 K) s) (hz : z∈T) : red ∘ point x=red ∘ z ↔ z=point x :=
      ⟨fun hit ↦ (inj x hx z hz hit).symm,fun eq ↦ eq ▸ rfl⟩
    calc
      _ = ∑ z∈T,if z=point x then W z*head x else 0 := Finset.sum_congr rfl fun z hz ↦ by
        by_cases hit : z=point x
        · simp [hit]
        · simp [hit,mt (same z hz).mp hit]
      _ = _ := by
        by_cases inside : point x∈T
        · simp [inside,mul_comm]
        · simp [inside,exterior _ inside]
  rw [←original]
  exact (complete J good B t ht bo bq vol ψ G X h nontriv xp ft).2

end DimensionGrowth
