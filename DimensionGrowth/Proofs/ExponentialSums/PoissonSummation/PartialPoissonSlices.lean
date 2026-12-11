/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Partial trace-dual completion in an arbitrary block of original
integral coordinates, with both endpoint weights at their actual shift. -/

public noncomputable section
open NumberField
open scoped SchwartzMap Classical
namespace DimensionGrowth

theorem shiftProduct_append {K : Type} [Field K] {r m s : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (w : 𝓢(ℝ,ℂ)) (t : ℝ) (ht : 0<t) (h : Vec (𝓞 K) (m+s)) (x : Vec (𝓞 K) m) (z : Vec (𝓞 K) s) :
    shiftProduct b w t ht h (Fin.append x z)=
      shiftProduct b w t ht (front h) x*shiftProduct b w t ht (back h) z := by
  simp [shiftProduct,Fin.prod_univ_add,front,back,-Fin.natAdd_eq_addNat]

/-- If all m-variable Fourier transforms of the actual residue function
have norm at most M, complete exactly these m variables by Poisson. The
other s variables cost B^s. Constants are independent of the residue
function, prime ideal, frequency and displacement. -/
theorem partialPoisson_of_completeSlices (K : Type) [Field K] [NumberField K] (m s : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (0:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q≠⊥)
      (B t : ℝ) (ht : 0<t), 1≤B → B≤(Q.absNorm:ℝ) → t^(Module.finrank ℚ K)=B →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → ∀ (g : Vec (𝓞 K ⧸ Q) (m+s) → ℂ) (M : ℝ),
        0≤M → (∀ (z : Vec (𝓞 K ⧸ Q) s) (v : Vec (𝓞 K ⧸ Q) m),
          ‖singleFT ψ (fun x ↦ g (Fin.append x z)) v‖≤M) →
        ∀ h : Vec (𝓞 K) (m+s),
        (∀ x : Vec (𝓞 K) m, shiftProduct b w t ht (front h) x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
        (∀ z : Vec (𝓞 K) s, ‖shiftProduct b w t ht (back h) z‖≤1 ∧
          (shiftProduct b w t ht (back h) z≠0 → ∀ i,integralWidth (z i:K) (A*B))) →
        let term := fun x : Vec (𝓞 K) (m+s) ↦ shiftProduct b w t ht h x*g ((Ideal.Quotient.mk Q) ∘ x)
        Summable term ∧ ‖∑' x,term x‖≤C*B^s*M := by
  classical
  obtain ⟨c,cp,complete⟩ := incompleteSum_of_completeFT m b w
  let D := (3^(Module.finrank ℚ K)*A)^s
  have dp : 0≤D := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hA)) _
  refine ⟨D*c,mul_nonneg dp cp,?_⟩
  intro Q _ _ hQ B t ht one big scale
  let _ := Ideal.Quotient.field Q
  intro ψ nontriv g M mp freq h head tail term
  let red := Ideal.Quotient.mk Q
  let U := shiftProduct b w t ht (front h)
  let V := shiftProduct b w t ht (back h)
  let fibre (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) := U x*g (Fin.append (red ∘ x) (red ∘ z))
  have bound (z : Vec (𝓞 K) s) : ‖∑' x,fibre z x‖≤c*M :=
    (complete Q hQ B t ht one big scale ψ (fun x ↦ g (Fin.append x (red ∘ z))) M (front h)
      nontriv mp (freq _)).2
  have factor (x : Vec (𝓞 K) m) (z : Vec (𝓞 K) s) : term (Fin.append x z)=V z*fibre z x := by
    have eq : red ∘ Fin.append x z=Fin.append (red ∘ x) (red ∘ z) := by
      funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    change shiftProduct b w t ht h (Fin.append x z)*g (red ∘ Fin.append x z)=_
    rw [shiftProduct_append,eq]
    change U x*V z*g _=V z*(U x*g _)
    ring
  obtain ⟨J,hJ,_⟩ := cutoffGrid (K:=K) m one hA
  obtain ⟨T,hT,htcard⟩ := cutoffGrid (K:=K) s one hA
  let e := Fin.appendEquiv (α:=𝓞 K) m s
  let grid := (J ×ˢ T).map e.toEmbedding
  have out (y : Vec (𝓞 K) (m+s)) (miss : y∉grid) : term y=0 := by
    by_contra ne
    let x : Vec (𝓞 K) m := front y
    let z : Vec (𝓞 K) s := back y
    have repr : Fin.append x z=y := Fin.append_castAdd_natAdd
    rw [←repr,factor] at ne
    have vz : V z≠0 := left_ne_zero_of_mul ne
    have ux : U x≠0 := left_ne_zero_of_mul (show U x*g _≠0 from right_ne_zero_of_mul ne)
    exact miss (Finset.mem_map.mpr ⟨(x,z),Finset.mem_product.mpr
      ⟨(hJ x).mpr (head x ux),(hT z).mpr ((tail z).2 vz)⟩,repr⟩)
  refine ⟨summable_of_hasFiniteSupport (grid.finite_toSet.subset (fun y hy ↦ by
    by_contra away
    exact hy (out y away))),?_⟩
  have sumEq : (∑' y,term y)=∑ z∈T,V z*∑' x,fibre z x := by
    rw [tsum_eq_sum out]
    simp only [grid,Finset.sum_map,Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    change (∑ x∈J,term (Fin.append x z))=_
    simp_rw [factor]
    rw [←Finset.mul_sum,tsum_eq_sum (s:=J)]
    intro x away
    have vanish : U x=0 := by
      by_contra ne
      exact away ((hJ x).mpr (head x ne))
    simp [fibre,vanish]
  rw [sumEq]
  calc
    _ ≤ ∑ _z∈T,c*M := (norm_sum_le ..).trans <| Finset.sum_le_sum fun z _ ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tail z).1).trans (bound z)
    _ ≤ (D*B^s)*(c*M) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right htcard (mul_nonneg cp mp)
    _ = _ := by ring

end DimensionGrowth
