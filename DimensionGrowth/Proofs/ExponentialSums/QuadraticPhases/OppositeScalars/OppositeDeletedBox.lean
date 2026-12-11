/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletedGrid
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Pull the two deletion counts back to the actual integral box at the
prime of norm comparable to B^σ with σ>1. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

theorem cubicHessian_rank_neg {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (h : Vec k n) : (hessian F (-h)).rank=(hessian F h).rank := by
  rw [show -h=(-1:k) • h by simp,←cubicHessianMap_apply hom,map_smul,cubicHessianMap_apply hom]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

theorem oppositeDeleted_integralAt (σ : ℝ) (largePrime : 1<σ) (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2≤n)
    (A : ℝ) (hA : 1≤A) : ∃ C B₀ : ℝ, 1≤C ∧ ∀ B ≥ B₀, ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^σ)),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ h : Vec (𝓞 K) n,
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let bad := {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) (A*B)) ∧ ¬geomGrid O (red x)}
        CardBound bad (C*B^(n-1)) ∧
          (3≤(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
            CardBound {x ∈ bad | eval (red (x+h)) F=eval (red x) F} (C*B^(n-2))) := by
  obtain ⟨c,cp,grid⟩ := oppositeDeleted_grid n b hn
  let D := (3:ℝ)^finrank ℚ K*A
  have d1 : 1≤D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (sub_pos.mpr largePrime)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K*A)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨c*D^n,B₀,one_le_mul_of_one_le_of_one_le cp (one_le_pow₀ d1),?_⟩
  intro B high Q big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ F hom H O adm h red bad
  obtain ⟨room,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  have ab := one_le_mul_of_one_le_of_one_le hA bo
  have apart : (2:ℝ)^finrank ℚ K*(A*B) < (Q.absNorm:ℝ) := calc
    _ = (2^finrank ℚ K*A)*B := (mul_assoc ..).symm
    _ < B^(σ-1)*B := mul_lt_mul_of_pos_right room bp
    _ = B^σ := by rw [←Real.rpow_add_one bp.ne',sub_add_cancel]
    _ ≤ _ := big.2.2.1
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (A*B)} (D*B) := by
    simpa [D,max_eq_right ab,←mul_assoc] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (A*B) (zero_le_one.trans ab)
  let T := side.1.toFinset
  let L := max 1 T.card
  have tc : (T.card:ℝ)≤D*B := by simpa only [T,←Set.ncard_eq_toFinset_card] using side.2
  have lc : (L:ℝ)≤D*B := by
    dsimp only [L]; rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le d1 bo) tc
  let k := 𝓞 K ⧸ Q
  let ι := algebraMap k (Alg k)
  let z (x : Vec (𝓞 K) n) := extendVec ι (red x)
  let ρ := ι.comp (Ideal.Quotient.mk Q)
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  have inj (x y : Vec (𝓞 K) n) (xbox : ∀ i,integralWidth (x i:K) (A*B))
      (ybox : ∀ i,integralWidth (y i:K) (A*B)) (same : z x=z y) : x=y := by
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) Q 0 (zero_le_one.trans ab)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using apart)
    · exact ⟨Submodule.mem_top,xbox i⟩
    · exact ⟨Submodule.mem_top,ybox i⟩
    · exact ι.injective (congrFun same i)
  have lift (Z : Set (Vec (Alg k) n)) (j : ℕ) (le : j≤n) (bound : CardBound (Z ∩ gridSet G) (c*L^j)) :
      CardBound {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) (A*B)) ∧ z x∈Z} (c*D^n*B^j) := by
    let U := {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) (A*B)) ∧ z x∈Z}
    have maps : Set.MapsTo z U (Z ∩ gridSet G) := fun x hx ↦ ⟨hx.2,fun i ↦
      Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr (hx.1 i))⟩
    have one : Set.InjOn z U := fun x hx y hy eq ↦ inj x y hx.1 hy.1 eq
    refine ⟨Set.Finite.of_injOn maps one bound.1,((Nat.cast_le.mpr
      (Set.ncard_le_ncard_of_injOn z maps one bound.1)).trans bound.2).trans ?_⟩
    calc c*(L:ℝ)^j ≤ c*(D*B)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lc _) (zero_le_one.trans cp)
         _ ≤ c*D^n*B^j := by
           rw [mul_pow,←mul_assoc]
           gcongr
  have result := grid k (geometric F) (hom.map ι) H O adm (z h) G L (le_max_left ..)
    (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  refine ⟨lift _ _ (Nat.sub_le ..) result.1,?_⟩
  intro rank
  apply (lift _ _ (Nat.sub_le ..) (result.2 rank)).subset
  rintro x ⟨⟨box,off⟩,eq⟩
  refine ⟨box,off,?_⟩
  have az : z (x+h)=z x+z h := funext fun i ↦ ρ.map_add (x i) (h i)
  have cast (y) : ι (eval (red y) F)=eval (z y) (geometric F) := MvPolynomial.map_eval ι (red y) F
  exact az ▸ (cast _).symm.trans ((congrArg ι eq).trans (cast _))

theorem oppositeDeleted_integral (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2≤n)
    (A : ℝ) (hA : 1≤A) : ∃ C B₀ : ℝ, 1≤C ∧ ∀ B ≥ B₀, ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^(6/5:ℝ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ h : Vec (𝓞 K) n,
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let bad := {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) (A*B)) ∧ ¬geomGrid O (red x)}
        CardBound bad (C*B^(n-1)) ∧
          (3≤(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
            CardBound {x ∈ bad | eval (red (x+h)) F=eval (red x) F} (C*B^(n-2))) :=
  oppositeDeleted_integralAt (6/5) (by norm_num) K n b hn A hA

end DimensionGrowth
