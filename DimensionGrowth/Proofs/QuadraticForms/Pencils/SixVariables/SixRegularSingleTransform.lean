/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingleTransform
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularResidueFrame

/-! The determinant mask and the single transform of the six-variable regular-pencil count in the
original residue coordinates, including every frequency along the vertex. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SixRegular

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- The single transform vanishes off the annihilator of the vertex.
On the annihilator the original quotient contributes its exact fibre size. -/
theorem singleTransform_pullbackAt {m : ℕ} (P : Pencil k m) (H : Poly k (m+2))
    (model : ∀ x t, eval (Fin.append x t) H =
      quad (P.matrix t) x + dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (L : Vec k n →ₗ[k] Vec k (m+2)) (J : Vec k (m+2) →ₗ[k] Vec k n) (split : ∀ y, L (J y)=y)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (l : Vec k n) :
    let S := {x : Vec k (m+2) | (P.matrix (back (m:=m) x)).det ≠ 0}
    let T := singleFT ψ (centered (linearPullback L H) (L ⁻¹' S)) l
    (¬(∀ v∈L.ker, dot l v=0) → T=0) ∧ ‖T‖ ≤ residueSize k^(((n-(m+2):ℕ):ℝ)+((m:ℝ)/2+2)) := by
  classical
  intro S T
  have mask : centered (linearPullback L H) (L ⁻¹' S) = centered H S ∘ L := by
    funext x
    have mem : x ∈ L ⁻¹' S ↔ L x ∈ S := Iff.rfl
    by_cases on : L x∈S <;> by_cases zero : eval (L x) H=0 <;>
      simp [Function.comp_apply,centered,mem,eval_linearPullback L x H,on,zero]
  have lift := singleFT_surjectivePullback ψ nt L J split (centered H S) l
  have annihilator := quotientFourierFrequency_iff L J split l
  have zero (outside : ¬(∀ v∈L.ker, dot l v=0)) : T=0 := by
    dsimp only [T]
    rw [mask]
    exact lift.2 (fun h ↦ outside (annihilator.mp h))
  refine ⟨zero,?_⟩
  by_cases kill : ∀ v∈L.ker, dot l v=0
  · have bounds := P.regularSingleTransform H (fun x ↦ by
      have app : Fin.append (front (m:=m) x) (back (m:=m) x)=x := Fin.append_castAdd_natAdd
      simpa only [app] using model (front (m:=m) x) (back (m:=m) x))
      ψ nt odd (quotientFourierFrequency J l)
    have rank := L.finrank_range_add_finrank_ker
    have sur : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    have dim : finrank k L.ker=n-(m+2) := by omega
    change ‖singleFT ψ (centered (linearPullback L H) (L ⁻¹' S)) l‖ ≤ _
    have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
    rw [mask,lift.1 (annihilator.mpr kill),norm_mul,norm_pow,Complex.norm_natCast,dim,Real.rpow_add qp,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left bounds (pow_nonneg qp.le _)
  · rw [zero kill,norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem singleTransform_pullback (P : Pencil k 6) (H : Poly k 8)
    (model : ∀ x t, eval (Fin.append x t) H =
      quad (P.matrix t) x + dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (L : Vec k n →ₗ[k] Vec k 8) (J : Vec k 8 →ₗ[k] Vec k n) (split : ∀ y, L (J y)=y)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (l : Vec k n) :
    let S := {x : Vec k 8 | (P.matrix (back (m:=6) x)).det ≠ 0}
    let T := singleFT ψ (centered (linearPullback L H) (L ⁻¹' S)) l
    (¬(∀ v∈L.ker, dot l v=0) → T=0) ∧ ‖T‖ ≤ residueSize k^(n-8+5) := by
  have result := singleTransform_pullbackAt P H model L J split ψ nt odd l
  refine ⟨result.1,result.2.trans_eq ?_⟩
  rw [←Real.rpow_natCast (residueSize k) (n-8+5)]
  congr 1
  push_cast
  norm_num

end DimensionGrowth.SixRegular
