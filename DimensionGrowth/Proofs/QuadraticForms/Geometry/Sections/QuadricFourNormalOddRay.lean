/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalCorankOneShear
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalRay

/-! Restriction of the original four-normal phase to a zero-radical
normal direction, with the actual two marked endpoint exclusions. -/
public noncomputable section
open Matrix MvPolynomial Finset Module
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

theorem odd_ray (N : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (n : ℕ) (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
      (M : Mat k N),M.IsSymm → Odd M.rank → ∀ (C : Poly k 4),C.IsHomogeneous 3 →
      ∀ (q : Vec k 4),q 0≠0 → (∀ x s,eval (L.symm (x,s • q)) F=(s*q 0)*quad M x+eval (s • q) C) →
      ∀ (σ : k),σ≠0 → ∀ (u w : k) (v : Vec k N) (l : Vec k 4) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : k,if t≠0 ∧ t*q 0+u≠0 ∧ t*q 0+w≠0 then
        ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t • q)) F+dot v x+dot l (t • q)) else 0‖
        ≤A*residueSize k^((N:ℝ)-M.rank/2+1/2) := by
  obtain ⟨A,p,pos,ray⟩ := quadricOddRadical_maskedRay N
  refine ⟨A,p,pos,?_⟩
  intro k _ _ char n F L M sym odd C hom q nq model σ ns u w v l ψ nt
  let J : Vec k 3 →ₗ[k] Vec k 4 := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).smulRight q
  let T := L.symm.toLinearMap.comp (((LinearMap.id : Vec k N →ₗ[k] Vec k N).prodMap J).comp
    (splitEndpointCoordinates k N 3).toLinearMap)
  let G := linearPullback T F
  let C' := linearPullback J C
  let e : Vec k 3 := Pi.single 0 1
  let l' : Vec k 3 := Pi.single 0 (dot l q)
  let M' := q 0 • M
  have rk : M'.rank=M.rank := rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nq)
  have val (x : Vec k N) (z : Vec k 3) : eval (Fin.append x z) G=eval (L.symm (x,z 0 • q)) F := by
    rw [show G=_ from rfl,eval_linearPullback]
    exact congrArg (fun z ↦ eval (L.symm z) F) (congrArg ((LinearMap.id : Vec k N →ₗ[k] Vec k N).prodMap J)
      ((splitEndpointCoordinates k N 3).apply_symm_apply (x,z)))
  have gm (x z) : eval (Fin.append x z) G=quadricZeroCentreModel M' (fun _ ↦ 0) (fun t ↦ eval t C') x z := by
    rw [val,model]
    have quadScale : quad M' x=q 0*quad M x := by
      change x ⬝ᵥ ((q 0 • M)*ᵥ x)=q 0*(x ⬝ᵥ M*ᵥ x)
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    have zero : quadricZeroCentreOutputs (fun _ : Fin N ↦ (0 : Poly k 3)) z=0 := funext fun _ ↦ map_zero _
    rw [quadricZeroCentreModel,quadScale,zero,show dot (0 : Vec k N) x=0 from zero_dotProduct _,add_zero,
      show C'=linearPullback J C from rfl,eval_linearPullback,mul_assoc]
    rfl
  have rz (a : M'.mulVecLin.ker) : eval e (quadricRadicalOutputMap M' (fun _ ↦ 0) a)=0 := by
    rw [quadricRadicalOutput_eval]
    change a.val ⬝ᵥ (fun _ ↦ eval e (0 : Poly k 3))=0
    simp
  have src := ray k char G M' (sym.smul _) (rk ▸ odd) (fun _ ↦ 0) (fun _ ↦ isHomogeneous_zero ..) C'
    (homogeneous_linearPullback _ hom) gm e (by simp [e]) rz σ ns (u/q 0) (w/q 0) v l' ψ nt
  rw [rk] at src
  apply le_trans (le_of_eq ?_) src
  apply congrArg norm
  refine sum_congr rfl fun t _ ↦ ?_
  have mask (a : k) : t*q 0+a≠0 ↔ t+a/q 0≠0 := by
    rw [show t*q 0+a=(t+a/q 0)*q 0 by field_simp [nq],mul_ne_zero_iff,and_iff_left nq]
  simp only [e,Pi.single_eq_same,mul_one,mask]
  split_ifs
  · unfold quadricCentredRay
    refine sum_congr rfl fun x _ ↦ ?_
    rw [val]
    simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,l',dotProduct_smul,
      show ∀ (a b : Vec k 4),dot a b=a ⬝ᵥ b from fun _ _ ↦ rfl,
      show ∀ (a b : Vec k 3),dot a b=a ⬝ᵥ b from fun _ _ ↦ rfl,single_dotProduct]
  · rfl

end DimensionGrowth.QuadricFourNormal
