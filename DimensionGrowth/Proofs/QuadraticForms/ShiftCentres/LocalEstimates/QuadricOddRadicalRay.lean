/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddDirections
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! On a zero-output direction, the three-normal centre restricts to
an odd-rank pencil ray. Its quadratic-character estimate keeps both original
endpoint cuts, including a displacement outside the zero-output cone. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricCentredRay {k : Type} [Field k] [Fintype k] {N : ℕ} (F : Poly k (N+3))
    (ψ : AddChar k ℂ) (σ : k) (v : Vec k N) (l t : Vec k 3) :=
  ∑ x : Vec k N,ψ (σ*eval (Fin.append x t) F+dot v x+dot l t)

theorem quadricOddRadical_maskedRay (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → ∀ (C : Poly k 3), C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
      ∀ (q : Vec k 3),q 0≠0 → (∀ c : M.mulVecLin.ker,eval q (quadricRadicalOutputMap M B c)=0) →
      ∀ (σ : k),σ≠0 → ∀ (u w : k) (v : Vec k N) (l : Vec k 3) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : k,if t≠0 ∧ t*q 0+u≠0 ∧ t*q 0+w≠0 then quadricCentredRay F ψ σ v l (t • q) else 0‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+1/2) := by
  obtain ⟨A,p,pa,ray⟩ := MovingRadical.oddDirectionWeil N
  refine ⟨A+2,max p 2,by linarith,?_⟩
  intro k _ _ char F M sym odd B bh C ch model q nq zero σ nσ u w v l ψ nt
  let J : Vec k 2 →ₗ[k] Vec k 3 := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).smulRight q
  let L := (splitEndpointCoordinates k N 3).symm.toLinearMap.comp
    (((LinearMap.id : Vec k N →ₗ[k] Vec k N).prodMap J).comp (splitEndpointCoordinates k N 2).toLinearMap)
  let G := linearPullback L F
  let P : Pencil k N := ⟨q 0 • M,0,sym.smul _,by simp [IsSymm],
    fun i ↦ linearPullback J (B i),fun i ↦ homogeneous_linearPullback _ (bh i),
    linearPullback J C,homogeneous_linearPullback _ ch⟩
  let e : Vec k 2 := Pi.single 0 1
  let l' : Vec k 2 := Pi.single 0 (dot l q)
  have form (x : Vec k N) (s : Vec k 2) : eval (Fin.append x s) G=eval (Fin.append x (s 0 • q)) F := by
    rw [show G=linearPullback L F from rfl,eval_linearPullback]
    exact congrArg (fun y ↦ eval y F) (congrArg (splitEndpointCoordinates k N 3).symm
      (congrArg ((LinearMap.id : Vec k N →ₗ[k] Vec k N).prodMap J)
        ((splitEndpointCoordinates k N 2).apply_symm_apply (x,s))))
  have pm (s : Vec k 2) : P.matrix s=(s 0*q 0) • M := by simp [P,Pencil.matrix,smul_smul]
  have gm (x s) : eval (Fin.append x s) G=quad (P.matrix s) x+dot (fun i ↦ eval s (P.b i)) x+eval s P.C := by
    rw [form,model,pm]
    have gram (a : k) : quad (a • M) x=a*quad M x := by
      change x ⬝ᵥ ((a • M) *ᵥ x)=a*(x ⬝ᵥ M *ᵥ x)
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [P,eval_linearPullback,quadricZeroCentreModel,gram]
    rfl
  have me : P.matrix e=q 0 • M := by rw [pm];simp [e]
  have rank : (P.matrix e).rank=M.rank := by rw [me,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nq)]
  have eta : MovingRadical.eta P e=0 := by
    ext c
    have hz : M *ᵥ c.val=0 := by
      have eq : P.matrix e *ᵥ c.val=0 := c.property
      have test : (q 0 • M) *ᵥ c.val=0 := (congrArg (fun A : Mat k N ↦ A *ᵥ c.val) me).symm.trans eq
      rwa [smul_mulVec,smul_eq_zero_iff_right nq] at test
    have h := zero ⟨c.val,hz⟩
    rw [quadricRadicalOutput_eval] at h
    change (fun i ↦ eval e (linearPullback J (B i))) ⬝ᵥ c.val=0
    rw [dotProduct_comm]
    convert h using 2
    funext i
    rw [eval_linearPullback]
    simp [J,e,quadricZeroCentreOutputs]
  have identity (t : k) : Pencil.rayTangentSum ψ G e σ t v l'=quadricCentredRay F ψ σ v l (t • q) := by
    unfold Pencil.rayTangentSum quadricCentredRay
    apply Finset.sum_congr rfl
    intro x _
    rw [form]
    simp [e,l',dot,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc,mul_comm]
  let Q := residueSize k
  let β := (N:ℝ)-M.rank/2
  let f (t : k) := if t=0 then 0 else Pencil.rayTangentSum ψ G e σ t v l'
  have pos : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos
  have co : ringChar k≠2 := by omega
  have amp (t : k) : ‖f t‖≤Q^β := by
    by_cases z : t=0
    · simpa only [f,z,ite_true,norm_zero] using (Real.rpow_nonneg (zero_le_one.trans pos) β)
    simpa only [f,ite_eq_right z,rank] using Pencil.rayTangent_norm_le ψ nt co P gm e (mul_ne_zero nσ z) v l'
  have whole := ray k ((le_max_left ..).trans_lt char) P G gm e (rank ▸ odd) eta σ nσ v l' ψ nt
  rw [rank] at whole
  let q' : Vec k 2 := Pi.single 0 (q 0)
  let u' : Vec k 2 := Pi.single 0 u
  let w' : Vec k 2 := Pi.single 0 w
  have cut := MovingRadical.maskedScale (isHomogeneous_X k (0:Fin 2)) q' u' w' f (A*Q^(β+1/2)) (Q^β)
    (Real.rpow_nonneg (by positivity) _) amp whole (mul_nonneg pa.le (Real.rpow_nonneg (by positivity) _))
  have eq (t : k) : (if t≠0 ∧ t*q 0+u≠0 ∧ t*q 0+w≠0 then quadricCentredRay F ψ σ v l (t • q) else 0)=
      (if eval (t • q'+u') (X 0)≠0 ∧ eval (t • q'+w') (X 0)≠0 then f t else 0) := by
    by_cases z : t=0 <;> simp [q',u',w',z,f,identity]
  simp_rw [eq]
  apply cut.trans
  have power : Q^β≤Q^(β+1/2) := Real.rpow_le_rpow_of_exponent_le pos (by linarith)
  push_cast
  dsimp only [β] at *
  nlinarith
end DimensionGrowth
