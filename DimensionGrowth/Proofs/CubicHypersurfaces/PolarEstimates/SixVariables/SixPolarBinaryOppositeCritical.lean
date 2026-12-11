/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential

/-! On the hyperplane where the opposite binary Gauss coefficient
vanishes, both binary frequencies join the five ternary equations in
one linear system on the same ternary variable. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

def criticalMap (p : Vec k 3) (h : Vec k 2) : Vec k 3 →ₗ[k] Vec k 5 × Vec k 2 :=
  (jacobian M.ternary.outputs p).mulVecLin.prod
    ((jacobian M.mixed p).mulVecLin+M.factor.smulRight ((2:k) • (M.matrix *ᵥ h)))

def criticalFiber (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) (b : k) : Finset (Vec k 3) :=
  (M.oppositeFiber p v b).filter (fun x ↦ M.binaryFrequency h w p (oppositePoint x b)=0)

private theorem quadric_shift [NeZero (2:k)] {f : ℕ} (Q : Fin f → Poly k 3) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (p x : Vec k 3) : (fun i ↦ eval (x+p) (Q i))=(fun i ↦ eval x (Q i))+(fun i ↦ eval p (Q i))+
      (jacobian Q p).mulVecLin x := by
  funext i
  let A := quadricHessian k 3 (Q i)
  obtain ⟨sym,gradient,values⟩ := quadricHessian_spec (hom i)
  have diag (z : Vec k 3) : z ⬝ᵥ A *ᵥ z=2*eval z (Q i) := values z
  have plus := diag (x+p)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=p) (y:=x)] at plus
  have row : (jacobian Q p).row i=A *ᵥ p := by
    funext j
    change eval p (pderiv j (Q i))=_
    rw [gradient j]
    simp [A,linForm,Matrix.mulVec,dotProduct]
  change eval (x+p) (Q i)=eval x (Q i)+eval p (Q i)+(jacobian Q p).row i ⬝ᵥ x
  rw [row,dotProduct_comm _ x]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination diag x + diag p - plus

/-- At fixed scalar the five output and two mixed equations have the
same offset as the differential applied to half the displacement. -/
theorem criticalFiber_equation [NeZero (2:k)] (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2)
    {x : Vec k 3} {b : k} (zero : M.factor p=0) (hx : x∈M.criticalFiber p v h w b) :
    b • (M.criticalMap p h x+(M.ternary.mapValue p,M.linearTerm p))=(v,w) := by
  obtain ⟨mem,test⟩ := Finset.mem_filter.mp hx
  refine Prod.ext (M.oppositeFiber_equation p v mem) ?_
  have shift : M.linearTerm (x+p)=M.linearTerm x+M.linearTerm p+(jacobian M.mixed p).mulVecLin x :=
    quadric_shift M.mixed M.homogeneous p x
  funext i
  have beta := congrFun test i
  simp only [binaryFrequency,oppositePoint_front,oppositePoint_back,cons_val_zero,cons_val_one,map_add,zero,
    add_zero,shift,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at beta
  change b*(((jacobian M.mixed p).mulVecLin x i+M.factor x*(2*(M.matrix *ᵥ h) i))+M.linearTerm p i)=w i
  linear_combination -beta

/-- The exact binary trace vanishes off the joined fibre. On it the
whole binary block contributes the scalar q². -/
theorem oppositeTransform_critical (ψ : AddChar k ℂ) (nt : ψ≠1) (p l : Vec k 3) (v d : Vec k 5)
    (h w : Vec k 2) (zero : M.factor p=0) : M.oppositeTransform ψ p l v d h w=
      (Fintype.card k:ℂ)^5*∑ b : k,if b=0 then 0 else ∑ x∈M.criticalFiber p v h w b,
        ψ (M.constantPhase d h p l (oppositePoint x b)) := by
  classical
  have pull (b : k) : (∑ x∈M.oppositeFiber p v b,M.slice ψ d h w p l (oppositePoint x b))=
      (Fintype.card k:ℂ)^2*∑ x∈M.criticalFiber p v h w b,ψ (M.constantPhase d h p l (oppositePoint x b)) := by
    unfold criticalFiber
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [M.zeroSlice_exact ψ nt d h w p l _ (by rw [M.oppositeCoefficient,zero,mul_zero])]
    split_ifs <;> simp
  rw [oppositeTransform,show (Fintype.card k:ℂ)^5=(Fintype.card k:ℂ)^3*(Fintype.card k:ℂ)^2 by ring,
    mul_assoc]
  apply congrArg ((Fintype.card k:ℂ)^3*·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with nb
  · exact (mul_zero _).symm
  exact pull b

private theorem criticalFiber_card [NeZero (2:k)] (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2)
    {b : k} (nb : b≠0) (zero : M.factor p=0) :
    (M.criticalFiber p v h w b).card≤(Fintype.card k)^(finrank k (M.criticalMap p h).ker) := by
  classical
  let C := M.criticalMap p h
  let S := M.criticalFiber p v h w b
  by_cases hit : S.Nonempty
  · obtain ⟨a,mem⟩ := hit
    have same {x : Vec k 3} (hx : x∈S) : C x=C a := by
      have eq := (M.criticalFiber_equation p v h w zero hx).trans (M.criticalFiber_equation p v h w zero mem).symm
      exact add_right_cancel (smul_right_injective _ nb eq)
    let T (x : S) : C.ker := ⟨x.val-a,by change C (x.val-a)=0;rw [map_sub,same x.property,sub_self]⟩
    have inj : Function.Injective T := fun x y eq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val eq))
    have bound := Fintype.card_le_of_injective T inj
    rwa [Fintype.card_coe,Module.card_eq_pow_finrank (K:=k)] at bound
  · rw [show M.criticalFiber p v h w b=∅ from Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty]
    omega

theorem oppositeTransform_critical_bound [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (zero : M.factor p=0) :
    ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^(6+finrank k (M.criticalMap p h).ker) := by
  classical
  let q := residueSize k
  let j := finrank k (M.criticalMap p h).ker
  have q0 : 0≤q := Nat.cast_nonneg _
  rw [M.oppositeTransform_critical ψ nt p l v d h w zero,norm_mul,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg q0 5)).trans
  have terms (b : k) : ‖if b=0 then (0:ℂ) else ∑ x∈M.criticalFiber p v h w b,
      ψ (M.constantPhase d h p l (oppositePoint x b))‖≤q^j := by
    split_ifs with nb
    · simpa using pow_nonneg q0 j
    apply (norm_sum_le ..).trans
    simp only [AddChar.norm_apply,Finset.sum_const,nsmul_eq_mul,mul_one]
    dsimp [q,j,residueSize]
    exact_mod_cast M.criticalFiber_card p v h w nb zero
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ ↦ terms b)) (pow_nonneg q0 5)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add]
  change q^5*(q*q^j)=q^6*q^j
  ring

/-- The codimension-two row also handles every critical shift with an
injective joined map. A nonzero ternary shift always leaves at most
one unsummed dimension, including the two original binary frequencies. -/
theorem oppositeTransform_joined_rows (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) :
    ((M.factor p≠0 ∨ Function.Injective (M.criticalMap p h)) →
      ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^6) ∧
    (p≠0 → ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^7) := by
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have one : 1≤residueSize k := by
    dsimp [residueSize]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α:=k))
  by_cases reg : M.factor p≠0
  · have bound := (M.oppositeTransform_factor_rows ψ nt odd p l v d h w reg).1
    exact ⟨fun _ ↦ bound,fun _ ↦ bound.trans (pow_le_pow_right₀ one (by decide))⟩
  have bound := M.oppositeTransform_critical_bound ψ nt p l v d h w (not_ne_iff.mp reg)
  refine ⟨fun cut ↦ ?_,fun nz ↦ ?_⟩
  · rw [show (M.criticalMap p h).ker=⊥ from LinearMap.ker_eq_bot.mpr (cut.resolve_left reg),finrank_bot,Nat.add_zero] at bound
    exact bound
  · let J := (jacobian M.ternary.outputs p).mulVecLin
    have sub : (M.criticalMap p h).ker≤J.ker := fun x hx ↦
      (show J x=0 from congrArg Prod.fst (LinearMap.mem_ker.mp hx))
    have le := Submodule.finrank_mono sub
    have rk := J.finrank_range_add_finrank_ker
    rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at rk
    dsimp only [J] at le rk
    have low := fiveTernary_jacobianRank_lower M.ternary p nz
    have limit (r c : ℕ) (sum : r+c=3) (two : 2≤r) : c≤1 := by omega
    have jdim : finrank k J.ker≤1 := limit _ _ rk low
    have cdim : finrank k (M.criticalMap p h).ker≤1 := le.trans jdim
    exact bound.trans (pow_le_pow_right₀ one (Nat.add_le_add_left cdim 6))

/-- On the critical hyperplane the full seven-frequency vector belongs
to the image of the same joined differential. -/
theorem oppositeTransform_critical_outside [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (zero : M.factor p=0)
    (off : (v,w)∉(M.criticalMap p h).range) : M.oppositeTransform ψ p l v d h w=0 := by
  let C := M.criticalMap p h
  have radial {f : ℕ} (Q : Fin f → Poly k 3) (hom : ∀ i,(Q i).IsHomogeneous 2) :
      (jacobian Q p).mulVecLin p=(2:k) • (fun i ↦ eval p (Q i)) := by
    have sum := quadric_shift Q hom p p
    rw [←two_smul k p] at sum
    funext i
    have t := congrFun sum i
    simp only [Pi.add_apply,(hom i).eval_smul,Pi.smul_apply,smul_eq_mul] at t ⊢
    linear_combination -t
  have cap : C p=(2:k) • (M.ternary.mapValue p,M.linearTerm p) := by
    refine Prod.ext (radial _ M.ternary.quadratic) ?_
    change (jacobian M.mixed p).mulVecLin p+M.factor p • _=_
    rw [zero,zero_smul,add_zero]
    exact radial _ M.homogeneous
  have self : (M.ternary.mapValue p,M.linearTerm p)∈C.range := by
    refine ⟨(2:k)⁻¹ • p,?_⟩
    rw [map_smul,cap,inv_smul_smul₀ (NeZero.ne (2:k))]
  have empty (b : k) : M.criticalFiber p v h w b=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply off
    rw [←M.criticalFiber_equation p v h w zero hx]
    exact C.range.smul_mem _ (C.range.add_mem (LinearMap.mem_range_self C x) self)
  rw [M.oppositeTransform_critical ψ nt p l v d h w zero]
  simp [empty]

end DimensionGrowth.SixPolarBinaryModel
