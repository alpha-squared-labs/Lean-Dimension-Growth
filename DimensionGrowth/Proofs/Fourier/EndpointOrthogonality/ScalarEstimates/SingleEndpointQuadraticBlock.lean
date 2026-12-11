/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! A residue-field alternative to geometric pushforward when the cubic
has a nonsingular quadratic block on its mask. No isotropic subspace
or geometric free coordinates of that quadratic block need to descend. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n f t m s : ℕ}

theorem nonsingularScaledQuadratic_norm (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (A : Mat k m) (symm : A.IsSymm) (unit : IsUnit A)
    (b : k) (nb : b ≠ 0) (v : Vec k m) :
    ‖phaseSum ψ Set.univ (fun a ↦ b*quad A a+dot v a)‖ = residueSize k^((m:ℝ)/2) := by
  let M := b • A
  have inv : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by
    rw [show M = b • A from rfl,Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr nb).pow _).mul ((Matrix.isUnit_iff_isUnit_det A).mp unit))
  have rank : M.rank = m := by simpa using M.rank_of_isUnit inv
  have scale (a : Vec k m) : quad M a = b*quad A a := by
    change a ⬝ᵥ (b • A).mulVec a = b*(a ⬝ᵥ A.mulVec a)
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have gauss := (quadratic_rank_radical ψ nontriv odd M (symm.smul b) v).1 (fun a ha ↦ by
    have zero : a = 0 := Matrix.mulVec_injective_iff_isUnit.mpr inv (ha.trans (Matrix.mulVec_zero M).symm)
    simp [zero,dot])
  simp_rw [scale] at gauss
  rw [rank,show (m:ℝ)-m/2 = m/2 by ring] at gauss
  exact gauss

/-- If the residue-field slices have a nonsingular quadratic part in
m variables, the normalized one-scalar transform is bounded by
the number of base points times Q^(m/2). This includes z·Q on z≠0,
for either Witt class of Q. -/
theorem singleEndpoint_rationalQuadraticBlock (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s)) (O : Set (Vec k s))
    (A : Vec k s → Mat k m) (D : Vec k s → Vec k m) (G : Vec k s → k)
    (mask : ∀ a x, geomGrid E.openSet (e.symm (a,x)) ↔ x ∈ O)
    (model : ∀ a x, x ∈ O → eval (e.symm (a,x)) E.F = quad (A x) a+dot (D x) a+G x)
    (regular : ∀ x ∈ O, (A x).IsSymm ∧ IsUnit (A x))
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k n) :
    ‖E.original ψ 0 l false‖ ≤ (O.ncard:ℝ) * residueSize k^((m:ℝ)/2) := by
  classical
  let v := normalCovector e l
  let w := tangentCovector e l
  let q := residueSize k
  let T := (Set.toFinite O).toFinset
  have mem (x) : x ∈ O ↔ x ∈ T := (Set.Finite.mem_toFinset _).symm
  have qpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have one (b : k) (nb : b ≠ 0) (x : Vec k s) (hx : x ∈ O) :
      ‖∑ a : Vec k m, ψ (b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x)))‖ = q^((m:ℝ)/2) := by
    let v' := b • D x+v
    let c := b*G x+dot w x
    have form (a : Vec k m) : b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x)) =
        (b*quad (A x) a+dot v' a)+c := by
      have freq : dot v' a = b*dot (D x) a+dot v a := by
        change (b • D x+v) ⬝ᵥ a = b*(D x ⬝ᵥ a)+v ⬝ᵥ a
        rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      rw [model a x hx,endpoint_dualFrame,freq]
      dsimp only [v,w,c]
      ring
    simp only [form,AddChar.map_add_eq_mul,←Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul] using
      nonsingularScaledQuadratic_norm ψ nontriv odd (A x) (regular x hx).1 (regular x hx).2 b nb v'
  have fixedScalar (b : k) (nb : b ≠ 0) :
      ‖phaseSum ψ {x | geomGrid E.openSet x} (fun x ↦ b*eval x E.F+dot l x)‖ ≤ O.ncard*q^((m:ℝ)/2) := by
    unfold phaseSum
    rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply (norm_sum_le ..).trans
    have major (x : Vec k s) :
        ‖∑ a : Vec k m, if geomGrid E.openSet (e.symm (a,x)) then
          ψ (b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x))) else 0‖ =
        if x ∈ T then q^((m:ℝ)/2) else 0 := by
      by_cases hx : x ∈ O <;> simp [mask,←mem,hx,one b nb x]
    change (∑ x : Vec k s, ‖∑ a : Vec k m, if geomGrid E.openSet (e.symm (a,x)) then
      ψ (b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x))) else 0‖) ≤ _
    simp only [major]
    rw [←Finset.sum_filter]
    have filter : Finset.univ.filter (fun x ↦ x ∈ T) = T := by ext x; simp
    rw [filter,Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card O]
  rw [singleEndpoint_original_normalization,norm_mul]
  have nr : ‖(Fintype.card k:ℂ)⁻¹‖ = q⁻¹ := by simp [q,residueSize]
  rw [nr]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr qpos.le)).trans
  have bound (b : k) : ‖if b ≠ 0 then phaseSum ψ {x | geomGrid E.openSet x} (fun x ↦ b*eval x E.F+dot l x) else 0‖ ≤
      O.ncard*q^((m:ℝ)/2) := by
    by_cases hb : b = 0
    · simp only [hb,ne_self_iff_false,ite_false,norm_zero]
      positivity
    · simpa [hb] using fixedScalar b hb
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ bound b) (inv_nonneg.mpr qpos.le)).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change q⁻¹*(q*(O.ncard*q^((m:ℝ)/2))) ≤ _
  rw [inv_mul_cancel_left₀ qpos.ne']

/-- In seven variables the model z·Q on z≠0 has the four-normal
endpoint bound Q_field^4 even if its three geometric isotropic
directions have no full residue-field isotropic plane. -/
theorem singleEndpoint_quadraticTimesCoordinate (E : Endpoint k 7 3 4)
    (e : Vec k 7 ≃ₗ[k] (Vec k 6 × Vec k 1)) (A : Mat k 6) (symm : A.IsSymm) (unit : IsUnit A)
    (mask : ∀ a z, geomGrid E.openSet (e.symm (a,z)) ↔ z 0 ≠ 0)
    (model : ∀ a z, z 0 ≠ 0 → eval (e.symm (a,z)) E.F = z 0*quad A a)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k 7) :
    ‖E.original ψ 0 l false‖ ≤ residueSize k^4 := by
  let O := {z : Vec k 1 | z 0 ≠ 0}
  let M (z : Vec k 1) := z 0 • A
  have regular (z) (hz : z ∈ O) : (M z).IsSymm ∧ IsUnit (M z) := by
    refine ⟨symm.smul _,(Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
    rw [show M z = z 0 • A from rfl,Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hz).pow _).mul ((Matrix.isUnit_iff_isUnit_det A).mp unit)
  have form (a z) (hz : z ∈ O) : eval (e.symm (a,z)) E.F = quad (M z) a+dot (0:Vec k 6) a+0 := by
    rw [model a z hz]
    change _ = a ⬝ᵥ (z 0 • A).mulVec a+((0:Vec k 6) ⬝ᵥ a)+0
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,zero_dotProduct,add_zero,add_zero]
    rfl
  have h := singleEndpoint_rationalQuadraticBlock E e O M (fun _ ↦ 0) (fun _ ↦ 0) mask form regular ψ nontriv odd l
  have card : (O.ncard : ℝ) ≤ residueSize k := by
    have le := Set.ncard_le_card O
    simpa [residueSize,Vec] using (Nat.cast_le (α := ℝ)).mpr le
  have exp : ((6:ℕ):ℝ)/2 = 3 := by norm_num
  rw [exp,Real.rpow_ofNat] at h
  apply h.trans (mul_le_mul_of_nonneg_right card (by unfold residueSize; positivity) |>.trans_eq ?_)
  ring

end DimensionGrowth
