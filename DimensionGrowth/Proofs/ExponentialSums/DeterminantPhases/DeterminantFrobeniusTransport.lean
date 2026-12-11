/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantFrobeniusPresentation
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantFrobeniusFrames

/-! Transport both the equation and its trace hyperplane through one
Lang frame. An extension of geometric Frobenius by left and right
multiplication, possibly with transpose, now gives the required
residue-field determinant presentation. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem determinantField_twistedPresentation (F : Poly k n) (twist : Bool)
    (G : Vec (Alg k) n →ₗ[Alg k] Mat (Alg k) 3) (N U V : Mat (Alg k) 3)
    (inj : Function.Injective G) (image : Set.range G={M | (N*M).trace=0}) (hu : IsUnit U) (hv : IsUnit V)
    (action : ∀ z : Vec (Alg k) n,G (fun i ↦ (z i)^Fintype.card k)=U*determinantFieldFrobenius k twist (G z)*V)
    (value : ∀ x : Vec (Alg k) n,eval x (geometric F)=(G x).det) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),
      finrank k E=(if twist then 2 else 1) ∧ ∃ (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3),
        Λ.rank=N.rank ∧ matrixPresentation F L Λ := by
  obtain ⟨S,T,hs,ht,changeFrame⟩ := determinantField_residueFrames k twist U V hu hv
  let J := (LinearMap.mulRight (Alg k) T).comp ((LinearMap.mulLeft (Alg k) S).comp G)
  let W := T⁻¹*N*S⁻¹
  have j (z : Vec (Alg k) n) : J z=S*G z*T := rfl
  have sd := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have td := (Matrix.isUnit_iff_isUnit_det _).mp ht
  have si := Matrix.nonsing_inv_mul S sd
  have ti := Matrix.nonsing_inv_mul T td
  have ts := Matrix.mul_nonsing_inv T td
  have st := Matrix.mul_nonsing_inv S sd
  have rank : W.rank=N.rank := by
    change (T⁻¹*N*S⁻¹).rank=_
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ sd),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ td)]
  have trace (M : Mat (Alg k) 3) : (W*(S*M*T)).trace=(N*M).trace := calc
    _ = ((T⁻¹*(N*M))*T).trace := by simp only [W,Matrix.mul_assoc,←Matrix.mul_assoc S⁻¹ S,si,one_mul]
    _ = (T*(T⁻¹*(N*M))).trace := Matrix.trace_mul_comm .. 
    _ = _ := by rw [←Matrix.mul_assoc,ts,one_mul]
  have jrange : Set.range J={M | (W*M).trace=0} := by
    ext M
    constructor
    · rintro ⟨z,rfl⟩
      change (W*(S*G z*T)).trace=0
      rw [trace]
      exact (show G z∈{M | (N*M).trace=0} from image ▸ Set.mem_range_self z)
    · intro zero
      let P := S⁻¹*M*T⁻¹
      have inv : S*P*T=M := by
        change S*(S⁻¹*M*T⁻¹)*T=M
        rw [←Matrix.mul_assoc S,←Matrix.mul_assoc S,st,one_mul,Matrix.mul_assoc,ti,mul_one]
      have mem : P∈Set.range G := image.symm ▸ ((trace P).symm.trans (inv ▸ zero))
      obtain ⟨z,gz⟩ := mem
      exact ⟨z,(j z).trans ((congrArg (fun X ↦ S*X*T) gz).trans inv)⟩
  let c := (S.det*T.det)⁻¹
  have nc : S.det*T.det≠0 := (sd.mul td).ne_zero
  have fixed (z) : J (fun i ↦ (z i)^Fintype.card k)=determinantFieldFrobenius k twist (J z) := by
    rw [j,action,j]
    exact changeFrame (G z)
  have val (x : Vec k n) : algebraMap k (Alg k) (eval x F)=c*(J (extendVec (algebraMap k (Alg k)) x)).det := by
    let y := extendVec (algebraMap k (Alg k)) x
    calc
      _ = (G y).det := (MvPolynomial.map_eval (algebraMap k (Alg k)) x F).trans (value y)
      _ = c*(J y).det := by
        rw [j,det_mul,det_mul,show S.det*(G y).det*T.det=S.det*T.det*(G y).det by ring,←mul_assoc,inv_mul_cancel₀ nc,one_mul]
  have inject : Function.Injective J := fun _ _ eq ↦ inj (hs.mul_right_inj.mp (ht.mul_left_inj.mp eq))
  obtain ⟨E,ef,fe,alg,degree,L,Λ,rk,pres⟩ := determinantField_equivariantPresentation F twist J W inject jrange fixed c (inv_ne_zero nc) val
  exact ⟨E,ef,fe,alg,degree,L,Λ,rk.trans rank,pres⟩

end DimensionGrowth
