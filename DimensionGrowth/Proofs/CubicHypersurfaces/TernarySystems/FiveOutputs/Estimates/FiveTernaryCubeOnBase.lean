/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryPureProjective

/-! Intrinsic recognition of a removable residual cube on the square centre.
It is enough that the original residual vanish on the common zero line
of the five quadratic outputs. -/

public noncomputable section
open MvPolynomial Matrix NumberField
namespace DimensionGrowth

/-- The criterion is evaluated on the original normal presentation, without
having to choose coordinates on its one-dimensional affine base. -/
@[expose] def ternarySquareBaseZero {k : Type} [Field k] (M : NormalForms k 3 5) : Prop :=
  ternaryProjectionRank 1 M ∧ ∀ x, M.mapValue x=0 → eval x M.residual=0

theorem fiveTernary_cubicInOutputIdeal {k : Type} [Field k] [NeZero (3:k)] (M : NormalForms k 3 5)
    (base : ternarySquareBaseZero M) : ∃ J : Vec k 3 →ₗ[k] Vec k 5, ∀ x,eval x M.residual=dot (J x) (M.mapValue x) := by
  obtain ⟨S,T,model⟩ := fiveTernary_rankOne_coordinates M base.1
  let G := linearPullback S.symm.toLinearMap M.residual
  obtain ⟨A,κ,shear⟩ := fiveTernary_squareCentre_residualShear G (homogeneous_linearPullback _ M.cubic)
  let u : Vec k 3 := ![0,0,1]
  have origin : ternarySquareCentreMap u=0 := by funext i;fin_cases i <;> simp [u,ternarySquareCentreMap]
  have basePoint : M.mapValue (S.symm u)=0 := by
    apply T.injective
    rw [model,S.apply_symm_apply,origin,map_zero]
  have van : κ=0 := by
    have eq := shear u
    rw [show eval u G=eval (S.symm u) M.residual from eval_linearPullback ..,base.2 _ basePoint,
      origin,show dot (A u) (0:Vec k 5)=0 from dotProduct_zero _,zero_add] at eq
    simpa [u] using eq.symm
  let D := rankTwoDualFrame T
  let J := D.symm.toLinearMap.comp (A.comp S.toLinearMap)
  refine ⟨J,fun x ↦ ?_⟩
  have eq := shear (S x)
  rw [show eval (S x) G=eval x M.residual from (eval_linearPullback ..).trans
    (congrArg (fun v ↦ eval v M.residual) (S.symm_apply_apply x)),van,zero_mul,add_zero,←model] at eq
  exact eq.trans (by simpa only [J,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,D,LinearEquiv.apply_symm_apply]
    using (rankTwoDualFrame_pair T (J x) (M.mapValue x)))

theorem fiveTernary_pureSquare_iff_baseZero {k : Type} [Field k] [NeZero (3:Alg k)] {n : ℕ} (F : Poly k n) :
    geomNormal F 3 5 ternaryPureSquareCentre ↔ geomNormal F 3 5 ternarySquareBaseZero := by
  constructor
  · rintro ⟨M,form,rank,pure⟩
    exact ⟨M,form,rank,fun x _ ↦ by rw [pure,map_zero]⟩
  · rintro ⟨M,⟨L,onto,read⟩,base⟩
    obtain ⟨J,shear⟩ := fiveTernary_cubicInOutputIdeal M base
    let K := Alg k
    let N : NormalForms K 3 5 := {M with residual := 0, cubic := isHomogeneous_zero ..}
    let V := (LinearMap.snd K (Vec K 5) (Vec K 3)).comp L
    let U := (LinearMap.fst K (Vec K 5) (Vec K 3)).comp L+J.comp V
    refine ⟨N,⟨U.prod V,?_,?_⟩,base.1,rfl⟩
    · rintro ⟨a,x⟩
      obtain ⟨u,eq⟩ := onto (a-J x,x)
      exact ⟨u,by change ((L u).1+J (L u).2,(L u).2)=(a,x);rw [eq];simp⟩
    · intro u
      rw [read]
      change dot (L u).1 (M.mapValue (L u).2)+eval (L u).2 M.residual=
        dot ((L u).1+J (L u).2) (M.mapValue (L u).2)+eval (L u).2 0
      rw [shear,map_zero,add_zero]
      exact (add_dotProduct ..).symm

end DimensionGrowth
