/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalImageRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! A projective source plane with dense image in the quaternary
normal surface. The plane passes through an actual point of full
Jacobian rank and is transverse to the kernel there. Consequently
all polynomial relations of the original outputs are preserved. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n f : ℕ}

/-- Over a characteristic-zero field, the vanishing ideal of all polynomial
output values is exactly the ideal of identities under substitution. -/
theorem polynomialOutput_relationIdeal (Q : Fin f → Poly k n) :
    vanishingIdeal k (Set.range (fun x i ↦ eval x (Q i)))=RingHom.ker (aeval (R:=k) Q).toRingHom := by
  ext P
  have val (y : Vec k n) : aeval (R:=k) y (aeval Q P)=aeval (R:=k) (fun i ↦ eval y (Q i)) P := by
    rw [comp_aeval_apply]; rfl
  refine ⟨fun h ↦ MvPolynomial.funext (fun y ↦ (val y).trans ((h _ (Set.mem_range_self y)).trans (map_zero _).symm)),?_⟩
  rintro h _ ⟨y,rfl⟩
  rw [←val,show aeval Q P=0 from h,map_zero]

/-- A full Jacobian minor on any three-dimensional source frame makes
its image dense in the full normal image. In particular, this criterion
is stable as the source plane varies. -/
theorem quaternaryNormal_fullRankPlane (M : NormalForms k 4 f)
    (upper : ∀ y,(jacobian M.outputs y).rank≤3) (E : Vec k 3 →ₗ[k] Vec k 4) (u : Vec k 3)
    (full : 3≤(jacobian (fun i ↦ linearPullback E (M.outputs i)) u).rank) :
    Function.Injective E ∧ LinearIndependent k (fun i ↦ linearPullback E (M.outputs i)) ∧
      ∀ P : Poly k f, aeval (fun i ↦ linearPullback E (M.outputs i)) P=0 ↔ aeval M.outputs P=0 := by
  classical
  let Q (i) := linearPullback E (M.outputs i)
  have pull : jacobian Q u=jacobian M.outputs (E u)*E.toMatrix' := by
    ext i j
    exact gradientAt_linearPullback E (M.outputs i) u j
  have rank : 3≤(jacobian Q u).rank := full
  have lower := rank.trans (pull ▸ Matrix.rank_mul_le_right _ _)
  rw [←Matrix.finrank_range_mulVecLin,LinearMap.mulVecLin_toMatrix'] at lower
  have dim := E.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dim
  have lower' : 3≤finrank k E.range := lower
  have total : finrank k E.range+finrank k E.ker=3 := dim
  have zero : finrank k E.ker=0 := by omega
  have inj : Function.Injective E := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  have original := polynomialImage_dimension_of_jacobian M.outputs upper ⟨E u,rank.trans (pull ▸ Matrix.rank_mul_le_left _ _)⟩
  have slice := polynomialImage_dimension_of_jacobian Q
    (fun y ↦ (jacobian Q y).rank_le_card_width.trans_eq (Fintype.card_fin _)) ⟨u,rank⟩
  let I := RingHom.ker (aeval (R:=k) M.outputs).toRingHom
  let V := RingHom.ker (aeval (R:=k) Q).toRingHom
  have eq₁ : ringKrullDim (Poly k f ⧸ I)=3 := by
    change affineDim (Set.range (fun x i ↦ eval x (M.outputs i)))=3 at original
    rwa [affineDim,polynomialOutput_relationIdeal] at original
  have eq₂ : ringKrullDim (Poly k f ⧸ V)=3 := by rwa [affineDim,polynomialOutput_relationIdeal] at slice
  have incl : I≤V := by
    rw [show I=vanishingIdeal k (Set.range M.mapValue) from (polynomialOutput_relationIdeal M.outputs).symm,
      show V=vanishingIdeal k (Set.range (fun x i ↦ eval x (Q i))) from (polynomialOutput_relationIdeal Q).symm]
    apply vanishingIdeal_anti_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨E x,funext (fun i ↦ (eval_linearPullback E x (M.outputs i)).symm)⟩
  have same : I=V := by
    by_contra ne
    obtain ⟨g,hv,hi⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne incl ne)
    let : I.IsPrime := RingHom.ker_isPrime _
    have ng : Ideal.Quotient.mk I g≠0 := fun v ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp v)
    have cut := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)
      (mem_nonZeroDivisors_of_ne_zero ng)
      (show Ideal.Quotient.factor incl (Ideal.Quotient.mk I g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv)
    rw [eq₁,eq₂] at cut
    norm_num at cut
  have equivalent (P : Poly k f) : aeval Q P=0 ↔ aeval M.outputs P=0 := by
    change P∈V ↔ P∈I
    rw [same]
  refine ⟨inj,Fintype.linearIndependent_iff.mpr (fun v van i ↦ Fintype.linearIndependent_iff.mp M.independent v ?_ i),
    equivalent⟩
  have testLin := (equivalent (linForm v)).mp (by simpa [linForm,smul_eq_C_mul] using van)
  simpa [linForm,smul_eq_C_mul] using testLin

/-- A three-dimensional image of a quadratic normal system with at
least four independent outputs is already dense on some linear
three-dimensional source. The kernel of substitution is identical. -/
theorem quaternaryNormal_dominantPlane (M : NormalForms k 4 f) (many : 4≤f)
    (upper : ∀ y,(jacobian M.outputs y).rank≤3) :
    ∃ E : Vec k 3 →ₗ[k] Vec k 4, Function.Injective E ∧
      LinearIndependent k (fun i ↦ linearPullback E (M.outputs i)) ∧
      (∀ P : Poly k f, aeval (fun i ↦ linearPullback E (M.outputs i)) P=0 ↔ aeval M.outputs P=0) := by
  classical
  obtain ⟨P,np,test⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent many
  let j : Fin f := ⟨0,by omega⟩
  obtain ⟨z,valid⟩ : ∃ z : Vec k 4, eval z (P*M.outputs j)≠0 := by
    by_contra! van
    exact mul_ne_zero np (M.independent.ne_zero j) (MvPolynomial.funext fun z ↦ (van z).trans (map_zero _).symm)
  rw [map_mul] at valid
  let A := (jacobian M.outputs z).mulVecLin
  let J := A.rangeRestrict
  have dim : finrank k A.range=3 := (finrank_range_mulVecLin _).trans
    ((upper z).antisymm (test z (left_ne_zero_of_mul valid)))
  have nonzero : J z≠0 := by
    intro trivial
    have row := congrArg (fun q : A.range ↦ q.val j) trivial
    have euler := congrArg (eval z) (M.quadratic j).sum_X_mul_pderiv
    simp only [map_sum,map_mul,eval_X,two_nsmul,map_add] at euler
    change ∑ i,eval z (pderiv i (M.outputs j))*z i=0 at row
    have eq : 2*eval z (M.outputs j)=0 := by
      rw [two_mul,←euler]
      simpa only [mul_comm] using row
    exact right_ne_zero_of_mul valid ((mul_eq_zero.mp eq).resolve_left (by norm_num))
  obtain ⟨R,right⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have inv (v) : J (R v)=v := DFunLike.congr_fun right v
  obtain ⟨c,one⟩ := Projective.exists_dual_eq_one k nonzero
  let lift : A.range →ₗ[k] Vec k 4 := R+c.smulRight (z-R (J z))
  have back (v) : J (lift v)=v := by
    change J (R v+c v • (z-R (J z)))=v
    rw [map_add,map_smul,map_sub,inv,inv,sub_self,smul_zero,add_zero]
  have through : lift (J z)=z := by
    change R (J z)+c (J z) • (z-R (J z))=z
    rw [one,one_smul]; abel
  let B := (finBasisOfFinrankEq k A.range dim).equivFun.symm
  let E := lift.comp B.toLinearMap
  let u := B.symm (J z)
  have point : E u=z := by change lift (B (B.symm _))=z; rw [B.apply_symm_apply,through]
  have identity (t) : J (E t)=B t := back _
  have independent : Function.Injective (A.comp E) := fun x y h ↦
    B.injective ((identity x).symm.trans ((Subtype.ext h : J (E x)=J (E y)).trans (identity y)))
  let Q (i) := linearPullback E (M.outputs i)
  have pull (v : Vec k 3) : jacobian Q v=jacobian M.outputs (E v)*E.toMatrix' := by
    ext i l
    exact gradientAt_linearPullback E (M.outputs i) v l
  have full : (jacobian Q u).rank=3 := by
    rw [pull,point,←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',
      LinearMap.finrank_range_of_inj independent,finrank_fin_fun]
  exact ⟨E,quaternaryNormal_fullRankPlane M upper E u full.ge⟩

end DimensionGrowth
