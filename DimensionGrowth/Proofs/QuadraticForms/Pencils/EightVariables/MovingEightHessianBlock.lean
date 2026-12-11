/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightJacobian
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import Mathlib.Algebra.MvPolynomial.Funext

/-! Full Hessian rank in the original eight-variable moving presentation. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
namespace MovingEightHessian
variable {k : Type} [Field k]

private def low : Fin 3 → Fin 8 := ![0,1,2]
private def mid : Fin 2 → Fin 8 := ![3,4]
private def high : Fin 3 → Fin 8 := ![5,6,7]

private theorem rowBlocks (M : Mat k 8) (v : Vec k 8) (i : Fin 8) :
    (M *ᵥ v) i = (M i ∘ low) ⬝ᵥ (v ∘ low) + (M i ∘ mid) ⬝ᵥ (v ∘ mid) + (M i ∘ high) ⬝ᵥ (v ∘ high) := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,low,mid,high,Function.comp_def]
  ring

private theorem borderedRank [CharZero k] (M : Mat k 8) (sym : M.IsSymm)
    (A : Mat k 2) (J : Mat k 3) (ha : A.det ≠ 0) (hj : J.det ≠ 0)
    (mix : ∀ i j, M (high i) (low j)=J i j)
    (last : ∀ i j, M (high i) (high j)=0)
    (cross : ∀ i j, M (high i) (mid j)=0)
    (diag : ∀ i j, M (mid i) (mid j)=2*A i j) : 8≤M.rank := by
  have inj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    change M *ᵥ v=0 at hv
    have l : J *ᵥ (v ∘ low)=0 := by
      funext i
      have row := (rowBlocks M v (high i)).symm.trans (congrFun hv (high i))
      simpa [Matrix.mulVec,dotProduct,Function.comp_def,mix,last,cross] using row
    have vl := Matrix.mulVec_injective_of_det_ne_zero hj (l.trans (J.mulVec_zero).symm)
    have dit (i j) : M (mid i) (high j)=0 := (sym.apply _ _).trans (cross j i)
    have vm : A *ᵥ (v ∘ mid)=0 := by
      funext i
      have row := (rowBlocks M v (mid i)).symm.trans (congrFun hv (mid i))
      rw [vl,dotProduct_zero,zero_add] at row
      have eq : 2*((A *ᵥ (v ∘ mid)) i)=0 := by
        simp only [Matrix.mulVec,dotProduct,Function.comp_apply,diag,dit,zero_mul,Finset.sum_const_zero,add_zero,Pi.zero_apply,mul_assoc] at row
        simpa only [Matrix.mulVec,dotProduct,Function.comp_apply,Finset.mul_sum] using row
      exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
    have vz := Matrix.mulVec_injective_of_det_ne_zero ha (vm.trans (A.mulVec_zero).symm)
    have jt (i j) : M (low i) (high j)=J j i := (sym.apply _ _).trans (mix j i)
    have top : Jᵀ *ᵥ (v ∘ high)=0 := by
      funext i
      have row := (rowBlocks M v (low i)).symm.trans (congrFun hv (low i))
      rw [vl,vz,dotProduct_zero,dotProduct_zero,zero_add,zero_add] at row
      simpa [Matrix.mulVec,dotProduct,Function.comp_def,jt] using row
    have vh := Matrix.mulVec_injective_of_det_ne_zero (J.det_transpose ▸ hj : Jᵀ.det ≠ 0)
      (top.trans (Jᵀ.mulVec_zero).symm)
    funext i
    fin_cases i <;> first | exact congrFun vl 0 | exact congrFun vl 1 | exact congrFun vl 2 |
      exact congrFun vz 0 | exact congrFun vz 1 | exact congrFun vh 0 | exact congrFun vh 1 | exact congrFun vh 2))
  exact (M.rank_of_isUnit (Matrix.mulVec_injective_iff_isUnit.mp inj)).ge

private def binary (f : Poly k 2) : Poly k 8 := rename (Fin.castAdd 6) f
private theorem binary_low (f : Poly k 2) (i : Fin 2) :
    pderiv (i.castAdd 6) (binary f)=binary (pderiv i f) := pderiv_rename (Fin.castAdd_injective 2 6) i f
private theorem binary_away (f : Poly k 2) (i : Fin 8) (hi : (2 : ℕ) ≤ (i : ℕ)) : pderiv i (binary f)=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro bad
  obtain ⟨v,_,hv⟩ := mem_vars_rename (Fin.castAdd 6) f bad
  have vlt := v.isLt
  have eq := congrArg Fin.val hv
  change v.val=i.val at eq
  omega

private def member (P : Pencil k 2) (i j : Fin 2) : Poly k 8 := X 0 * C (P.M₀ i j)+X 1*C (P.M₁ i j)
private def equation (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Poly k 8 :=
  X 5*(X 0*X 2+binary (b 0))+X 6*(X 1*X 2+binary (b 1))+X 7*binary H +
    X 3*(member P 0 0 * X 3 + member P 0 1 * X 4)+X 4*(member P 1 0 * X 3 + member P 1 1 * X 4)+
    binary (P.b 0)*X 3+binary (P.b 1)*X 4+binary P.C

private abbrev Coords (k : Type) := (Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k)
private def coordinates : Vec k 8 →ₗ[k] Coords k where
  toFun z := ((![z 0,z 1],![z 3,z 4]),((![z 5,z 6],z 2),z 7))
  map_add' x y := by ext i <;> first | fin_cases i <;> rfl | rfl
  map_smul' s x := by ext i <;> first | fin_cases i <;> rfl | rfl

private theorem binary_zero (f : Poly k 2) : pderiv 0 (binary f)=binary (pderiv 0 f) := binary_low f 0
private theorem binary_one (f : Poly k 2) : pderiv 1 (binary f)=binary (pderiv 1 f) := binary_low f 1

private theorem evalBinary (z : Vec k 8) (f : Poly k 2) : eval z (binary f)=eval ![z 0,z 1] f := by
  rw [binary,eval_rename]
  apply congrArg (fun y : Vec k 2 ↦ eval y f)
  funext i
  fin_cases i <;> rfl

private theorem evalEquation (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 8) :
    let u := coordinates z
    eval z (equation P b H) =
      dot u.2.1.1 (fun i ↦ u.1.1 i*u.2.1.2+eval u.1.1 (b i))+u.2.2*eval u.1.1 H +
        quad (P.matrix u.1.1) u.1.2+dot (fun i ↦ eval u.1.1 (P.b i)) u.1.2+eval u.1.1 P.C := by
  simp [coordinates,equation,member,evalBinary,quad,dot,Pencil.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

private theorem dHigh (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (i : Fin 3) :
    pderiv (high i) (equation P b H) = ![X 0*X 2+binary (b 0),X 1*X 2+binary (b 1),binary H] i := by
  fin_cases i <;> simp (disch := decide) [high,equation,member,pderiv_mul,pderiv_X,Pi.single_apply,binary_away]

private theorem hessianBlocks [CharZero k] (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (t : Vec k 2) (ξ : k)
    (ha : (P.matrix t).det ≠ 0) (hj : (movingEightOutputJacobian b H t ξ).det ≠ 0) :
    let z : Vec k 8 := ![t 0,t 1,ξ,0,0,0,0,0]
    8 ≤ (hessian (equation P b H) z).rank := by
  intro z
  have tz : (![t 0,t 1] : Vec k 2)=t := by ext i; fin_cases i <;> rfl
  have sym := hessian_isSymm (equation P b H) z
  apply borderedRank _ sym (P.matrix t) (movingEightOutputJacobian b H t ξ) ha hj
  · intro i j
    rw [←sym.apply]
    change eval z (pderiv (low j) (pderiv (high i) (equation P b H))) = _
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [low,movingEightOutputJacobian,z,pderiv_mul,pderiv_X,
      Pi.single_apply,binary_zero,binary_one,binary_away,evalBinary,tz]
  · intro i j
    change eval z (pderiv (high i) (pderiv (high j) (equation P b H))) = _
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [high,pderiv_mul,pderiv_X,Pi.single_apply,binary_away]
  · intro i j
    rw [←sym.apply]
    change eval z (pderiv (mid j) (pderiv (high i) (equation P b H))) = _
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [mid,pderiv_mul,pderiv_X,Pi.single_apply,binary_away]
  · intro i j
    have s₀ := P.sym₀.apply (0 : Fin 2) 1
    have s₁ := P.sym₁.apply (0 : Fin 2) 1
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [hessian,mid,equation,member,z,Pencil.matrix,pderiv_mul,
      pderiv_X,Pi.single_apply,binary_away,s₀,s₁] <;> ring

end MovingEightHessian
open MovingEightHessian in
/-- A moving eight-variable cubic in characteristic zero has a full-rank
Hessian at a point of its original coordinate space. -/
theorem movingEight_fullHessian {k : Type} [Field k] [CharZero k] {G : Poly k 8}
    (hom : G.IsHomogeneous 3) (model : movingEight G) : ∃ x, 8 ≤ (hessian G x).rank := by
  classical
  obtain ⟨P,b,H,_,qH,nH,reg,_,R,onto,ev⟩ := model
  obtain ⟨t,ξ,ha,hj⟩ := movingEight_jacobianWitness P reg b H qH nH
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let L := J.comp (coordinates (k:=k))
  have lift (z : Vec k 8) : R (L z)=coordinates z := LinearMap.congr_fun right _
  have eq : linearPullback L G=equation P b H := by
    apply MvPolynomial.funext
    intro z
    rw [eval_linearPullback,ev,lift,evalEquation]
  let z : Vec k 8 := ![t 0,t 1,ξ,0,0,0,0,0]
  refine ⟨L z,?_⟩
  have full := hessianBlocks P b H t ξ ha hj
  change 8≤(hessian (equation P b H) z).rank at full
  rw [←eq,cubicHessian_linearPullback L hom] at full
  exact full.trans ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..))

end DimensionGrowth
