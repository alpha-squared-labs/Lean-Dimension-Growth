/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDiagonalBinary
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDiagonalLifts
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The unnormalized rank-two scalar bounds in the original five
output and three source coordinates. The diagonalizing frames and
binary shear are fixed before any additive character is chosen. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The action on covectors dual to the change of point coordinates. -/
def rankTwoDualFrame {n : ℕ} (S : Vec k n ≃ₗ[k] Vec k n) : Vec k n ≃ₗ[k] Vec k n :=
  let pair := dotProductEquiv k (Fin n)
  (pair.trans S.symm.dualMap).trans pair.symm

theorem rankTwoDualFrame_pair {n : ℕ} (S : Vec k n ≃ₗ[k] Vec k n) (c y : Vec k n) :
    dot (rankTwoDualFrame S c) (S y)=dot c y := by
  let pair := dotProductEquiv k (Fin n)
  change pair (pair.symm (S.symm.dualMap (pair c))) (S y)=_
  rw [pair.apply_symm_apply]
  change dot c (S.symm (S y))=_
  rw [S.symm_apply_apply]

private theorem adaptedSum [Fintype k] (H : NormalForms k 3 5) (S : Vec k 3 ≃ₗ[k] Vec k 3)
    (T : Vec k 5 ≃ₗ[k] Vec k 5) (κ : k) (model : ∀ x,T (H.mapValue x)=ternaryRankTwoValue κ (S x))
    (ψ : AddChar k ℂ) (c : Vec k 5) (p : Vec k 3) (v : Vec k 5) (w : Vec k 3) :
    ternaryScalarFibreSum ψ H.mapValue H.residual c p v w=
      ternaryScalarFibreSum ψ (ternaryRankTwoValue κ) (linearPullback S.symm.toLinearMap H.residual)
        (rankTwoDualFrame T c) (S p) (T v) (rankTwoDualFrame S w) := by
  unfold ternaryScalarFibreSum
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs => rw [←Equiv.sum_comp S.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  have co : (b • ternaryRankTwoValue κ (S x)+r • ternaryRankTwoValue κ (S x+S p)= -(T v)) ↔
      b • H.mapValue x+r • H.mapValue (x+p)= -v := by
    rw [←S.map_add,←model,←model,←T.map_smul,←T.map_smul,←T.map_add,show -(T v)=T (-v) from (map_neg T v).symm,T.injective.eq_iff]
  simp only [LinearEquiv.coe_toEquiv]
  simp only [co]
  simp only [←S.map_add,←model,rankTwoDualFrame_pair,eval_linearPullback,
    LinearEquiv.coe_toLinearMap,S.symm_apply_apply]

private theorem binaryCriterion [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (G : Poly k 3) (κ : k) (nk : κ≠0) (Λ : Vec k 2 →ₗ[k] Vec k 2)
    (shear : ∀ x,eval (binaryPlanePoint x) G=dot (Λ x) (binaryDiagonalValue κ x))
    (c v : Vec k 5) (p w : Vec k 3) (hp : p 2=0) (hv : binaryPlaneFrequency v) (np : p≠0) (nv : v≠0)
    (active : binaryPlaneFront c+Λ (binaryPlaneFront p)≠0)
    (off : dot c (ternaryRankTwoValue κ p)+eval p G≠0 ∨ dot c v+dot w p≠0) :
    ‖ternaryScalarFibreSum ψ (ternaryRankTwoValue κ) G c p v w‖≤residueSize k*(2*Real.sqrt (residueSize k)+26) := by
  let z := binaryPlaneFront p
  let y := binaryPlaneFront v
  let d := binaryPlaneFront c+Λ z
  let f := (dotProductEquiv k (Fin 2) y).comp Λ
  let l := binaryPlaneFront w-(dotProductEquiv k (Fin 2)).symm f
  have restore : binaryPlanePoint z=p := by
    funext i; fin_cases i <;> first | rfl | exact hp.symm
  have freq : Fin.append y (0:Vec k 3)=v := by
    funext i; fin_cases i <;> first | rfl | exact hv.1.symm | exact hv.2.1.symm | exact hv.2.2.symm
  have nz : z≠0 := fun zero ↦ np (restore.symm.trans (by rw [zero]; funext i; fin_cases i <;> rfl))
  have ny : y≠0 := fun zero ↦ nv (freq.symm.trans (by rw [zero]; funext i; fin_cases i <;> rfl))
  have fval : (dotProductEquiv k (Fin 2)).symm f ⬝ᵥ z=y ⬝ᵥ Λ z :=
    congrArg (fun g : Module.Dual k (Vec k 2) ↦ g z) ((dotProductEquiv k (Fin 2)).apply_symm_apply f)
  have cubic : dot d (binaryDiagonalValue κ z)=dot c (ternaryRankTwoValue κ p)+eval p G := by
    rw [←restore,shear]
    change (binaryPlaneFront c+Λ z) ⬝ᵥ _=_
    rw [add_dotProduct]
    congr 1
    simp [dot,ternaryRankTwoValue,binaryPlanePoint,binaryPlaneFront,binaryDiagonalValue,Fin.sum_univ_succ]
  have pairing : dot d y+dot l z=dot c v+dot w p := by
    change (binaryPlaneFront c+Λ z) ⬝ᵥ y+(binaryPlaneFront w-(dotProductEquiv k (Fin 2)).symm f) ⬝ᵥ z=_
    rw [add_dotProduct,sub_dotProduct,fval,dotProduct_comm (Λ z) y]
    have first : binaryPlaneFront c ⬝ᵥ y=dot c v := by
      simp [dot,binaryPlaneFront,y,hv.1,hv.2.1,hv.2.2,Fin.sum_univ_succ]
    have second : binaryPlaneFront w ⬝ᵥ z=dot w p := by
      simp [dot,z,binaryPlaneFront,hp,Fin.sum_univ_succ]
    rw [first,second]; abel
  rw [fiveTernary_diagonalBinary_sum ψ G κ Λ shear c v p w hp hv]
  apply binaryDiagonal_scalarBound ψ nt odd κ nk d z y l nz ny active
  intro a rad
  by_contra! zero
  have both : dot d y+dot l z=0 := by
    change d ⬝ᵥ y+dot l z=0
    rw [rad,dotProduct_smul]
    change a*dot d (binaryDiagonalValue κ z)+dot l z=0
    rw [zero.1,zero.2,mul_zero,add_zero]
  exact off.elim (· (cubic.symm.trans zero.1)) (· (pairing.symm.trans both))

/-- Off the binary plane the scalar fibre sum is O(q). On the binary
plane it is O(q^{3/2}) when the two projected frequencies are nonzero
and the adjusted normal twist survives. The two general scalar-phase
coefficients are tested in the original input coordinates. -/
theorem fiveTernary_rankTwo_scalarBounds :
    ∃ A : ℝ,0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],ringChar k≠2 →
      ∀ H : NormalForms k 3 5,ternaryProjectionRank 2 H →
      ∃ (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5) (Ω : Vec k 3 →ₗ[k] Vec k 2),
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (c : Vec k 5) (p : Vec k 3) (v : Vec k 5) (w : Vec k 3),
      (dot c (H.mapValue p)+eval p H.residual≠0 ∨ dot c v+dot w p≠0) →
      let special := (S p) 2=0 ∧ binaryPlaneFrequency (T v)
      let sum := ternaryScalarFibreSum ψ H.mapValue H.residual c p v w
      (¬special → ‖sum‖≤A*residueSize k) ∧
      (special → p≠0 → v≠0 → binaryPlaneFront (rankTwoDualFrame T c)+Ω p≠0 →
        ‖sum‖≤residueSize k*(2*Real.sqrt (residueSize k)+26)) := by
  obtain ⟨A,pos,rough⟩ := fiveTernary_diagonal_offPlaneBound
  refine ⟨A,pos,?_⟩
  intro k _ _ _ odd H rank
  obtain ⟨κ,S,T,nk,model⟩ := fiveTernary_rankTwo_coordinates H (NeZero.ne _) rank
  let G := linearPullback S.symm.toLinearMap H.residual
  have cubic : G.IsHomogeneous 3 := homogeneous_linearPullback _ H.cubic
  obtain ⟨Λ,shear⟩ := fiveTernary_diagonalBinary_shear G cubic κ nk
  let J : Vec k 3 →ₗ[k] Vec k 2 := LinearMap.funLeft k k (Fin.castAdd 1 : Fin 2 → Fin 3)
  let Ω := Λ.comp (J.comp S.toLinearMap)
  refine ⟨S,T,Ω,?_⟩
  intro ψ nt c p v w off
  have j : J (S p)=binaryPlaneFront (S p) := by funext i; fin_cases i <;> rfl
  have trans : dot (rankTwoDualFrame T c) (ternaryRankTwoValue κ (S p))+eval (S p) G≠0 ∨
      dot (rankTwoDualFrame T c) (T v)+dot (rankTwoDualFrame S w) (S p)≠0 := by
    simpa only [←model,rankTwoDualFrame_pair,G,eval_linearPullback,LinearEquiv.coe_toLinearMap,S.symm_apply_apply] using off
  dsimp only
  rw [adaptedSum H S T κ model]
  constructor
  · intro out
    apply rough k κ nk G cubic ψ nt _ _ _ _ _ trans
    unfold binaryPlaneFrequency at out
    tauto
  · rintro ⟨hp,hv⟩ np nv adjusted
    apply binaryCriterion ψ nt odd G κ nk Λ shear _ _ _ _ hp hv (S.map_ne_zero_iff.mpr np) (T.map_ne_zero_iff.mpr nv) _ trans
    simpa only [Ω,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,j] using adjusted

end DimensionGrowth
