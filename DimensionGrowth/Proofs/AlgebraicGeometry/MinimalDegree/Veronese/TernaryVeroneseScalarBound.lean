/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryExceptionalPhase
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel

/-! An unnormalized six-ternary fibre sum. Off the cubic and pairing
equations the bound holds on every endpoint fibre, so it can be
applied separately to the few lifts of a five-coordinate covector. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

def ternaryScalarFibreSum {k : Type} [Field k] [Fintype k] {f : ℕ} (ψ : AddChar k ℂ)
    (H : Vec k 3 → Vec k f) (G : Poly k 3) (c : Vec k f) (p : Vec k 3) (v : Vec k f) (w : Vec k 3) : ℂ :=
  ∑ b : k,∑ r : k,∑ x : Vec k 3,if b*r*(b+r)≠0 ∧ b • H x+r • H (x+p)= -v then
    ψ (b*eval x G+r*(dot c (H (x+p))+eval (x+p) G)+dot w x) else 0

/-- Without a dimension condition, off the two simultaneous coefficient
zeros the unnormalized complete Veronese endpoint sum is O(q). -/
theorem sixTernary_completeFibre_bound :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (G : Poly k 3),
      G.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (c : Vec k 6) (p : Vec k 3) (v : Vec k 6) (w : Vec k 3),
      dot c (sixTernarySquare p)+eval p G≠0 ∨ dot c v+dot w p≠0 →
      ‖ternaryScalarFibreSum ψ sixTernarySquare G c p v w‖≤C*residueSize k := by
  obtain ⟨D,dp,small⟩ := normalPair_dimension_bound 3 6 (by decide)
  let C := max D 16
  refine ⟨C,dp.trans_le (le_max_left ..),?_⟩
  intro k _ _ _ G hom ψ nt c p v w off
  let K := Alg k
  let φ := algebraMap k K
  let E := splitEndpointCoordinates k 6 3
  let M := squareNormalForms K
  let H := squareNormalForms k
  let shift (i : Fin 3) : Fin 9 := i.natAdd 6
  let F : Poly k 9 := (∑ i : Fin 6,X (i.castAdd 3)*rename shift (H.outputs i))+rename shift G
  have cubic : F.IsHomogeneous 3 := (IsHomogeneous.sum _ _ _ fun i _ ↦
    (isHomogeneous_X k (i.castAdd 3)).mul (H.quadratic i).rename_isHomogeneous).add hom.rename_isHomogeneous
  have form (a : Vec k 6) (x : Vec k 3) : eval (E.symm (a,x)) F=dot a (sixTernarySquare x)+eval x G := by
    change eval (Fin.append a x) F=_
    have backEq : Fin.append a x ∘ shift=x := funext (Fin.append_right a x)
    simp only [F,map_add,map_sum,map_mul,eval_X,eval_rename,backEq,Fin.append_left,H,squareNormalForms,square_eval,dot]
  have out (x) : extendVec φ (sixTernarySquare x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ ((sixTernarySquare x) i)=eval (extendVec φ x) ((squareNormalForms K).outputs i)
    rw [show (squareNormalForms K).outputs i=sixTernarySquare X i from rfl,square_eval]
    fin_cases i <;> simp [sixTernarySquare,extendVec]
  let h := E.symm (c,p)
  let J := endpointDualCoordinates E
  let l := J.symm (v,w)
  have ep : (E h).2=p := congrArg Prod.snd (E.apply_symm_apply _)
  have ec : (E h).1=c := congrArg Prod.fst (E.apply_symm_apply _)
  have nv : normalCovector E l=v := congrArg Prod.fst (J.apply_symm_apply _)
  have tw : tangentCovector E l=w := congrArg Prod.snd (J.apply_symm_apply _)
  have norm := normalPair_sumCoordinates F E sixTernarySquare (fun x ↦ eval x G) form ψ nt h l
  dsimp only at norm
  rw [ec,ep,nv,tw] at norm
  let T := scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have normalized : ‖T‖=q^4*‖ternaryScalarFibreSum ψ sixTernarySquare G c p v w‖ := by
    rw [show T=_ from norm,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
    change q⁻¹^2*q^6*_=_ 
    rw [show q⁻¹^2*q^6=q^4 by field_simp]
    rfl
  let S := fullEndpointFiber M (extendVec φ (E h).2) (extendVec φ (normalCovector E l))
  have bd : ‖T‖≤C*q^5 := by
    by_cases low : dimAtMost S 1
    · exact (small k 9 F E M sixTernarySquare _ out form ψ nt h l 1 low).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le _))
    have upper := sixTernary_fullEndpoint_dimension M (extendVec φ (E h).2) (extendVec φ (normalCovector E l))
    have dim : 2≤affineDim S := by
      rcases upper with empty|⟨d,hd,le⟩
      · exact (low (Or.inl empty)).elim
      have eq : d=2 := by by_contra ne;exact low (Or.inr ⟨d,hd,by omega⟩)
      rw [show affineDim S=d from hd,eq];rfl
    have val : eval h F=dot c (sixTernarySquare p)+eval p G := form c p
    have pair : dot l h=dot c v+dot w p := by
      rw [show h=E.symm (c,p) from rfl,endpoint_dualFrame,nv,tw,show dot v c=dot c v from dotProduct_comm v c]
    exact (sixTernary_highPhase F cubic E M sixTernarySquare _ out form ψ nt h l dim (by rwa [val,pair])).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le _))
  rw [normalized] at bd
  exact le_of_mul_le_mul_left (bd.trans_eq (by ring : C*q^5=q^4*(C*q))) (pow_pos qp 4)

end DimensionGrowth
