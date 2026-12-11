/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! The zero-endpoint remainder in `Claim.finiteFourNormalBase` at the full number of outputs.
The free-coordinate sum contributes q^(f−2) and the discarded endpoints
cost O(q²) off H(p)=v=0. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem finiteBase_pair_boundOfTrace_outputs (f : ℕ) (two : 2≤f) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (f+4))
      (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f) (M : NormalForms (Alg k) 4 f),
      M.base.Finite → (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (h l : Vec k (f+4)),
      let z := Fin.append (e h).2 (normalCovector e l)
      let w := Fin.append (e h).1 (tangentCovector e l)
      ¬geomGrid (endpointZeroParameters M) z →
      ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖ ≤
        residueSize k^(f-2)*(‖twoEndpointTrace H M ψ z w‖+C*residueSize k^2) := by
  obtain ⟨C,cp,error⟩ := finiteBase_endpointTraceRemainder 4 f
  refine ⟨C,cp,?_⟩
  intro k _ _ F e H M base defn form ψ nt h l z w off
  let φ := algebraMap k (Alg k)
  let c := (e h).1
  let p := (e h).2
  let v := normalCovector e l
  let u := tangentCovector e l
  let g (s : Vec k (4+2)) := let x := front s
    back s 0*eval x H.residual+back s 1*(dot c (H.mapValue (x+p))+eval (x+p) H.residual)+dot u x
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  have out (x) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ (eval x (H.outputs i))=eval _ (M.outputs i)
    rw [defn]
    exact MvPolynomial.map_eval φ x (H.outputs i)
  have away : ¬(M.mapValue (extendVec φ p)=0 ∧ extendVec φ v=0) := by
    apply mt _ off
    intro inside
    change M.mapValue (extendVec φ (front (Fin.append p v)))=0 ∧ extendVec φ (back (Fin.append p v))=0
    rwa [head,tail]
  have small := error k M base (extendVec φ p) (extendVec φ v) away ψ g
  have traceEq : twoEndpointTrace H M ψ z w =
      phaseSum ψ {x | geomGrid (twoEndpointFiber M (extendVec φ p) (extendVec φ v)) x} g := by
    unfold twoEndpointTrace
    rw [show z=Fin.append p v from rfl,head,tail]
    apply congrArg (phaseSum ψ _)
    funext s
    let t : Vec k 4 := front s
    let b := back s 0
    let r := back s 1
    change b*eval t H.residual+r*eval (t+p) H.residual+
      dot (Fin.append c u) (Fin.append (r • H.mapValue (t+p)) t)=
      b*eval t H.residual+r*(dot c (H.mapValue (t+p))+eval (t+p) H.residual)+dot u t
    have pairing : dot (Fin.append c u) (Fin.append (r • H.mapValue (t+p)) t)=
        r*dot c (H.mapValue (t+p))+dot u t := by
      have block (a : Vec k f) := (show dot (Fin.append c u) (Fin.append a t)=dot c a+dot u t by
        rw [dot,Fin.sum_univ_add (a:=f) (b:=4)]
        simp [dot,-Fin.natAdd_eq_addNat])
      rw [block]
      exact congrArg (·+dot u t) (dotProduct_smul _ _ _)
    rw [pairing]; ring
  have formula := normalPair_exactOrthogonality F e M H.mapValue (fun x ↦ eval x H.residual) out form ψ nt h l
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  rw [formula,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast,traceEq]
  change q⁻¹^2*q^f*‖phaseSum ψ _ g‖≤q^(f-2)*_
  have factor : q⁻¹^2*q^f=q^(f-2) := by
    conv_lhs => rw [show f=(f-2)+2 by omega,pow_add]
    field_simp
  rw [factor]
  exact mul_le_mul_of_nonneg_left small (pow_nonneg qp.le _)

end DimensionGrowth
