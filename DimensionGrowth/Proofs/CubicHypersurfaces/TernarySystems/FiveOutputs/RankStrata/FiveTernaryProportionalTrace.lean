/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace

/-! The proportional-output trace of the square projection centre on
the original finite field. The aligned and punctured pieces have
different exceptional twisting frequencies. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem fiveTernary_proportional_trace (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ : k) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) :
    let a := p 2
    let m := dot c (ternarySquareCentreMap p)
    let d := dot l p
    let e := l 2-μ*squareCentreMixedCoefficient c p
    twoEndpointTrace H M ψ (Fin.append p (squareCentreFrequency p μ 0)) (Fin.append c l)=
      (∑ s : k,∑ r : k,if squareBoundaryOpen μ s r then ψ (r*(s+1)^2*(m+κ*a^3)+s*(d-μ*κ*a^3)) else 0)+
      ∑ s : k,∑ y : k,if squareInteriorOpen μ s y then
        ψ ((κ*μ/(s*(s+1)))*y^3+(e-3*κ*μ*a^2)*y+(d-μ*m-2*κ*μ*a^3)*s-μ*m-κ*μ*a^3) else 0 := by
  intro a m d e
  let v := squareCentreFrequency p μ 0
  let g (z : Vec k (3+2)) := let x : Vec k 3 := front z
    back z 0*eval x H.residual+back z 1*eval (x+p) H.residual+
      dot (Fin.append c l) (Fin.append (back z 1 • H.mapValue (x+p)) x)
  have exactTrace : twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)=
      ∑ z : Vec k (3+2),if z∈twoEndpointFiber H p v then ψ (g z) else 0 := by
    unfold twoEndpointTrace phaseSum
    rw [show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)]
    simp only [Set.mem_ofPred_eq,rational_twoEndpointFiber H M defined]
    rfl
  have phase (x : Vec k 3) (b r : k) : g (Fin.append x ![b,r])=
      r*dot c (ternarySquareCentreMap (x+p))+dot l x+κ*(b*(x 2)^3+r*((x+p) 2)^3) := by
    have pairing (u : Vec k 5) : dot (Fin.append c l) (Fin.append u x)=dot c u+dot l x := by
      rw [dot,Fin.sum_univ_add (a:=5) (b:=3)]
      simp [dot,-Fin.natAdd_eq_addNat]
    simp only [g,show front (Fin.append x ![b,r])=x from funext (Fin.append_left x ![b,r]),
      show back (Fin.append x ![b,r])=![b,r] from funext (Fin.append_right x ![b,r]),
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,res,pairing,model]
    rw [show dot c (r • ternarySquareCentreMap (x+p))=r*dot c _ from dotProduct_smul ..]
    ring
  change twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)=_
  rw [exactTrace,fiveTernary_proportional_reindex H model p P μ]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with mask
    · apply congrArg ψ
      change g (Fin.append _ ![squareBoundaryScalar μ s r,r])=_
      rw [phase,squareCentreEndpointPoint_add]
      have radial (t : k) : dot c (ternarySquareCentreMap (squareCentreEndpointPoint p t 0))=t^2*m := by
        simp [m,dot,ternarySquareCentreMap,squareCentreEndpointPoint,Fin.sum_univ_succ];ring
      have lin : dot l (squareCentreEndpointPoint p s 0)=s*d := by
        simp [d,dot,squareCentreEndpointPoint,Fin.sum_univ_succ];ring
      rw [radial,lin]
      change r*((s+1)^2*m)+s*d+κ*(squareBoundaryScalar μ s r*(0+a*s)^3+r*(0+a*(s+1))^3)=_
      simp only [zero_add,←mul_assoc]
      exact squareBoundary_phase s a μ r κ m d mask.1
    · rfl
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with mask
    · apply congrArg ψ
      obtain ⟨_,ns,nt,ny⟩ := mask
      have b : squareCentreLeftScalar μ 0 s y=μ/s := by unfold squareCentreLeftScalar;field_simp;ring
      have r : squareCentreRightScalar μ 0 s y= -μ/(s+1) := by unfold squareCentreRightScalar;field_simp;ring
      change g (Fin.append _ ![μ/s,-μ/(s+1)])=_
      rw [phase,←b,←r,fiveTernary_exceptionalPhase p c l μ 0 κ s y ns nt ny]
      simp only [zero_mul,add_zero]
      exact squareInterior_phase s y a μ κ m (d-μ*m) e ns nt ny
    · rfl

/-- The full proportional trace costs at most two copies of the affine
plane. Away from the two specified pairs of frequency equations it has
size at most q(8+2√q); with zero residual cube it has size at most 9q. -/
theorem fiveTernary_proportional_trace_bounds [NeZero (2:k)] (p3 : ringChar k≠3)
    (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ : k) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let a := p 2
    let m := dot c (ternarySquareCentreMap p)
    let d := dot l p
    let e := l 2-μ*squareCentreMixedCoefficient c p
    let V := twoEndpointTrace H M ψ (Fin.append p (squareCentreFrequency p μ 0)) (Fin.append c l)
    let q := residueSize k
    ‖V‖≤2*q^2 ∧ ((m+κ*a^3≠0 ∨ d-μ*κ*a^3≠0) →
      (κ≠0 ∨ μ=0 ∨ d-μ*m≠0 ∨ e≠0) → ‖V‖≤q*(8+2*Real.sqrt q) ∧ (κ=0 → ‖V‖≤9*q)) := by
  intro a m d e V q
  let B := ∑ s : k,∑ r : k,if squareBoundaryOpen μ s r then ψ (r*(s+1)^2*(m+κ*a^3)+s*(d-μ*κ*a^3)) else 0
  let I := ∑ s : k,∑ y : k,if squareInteriorOpen μ s y then
    ψ ((κ*μ/(s*(s+1)))*y^3+(e-3*κ*μ*a^2)*y+(d-μ*m-2*κ*μ*a^3)*s-μ*m-κ*μ*a^3) else 0
  have trace : V=B+I := fiveTernary_proportional_trace H M defined model κ res p P μ c l ψ
  have tri : ‖V‖≤‖B‖+‖I‖ := trace ▸ norm_add_le B I
  have plane (g : k → k → ℂ) (unit : ∀ s y,‖g s y‖≤1) : ‖∑ s : k,∑ y : k,g s y‖≤q^2 := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun s _ ↦ (norm_sum_le ..).trans
      (Finset.sum_le_sum fun y _ ↦ unit s y)).trans_eq ?_)
    simp [q,residueSize,pow_two]
  have qp : 1≤q := by
    change 1≤(Fintype.card k:ℝ)
    exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have sq : 1≤Real.sqrt q := (Real.one_le_sqrt.mpr qp)
  constructor
  · have bc : ‖B‖≤q^2 := plane _ (fun s r ↦ by split_ifs <;> simp [AddChar.norm_apply])
    have ic : ‖I‖≤q^2 := plane _ (fun s y ↦ by split_ifs <;> simp [AddChar.norm_apply])
    linarith
  · intro active other
    have bc : ‖B‖≤7*q := fiveTernary_proportional_boundarySum ψ nt _ _ _ active
    by_cases silent : μ=0
    · have ic : I=0 := by simp [I,squareInteriorOpen,silent]
      rw [ic,norm_zero,add_zero] at tri
      exact ⟨tri.trans (bc.trans (by nlinarith [mul_nonneg (by linarith : 0≤q) (Real.sqrt_nonneg q)])),
        fun _ ↦ by linarith⟩
    by_cases zero : κ=0
    · have lin := fiveTernary_proportional_interiorLinearSum ψ nt μ (d-μ*m) e (-μ*m)
        ((other.resolve_left (not_not.mpr zero)).resolve_left silent)
      have ic : ‖I‖≤2*q := by
        dsimp only [I]
        simpa [zero,add_comm,add_left_comm,sub_eq_add_neg] using lin
      have nine : ‖V‖≤9*q := by linarith
      exact ⟨nine.trans (by nlinarith [mul_le_mul_of_nonneg_left sq (show 0≤q by linarith)]),fun _ ↦ nine⟩
    · have cub := fiveTernary_proportional_interiorCubicSum ψ nt p3 μ (κ*μ)
        (d-μ*m-2*κ*μ*a^3) (e-3*κ*μ*a^2) (-(μ*m)-κ*μ*a^3) (mul_ne_zero zero silent)
      have ic : ‖I‖≤q*(1+2*Real.sqrt q) := by simpa [I,sub_eq_add_neg,add_assoc] using cub
      exact ⟨by linarith [show 7*q+q*(1+2*Real.sqrt q)=q*(8+2*Real.sqrt q) by ring],
        fun h ↦ (zero h).elim⟩

end DimensionGrowth
