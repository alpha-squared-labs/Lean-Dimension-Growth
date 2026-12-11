/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTwistDomain
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The inverse-centre polynomial family computes the original retained
sum on rational points. The auxiliary coordinate contributes one term
for each retained endpoint pair and scalar pair. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace PlaneBaseNonzero
variable {k : Type} [Field k] {m d : ℕ}

omit [Field k] in
private theorem headAppend {a b : ℕ} (x : Vec k a) (y : Vec k b) :
    front (Fin.append x y)=x := funext (Fin.append_left x y)
omit [Field k] in
private theorem tailAppend {a b : ℕ} (x : Vec k a) (y : Vec k b) :
    back (Fin.append x y)=y := funext (Fin.append_right x y)

private theorem rationalDomain (G : Mat k d) (P : Poly k (m+1))
    (z : Vec k (Base m d)) (q : Vec k (Fibre m)) :
    geomGrid ((twists G P).domain (extendVec (algebraMap k (Alg k)) z)) q ↔
      let V := values (RingHom.id k) G P z q
      V.equation=0 ∧ V.inverse=0 ∧ V.openMask≠0 := by
  let η := algebraMap k (Alg k)
  let V := values (RingHom.id k) G P z q
  have mapped : V.map η=values η G P (extendVec η z) (extendVec η q) :=
    values_map (RingHom.id k) η G P z q
  change ((values η G P (extendVec η z) (extendVec η q)).equation=0 ∧
    (values η G P (extendVec η z) (extendVec η q)).inverse=0 ∧
    (values η G P (extendVec η z) (extendVec η q)).openMask≠0) ↔ _
  rw [←mapped]
  change ((η ∘ V.equation) = 0 ∧ η V.inverse=0 ∧ η V.openMask≠0) ↔
    V.equation=0 ∧ V.inverse=0 ∧ V.openMask≠0
  simp only [funext_iff,Function.comp_apply,Pi.zero_apply,map_eq_zero,map_ne_zero]

private theorem fibreSum [Fintype k] (f : Vec k (Fibre m) → ℂ) :
    ∑ q,f q=∑ b : k,∑ r : k,∑ x : Vec k (m+1),∑ j : Vec k 1,f (Fin.append (Fin.append x ![b,r]) j) := by
  rw [←(splitEndpointCoordinates k ((m+1)+2) 1).symm.toEquiv.sum_comp,Fintype.sum_prod_type]
  rw [←(scalarCentreEquiv (k:=k) (t:=m+1)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 520000 in
theorem extensionTrace [Fintype k] (G : Mat k d) (P : Poly k (m+1)) (ψ : AddChar k ℂ)
    (p v c l : Vec k (m+1)) (du lu : Vec k d) :
    extensionSum (twists G P).family (Algebra.ofId k (Alg k)) ψ
      (Fin.append (Fin.append (Fin.append p v) (Fin.append du lu)) (Fin.append c l)) =
      ∑ b : k,∑ r : k,∑ x : Vec k (m+1),if planeBase_nonzeroKeep p v x b r then
        ψ (planeBase_nonzeroResidual G P p du lu x b r+dot c (r • ((x+p) 0 • (x+p)))+dot l x) else 0 := by
  classical
  let z := Fin.append (Fin.append p v) (Fin.append du lu)
  let T := twists G P
  rw [polynomialTwists_trace T rfl]
  unfold phaseSum
  rw [fibreSum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  let coefficient := b*x 0+r*(x+p) 0
  let oneInv : Vec k 1 := fun _ ↦ coefficient⁻¹
  let q (j : Vec k 1) := Fin.append (Fin.append x ![b,r]) j
  have mask (j : Vec k 1) : geomGrid (T.domain (extendVec (algebraMap k (Alg k)) z)) (q j) ↔
      planeBase_nonzeroKeep p v x b r ∧ j=oneInv := by
    rw [rationalDomain]
    have chart := valuesCriterion (RingHom.id k) G P z (q j)
    simp only [q,z,headAppend,tailAppend,Matrix.cons_val_zero,Matrix.cons_val_one] at chart
    rw [chart]
    apply and_congr_right
    intro _
    exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h,fun h ↦ congrFun h 0⟩
  let phase (j : Vec k 1) := eval (Fin.append z (q j)) T.phase+
    dot (Fin.append c l) (fun i ↦ eval (Fin.append z (q j)) (T.outputs i))
  change (∑ j : Vec k 1,if geomGrid (T.domain (extendVec (algebraMap k (Alg k)) z)) (q j) then ψ (phase j) else 0)=_
  simp_rw [mask]
  by_cases keep : planeBase_nonzeroKeep p v x b r
  · simp only [keep,true_and,ite_true,Finset.sum_ite_eq',Finset.mem_univ]
    apply congrArg ψ
    have pv := polynomials_eval (RingHom.id k) G P z (q oneInv)
    have ph : eval (Fin.append z (q oneInv)) T.phase=(values (RingHom.id k) G P z (q oneInv)).phase :=
      congrArg Values.phase pv
    have ov : (fun i ↦ eval (Fin.append z (q oneInv)) (T.outputs i))=(values (RingHom.id k) G P z (q oneInv)).outputs :=
      congrArg Values.outputs pv
    simp only [phase,ph,ov,values,z,q,headAppend,tailAppend,Matrix.cons_val_zero,Matrix.cons_val_one,RingHom.id_apply]
    let ff := (2:k)⁻¹ • (lu+(r*(x+p) 0) • (G *ᵥ du))
    change b*eval x P+r*eval (x+p) P+r*(x+p) 0*2⁻¹*quad G du-2*coefficient⁻¹*quad G⁻¹ ff+
      dot (Fin.append c l) (Fin.append (r • ((x+p) 0 • (x+p))) x)=_
    rw [show dot (Fin.append c l) (Fin.append (r • ((x+p) 0 • (x+p))) x)=dot c (r • ((x+p) 0 • (x+p)))+dot l x by
      simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]]
    change _=b*eval x P+r*eval (x+p) P+r*(x+p) 0/2*quad G du-quad G⁻¹ ff/(coefficient/2)+_+_
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring
  · simp [keep]

end PlaneBaseNonzero

theorem planeBase_nonzeroExtensionTrace {k : Type} [Field k] [Fintype k] {n m d a : ℕ}
    (F : Poly k n) (G : Mat k d) (P : Poly k (m+1))
    (e : Vec k n ≃ₗ[k] (Vec k (m+1) × Vec k ((m+1)+d)))
    (sym : G.IsSymm) (unit : IsUnit G) (even : d=2*a)
    (block : ∀ c x u,eval (e.symm (c,Fin.append x u)) F=
      dot c (x 0 • x)+x 0/2*quad G u+eval x P)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k n) :
    let Y := fun z : Vec k n ↦ front (n:=d) (e z).2 0
    let p := front (n:=d) (e h).2
    let du := back (m:=m+1) (e h).2
    let c := (e h).1
    let v := normalCovector e w
    let ell := tangentCovector e w
    scalarPiece ψ F {z | Y z≠0} (fun _ z b r ↦ b*r*(b+r)≠0 ∧ b*Y z+r*Y (z+h)≠0) h w =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^(m+1)*
        ((quadraticChar k ((-1)^a*G.det):ℂ)*(Fintype.card k:ℂ)^a)*
      extensionSum (PlaneBaseNonzero.twists G P).family (Algebra.ofId k (Alg k)) ψ
        (Fin.append (Fin.append (Fin.append p v) (Fin.append du (back (m:=m+1) ell))) (Fin.append c (front (n:=d) ell))) := by
  intro Y p du c v ell
  rw [PlaneBaseNonzero.extensionTrace]
  exact planeBase_nonzeroTrace F G P e sym unit even block ψ nt odd h w

end DimensionGrowth
