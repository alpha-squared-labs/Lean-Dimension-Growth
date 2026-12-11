/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum

/-! The normalized scalar sum on a rational free plane, with the
zero-output locus removed at both endpoints, is the actual trace on
the moving two-endpoint variety. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Reduced trace with a prescribed subset of the two scalar variables. -/
@[expose] def twoEndpointTraceOn {k : Type} [Field k] [Fintype k] {t f : ℕ}
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f) (ψ : AddChar k ℂ)
    (test : k → k → Prop) (z : Vec k (t+f)) (w : Vec k (f+t)) : ℂ :=
  phaseSum ψ {s | geomGrid (twoEndpointFiber M (extendVec (algebraMap k (Alg k)) (front z))
    (extendVec (algebraMap k (Alg k)) (back z))) s ∧ test (back s 0) (back s 1)} (fun s ↦
      back s 0*eval (front s) H.residual + back s 1*eval (front s+front z) H.residual +
        dot w (Fin.append (back s 1 • H.mapValue (front s+front z)) (front s)))

theorem maskedEndpointPair_traceOn {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (test : k → k → Prop) :
    scalarPiece ψ F {x | H.mapValue (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0 ∧ test b r) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f *
        twoEndpointTraceOn H M ψ test (Fin.append (e h).2 (normalCovector e l))
          (Fin.append (e h).1 (tangentCovector e l)) := by
  classical
  let d := (e h).1
  let p := (e h).2
  let v := normalCovector e l
  let w := tangentCovector e l
  let ι := algebraMap k (Alg k)
  let U := {x | H.mapValue x≠0}
  let pack := scalarCentreEquiv (k:=k) (t:=t)
  have output (x) : M.mapValue (extendVec ι x)=extendVec ι (H.mapValue x) := by
    funext i
    change eval _ (M.outputs i)=ι (eval x (H.outputs i))
    rw [defn]
    exact (MvPolynomial.map_eval ι x _).symm
  have nz (u : Vec k f) : extendVec ι u≠0 ↔ u≠0 := by
    simp only [ne_eq,funext_iff,extendVec,Pi.zero_apply,map_eq_zero]
  let S := twoEndpointFiber M (extendVec ι p) (extendVec ι v)
  have mem (a r : k) (x : Vec k t) :
      geomGrid S (pack (a,r,x)) ↔
        ((x∈U ∧ x+p∈U) ∧ a*r*(a+r)≠0) ∧ a • H.mapValue x+r • H.mapValue (x+p)= -v := by
    let z := pack (a,r,x)
    have fx : front (extendVec ι z)=extendVec ι x := by
      funext i; simp [z,pack,scalarCentreEquiv,extendVec,front]
    have sr (i : Fin 2) : back (extendVec ι z) i=ι (![a,r] i) := by
      simp [z,pack,scalarCentreEquiv,extendVec,back]
    have add : extendVec ι x+extendVec ι p=extendVec ι (x+p) := by ext; simp [extendVec]
    change back (extendVec ι z) 0*back (extendVec ι z) 1*(back (extendVec ι z) 0+back (extendVec ι z) 1)≠0 ∧
      M.mapValue (front (extendVec ι z))≠0 ∧ M.mapValue (front (extendVec ι z)+extendVec ι p)≠0 ∧
      back (extendVec ι z) 0 • M.mapValue (front (extendVec ι z))+
      back (extendVec ι z) 1 • M.mapValue (front (extendVec ι z)+extendVec ι p) = -extendVec ι v ↔ _
    simp only [sr,Matrix.cons_val_zero,Matrix.cons_val_one,←map_add,←map_mul,map_ne_zero,fx,add,output,nz,
      U,Set.mem_ofPred_eq]
    have eq : ι a • extendVec ι (H.mapValue x)+ι r • extendVec ι (H.mapValue (x+p))= -extendVec ι v ↔
        a • H.mapValue x+r • H.mapValue (x+p)= -v := by
      simp only [funext_iff,extendVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,←map_mul,←map_add,
        ←map_neg,ι.injective.eq_iff]
    rw [eq]
    tauto
  change scalarPiece ψ F {y | (e y).2∈U} (fun _ _ b r ↦ b*r*(b+r)≠0 ∧ test b r) h l=_
  rw [normalPair_sumCoordinatesOnWhere F e U H.mapValue (fun x ↦ eval x H.residual) form ψ nt h l
    (fun _ b r ↦ b*r*(b+r)≠0 ∧ test b r)]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*z)
  unfold twoEndpointTraceOn phaseSum
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  change _=∑ s : Vec k (t+2),@ite ℂ (geomGrid (twoEndpointFiber M (extendVec ι (front (Fin.append p v)))
    (extendVec ι (back (Fin.append p v)))) s ∧ test (back s 0) (back s 1)) (Classical.propDecidable _) (ψ _) 0
  rw [head,tail,←pack.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  rw [show geomGrid (twoEndpointFiber M (extendVec ι p) (extendVec ι v)) (pack (a,r,x)) ↔ _ from mem a r x]
  have centre : front (pack (a,r,x))=x := funext (Fin.append_left x _)
  have second : back (m:=t) (pack (a,r,x)) (1:Fin 2)=r := by simp [pack,scalarCentreEquiv,back]
  have first : back (m:=t) (pack (a,r,x)) (0:Fin 2)=a := by simp [pack,scalarCentreEquiv,back]
  rw [first,second]
  have gate (a b c d : Prop) : ((a ∧ (b ∧ d)) ∧ c) ↔ (((a ∧ b) ∧ c) ∧ d) := by tauto
  split_ifs with h₁ h₂ h₂
  · congr 1
    have pairing (y : Vec k f) : dot (Fin.append d w) (Fin.append y x)=dot d y+dot w x := by
      rw [dot,Fin.sum_univ_add (a:=f) (b:=t)]
      simp [dot,-Fin.natAdd_eq_addNat]
    rw [centre,pairing,show dot d (r • H.mapValue (x+p))=r*dot d (H.mapValue (x+p)) from dotProduct_smul ..]
    dsimp only [d,p,w]
    ring
  · exact (h₂ ((gate _ _ _ _).mp h₁)).elim
  · exact (h₁ ((gate _ _ _ _).mpr h₂)).elim
  · rfl

theorem maskedEndpointPair_trace {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) :
    scalarPiece ψ F {x | H.mapValue (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f *
        twoEndpointTrace H M ψ (Fin.append (e h).2 (normalCovector e l))
          (Fin.append (e h).1 (tangentCovector e l)) := by
  simpa only [twoEndpointTraceOn,twoEndpointTrace,and_true] using
    maskedEndpointPair_traceOn F e H M defn form ψ nt h l (fun _ _ ↦ True)

end DimensionGrowth
