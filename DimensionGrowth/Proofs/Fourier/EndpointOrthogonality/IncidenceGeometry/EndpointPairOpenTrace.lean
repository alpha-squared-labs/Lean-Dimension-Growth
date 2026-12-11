/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The normalized scalar sum on a rational free plane, with the
zero-output locus removed at both endpoints, is the actual trace on
the moving two-endpoint variety. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The family obtained by cutting each geometric endpoint by the same open. -/
@[expose] def twoEndpointOpenTwists {k : Type} [Field k] {t f : ℕ}
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f) (W : Set (Vec (Alg k) t)) :
    Twists k (t+f) (t+2) (f+t) where
  domain z := {q∈twoEndpointFiber M (front z) (back z) | front q∈W ∧ front q+front z∈W}
  phase := twoEndpointResidualPolynomial H
  outputs := twoEndpointOutputPolynomials H

/-- Arithmetic trace with both endpoints cut by the prescribed geometric open. -/
@[expose] def twoEndpointOpenTrace {k : Type} [Field k] [Fintype k] {t f : ℕ}
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f) (W : Set (Vec (Alg k) t))
    (ψ : AddChar k ℂ) (z : Vec k (t+f)) (w : Vec k (f+t)) : ℂ :=
  let ι := algebraMap k (Alg k)
  phaseSum ψ {s | geomGrid {q∈twoEndpointFiber M (extendVec ι (front z)) (extendVec ι (back z)) |
    front q∈W ∧ front q+extendVec ι (front z)∈W} s} (fun s ↦
    back s 0*eval (front s) H.residual + back s 1*eval (front s+front z) H.residual +
      dot w (Fin.append (back s 1 • H.mapValue (front s+front z)) (front s)))

theorem maskedEndpointPair_openTrace {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (W : Set (Vec (Alg k) t)) (nonzero : ∀ x∈W,M.mapValue x≠0)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) :
    scalarPiece ψ F {x | geomGrid W (e x).2} (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f *
        twoEndpointOpenTrace H M W ψ (Fin.append (e h).2 (normalCovector e l))
          (Fin.append (e h).1 (tangentCovector e l)) := by
  classical
  let d := (e h).1
  let p := (e h).2
  let v := normalCovector e l
  let w := tangentCovector e l
  let ι := algebraMap k (Alg k)
  let U := {x | geomGrid W x}
  let pack := scalarCentreEquiv (k:=k) (t:=t)
  have output (x) : M.mapValue (extendVec ι x)=extendVec ι (H.mapValue x) := by
    funext i
    change eval _ (M.outputs i)=ι (eval x (H.outputs i))
    rw [defn]
    exact (MvPolynomial.map_eval ι x _).symm
  have nz (u : Vec k f) : extendVec ι u≠0 ↔ u≠0 := by
    simp only [ne_eq,funext_iff,extendVec,Pi.zero_apply,map_eq_zero]
  let S := {q∈twoEndpointFiber M (extendVec ι p) (extendVec ι v) | front q∈W ∧ front q+extendVec ι p∈W}
  have mem (a r : k) (x : Vec k t) :
      geomGrid S (pack (a,r,x)) ↔
        ((x∈U ∧ x+p∈U) ∧ a*r*(a+r)≠0) ∧ a • H.mapValue x+r • H.mapValue (x+p)= -v := by
    let z := pack (a,r,x)
    have fx : front (extendVec ι z)=extendVec ι x := by
      funext i; simp [z,pack,scalarCentreEquiv,extendVec,front]
    have sr (i : Fin 2) : back (extendVec ι z) i=ι (![a,r] i) := by
      simp [z,pack,scalarCentreEquiv,extendVec,back]
    have add : extendVec ι x+extendVec ι p=extendVec ι (x+p) := by ext; simp [extendVec]
    change (back (extendVec ι z) 0*back (extendVec ι z) 1*(back (extendVec ι z) 0+back (extendVec ι z) 1)≠0 ∧
      M.mapValue (front (extendVec ι z))≠0 ∧ M.mapValue (front (extendVec ι z)+extendVec ι p)≠0 ∧
      back (extendVec ι z) 0 • M.mapValue (front (extendVec ι z))+
      back (extendVec ι z) 1 • M.mapValue (front (extendVec ι z)+extendVec ι p) = -extendVec ι v) ∧ front (extendVec ι z)∈W ∧ front (extendVec ι z)+extendVec ι p∈W ↔ _
    simp only [sr,Matrix.cons_val_zero,Matrix.cons_val_one,←map_add,←map_mul,map_ne_zero,fx,add,output,nz,
      U,Set.mem_ofPred_eq]
    have eq : ι a • extendVec ι (H.mapValue x)+ι r • extendVec ι (H.mapValue (x+p))= -extendVec ι v ↔
        a • H.mapValue x+r • H.mapValue (x+p)= -v := by
      simp only [funext_iff,extendVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,←map_mul,←map_add,
        ←map_neg,ι.injective.eq_iff]
    rw [eq]
    have ne (x : Vec k t) (h : extendVec ι x∈W) : H.mapValue x≠0 :=
      (nz _).mp (output x ▸ nonzero _ h)
    change (_ ∧ _ ∧ _ ∧ _) ∧ _ ∧ _ ↔ ((_ ∧ _) ∧ _) ∧ _
    exact ⟨fun ⟨⟨s,_,_,rel⟩,l,r⟩ ↦ ⟨⟨⟨l,r⟩,s⟩,rel⟩,
      fun ⟨⟨⟨l,r⟩,s⟩,rel⟩ ↦ ⟨⟨s,ne _ l,ne _ r,rel⟩,l,r⟩⟩
  change scalarPiece ψ F {y | (e y).2∈U} (fun _ _ b r ↦ b*r*(b+r)≠0) h l=_
  rw [normalPair_sumCoordinatesOnWhere F e U H.mapValue (fun x ↦ eval x H.residual) form ψ nt h l
    (fun _ b r ↦ b*r*(b+r)≠0)]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*z)
  unfold twoEndpointOpenTrace phaseSum
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  change _=∑ s : Vec k (t+2),@ite ℂ (geomGrid {q∈twoEndpointFiber M (extendVec ι (front (Fin.append p v)))
    (extendVec ι (back (Fin.append p v))) | front q∈W ∧ front q+extendVec ι (front (Fin.append p v))∈W} s) (Classical.propDecidable _) (ψ _) 0
  rw [head,tail,←pack.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  rw [show geomGrid S (pack (a,r,x)) ↔ _ from mem a r x]
  have centre : front (pack (a,r,x))=x := funext (Fin.append_left x _)
  have second : back (m:=t) (pack (a,r,x)) (1:Fin 2)=r := by simp [pack,scalarCentreEquiv,back]
  have first : back (m:=t) (pack (a,r,x)) (0:Fin 2)=a := by simp [pack,scalarCentreEquiv,back]
  rw [first,second]
  split_ifs with h
  · congr 1
    have pairing (y : Vec k f) : dot (Fin.append d w) (Fin.append y x)=dot d y+dot w x := by
      rw [dot,Fin.sum_univ_add (a:=f) (b:=t)]
      simp [dot,-Fin.natAdd_eq_addNat]
    rw [centre,pairing,show dot d (r • H.mapValue (x+p))=r*dot d (H.mapValue (x+p)) from dotProduct_smul ..]
    dsimp only [d,p,w]
    ring
  · rfl

theorem twoEndpointOpenTwists_trace {k : Type} [Field k] [Fintype k] {t f : ℕ} (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (W : Set (Vec (Alg k) t)) (ψ : AddChar k ℂ) (z : Vec k (t+f)) (w : Vec k (f+t)) :
    extensionSum (twoEndpointOpenTwists H M W).family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=
      twoEndpointOpenTrace H M W ψ z w := by
  rw [polynomialTwists_trace _ rfl]
  unfold twoEndpointOpenTrace
  apply congrArg (phaseSum ψ _)
  funext s
  have phase := twist_phase_value (RingHom.id k) H M z s
  have output := twist_output_value (RingHom.id k) H M z s
  simp only [MvPolynomial.map_id] at phase output
  exact congrArg₂ (·+·) phase (congrArg (dot w) output)


/-- A uniform complexity bound independent of the two normal systems and
the coefficients of the descended endpoint open. -/
theorem twoEndpointOpenTwists_size (t f b : ℕ) :
    ∃ B,∀ (k : Type) [Field k] (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
      (W : Set (Vec (Alg k) t)), (∀ i,M.outputs i=geometric (H.outputs i)) →
      complexity W b → (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈W ↔ x∈W) →
      (twoEndpointOpenTwists H M W).size B := by
  obtain ⟨a,bound⟩ := twoEndpointFamily_complexity t f
  let N := (t+f)+(t+2)
  let c := N+b
  let d := c+c+c*c
  obtain ⟨B,applySize⟩ := polynomialTwists_size (t+f) (t+2) (f+t) (a+d+a*d) 4
  refine ⟨B,?_⟩
  intro k _ H M W defn cx stable
  let K := Alg k
  let x := LinearMap.funLeft K K (fun i : Fin t ↦ (i.castAdd 2).natAdd (t+f))
  let p := LinearMap.funLeft K K (fun i : Fin t ↦ (i.castAdd f).castAdd (t+2))
  let T := twoEndpointOpenTwists H M W
  have mask : joint T.domain=twoEndpointFamily M ∩ (x ⁻¹' W ∩ (x+p) ⁻¹' W) := rfl
  have degrees := twoEndpointPolynomial_degrees H
  apply applySize k T rfl (mask ▸ (bound K M).inter ((complexity_linearPullback x cx).inter
    (complexity_linearPullback (x+p) cx))) degrees.1 degrees.2
  intro σ z q
  have inc := domain_stable H M defn σ z q
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  refine and_congr inc (and_congr (stable σ (front q)) ?_)
  have addition : front (n:=2) (extendVec σ.toRingHom q)+front (n:=f) (extendVec σ.toRingHom z)=
      extendVec σ.toRingHom (front (n:=2) q+front (n:=f) z) := funext fun i ↦ (map_add σ ..).symm
  rw [addition]
  exact stable σ _

end DimensionGrowth
