/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The moving two-endpoint family. Its polynomial twist variables are
the free displacement and the transverse frequency. The residual cubic
remains in the phase; all rational parameters lie in the given field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

private def centreVar (k : Type) [Field k] (t f : ℕ) (i : Fin t) : Poly k ((t+f)+(t+2)) :=
  X ((i.castAdd 2).natAdd (t+f))

private def shiftVar (k : Type) [Field k] (t f : ℕ) (i : Fin t) : Poly k ((t+f)+(t+2)) :=
  X ((i.castAdd f).castAdd (t+2))

private def scalarVar (k : Type) [Field k] (t f : ℕ) (i : Fin 2) : Poly k ((t+f)+(t+2)) :=
  X ((i.natAdd t).natAdd (t+f))

/-- The residual phase in two-endpoint coordinates, before choosing the quadratic outputs. -/
def pairedCubicResidual (f : ℕ) (G : Poly k t) : Poly k ((t+f)+(t+2)) :=
  scalarVar k t f 0*aeval (centreVar k t f) G + scalarVar k t f 1*aeval (centreVar k t f+shiftVar k t f) G

def twoEndpointResidualPolynomial (H : NormalForms k t f) : Poly k ((t+f)+(t+2)) :=
  pairedCubicResidual f H.residual

def twoEndpointOutputPolynomials (H : NormalForms k t f) : Fin (f+t) → Poly k ((t+f)+(t+2)) :=
  Fin.append (fun i ↦ scalarVar k t f 1*aeval (centreVar k t f+shiftVar k t f) (H.outputs i)) (centreVar k t f)

private def endpointTwists (H : NormalForms k t f) (M : NormalForms (Alg k) t f) : Twists k (t+f) (t+2) (f+t) where
  domain z := twoEndpointFiber M (front z) (back z)
  phase := twoEndpointResidualPolynomial H
  outputs := twoEndpointOutputPolynomials H

private theorem evaluate_forms {E : Type} [Field E] (ρ : k →+* E)
    (z : Vec E (t+f)) (s : Vec E (t+2)) (Q : Poly k t) :
    eval (Fin.append z s) (map ρ (aeval (centreVar k t f) Q))=eval (front s) (map ρ Q) ∧
    eval (Fin.append z s) (map ρ (aeval (centreVar k t f+shiftVar k t f) Q))=eval (front s+front z) (map ρ Q) := by
  have ev (u : Fin t → Poly k ((t+f)+(t+2))) (x : Vec E t)
      (value : ∀ i, eval (Fin.append z s) (map ρ (u i))=x i) :
      eval (Fin.append z s) (map ρ (aeval u Q))=eval x (map ρ Q) := by
    rw [map_aeval_eq_aeval_map_map]
    change aeval (R:=E) (Fin.append z s) (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun y : Vec E t ↦ eval y (map ρ Q)) (funext value)
  exact ⟨ev _ _ (fun i ↦ by simp [centreVar,front,-Fin.natAdd_eq_addNat]),
    ev _ _ (fun i ↦ by simp [shiftVar,centreVar,front,-Fin.natAdd_eq_addNat])⟩

theorem twoEndpointOutputPolynomials_eval {E : Type} [Field E] (ρ : k →+* E) (H : NormalForms k t f)
    (z : Vec E (t+f)) (s : Vec E (t+2)) :
    (fun i ↦ eval (Fin.append z s) (map ρ ((twoEndpointOutputPolynomials H) i))) =
      Fin.append (back s 1 • fun i ↦ eval (front s+front z) (map ρ (H.outputs i))) (front s) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [twoEndpointOutputPolynomials,Fin.append_left,map_mul,scalarVar,map_X,eval_X,Fin.append_right,
      (evaluate_forms ρ z s _).2,Pi.smul_apply,smul_eq_mul,back]
  | right i => simp [twoEndpointOutputPolynomials,centreVar,front,-Fin.natAdd_eq_addNat]

theorem pairedCubicResidual_eval {E : Type} [Field E] (ρ : k →+* E) (f : ℕ) (G : Poly k t)
    (z : Vec E (t+f)) (s : Vec E (t+2)) :
    eval (Fin.append z s) (map ρ (pairedCubicResidual f G)) =
      back s 0*eval (front s) (map ρ G) + back s 1*eval (front s+front z) (map ρ G) := by
  simp only [pairedCubicResidual,map_add,map_mul,scalarVar,map_X,eval_X,Fin.append_right,back,
    (evaluate_forms ρ z s _).1,(evaluate_forms ρ z s _).2]

theorem twoEndpointResidualPolynomial_eval {E : Type} [Field E] (ρ : k →+* E) (H : NormalForms k t f)
    (z : Vec E (t+f)) (s : Vec E (t+2)) :
    eval (Fin.append z s) (map ρ (twoEndpointResidualPolynomial H)) =
      back s 0*eval (front s) (map ρ H.residual) + back s 1*eval (front s+front z) (map ρ H.residual) :=
  pairedCubicResidual_eval ρ f H.residual z s

private theorem twist_output_value {E : Type} [Field E] (ρ : k →+* E) (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (z : Vec E (t+f)) (s : Vec E (t+2)) :
    (fun i ↦ eval (Fin.append z s) (map ρ ((endpointTwists H M).outputs i))) =
      Fin.append (back s 1 • fun i ↦ eval (front s+front z) (map ρ (H.outputs i))) (front s) := twoEndpointOutputPolynomials_eval ρ H z s

private theorem twist_phase_value {E : Type} [Field E] (ρ : k →+* E) (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (z : Vec E (t+f)) (s : Vec E (t+2)) :
    eval (Fin.append z s) (map ρ (endpointTwists H M).phase) =
      back s 0*eval (front s) (map ρ H.residual) + back s 1*eval (front s+front z) (map ρ H.residual) := twoEndpointResidualPolynomial_eval ρ H z s

private theorem domain_stable (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i)) (σ : Alg k ≃ₐ[k] Alg k)
    (z : Vec (Alg k) (t+f)) (s : Vec (Alg k) (t+2)) :
    extendVec σ.toRingHom s∈(endpointTwists H M).domain (extendVec σ.toRingHom z) ↔
      s∈(endpointTwists H M).domain z := by
  let φ := σ.toRingHom
  have roots (x : Vec (Alg k) t) : M.mapValue (extendVec φ x)=extendVec φ (M.mapValue x) := by
    funext i
    have fixed : φ.comp (algebraMap k (Alg k))=algebraMap k (Alg k) := RingHom.ext fun a ↦ σ.commutes a
    change eval (extendVec φ x) (M.outputs i)=φ (eval x (M.outputs i))
    have h := MvPolynomial.map_eval φ x (geometric (H.outputs i))
    rw [geometric,MvPolynomial.map_map,fixed] at h
    rw [defn]; exact h.symm
  let x : Vec (Alg k) t := front s
  let p : Vec (Alg k) t := front z
  let v : Vec (Alg k) f := back z
  let a : Alg k := back s 0
  let r : Alg k := back s 1
  have add : extendVec φ x+extendVec φ p=extendVec φ (x+p) := funext fun _ ↦ (map_add φ ..).symm
  change φ a*φ r*(φ a+φ r)≠0 ∧ M.mapValue (extendVec φ x)≠0 ∧
    M.mapValue (extendVec φ x+extendVec φ p)≠0 ∧
    φ a • M.mapValue (extendVec φ x)+φ r • M.mapValue (extendVec φ x+extendVec φ p)= -extendVec φ v ↔
    a*r*(a+r)≠0 ∧ M.mapValue x≠0 ∧ M.mapValue (x+p)≠0 ∧ a • M.mapValue x+r • M.mapValue (x+p)= -v
  rw [add,roots,roots]
  have zero (u : Vec (Alg k) f) : extendVec φ u=0 ↔ u=0 :=
    ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext; simp [eq,extendVec]⟩
  rw [show extendVec φ (M.mapValue x)≠0 ↔ M.mapValue x≠0 from not_congr (zero _),
    show extendVec φ (M.mapValue (x+p))≠0 ↔ M.mapValue (x+p)≠0 from not_congr (zero _)]
  simp only [←map_add,←map_mul,map_ne_zero,_root_.funext_iff,extendVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.neg_apply,←map_neg,φ.injective.eq_iff,←map_add,←map_mul]

private theorem endpointSummand_degree (a : Fin 2) (shift : Bool) (Q : Poly k t) (cap : Q.totalDegree≤3) :
    (scalarVar k t f a*aeval (if shift then centreVar k t f+shiftVar k t f else centreVar k t f) Q).totalDegree≤4 := by
  have lin (i : Fin t) : ((if shift then centreVar k t f+shiftVar k t f else centreVar k t f) i).totalDegree≤1 := by
    cases shift
    · exact (totalDegree_X ..).le
    · exact (totalDegree_add ..).trans (max_le (totalDegree_X ..).le (totalDegree_X ..).le)
  have deg := (totalDegree_aeval_le (D:=1) Q (fun i _ ↦ lin i)).trans (by simpa using cap)
  exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le deg)

theorem pairedCubicResidual_degree (f : ℕ) (G : Poly k t) (hom : G.IsHomogeneous 3) :
    (pairedCubicResidual f G).totalDegree≤4 :=
  (totalDegree_add ..).trans (max_le (endpointSummand_degree 0 false G hom.totalDegree_le)
    (endpointSummand_degree 1 true G hom.totalDegree_le))

theorem twoEndpointPolynomial_degrees (H : NormalForms k t f) :
    (twoEndpointResidualPolynomial H).totalDegree≤4 ∧ ∀ i,((twoEndpointOutputPolynomials H) i).totalDegree≤4 := by
  refine ⟨pairedCubicResidual_degree f _ H.cubic,?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    simpa only [twoEndpointOutputPolynomials,Fin.append_left,ite_true] using
      endpointSummand_degree (f:=f) 1 true _ ((H.quadratic i).totalDegree_le.trans (by decide))
  | right i => simpa only [twoEndpointOutputPolynomials,Fin.append_right] using
      (show (centreVar k t f i).totalDegree≤4 from (totalDegree_X ..).le.trans (by decide))

private theorem endpointTwists_degrees (H : NormalForms k t f) (M : NormalForms (Alg k) t f) :
    (endpointTwists H M).phase.totalDegree≤4 ∧ ∀ i,((endpointTwists H M).outputs i).totalDegree≤4 := twoEndpointPolynomial_degrees H

/-- The `Claim.topDegreeTwists` family of the original endpoint argument has uniformly
bounded size. Its output is injective on the two nonzero endpoints. -/
private theorem endpointTwists_inputs (endpoint : Claim.endpointInjection) (t f : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (H : NormalForms k t f) (M : NormalForms (Alg k) t f),
      (∀ i,M.outputs i=geometric (H.outputs i)) → (endpointTwists H M).size B ∧ (endpointTwists H M).finiteFibres := by
  obtain ⟨b,mask⟩ := twoEndpointFamily_complexity t f
  obtain ⟨B,size⟩ := polynomialTwists_size (t+f) (t+2) (f+t) b 4
  refine ⟨B,?_⟩
  intro k _ H M defn
  let T := endpointTwists H M
  obtain ⟨phase,outputs⟩ := endpointTwists_degrees H M
  refine ⟨size k T rfl (mask _ M) phase outputs (domain_stable H M defn),?_⟩
  intro z y
  apply Set.Subsingleton.finite
  intro x hx x' hx'
  apply (endpoint (Alg k) f t M (front z) (back z)).1 hx.1 hx'.1
  have eq : T.D z x=T.D z x' := hx.2.trans hx'.2.symm
  have D (u) : T.D z u=Fin.append (back u 1 • M.mapValue (front u+front z)) (front u) := by
    change (fun i ↦ eval (Fin.append z u) (geometric ((endpointTwists H M).outputs i)))=_
    have read : M.mapValue (front u+front z)=fun i ↦ eval (front u+front z) (geometric (H.outputs i)) :=
      funext fun i ↦ congrArg (eval (front u+front z)) (defn i)
    rw [read]
    exact twist_output_value (algebraMap k (Alg k)) H M z u
  rw [D,D] at eq
  exact (splitEndpointCoordinates (Alg k) f t).symm.injective eq

/-- The rational trace after summing in the free variables, restricted
to the two nonzero endpoint outputs. The full residual cubic is retained. -/
@[expose] def twoEndpointTrace [Fintype k] (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (ψ : AddChar k ℂ) (z : Vec k (t+f)) (w : Vec k (f+t)) : ℂ :=
  phaseSum ψ {s | geomGrid (twoEndpointFiber M (extendVec (algebraMap k (Alg k)) (front z))
    (extendVec (algebraMap k (Alg k)) (back z))) s} (fun s ↦
      back s 0*eval (front s) H.residual + back s 1*eval (front s+front z) H.residual +
        dot w (Fin.append (back s 1 • H.mapValue (front s+front z)) (front s)))

private theorem endpointTwists_trace [Fintype k] (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (ψ : AddChar k ℂ) (z : Vec k (t+f)) (w : Vec k (f+t)) :
    extensionSum (endpointTwists H M).family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=
      twoEndpointTrace H M ψ z w := by
  rw [polynomialTwists_trace _ rfl]
  unfold twoEndpointTrace
  apply congrArg (phaseSum ψ _)
  funext s
  have phase := twist_phase_value (RingHom.id k) H M z s
  have output := twist_output_value (RingHom.id k) H M z s
  simp only [MvPolynomial.map_id] at phase output
  rw [phase,output]
  rfl

/-- On the original (p,v) family the exceptional (c,l) frequencies form
a single bounded-complexity constructible family. In dimension e the
exception costs e conditions and gains a half-power off its support. -/
theorem twoEndpoint_topTwists (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) (t f : ℕ) :
    ∃ (b p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀<ringChar k → ∀ (H : NormalForms k t f) (M : NormalForms (Alg k) t f),
      (∀ i,M.outputs i=geometric (H.outputs i)) → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ e : ℕ, 1≤e →
      ∃ E : Vec (Alg k) (t+f) → Set (Vec (Alg k) (f+t)), complexity (joint E) b ∧
        (∀ z,affineDim (twoEndpointFiber M (front z) (back z))=e → codimAtLeast (E z) e) ∧
        ∀ (z : Vec k (t+f)) (w : Vec k (f+t)), let φ := algebraMap k (Alg k)
          affineDim (twoEndpointFiber M (extendVec φ (front z)) (extendVec φ (back z)))=e →
          ‖twoEndpointTrace H M ψ z w‖≤C*residueSize k^e ∧
          (¬geomGrid (E (extendVec φ z)) w → ‖twoEndpointTrace H M ψ z w‖≤C*residueSize k^((e:ℝ)-1/2)) := by
  obtain ⟨B,inputs⟩ := endpointTwists_inputs endpoint t f
  obtain ⟨b,p₀,C,cp,twist⟩ := top B
  refine ⟨b,p₀,C,cp,?_⟩
  intro k _ _ high H M output ψ nt e pos
  obtain ⟨size,fibres⟩ := inputs k H M output
  obtain ⟨E,cx,cod,profile⟩ := twist k high _ _ _ (endpointTwists H M) ψ nt rfl size fibres e pos
  refine ⟨E,cx,cod,?_⟩
  intro z w φ dim
  have bounds := profile z w dim
  simp only [endpointTwists_trace] at bounds
  exact ⟨bounds.1,fun off ↦ bounds.2 (fun inside ↦ off (show geomGrid (E (extendVec φ z)) w from inside))⟩

end DimensionGrowth
