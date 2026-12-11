/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedSurfacePhase
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.SignedFibreTraceDescent
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound

/-! The trace on the inverse graph is the original normal sum over each
finite extension with its own quadratic character and the trace character. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

def quadricSignedLevelSum (Q : Poly k 3) (P : Poly k 4) (u d : k) (ψ : AddChar k ℂ) : ℂ :=
  ∑ t : Vec k 3,if t 0≠0 ∧ eval t Q=0 ∧ t 0+u≠0 ∧ t 0+d≠0 then
    (quadraticChar k (t 0):ℂ)*ψ (eval (Fin.snoc t ((t 0)⁻¹)) P) else 0

omit [Fintype k] in
theorem quadricSignedLevelTwists_trace {L : Type} [Field L] [Fintype L] [Algebra k L]
    (j : L →ₐ[k] Alg k) (Q : Poly k 3) (P : Poly k 4) (u d : k) (ψ : AddChar k ℂ) :
    extensionSum (quadricSignedLevelTwists Q P u d).family j ψ 0=
      quadricSignedLevelSum (MvPolynomial.map (algebraMap k L) Q) (MvPolynomial.map (algebraMap k L) P)
        (algebraMap k L u) (algebraMap k L d) (extendChar ψ) := by
  let φ := algebraMap k L
  let T := quadricSignedLevelTwists Q P u d
  have ev {n} (A : Poly k n) (x : Vec L n) :
      eval (extendVec j.toRingHom x) (geometric A)=j (eval x (MvPolynomial.map φ A)) := by
    have mp : MvPolynomial.map j.toRingHom (MvPolynomial.map φ A)=geometric A := by
      rw [MvPolynomial.map_map]
      exact congrArg (fun h : k →+* Alg k ↦ MvPolynomial.map h A) (RingHom.ext j.commutes)
    rw [←mp]
    exact (MvPolynomial.map_eval j.toRingHom x _).symm
  have inv (a : L) : geometricValue j (j a)=a := Function.leftInverse_invFun j.injective a
  have fixed (z : Vec (Alg k) 0) (x : Vec (Alg k) 4) : Fin.append z x=x := by
    funext i
    have hi : i.natAdd 0=i := Fin.ext (by simp)
    simpa only [hi] using Fin.append_right z x i
  let f (x : Vec L 4) := if eval (front (m:=3) (n:=1) x) (MvPolynomial.map φ Q)=0 ∧ x 0*x 3=1 ∧
      x 0+φ u≠0 ∧ x 0+φ d≠0 then (quadraticChar L (x 0):ℂ)*extendChar ψ (eval x (MvPolynomial.map φ P)) else 0
  have trace : extensionSum T.family j ψ 0=∑ x : Vec L 4,f x := by
    unfold extensionSum
    apply sum_congr rfl
    intro x _
    let t := extendVec j.toRingHom (0 : Vec L (0+0))
    have head : front (m:=3) (n:=1) (extendVec j.toRingHom x)=extendVec j.toRingHom (front (m:=3) (n:=1) x) := rfl
    have coord (i) : extendVec j.toRingHom x i=j (x i) := rfl
    have mask : extendVec j.toRingHom x∈T.domain (front t) ↔
        eval (front (m:=3) (n:=1) x) (MvPolynomial.map φ Q)=0 ∧ x 0*x 3=1 ∧ x 0+φ u≠0 ∧ x 0+φ d≠0 := by
      change eval (front _) (geometric Q)=0 ∧ _ ↔ _
      have add (a : k) : j (x 0)+algebraMap k (Alg k) a=j (x 0+φ a) := by rw [map_add,j.commutes]
      have eqOne (c : L) : j c=1 ↔ c=1 := (map_eq_one_iff j j.injective)
      simp only [head,ev,coord,←map_mul,add,map_eq_zero,eqOne,map_ne_zero]
    have unit : T.family.unit t (extendVec j.toRingHom x)=j (x 0) := by
      simp only [T,Twists.family,quadricSignedLevelTwists,fixed,geometric,map_X,eval_X,coord]
    have val : T.family.value t (extendVec j.toRingHom x)=j (eval x (MvPolynomial.map φ P)) := by
      simp only [T,Twists.family,quadricSignedLevelTwists,fixed,ev,dot,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change (if extendVec j.toRingHom x∈T.domain (front t) then
      (quadraticChar L (geometricValue j (T.family.unit t (extendVec j.toRingHom x))):ℂ)*extendChar ψ (geometricValue j (T.family.value t (extendVec j.toRingHom x))) else 0)=f x
    simp only [mask,unit,val,inv,f]
  rw [show quadricSignedLevelTwists Q P u d=T from rfl,trace,←(Fin.appendEquiv (α:=L) 3 1).sum_comp,Fintype.sum_prod_type,quadricSignedLevelSum]
  apply sum_congr rfl
  intro t _
  have at0 (a : Vec L 1) : Fin.append t a 0=t 0 := Fin.append_left t a 0
  have at3 (a : Vec L 1) : Fin.append t a 3=a 0 := Fin.append_right t a 0
  have head (a : Vec L 1) : front (m:=3) (n:=1) (Fin.append t a)=t := funext (Fin.append_left t a)
  have app (a : Vec L 1) : (Fin.appendEquiv (α:=L) 3 1) (t,a)=Fin.append t a := rfl
  let a : Vec L 1 := fun _ ↦ (t 0)⁻¹
  have snoc : Fin.append t a=Fin.snoc t ((t 0)⁻¹) := by funext i;fin_cases i <;> rfl
  change (∑ z : Vec L 1,f ((Fin.appendEquiv 3 1) (t,z)))=_
  simp only [app,f,head,at0,at3]
  by_cases ny : t 0=0
  · simp [ny]
  · rw [sum_eq_single_of_mem a (mem_univ _) (fun z _ ne ↦ ?_)]
    · simp [a,ny,snoc,φ]
    · have miss : t 0*z 0≠1 := fun eq ↦ ne (funext fun i ↦
        (congrArg z (Subsingleton.elim i 0)).trans (mul_left_cancel₀ ny (eq.trans (mul_inv_cancel₀ ny).symm)))
      simp [miss]

/-- The same coefficient bound works for all degree-D additive polynomials,
ternary levels of degree at most two and both original endpoint omissions. -/
theorem quadricSignedLevelSum_of_splitGrowth (D : ℕ) :
    ∃ (K : ℕ) (p : ℕ),∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4) (u d : k),Q.totalDegree≤2 → Q≠0 → P.totalDegree≤D →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (m : ℕ),0 < m → ∀ (N : ℕ) (C : ℝ),0≤C →
    (∀ r≥N,∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L) (_ : L →ₐ[k] Alg k),
      Module.finrank k L=m*r ∧
      ‖quadricSignedLevelSum (MvPolynomial.map (algebraMap k L) Q) (MvPolynomial.map (algebraMap k L) P)
        (algebraMap k L u) (algebraMap k L d) (extendChar ψ)‖≤C*(residueSize k^(3/2:ℝ))^(m*r)) →
    ‖quadricSignedLevelSum Q P u d ψ‖≤K*residueSize k^(3/2:ℝ) := by
  obtain ⟨b,sz⟩ := quadricSignedLevelTwists_size D
  obtain ⟨K,p,betti⟩ := referenceEtale_uniformBetti b
  refine ⟨K,max p 2,?_⟩
  intro k _ _ high Q P u d qd nz pd ψ nt m pos N C nn growth
  let T := quadricSignedLevelTwists Q P u d
  have size := sz k Q P u d qd pd
  have dim := affineDim_le_of_dimAtMost (d:=2) (quadricSignedLevelTwists_dimension Q P u d qd nz)
  have trans := signedSurface_allTraces_of_splitGrowth T size dim ψ (by omega) nt m pos N C nn
    (fun r hr ↦ by
      obtain ⟨L,_,_,_,j,e,est⟩ := growth r hr
      exact ⟨L,_,_,_,j,e,(quadricSignedLevelTwists_trace j Q P u d ψ).symm ▸ est⟩) (Algebra.ofId k (Alg k))
  have card := (betti k 0 4 T.family ψ ((le_max_left ..).trans_lt high) size.2.2.2.1 nt 0).1
  rw [show T=quadricSignedLevelTwists Q P u d from rfl,quadricSignedLevelTwists_trace,Module.finrank_self,pow_one] at trans
  have self : extendChar (E:=k) ψ=ψ := by ext a;simp [extendChar]
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id,RingHom.id_apply,self] at trans
  have bound : (∑ i∈range (2*4+1),referenceEtale.rank T.family ψ 0 i : ℕ)≤(K:ℝ) := by exact_mod_cast card
  exact trans.trans (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth
