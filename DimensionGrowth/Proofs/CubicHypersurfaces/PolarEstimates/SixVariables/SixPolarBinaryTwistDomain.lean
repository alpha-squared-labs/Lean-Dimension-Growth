/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistValues
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss

/-! The actual geometric mask and the three extra polynomial
equations are defined over the same original residue field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

theorem joinedBase_induction {P : Vec k 12 → Prop}
    (all : ∀ (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2),P (joinedBase p v h w)) (s : Vec k 12) : P s := by
  let a : Vec k (3+5) := front (m:=8) (n:=4) s
  let b : Vec k (2+2) := back (m:=8) (n:=4) s
  have eq : joinedBase (front a) (back a) (front b) (back b)=s := by
    unfold joinedBase
    rw [show Fin.append (front (m:=3) a) (back a)=a from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=2) b) (back b)=b from Fin.append_castAdd_natAdd]
    exact Fin.append_castAdd_natAdd
  exact eq ▸ all _ _ _ _

def binaryTwists : Twists k 12 5 8 where
  domain s := M.geometricBinaryModel.singularDomain (front (m:=3) (n:=5) (front (m:=8) (n:=4) s))
    (back (m:=3) (n:=5) (front (m:=8) (n:=4) s)) (front (m:=2) (n:=2) (back (m:=8) (n:=4) s))
    (back (m:=2) (n:=2) (back (m:=8) (n:=4) s))
  phase := M.twistPolynomials.phase
  outputs := M.twistPolynomials.outputs

theorem binaryTwists_domain (p : Vec (Alg k) 3) (v : Vec (Alg k) 5) (h w : Vec (Alg k) 2) :
    M.binaryTwists.domain (joinedBase p v h w)=M.geometricBinaryModel.singularDomain p v h w := by
  have left {n m} (a : Vec (Alg k) n) (b : Vec (Alg k) m) : front (Fin.append a b)=a := funext (Fin.append_left a b)
  have right {n m} (a : Vec (Alg k) n) (b : Vec (Alg k) m) : back (Fin.append a b)=b := funext (Fin.append_right a b)
  simp only [binaryTwists,joinedBase,left,right]

theorem geometricTwistPolynomials_read (p : Vec (Alg k) 3) (v : Vec (Alg k) 5) (h w : Vec (Alg k) 2)
    (z : Vec (Alg k) 5) :
    let s := joinedBase p v h w
    let N := M.geometricBinaryModel
    M.twistPolynomials.map (fun Q ↦ eval (Fin.append s z) (geometric Q))=
      ⟨N.coefficient p z,N.binaryFrequency h w p z,N.constantPhase 0 h p 0 z,
        Fin.append (back (m:=3) (n:=2) z 1 • N.ternary.mapValue (front (m:=3) (n:=2) z+p)) (front (m:=3) (n:=2) z)⟩ := by
  intro s N
  have eq (Q : Poly k 17) : eval (Fin.append s z) (geometric Q)=eval₂Hom (algebraMap k (Alg k)) (Fin.append s z) Q :=
    MvPolynomial.eval_map .. 
  rw [funext eq,M.twistPolynomials_eval,←M.twistValues_geometric]
  exact N.twistValues_ground .. 

theorem binaryTwists_mem (p : Vec (Alg k) 3) (v : Vec (Alg k) 5) (h w : Vec (Alg k) 2) (z : Vec (Alg k) 5) :
    let s := joinedBase p v h w
    let val (q : Poly k 17) := eval (Fin.append s z) (geometric q)
    z∈M.binaryTwists.domain s ↔ z∈twoEndpointFiber M.ternary.geometricModel p v ∧
      val M.twistPolynomials.coefficient=0 ∧ ∀ i,val (M.twistPolynomials.frequency i)=0 := by
  intro s val
  have read := M.geometricTwistPolynomials_read p v h w z
  have a := congrArg TwistValues.coefficient read
  have f := congrArg TwistValues.frequency read
  rw [M.binaryTwists_domain]
  change (_∧_∧_) ↔ _∧val M.twistPolynomials.coefficient=0 ∧ ∀ i,val (M.twistPolynomials.frequency i)=0
  rw [show val M.twistPolynomials.coefficient=_ from a]
  have same : (∀ i,val (M.twistPolynomials.frequency i)=0) ↔ M.geometricBinaryModel.binaryFrequency h w p z=0 := by
    rw [funext_iff]
    exact forall_congr' (fun i ↦ by rw [show val (M.twistPolynomials.frequency i)=_ from congrFun f i];rfl)
  rw [same]
  rfl

theorem binaryTwists_finite : M.binaryTwists.finiteFibres := by
  intro s y
  induction s using joinedBase_induction with
  | all p v h w =>
    apply Set.Subsingleton.finite
    intro z hz t ht
    have v1 := congrArg TwistValues.outputs (M.geometricTwistPolynomials_read p v h w z)
    have v2 := congrArg TwistValues.outputs (M.geometricTwistPolynomials_read p v h w t)
    have eq : M.binaryTwists.D (joinedBase p v h w) z=M.binaryTwists.D (joinedBase p v h w) t :=
      (show _=y from hz.2).trans (show _=y from ht.2).symm
    rw [M.binaryTwists_domain] at hz ht
    change (fun i ↦ eval _ (geometric (M.twistPolynomials.outputs i)))=(fun i ↦ eval _ (geometric (M.twistPolynomials.outputs i))) at eq
    have data := (v1.symm.trans eq).trans v2
    apply M.geometricBinaryModel.singularDomain_injOn p v h w hz.1 ht.1
    apply Prod.ext
    · funext i
      simpa only [TwistValues.outputs,Fin.append_left] using congrFun data (i.castAdd 3)
    · funext i
      simpa only [TwistValues.outputs,Fin.append_right] using congrFun data (i.natAdd 5)

theorem binaryTwists_stable (σ : Alg k ≃ₐ[k] Alg k) (s : Vec (Alg k) 12) (z : Vec (Alg k) 5) :
    extendVec σ.toRingHom z∈M.binaryTwists.domain (extendVec σ.toRingHom s) ↔ z∈M.binaryTwists.domain s := by
  induction s using joinedBase_induction with
  | all p v h w =>
    let ρ := σ.toRingHom
    have append {m n} (a : Vec (Alg k) m) (b : Vec (Alg k) n) :
        extendVec ρ (Fin.append a b)=Fin.append (extendVec ρ a) (extendVec ρ b) := mapAppend ρ a b
    have jb : extendVec ρ (joinedBase p v h w)=joinedBase (extendVec ρ p) (extendVec ρ v) (extendVec ρ h) (extendVec ρ w) := by
      unfold joinedBase; simp only [append]
    rw [jb]
    have m1 := M.binaryTwists_mem (extendVec ρ p) (extendVec ρ v) (extendVec ρ h) (extendVec ρ w) (extendVec ρ z)
    have m2 := M.binaryTwists_mem p v h w z
    dsimp only at m1 m2
    rw [m1,m2]
    have ep := domain_stable M.ternary M.ternary.geometricModel (fun _ ↦ rfl) σ (Fin.append p v) z
    change extendVec ρ z∈twoEndpointFiber M.ternary.geometricModel _ _ ↔ z∈twoEndpointFiber M.ternary.geometricModel _ _ at ep
    have left {m n} (a : Vec (Alg k) m) (b : Vec (Alg k) n) : front (Fin.append a b)=a := funext (Fin.append_left a b)
    have right {m n} (a : Vec (Alg k) m) (b : Vec (Alg k) n) : back (Fin.append a b)=b := funext (Fin.append_right a b)
    change extendVec ρ z∈twoEndpointFiber M.ternary.geometricModel
      (front (n:=5) (extendVec ρ (Fin.append p v))) (back (m:=3) (extendVec ρ (Fin.append p v))) ↔
      z∈twoEndpointFiber M.ternary.geometricModel (front (Fin.append p v)) (back (Fin.append p v)) at ep
    simp only [append,left,right] at ep
    rw [ep,←jb,←append]
    have ev (Q : Poly k 17) : eval (extendVec ρ (Fin.append (joinedBase p v h w) z)) (geometric Q)=
        ρ (eval (Fin.append (joinedBase p v h w) z) (geometric Q)) := eval_geometric_conjugate σ _ _
    simp only [ev,map_eq_zero]

end DimensionGrowth.SixPolarBinaryModel
