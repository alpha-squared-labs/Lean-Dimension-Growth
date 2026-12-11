/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters

/-! The original and reduced `Claim.nonsplitOrthogonality` phases in the same geometric frame. Both
scalars are kept, including the closed coordinate r = 0 for one endpoint. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Endpoint

variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- Insert a free coordinate into a geometric reduced fibre, retaining the
original order of the two scalar coordinates in the unreduced phase. -/
def scalarLift (a : Vec (Alg k) f) (z : Vec (Alg k) (t+2)) : Vec (Alg k) (2+n) :=
  Fin.append (back z) (E.frame.symm (a, front z))

/-- The coefficient of the free variables in the original phase, expressed
in the geometric frame. Its zero set cuts out the reduced incidence. -/
def freeCoefficient (h l : Vec k n) (z : Vec (Alg k) (t+2)) : Vec (Alg k) f :=
  let h' := E.frame (extendVec (algebraMap k (Alg k)) h)
  let H := fun x i ↦ eval x (E.H i)
  back z 0 • H (front z) + back z 1 • H (front z + h'.2) +
    normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)

theorem scalarLift_domain (h l : Vec k n) (pair : Bool) (a : Vec (Alg k) f)
    (z : Vec (Alg k) (t+2)) :
    E.scalarLift a z ∈ (E.originalScalarPhase h l pair).domain 0 ↔
      scalars pair (back z 0) (back z 1) ∧ front z ∈ E.normalOpen ∧
        (pair = true → front z + (E.frame (extendVec (algebraMap k (Alg k)) h)).2 ∈ E.normalOpen) := by
  change (_ ∧ _ ∈ E.openSet ∧ (pair = true → _ ∈ E.openSet)) ↔ _
  have tail : back (m:=2) (E.scalarLift a z) = E.frame.symm (a,front z) :=
    funext fun i ↦ Fin.append_right _ _ i
  rw [tail,E.open_eq,E.open_eq,map_add,E.frame.apply_symm_apply]
  simp only [scalarLift,front,Fin.append_left,Prod.snd_add]

theorem scalarLift_value (h l : Vec k n) (pair : Bool) (a : Vec (Alg k) f)
    (z : Vec (Alg k) (t+2)) :
    (E.originalScalarPhase h l pair).value 0 (E.scalarLift a z) =
      dot a (E.freeCoefficient h l z) + (E.reduced h l pair).value 0 z := by
  let ι := algebraMap k (Alg k)
  let h' := extendVec ι h
  let l' := extendVec ι l
  let s : Vec (Alg k) 2 := back z
  let x : Vec (Alg k) t := front z
  let y := E.frame.symm (a,x)
  have tail : (Fin.append s y) ∘ Fin.natAdd 2 = y := funext (Fin.append_right s y)
  have value : (E.originalScalarPhase h l pair).value 0 (E.scalarLift a z) =
      s 0 * eval y (geometric E.F) + s 1 * eval (y+h') (geometric E.F) + dot l' y := by
    change eval (Fin.append s y) (geometric (E.originalScalarPolynomial h l)) = _
    simp [originalScalarPolynomial,geometric,map_rename,eval_rename,tail,affineTranslate_map,
      affineTranslate_eval,h',ι,l',extendVec,linForm,dot]
    exact Or.inl rfl
  rw [value,E.eqn,E.eqn,map_add,show E.frame y=(a,x) from E.frame.apply_symm_apply _,
    endpoint_dualFrame E.frame l' a x]
  change s 0 * (dot a _ + _) + s 1 * (dot (a + (E.frame h').1) _ + _) + (_+_) =
    dot a (s 0 • _ + s 1 • _ + _) + (_ + _ + _ + dot l' (E.frame.symm (0,x)))
  rw [endpoint_dualFrame E.frame l' 0 x]
  let H (y : Vec (Alg k) t) (i : Fin f) := eval y (E.H i)
  let p := (E.frame h').2
  let d := (E.frame h').1
  let v := normalCovector E.frame l'
  let w := tangentCovector E.frame l'
  change s 0 * (a ⬝ᵥ H x + eval x E.G) + s 1 * ((a+d) ⬝ᵥ H (x+p) + eval (x+p) E.G) +
      (v ⬝ᵥ a + w ⬝ᵥ x) = a ⬝ᵥ (s 0 • H x + s 1 • H (x+p) + v) +
      (s 0*eval x E.G + s 1*eval (x+p) E.G + s 1*(d ⬝ᵥ H (x+p)) + (v ⬝ᵥ 0 + w ⬝ᵥ x))
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,add_dotProduct,
    dotProduct_zero,dotProduct_comm a v]
  simp only [smul_eq_mul]
  ring

/-- The zero coefficient is detected by the coordinate free directions;
the original point set is a full affine free space above that incidence. -/
theorem reduced_domain_coefficient (h l : Vec k n) (pair : Bool) (z : Vec (Alg k) (t+2)) :
    z ∈ (E.reduced h l pair).domain 0 ↔
      E.scalarLift 0 z ∈ (E.originalScalarPhase h l pair).domain 0 ∧ E.freeCoefficient h l z = 0 := by
  rw [E.scalarLift_domain]
  let freq := extendVec (algebraMap k (Alg k)) l
  let v := normalCovector E.frame freq
  let A := back z 0 • (fun i ↦ eval (front z) (E.H i)) +
    back z 1 • (fun i ↦ eval (front z + (E.frame (extendVec (algebraMap k (Alg k)) h)).2) (E.H i))
  have coeff (a : Vec (Alg k) f) : dot a A + dot freq (E.frame.symm (a,0)) = a ⬝ᵥ (A+v) := by
    rw [endpoint_dualFrame,dotProduct_add]
    change a ⬝ᵥ A + (v ⬝ᵥ a + _ ⬝ᵥ 0) = _
    rw [dotProduct_zero,add_zero,dotProduct_comm v]
  have zero : (∀ a, dot a A + dot freq (E.frame.symm (a,0)) = 0) ↔ A+v=0 := by
    simp_rw [coeff]
    exact ⟨fun h ↦ funext fun i ↦ (single_one_dotProduct i (A+v)).symm.trans (h (Pi.single i 1)),
      fun h a ↦ by rw [h,dotProduct_zero]⟩
  change (_ ∧ _ ∧ _ ∧ (∀ a, dot a A + dot freq (E.frame.symm (a,0)) = 0)) ↔
    (_ ∧ _ ∧ _) ∧ A+v=0
  tauto

end DimensionGrowth.Endpoint
