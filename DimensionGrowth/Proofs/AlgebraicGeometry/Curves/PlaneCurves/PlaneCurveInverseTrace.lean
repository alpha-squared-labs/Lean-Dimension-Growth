/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveInverseLevels
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScaleCurve
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The actual unsigned trace on a plane curve in a coordinate and its
inverse. A nonconstant geometric phase gives square-root cancellation. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

def planeCurveInverseSum (F : Poly k 2) (P : Poly k 3) (ψ : AddChar k ℂ) : ℂ :=
  ∑ x : k,∑ y : k,if eval ![x,y] F=0 ∧ y≠0 then ψ (eval ![x,y,y⁻¹] P) else 0

theorem planeCurveInverse_trace (F : Poly k 2) (P : Poly k 3) (ψ : AddChar k ℂ) :
    extensionSum (polynomialPhase (planeCurveInverseGraph (geometric F)) P) (Algebra.ofId k (Alg k)) ψ 0=
      planeCurveInverseSum F P ψ := by
  let E : (k × k × k) ≃ Vec k 3 := {
    toFun := fun t ↦ ![t.1,t.2.1,t.2.2]
    invFun := fun v ↦ (v 0,v 1,v 2)
    left_inv := by rintro ⟨_,_,_⟩;rfl
    right_inv := by intro v;funext i;fin_cases i <;> rfl }
  rw [polynomialPhase_ground_sum,←E.sum_comp,Fintype.sum_prod_type,planeCurveInverseSum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  let φ := algebraMap k (Alg k)
  have mask (t : k) : geomGrid (planeCurveInverseGraph (geometric F)) (E (x,y,t)) ↔
      eval ![x,y] F=0 ∧ y*t=1 := by
    change eval ![φ x,φ y] (map φ F)=0 ∧ φ y*φ t=1 ↔ _
    have pr : ![φ x,φ y]=φ ∘ ![x,y] := by funext i;fin_cases i <;> rfl
    rw [pr,←MvPolynomial.map_eval,←map_mul,map_eq_one_iff _ φ.injective,map_eq_zero_iff _ φ.injective]
  simp_rw [mask]
  by_cases ny : y=0
  · simp [ny]
  · have reciprocal (t : k) : y*t=1 ↔ t=y⁻¹ := ⟨eq_inv_of_mul_eq_one_right,fun h ↦ h ▸ mul_inv_cancel₀ ny⟩
    simp_rw [reciprocal]
    by_cases z : eval ![x,y] F=0 <;> simp [z,ny,E]

theorem planeCurveInverse_nonconstant (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (F : Poly k 2) (P : Poly k 3),F.totalDegree≤4 → Irreducible (geometric F) → P.totalDegree≤D →
    (¬∃ c : Alg k,∀ x∈planeCurveInverseGraph (geometric F),eval x (geometric P)=c) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ‖planeCurveInverseSum F P ψ‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,bound⟩ := RegularPencil.affineCurveFinitePhase_bound 3 (3+(4+2)+1) D
  refine ⟨A,p,ap,?_⟩
  intro k _ _ char F P dF irr dP varying ψ nt
  obtain ⟨cx,dim⟩ := planeCurveInverse_geometry ((Finset.sup_mono (support_map_subset _ _)).trans dF) irr.ne_zero
  have defined : (polynomialPhase (planeCurveInverseGraph (geometric F)) P).definedOver := by
    apply polynomialPhase_definedOver
    intro σ x
    have pr : ![σ (x 0),σ (x 1)]=extendVec σ.toRingHom ![x 0,x 1] := by funext i;fin_cases i <;> rfl
    change eval ![σ (x 0),σ (x 1)] (geometric F)=0 ∧ σ (x 1)*σ (x 2)=1 ↔ _
    rw [pr,eval_geometric_conjugate,←map_mul,map_eq_one_iff _ σ.injective,map_eq_zero_iff _ σ.injective]
    rfl
  rw [←planeCurveInverse_trace]
  exact bound k char _ P cx dP defined dim (planeCurveInverse_finiteLevels _ irr _ varying) ψ nt

end DimensionGrowth
