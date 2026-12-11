/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveInverseTrace
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderConstantTrace
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Square-root cancellation for the marked quadratic character on
a smooth binary quadratic level with arbitrary bounded additive phase. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

private def cylinderSquare {k : Type} [Field k] (P : Poly k 3) : Poly k 3 :=
  aeval ![X 0,X 1^2,X 2^2] P

private theorem cylinderSquare_eval {k K : Type} [Field k] [Field K] (φ : k →+* K)
    (P : Poly k 3) (x y t : K) :
    eval ![x,y,t] (map φ (cylinderSquare P))=eval ![x,y^2,t^2] (map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [cylinderSquare]
  | add P Q hp hq => simpa only [cylinderSquare,map_add] using congrArg₂ (·+·) hp hq
  | mul_X P i hp =>
    have factors (P : Poly k 3) (i : Fin 3) : cylinderSquare (P*X i)=cylinderSquare P* (![X 0,X 1^2,X 2^2] i) := by simp [cylinderSquare]
    rw [factors,map_mul,map_mul,map_mul,map_mul,hp]
    congr 1
    fin_cases i <;> simp

private theorem cylinderSquare_degree {k : Type} [Field k] (P : Poly k 3) :
    (cylinderSquare P).totalDegree≤2*P.totalDegree := by
  let T : Fin 3 → Poly k 3 := ![X 0,X 1^2,X 2^2]
  have deg (i : Fin 3) : (T i).totalDegree≤2 := by fin_cases i <;> simp [T]
  change (eval₂ C T P).totalDegree≤_
  simpa [Nat.mul_comm] using totalDegree_eval₂_C_comp_le (D:=2) P (RingHom.id k) (f:=T) (fun i _ ↦ deg i)

theorem quadricCylinder_signedCurve (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k → ∀ (a b : k),a≠0 → b≠0 →
    ∀ (P : Poly k 3),P.totalDegree≤D → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ x : k,∑ y : k,(quadraticChar k y:ℂ)*(if x^2=a*y^2+b ∧ y≠0 then
      ψ (eval ![x,y,y⁻¹] P) else 0)‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,nonconst⟩ := planeCurveInverse_nonconstant (2*D)
  obtain ⟨B,bp,flat⟩ := quadricCylinder_constantSigned
  refine ⟨2*A+B,max p 4,by linarith,?_⟩
  intro k _ _ high a b ha hb P deg ψ nt
  let φ := algebraMap k (Alg k)
  let S (e : ℕ) := planeCurveInverseGraph (geometric (quadricCylinderEquation e a b))
  let f (x y : k) : ℂ := if x^2=a*y^2+b ∧ y≠0 then ψ (eval ![x,y,y⁻¹] P) else 0
  change ‖∑ x : k,∑ y : k,(quadraticChar k y:ℂ)*f x y‖≤_
  have mask (e : ℕ) (x y t : Alg k) : ![x,y,t]∈S e ↔ x^2=φ a*y^e+φ b ∧ y*t=1 := by
    simp [S,planeCurveInverseGraph,geometric,quadricCylinderEquation,φ,sub_eq_zero]
  have irr (e : ℕ) (ep : 0<e) (lo : e≤4) : Irreducible (geometric (quadricCylinderEquation e a b)) := by
    apply quadricCylinderEquation_geometric _ _ _ _ ha hb
    rw [Ne,CharP.cast_eq_zero_iff k (ringChar k)]
    exact Nat.not_dvd_of_pos_of_lt ep (by omega)
  have sqrtNN := Real.sqrt_nonneg (residueSize k)
  by_cases constant : ∃ c : Alg k,∀ x∈S 2,eval x (geometric P)=c
  · obtain ⟨c,hc⟩ := constant
    let v := Function.invFun φ c
    have val (x y : k) (eq : x^2=a*y^2+b) (ny : y≠0) : eval ![x,y,y⁻¹] P=v := by
      have mem := (mask 2 (φ x) (φ y) (φ (y⁻¹))).mpr ⟨by simpa only [map_pow,map_mul,map_add] using congrArg φ eq,
        by rw [←map_mul,mul_inv_cancel₀ ny,map_one]⟩
      have pt : φ ∘ ![x,y,y⁻¹]=![φ x,φ y,φ (y⁻¹)] := by funext i;fin_cases i <;> rfl
      have h := MvPolynomial.map_eval φ ![x,y,y⁻¹] P
      rw [pt] at h
      exact ((Function.leftInverse_invFun φ.injective _).symm).trans (congrArg (Function.invFun φ) (h.trans (hc _ mem)))
    have term (x y : k) : (quadraticChar k y:ℂ)*f x y=
        ((quadraticChar k y:ℂ)*(if x^2=a*y^2+b then 1 else 0))*ψ v := by
      by_cases ny : y=0
      · simp [ny]
      by_cases eq : x^2=a*y^2+b <;> simp [f,ny,eq,val]
    simp_rw [term,←sum_mul]
    rw [norm_mul,AddChar.norm_apply,mul_one]
    exact (flat k (by omega) a b ha hb).trans (mul_le_mul_of_nonneg_right (by linarith) sqrtNN)
  · have copied : ¬∃ c : Alg k,∀ x∈S 4,eval x (geometric (cylinderSquare P))=c := by
      rintro ⟨c,eq⟩
      apply constant
      refine ⟨c,fun x hx ↦ ?_⟩
      have coord : x=![x 0,x 1,x 2] := by funext i;fin_cases i <;> rfl
      have original := (mask 2 ..).mp (coord ▸ hx)
      obtain ⟨s,ss⟩ := IsAlgClosed.exists_pow_nat_eq (x 1) (by decide : 0<2)
      have ny : x 1≠0 := fun h ↦ by simpa [h] using original.2
      have ns : s≠0 := fun h ↦ ny (by simpa [h] using ss.symm)
      have rel : s^4=(x 1)^2 := by rw [←ss];ring
      have inv : (s⁻¹)^2=x 2 := by rw [inv_pow,ss,eq_inv_of_mul_eq_one_right original.2]
      have pulled := eq ![x 0,s,s⁻¹] ((mask 4 ..).mpr ⟨rel ▸ original.1,mul_inv_cancel₀ ns⟩)
      rw [show geometric (cylinderSquare P)=map φ (cylinderSquare P) from rfl,cylinderSquare_eval,ss,inv,←coord] at pulled
      exact pulled
    have main := nonconst k (by omega) _ P ((quadricCylinderEquation_degree 2 a b).trans (by decide)) (irr 2 (by decide) (by decide))
      (by omega) constant ψ nt
    have cover := nonconst k (by omega) _ (cylinderSquare P) ((quadricCylinderEquation_degree 4 a b).trans (by decide))
      (irr 4 (by decide) le_rfl) ((cylinderSquare_degree P).trans (by omega)) copied ψ nt
    have raw : planeCurveInverseSum (quadricCylinderEquation 2 a b) P ψ=∑ x : k,∑ y : k,f x y := by
      simp [planeCurveInverseSum,f,quadricCylinderEquation,sub_eq_zero]
    have pull : planeCurveInverseSum (quadricCylinderEquation 4 a b) (cylinderSquare P) ψ=∑ x : k,∑ y : k,f x (y^2) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      have val := cylinderSquare_eval (RingHom.id k) P x y (y⁻¹)
      have pow4 : (y^2)^2=y^4 := by ring
      simpa [planeCurveInverseSum,f,quadricCylinderEquation,sub_eq_zero,pow4,val,inv_pow] using
        congrArg (fun z : k ↦ if x^2=a*y^4+b ∧ y≠0 then ψ z else 0)
          (by simpa only [map_id,inv_pow] using val : eval ![x,y,y⁻¹] (cylinderSquare P)=eval ![x,y^2,(y^2)⁻¹] P)
    simp_rw [cylinder_square_difference (by omega : ringChar k≠2),sum_sub_distrib]
    rw [←raw,←pull]
    exact (norm_sub_le ..).trans ((add_le_add cover main).trans (by nlinarith [mul_nonneg bp sqrtNN]))

end DimensionGrowth
