/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingQuadrics
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuarticSegreRowShears
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext

/-! The restriction of the discriminant to the rank-one hyperplane
and the upper-row shear determine the quartic on all six matrix
coordinates, including the complementary coordinate hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- A linear measurement on a row of the original matrix frame. -/
def segreRowPolynomial (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (i : Fin 2)
    (f : Dual k (Vec k 3)) : Poly k 6 :=
  functionalPolynomial (f.comp ((LinearMap.proj i).comp M.toLinearMap))

omit [CharZero k] in
theorem segreRowPolynomial_eval (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (i : Fin 2)
    (f : Dual k (Vec k 3)) (x : Vec k 6) : eval x (segreRowPolynomial M i f)=f (M x i) :=
  eval_functionalPolynomial _ x

omit [CharZero k] in
theorem segreRowPolynomial_hom (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (i : Fin 2)
    (f : Dual k (Vec k 3)) : (segreRowPolynomial M i f).IsHomogeneous 1 := functionalPolynomial_hom _

/-- A quartic singular on the Segre locus with the specified restriction
on x₀₀=0 is a product of two explicit quadratic minors. -/
theorem segreQuartic_sectionFormula (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {D L : Poly k 6}
    (quartic : D.IsHomogeneous 4) (sing : ∀ (s t : k) (v : Vec k 3),M.symm (of ![s • v,t • v])∈singularCone D)
    (lead : ∀ x,eval x L=M x 0 0) (l m : Dual k (Vec k 3)) (c : k)
    (restriction : ∀ x : Vec k 6,M x 0 0=0 → eval x D= -c*(M x 1 0)^2*l (M x 0)*m (M x 0)) :
    let s := segreRowPolynomial M 1 (LinearMap.proj 0)
    D= -C c*(s*segreRowPolynomial M 0 l-L*segreRowPolynomial M 1 l)*
      (s*segreRowPolynomial M 0 m-L*segreRowPolynomial M 1 m) := by
  intro s
  let R := -C c*(s*segreRowPolynomial M 0 l-L*segreRowPolynomial M 1 l)*
    (s*segreRowPolynomial M 0 m-L*segreRowPolynomial M 1 m)
  have sv (x : Vec k 6) : eval x s=M x 1 0 := segreRowPolynomial_eval _ _ _ _
  have nz : s≠0 := by
    intro z
    have h := sv (M.symm (single 1 0 1))
    rw [M.apply_symm_apply,z,map_zero] at h
    simp [Matrix.single] at h
  have on (x : Vec k 6) (nonzero : M x 1 0≠0) : eval x D=eval x R := by
    let a := M x 0
    let b := M x 1
    let t := -(a 0)/(b 0)
    let y := M.symm (of ![a+t • b,b])
    have head : M y 0 0=0 := by
      change M (M.symm _) 0 0=0
      rw [M.apply_symm_apply]
      change a 0 + t*b 0=0
      dsimp [t]; field_simp [show b 0≠0 from nonzero]; ring
    have base : of ![a,b]=M x := by funext i; fin_cases i <;> rfl
    have eq := segreQuartic_upperShear quartic M sing a b t
    rw [base,M.symm_apply_apply,show M.symm (of ![a+t • b,b])=y from rfl,restriction y head] at eq
    have yy : M y=of ![a+t • b,b] := M.apply_symm_apply _
    rw [←eq,yy]
    change -c*(b 0)^2*l (a+t • b)*m (a+t • b)=eval x R
    simp only [R,map_add,map_smul,smul_eq_mul,map_mul,map_sub,map_neg,eval_C,sv,segreRowPolynomial_eval,lead]
    change -c*(b 0)^2*(l a+t*l b)*(m a+t*m b)= -c*(b 0*l a-a 0*l b)*(b 0*m a-a 0*m b)
    dsimp [t]; field_simp [show b 0≠0 from nonzero]; ring
  have zero : s*(D-R)=0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul,map_sub,map_zero,sv]
    by_cases h : M x 1 0=0
    · rw [h,zero_mul]
    · rw [on x h,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)

end DimensionGrowth
