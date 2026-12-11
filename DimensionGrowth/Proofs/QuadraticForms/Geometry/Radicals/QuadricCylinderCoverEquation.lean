/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneComponents
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! The plane curves obtained from a nonzero binary quadratic level
by completing the square and by adjoining a square root of its marked
coordinate. Their geometric integrality is uniform in the coefficients. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def quadricCylinderEquation {k : Type} [Field k] (e : ℕ) (a b : k) : Poly k 2 :=
  X 0^2 - (C a*X 1^e+C b)

theorem quadricCylinderEquation_degree {k : Type} [Field k] (e : ℕ) (a b : k) :
    (quadricCylinderEquation e a b).totalDegree≤max 2 e := by
  apply (totalDegree_sub ..).trans
  apply max_le
  · exact (totalDegree_pow ..).trans (by simp)
  · apply (totalDegree_add ..).trans
    apply max_le
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left (totalDegree_pow ..) _).trans (by simp))
    · simp

private theorem cylinder_nested_irreducible {k : Type} [Field k]
    (e : ℕ) (he : (e:k)≠0) (a b : k) (ha : a≠0) (hb : b≠0) :
    Irreducible (Polynomial.X^2-Polynomial.C (Polynomial.C a*Polynomial.X^e+Polynomial.C b)) := by
  let T := Polynomial.X^e - Polynomial.C (-b/a)
  let R := Polynomial.C a*Polynomial.X^e+Polynomial.C b
  have scale : T*Polynomial.C a=R := by
    dsimp only [T,R]
    rw [sub_mul,←Polynomial.C_mul]
    rw [div_mul_cancel₀ _ ha,map_neg,sub_neg_eq_add,mul_comm]
  have mult : Associated T R := scale ▸ associated_mul_unit_right _ _ ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C)
  have sf : Squarefree R := mult.squarefree_iff.mp
    (Polynomial.separable_X_pow_sub_C (-b/a) he (div_ne_zero (neg_ne_zero.mpr hb) ha)).squarefree
  have en : e≠0 := by rintro rfl;exact he (by simp)
  have nt : ¬IsUnit R := by
    intro unit
    have monic := Polynomial.monic_X_pow_sub_C (-b/a) en
    have one := monic.eq_one_of_isUnit (mult.isUnit_iff.mpr unit)
    have dg := congrArg Polynomial.natDegree one
    simp [en] at dg
  by_contra reducible
  obtain ⟨f,g,prod,add⟩ := ((Polynomial.monic_X_pow_sub_C R (by decide : 2≠0)).not_irreducible_iff_exists_add_mul_eq_coeff
    (Polynomial.natDegree_X_pow_sub_C R)).mp reducible
  simp [Polynomial.coeff_X_pow] at prod add
  have gf : g = -f := eq_neg_of_add_eq_zero_right add.symm
  rw [gf] at prod
  have rr : f*f=R := by linear_combination prod
  have unit : IsUnit f := sf f (rr ▸ dvd_rfl)
  exact nt (rr ▸ unit.mul unit)

theorem quadricCylinderEquation_irreducible {k : Type} [Field k] (e : ℕ) (he : (e:k)≠0)
    (a b : k) (ha : a≠0) (hb : b≠0) : Irreducible (quadricCylinderEquation e a b) := by
  let E := (finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv k (Fin 1)))
  apply (MulEquiv.irreducible_iff E.toMulEquiv).mp
  have x1 : finSuccEquiv k 1 (X (1 : Fin 2))=Polynomial.C (X 0) := finSuccEquiv_X_succ (j:=0)
  have onX : (uniqueAlgEquiv k (Fin 1)) (X 0)=Polynomial.X := eval₂_X .. 
  have onC (t : k) : E (C t)=Polynomial.C (Polynomial.C t) := E.commutes t
  have zero : E (X 0)=Polynomial.X := by
    change Polynomial.map _ (finSuccEquiv k 1 (X 0))=_
    rw [finSuccEquiv_X_zero,Polynomial.map_X]
  have one : E (X 1)=Polynomial.C Polynomial.X := by
    change Polynomial.map _ (finSuccEquiv k 1 (X 1))=_
    rw [x1,Polynomial.map_C]
    exact congrArg Polynomial.C onX
  change Irreducible (E (X 0^2-(C a*X 1^e+C b)))
  rw [map_sub,map_pow,map_add,map_mul,map_pow,zero,one,onC,onC,←Polynomial.C_pow,←Polynomial.C_mul,←Polynomial.C_add]
  exact cylinder_nested_irreducible e he a b ha hb

theorem quadricCylinderEquation_geometric {k : Type} [Field k] (e : ℕ) (he : (e:k)≠0)
    (a b : k) (ha : a≠0) (hb : b≠0) : Irreducible (geometric (quadricCylinderEquation e a b)) := by
  let φ := algebraMap k (Alg k)
  have ch : (e:Alg k)≠0 := by simpa only [map_natCast] using (map_ne_zero φ).mpr he
  simpa [geometric,quadricCylinderEquation,φ] using
    quadricCylinderEquation_irreducible e ch (φ a) (φ b) ((map_ne_zero φ).mpr ha) ((map_ne_zero φ).mpr hb)

end DimensionGrowth
