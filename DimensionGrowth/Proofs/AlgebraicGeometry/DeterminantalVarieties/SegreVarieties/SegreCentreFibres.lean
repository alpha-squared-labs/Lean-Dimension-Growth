/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection

/-! The two endpoint equations for the four Segre quadrics.
The zero level is the union of the two binary coordinate planes. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem segreFour_zero_iff (p : Vec k 4) :
    segreFourValues p=0 ↔ (p 0=0 ∧ p 1=0) ∨ (p 2=0 ∧ p 3=0) := by
  constructor
  · intro eq
    by_cases h : p 0=0 ∧ p 1=0
    · exact Or.inl h
    · right
      rcases not_and_or.mp h with n|n
      · exact ⟨(mul_eq_zero.mp (congrFun eq 0)).resolve_left n,(mul_eq_zero.mp (congrFun eq 1)).resolve_left n⟩
      · exact ⟨(mul_eq_zero.mp (congrFun eq 2)).resolve_left n,(mul_eq_zero.mp (congrFun eq 3)).resolve_left n⟩
  · rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩) <;> funext i <;> fin_cases i <;> simp [segreFourValues,h₀,h₁]

/-- The geometric bad mask costs two conditions among the four normal variables. -/
theorem segreFour_zeroFibre_dimension [Infinite k] :
    dimAtMost {p : Vec k 4 | segreFourValues p=0} 2 := by
  let P : Vec k 2 →ₗ[k] Vec k 4 := LinearMap.pi ![LinearMap.proj 0,LinearMap.proj 1,0,0]
  let Q : Vec k 2 →ₗ[k] Vec k 4 := LinearMap.pi ![0,0,LinearMap.proj 0,LinearMap.proj 1]
  let S := (Set.univ : Set (Vec k 2))
  have small (R : Vec k 2 →ₗ[k] Vec k 4) : dimAtMost (R '' S) 2 :=
    dimAtMost_of_affineDim_le _ ((linearImage_affineDim_le R S).trans_eq (affineDim_univ 2))
  apply dimAtMost_subset (T:=P '' S ∪ Q '' S) _ (dimAtMost_union (small P) (small Q))
  intro p hp
  rcases (segreFour_zero_iff p).mp hp with ⟨a,b⟩|⟨a,b⟩
  · right
    refine ⟨![p 2,p 3],Set.mem_univ _,?_⟩
    funext i
    fin_cases i <;> simp [Q,a,b]
  · left
    refine ⟨![p 0,p 1],Set.mem_univ _,?_⟩
    funext i
    fin_cases i <;> simp [P,a,b]

private theorem segreModel_zeroFibre [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) : dimAtMost (M.fiber 0) 2 :=
  dimAtMost_subset (fun x hx ↦ (tensor x).symm.trans hx) segreFour_zeroFibre_dimension

/-- The nonzero translated output costs at most one factor parameter
and two scalar parameters. Zero output allows two factor parameters,
and a nonzero displacement output fixes one scalar combination. -/
theorem trilinear_centreDimensions [IsAlgClosed k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p v : Vec k 4) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 3 ∧
    dimAtMost (zeroCentreEndpointFiber M p v) 4 ∧
    (M.mapValue p≠0 → dimAtMost (zeroCentreEndpointFiber M p v) 3) := by
  have base := segreModel_zeroFibre M tensor
  exact ⟨nonzeroCentre_dimension_of_levels M 1 (fun y ny ↦ dimAtMost_subset
    (fun x hx ↦ (tensor x).symm.trans hx) (segreFour_nonzeroFibre_dimension y ny)) p v,
    zeroCentreEndpointFiber_freeU_dimAtMost M p v 2 base,
    fun hp ↦ zeroCentreEndpointFiber_fixedU_dimAtMost M p v 2 hp base⟩

/-- In the original eight parameters (p,v), zero centre with nonzero
displacement output costs three conditions. For zero displacement output
it costs six, since then v=0 and p lies in the two binary planes. -/
theorem trilinear_zeroCentre_codim [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) :
    codimAtLeast {z : Vec k (4+4) | M.mapValue (front (n:=4) z)≠0 ∧
      (zeroCentreEndpointFiber M (front (n:=4) z) (back (m:=4) z)).Nonempty} 3 ∧
    codimAtLeast {z : Vec k (4+4) | M.mapValue (front (n:=4) z)=0 ∧
      (zeroCentreEndpointFiber M (front (n:=4) z) (back (m:=4) z)).Nonempty} 6 :=
  ⟨zeroCentre_nonzeroDisplacement_codim M,zeroCentre_zeroDisplacement_codim M 2 (segreModel_zeroFibre M tensor)⟩

end DimensionGrowth
