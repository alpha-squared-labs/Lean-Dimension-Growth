/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! The extra affine direction on a ruled centre is detected by the
nonlinear coefficient of the original second endpoint scalar. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Matrix
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]

/-- On a full-dimensional set of the three ruling parameters, the
additional rational coefficient gives a fourth affine direction. -/
theorem rulingGraph_fourDirections (μ η : K) (live : η≠0) (S : Set (Vec K 3))
    (large : 3≤affineDim S) (regular : ∀ z∈S,z 1≠0) :
    4≤finrank K (outputDirections
      (fun z : Vec K 3 ↦ ![z 0,z 1,z 2,(z 0+1)*(-μ+η*z 0/(z 1))]) S) := by
  let D (z : Vec K 3) : Vec K 4 := ![z 0,z 1,z 2,(z 0+1)*(-μ+η*z 0/(z 1))]
  change 4≤finrank K (outputDirections D S)
  let W := outputDirections D S
  by_contra small
  change ¬4≤finrank K W at small
  have dim : finrank K W+finrank K (coordinateAnnihilator W)=4 := coordinateAnnihilator_rank W
  have positive : 1≤finrank K (coordinateAnnihilator W) := by omega
  obtain ⟨c,hc,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp positive)
  obtain ⟨x₀,h₀⟩ : S.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) large
  let q := c ⬝ᵥ D x₀
  have equal (x) (hx : x∈S) : c ⬝ᵥ D x=q := by
    have dif : D x-D x₀∈W := Submodule.subset_span ⟨x,hx,x₀,h₀,rfl⟩
    have eq := (mem_coordinateAnnihilator W c).mp hc _ dif
    rwa [dotProduct_sub,sub_eq_zero] at eq
  let F : Poly K 3 := X 1*(C (c 0)*X 0+C (c 1)*X 1+C (c 2)*X 2-C q-C (c 3*μ)*(X 0+1))
    +C (c 3*η)*X 0*(X 0+1)
  have value (x : Vec K 3) :
      eval x F=x 1*(c 0*x 0+c 1*x 1+c 2*x 2-q-c 3*μ*(x 0+1))+c 3*η*x 0*(x 0+1) := by
    simp only [F,map_add,map_sub,map_mul,eval_X,eval_C,map_one]
  have van (x) (hx : x∈S) : eval x F=0 := by
    have rel := equal x hx
    have sum : c 0*x 0+c 1*x 1+c 2*x 2+c 3*((x 0+1)*(-μ+η*x 0/x 1))=q := by
      simpa [dotProduct,D,Fin.sum_univ_succ,add_assoc] using rel
    rw [value x]
    field_simp [regular x hx] at sum
    linear_combination sum
  have nz : F≠0 := by
    intro dead
    have all (x : Vec K 3) :
        x 1*(c 0*x 0+c 1*x 1+c 2*x 2-q-c 3*μ*(x 0+1))+c 3*η*x 0*(x 0+1)=0 := by
      rw [←value x,dead,map_zero]
    have last : c 3=0 := by
      have eq := all ![1,0,0]
      change (0:K)*(c 0*1+c 1*0+c 2*0-q-c 3*μ*(1+1))+c 3*η*1*(1+1)=0 at eq
      simp only [zero_mul,zero_add,mul_one,one_add_one_eq_two] at eq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (NeZero.ne (2:K)))).resolve_right live
    have lin (a b d : K) (nb : b≠0) : c 0*a+c 1*b+c 2*d=q := by
      have eq := all ![a,b,d]
      change b*(c 0*a+c 1*b+c 2*d-q-c 3*μ*(a+1))+c 3*η*a*(a+1)=0 at eq
      rw [last,zero_mul,zero_mul,sub_zero,zero_mul,zero_mul,zero_mul,add_zero] at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nb)
    have q₁ : c 1=q := by simpa using lin 0 1 0 one_ne_zero
    have q₂ : c 1*2=q := by simpa using lin 0 2 0 (NeZero.ne (2:K))
    have m : c 1=0 := by linear_combination q₂-q₁
    have a : c 0=0 := by
      have h := lin 1 1 0 one_ne_zero
      simp only [mul_one,mul_zero,add_zero] at h
      linear_combination h-q₁
    have d : c 2=0 := by
      have h := lin 0 1 1 one_ne_zero
      simp only [mul_one,mul_zero,zero_add] at h
      linear_combination h-q₁
    exact nonzero (funext fun i ↦ by fin_cases i <;> assumption)
  have cap : dimAtMost S 2 := dimAtMost_subset (T:={z | eval z F=0}) (fun z hz ↦ van z hz)
    (hypersurface_dimAtMost (F:=F) (d:=2) nz)
  exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost cap))

end DimensionGrowth.PlaneConicFour
