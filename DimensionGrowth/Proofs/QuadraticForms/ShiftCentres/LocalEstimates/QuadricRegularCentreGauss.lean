/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentrePhase
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! Tangential summation at a regular centre in the two-scalar
quadric model. The transverse symmetric matrix can be degenerate
and its nonsingular part can have either Witt class. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricCentreCoefficient (t p : Vec k 3) (b r : k) : k :=
  b*t 0+r*(t+p) 0

def quadricCentreFrequency (M : Mat k N) (B : Fin N → Poly k 3) (d v : Vec k N)
    (t p : Vec k 3) (b r : k) : Vec k N :=
  v+b • quadricZeroCentreOutputs B t+r • quadricZeroCentreOutputs B (t+p)+
    (2*r*(t+p) 0) • (M *ᵥ d)

def quadricCentrePhase (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (t p l : Vec k 3) (b r : k) (x : Vec k N) : k :=
  b*quadricZeroCentreModel M B C x t+r*quadricZeroCentreModel M B C (x+d) (t+p)+dot v x+dot l t

private theorem translate (M : Mat k N) (sym : M.IsSymm) (x u : Vec k N) (c : k) :
    quad M (x+c • u)=quad M x+2*c*dot (M *ᵥ u) x+c^2*quad M u := by
  change (x+c • u) ⬝ᵥ M *ᵥ (x+c • u)=x ⬝ᵥ M *ᵥ x+2*c*((M *ᵥ u) ⬝ᵥ x)+c^2*(u ⬝ᵥ M *ᵥ u)
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_add,dotProduct_smul,
    dotProduct_smul,sym.dotProduct_mulVec_comm (x:=u) (y:=x),dotProduct_comm (M *ᵥ u) x]
  simp only [smul_eq_mul]
  ring

theorem quadricCentre_phase_expansion (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (C : Vec k 3 → k) (d v : Vec k N) (t p l : Vec k 3) (b r : k) (x : Vec k N) :
    quadricCentrePhase M B C d v t p l b r x =
      quadricCentreCoefficient t p b r*quad M x+dot (quadricCentreFrequency M B d v t p b r) x+
      quadricCentrePhase M B C d v t p l b r 0 := by
  have translated := translate M sym x d 1
  simp only [one_smul,mul_one,one_pow,one_mul] at translated
  have dotEq (u w : Vec k N) : dot u w=u ⬝ᵥ w := rfl
  simp only [quadricCentrePhase,quadricZeroCentreModel,quadricCentreCoefficient,quadricCentreFrequency,
    zero_add,translated,show quad M 0=0 from zero_dotProduct _,dotEq,dotProduct_add,add_dotProduct,
    smul_dotProduct,smul_eq_mul,dotProduct_zero]
  ring

variable [Fintype k]

/-- Exact stationary phase for the original tangential variable. For
a compatible frequency M u the completed-square term is -Q(u)/(4λ)
and changing λ twists the Gauss factor by the rank power of the
quadratic character. -/
theorem quadricRegularCentre_stationaryPhase [DecidableEq k] (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (odd : ringChar k≠2) (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (C : Vec k 3 → k) (d v : Vec k N) (t p l : Vec k 3) (b r : k)
    (regular : quadricCentreCoefficient t p b r≠0) (u : Vec k N)
    (compatible : M *ᵥ u=quadricCentreFrequency M B d v t p b r) :
    let a := quadricCentreCoefficient t p b r
    (∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l b r x)) =
      ψ (quadricCentrePhase M B C d v t p l b r 0-quad M u/(4*a))*
        ((quadraticChar k a:ℂ)^M.rank*∑ x : Vec k N,ψ (quad M x)) := by
  classical
  intro a
  let z := quadricCentrePhase M B C d v t p l b r 0-quad M u/(4*a)
  let e := (2*a)⁻¹
  have term (x : Vec k N) : quadricCentrePhase M B C d v t p l b r x=z+a*quad M (x+e • u) := by
    rw [quadricCentre_phase_expansion M sym,←compatible,translate M sym]
    change a*quad M x+dot (M *ᵥ u) x+_=_
    dsimp only [z,e]
    rw [show (4:k)=2*2 by ring]
    field_simp [show a≠0 from regular,Ring.two_ne_zero odd]
    ring
  calc
    _ = ψ z * ∑ x : Vec k N,ψ (a*quad M (x+e • u)) := by simp only [term,AddChar.map_add_eq_mul,Finset.mul_sum]
    _ = ψ z * ∑ x : Vec k N,ψ (a*quad M x) := congrArg (ψ z*·)
      (Equiv.sum_comp (Equiv.addRight (e • u)) (fun x : Vec k N ↦ ψ (a*quad M x)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nontriv odd M sym a regular]

/-- The radical imposes precisely membership of the shifted original
frequency in the image of M. On that image the magnitude is Q^(N-R/2). -/
theorem quadricRegularCentre_tangentSum (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (t p l : Vec k 3) (b r : k) (regular : quadricCentreCoefficient t p b r≠0) :
    let w := quadricCentreFrequency M B d v t p b r
    let S := ∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l b r x)
    (w∉M.mulVecLin.range → S=0) ∧ (w∈M.mulVecLin.range → ‖S‖=residueSize k^((N:ℝ)-M.rank/2)) := by
  classical
  intro w S
  let a := quadricCentreCoefficient t p b r
  let z := quadricCentrePhase M B C d v t p l b r 0
  let T := phaseSum ψ Set.univ (fun x ↦ quad (a • M) x+dot w x)
  have scale (x : Vec k N) : quad (a • M) x=a*quad M x := by
    change x ⬝ᵥ (a • M) *ᵥ x=a*(x ⬝ᵥ M *ᵥ x)
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  have fac : S=T*ψ z := by
    dsimp only [S,T,z]
    simp only [phaseSum,Set.mem_univ,ite_true,scale,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [←AddChar.map_add_eq_mul]
    exact congrArg ψ (quadricCentre_phase_expansion M sym B C d v t p l b r x)
  have ker (x : Vec k N) : (a • M) *ᵥ x=0 ↔ M *ᵥ x=0 := by
    rw [smul_mulVec,smul_eq_zero]
    simp [a,regular]
  have rank : (a • M).rank=M.rank := Matrix.rank_smul_of_mem_nonZeroDivisors M
    (mem_nonZeroDivisors_of_ne_zero regular)
  have gauss := quadratic_rank_radical ψ nontriv odd (a • M) (sym.smul a) w
  have image := endpointQuadratic_compatibility_iff M sym w
  constructor
  · intro outside
    have fails : ¬∀ x, M *ᵥ x=0 → dot w x=0 := fun kill ↦ outside (image.mp kill)
    push Not at fails
    obtain ⟨x,hx,bad⟩ := fails
    have zero : T=0 := gauss.2 ⟨x,(ker x).mpr hx,bad⟩
    rw [fac,zero,zero_mul]
  · intro inside
    have size : ‖T‖=residueSize k^((N:ℝ)-(a • M).rank/2) :=
      gauss.1 fun x hx ↦ image.mpr inside x ((ker x).mp hx)
    rw [fac,norm_mul,AddChar.norm_apply,mul_one,size,rank]

end DimensionGrowth
