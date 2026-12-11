/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The explicit degree-three, degree-one and reciprocal coefficients
on a normalized ray of the common-factor plane. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour

variable {k : Type} [Field k] [Fintype k]

theorem normalizedRay (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (q : Vec k 3) (first : q 0=1) (b v y : Vec k 6) (liftB : M*ᵥb=quadricZeroCentreOutputs B q)
    (liftV : M*ᵥy=v) (l : Vec k 3) (σ t : k) (nσ : σ≠0) (nt : t≠0) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (odd : ringChar k≠2) :
    quadricCentredRay F ψ σ v l (t • q) = (∑ x : Vec k 6,ψ (quad M x)) *
      ψ ((σ*(eval q C-quad M b/4))*t^3 + (dot l q-dot b v/2)*t + (-quad M y/(4*σ))/t) := by
  let f := σ*t^2
  let a := t • q
  let lift := f • b+y
  have scale : quadricCentreCoefficient a 0 σ 0=σ*t := by simp [quadricCentreCoefficient,a,first]
  have out : quadricZeroCentreOutputs B a=t^2 • quadricZeroCentreOutputs B q := funext fun i ↦ (bh i).eval_smul t q
  have compatible : M *ᵥ lift = quadricCentreFrequency M B 0 v a 0 σ 0 := by
    rw [show M*ᵥlift=M*ᵥ(f • b+y) from rfl,mulVec_add,mulVec_smul,liftB,liftV]
    simp [quadricCentreFrequency,out,smul_smul,f,add_comm]
  have stat := quadricRegularCentre_stationaryPhase ψ nontriv odd M sym B (fun s ↦ eval s C) 0 v a 0 l σ 0
    (scale ▸ mul_ne_zero nσ nt) lift compatible
  have const : quadricCentrePhase M B (fun s ↦ eval s C) 0 v a 0 l σ 0 0=σ*(t^3*eval q C)+t*dot l q := by
    simp [quadricCentrePhase,quadricZeroCentreModel,a,quad,dot,dotProduct,Finset.mul_sum,mul_left_comm,mul_assoc,mul_comm,ch.eval_smul]
  have expand : quad M lift=f^2*quad M b+2*f*dot b v+quad M y := by rw [show lift=f • b+y from rfl,Pencil.quad_expand M sym,liftV]
  have sign : (quadraticChar k (σ*t):ℂ)^4=1 := by
    have sq : (quadraticChar k (σ*t):ℂ)^2=1 := by exact_mod_cast quadraticChar_sq_one (mul_ne_zero nσ nt)
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,one_pow]
  dsimp only at stat
  rw [const,scale,rk,sign,one_mul,expand] at stat
  have id : σ*(t^3*eval q C)+t*dot l q-(f^2*quad M b+2*f*dot b v+quad M y)/(4*(σ*t))=
      (σ*(eval q C-quad M b/4))*t^3 + (dot l q-dot b v/2)*t + (-quad M y/(4*σ))/t := by
    dsimp only [f]
    rw [show (4:k)=2*2 by ring]
    field_simp [nσ,nt,Ring.two_ne_zero odd]
    ring
  rw [id,mul_comm] at stat
  simpa only [a,quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model] using stat

end DimensionGrowth.NineRankFour
