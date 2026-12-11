/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreRanks
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Arithmetic trace of the three-normal phase used in `Claim.regularTernaryCentre`, with its
original ground-field twists and the two deleted endpoint hyperplanes. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- On ground-field parameters the trace of the actual `Claim.regularTernaryCentre` family is
the signed normal sum. The endpoints may coincide. -/
theorem largeTernary_regularTrace (A : Mat k m) (B : Fin m → Poly k 3) (C : Poly k 3)
    (v : Vec k m) (σ a d : k) (ψ : AddChar k ℂ) (l : Vec k 3) :
    let ι := algebraMap k (Alg k)
    extensionSum (RegularTernaryCentre.phase (A.map ι) (fun i ↦ geometric (B i))
      (geometric C) (extendVec ι v) (ι σ) (ι a) (ι d)) (Algebra.ofId k (Alg k)) ψ l =
      ∑ t : Vec k 3, if t 0*(t 0-a)*(t 0-d)≠0 then
        (quadraticChar k (t 0 ^ m) : ℂ) * ψ (σ*eval t C+dot l t-
          quad A (fun i ↦ σ*eval t (B i)+v i)/(σ*t 0)) else 0 := by
  intro ι
  let j := Algebra.ofId k (Alg k)
  have inv (x : k) : geometricValue j (ι x)=x := Function.leftInverse_invFun j.injective x
  unfold extensionSum
  apply sum_congr rfl
  intro t _
  have ev (P : Poly k 3) : eval (extendVec ι t) (geometric P)=ι (eval t P) :=
    (MvPolynomial.map_eval ι t P).symm
  have mask : ι (t 0)*(ι (t 0)-ι a)*(ι (t 0)-ι d)≠0 ↔ t 0*(t 0-a)*(t 0-d)≠0 := by
    rw [←map_sub,←map_sub,←map_mul,←map_mul,map_ne_zero_iff _ ι.injective]
  have value :
      ι σ*eval (extendVec ι t) (geometric C)+dot (extendVec ι l) (extendVec ι t)-
        quad (A.map ι) (fun i ↦ ι σ*eval (extendVec ι t) (geometric (B i))+ι (v i))/(ι σ*ι (t 0)) =
      ι (σ*eval t C+dot l t-quad A (fun i ↦ σ*eval t (B i)+v i)/(σ*t 0)) := by
    simp only [ev,quad,dot,extendVec,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sub,map_div₀,
      map_add,map_mul,map_sum]
  have test : extendVec j.toRingHom t ∈ (RegularTernaryCentre.phase (A.map ι)
      (fun i ↦ geometric (B i)) (geometric C) (extendVec ι v) (ι σ) (ι a) (ι d)).domain
      (extendVec j.toRingHom l) ↔ t 0*(t 0-a)*(t 0-d)≠0 := mask
  rw [test]
  split_ifs
  · change (quadraticChar k (geometricValue j ((ι (t 0))^m)):ℂ)*extendChar ψ (geometricValue j _) = _
    have pv : (RegularTernaryCentre.phase (A.map ι) (fun i ↦ geometric (B i))
        (geometric C) (extendVec ι v) (ι σ) (ι a) (ι d)).value (extendVec j.toRingHom l)
        (extendVec j.toRingHom t)=_ := value
    rw [←map_pow,inv,pv,inv]
    simp only [extendChar,AddChar.coe_mk,Algebra.trace_self_apply]
  · rfl

/-- Completing the original tangential square leaves precisely the `Claim.regularTernaryCentre`
phase with inverse matrix divided by four. The scalar sign is independent
of the normal variable. -/
theorem largeTernary_regularTangent [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0)
    (B : Fin m → Poly k 3) (C : Poly k 3) {σ : k} (ns : σ≠0) (v : Vec k m) (l t : Vec k 3)
    (reg : t 0≠0) :
    (∑ x : Vec k m,ψ (σ*quadricZeroCentreModel M B (fun w ↦ eval w C) x t+dot v x+dot l t)) =
      ((quadraticChar k σ:ℂ)^m*(∑ x : Vec k m,ψ (quad M x))) *
      ((quadraticChar k (t 0^m):ℂ)*ψ (σ*eval t C+dot l t-
        quad ((4:k)⁻¹ • M⁻¹) (fun i ↦ σ*eval t (B i)+v i)/(σ*t 0))) := by
  let g := σ • quadricZeroCentreOutputs B t + v
  let u := M⁻¹ *ᵥ g
  let a := σ*t 0
  have na : a≠0 := mul_ne_zero ns reg
  have linear : M *ᵥ u=g := by
    rw [show u=M⁻¹ *ᵥ g from rfl,mulVec_mulVec,M.mul_nonsing_inv det.isUnit,one_mulVec]
  have pairing (x : Vec k m) : dot u (M *ᵥ x)=dot g x :=
    sym.dotProduct_mulVec_comm.trans ((congrArg (x ⬝ᵥ ·) linear).trans (dotProduct_comm x g))
  have dual : quad M u=quad M⁻¹ g := by change u ⬝ᵥ M *ᵥ u=g ⬝ᵥ u; rw [linear,dotProduct_comm]
  let shift := (2*a)⁻¹
  let c := σ*eval t C+dot l t-quad ((4:k)⁻¹ • M⁻¹) g/a
  have phase (x : Vec k m) : σ*quadricZeroCentreModel M B (fun w ↦ eval w C) x t+dot v x+dot l t =
      a*quad M (shift • u+x)+c := by
    rw [Pencil.quad_expand M sym,dual,pairing]
    have scale : quad ((4:k)⁻¹ • M⁻¹) g=(4:k)⁻¹*quad M⁻¹ g := by
      change g ⬝ᵥ ((4:k)⁻¹ • M⁻¹) *ᵥ g=_
      rw [smul_mulVec,dotProduct_smul]; rfl
    have cross : dot g x=σ*dot (quadricZeroCentreOutputs B t) x+dot v x := by
      change (σ • _+v) ⬝ᵥ x=_
      rw [add_dotProduct,smul_dotProduct]; rfl
    rw [cross]
    dsimp only [quadricZeroCentreModel,c,shift]
    rw [scale,show (4:k)=2*2 by ring]
    change σ*(t 0*quad M x+_+_) +_+_=_
    rw [mul_add,mul_add,←mul_assoc σ (t 0),show σ*t 0=a from rfl]
    field_simp [na,NeZero.ne (2:k)]
    ring
  have rank : M.rank=m := by simpa only [Fintype.card_fin] using M.rank_of_det_ne_zero det
  calc
    _ = (∑ x : Vec k m,ψ (a*quad M (shift • u+x)))*ψ c := by
      simp only [phase,AddChar.map_add_eq_mul,sum_mul]
    _ = (∑ x : Vec k m,ψ (a*quad M x))*ψ c := congrArg (·*_)
      (Equiv.sum_comp (Equiv.addLeft (shift • u)) (fun x : Vec k m ↦ ψ (a*quad M x)))
    _ = _ := by
      rw [quadraticGauss_rankScaling ψ nt odd M sym a na,rank]
      simp only [a,map_mul,Int.cast_mul,mul_pow,map_pow,Int.cast_pow]
      change _=_ * (_ * ψ c)
      ring

end DimensionGrowth
