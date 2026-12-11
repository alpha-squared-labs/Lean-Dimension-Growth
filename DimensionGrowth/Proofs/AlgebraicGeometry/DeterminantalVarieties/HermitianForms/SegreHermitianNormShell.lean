/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianCongruence
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroConicGauss
import Mathlib.FieldTheory.Finite.Trace

/-! Fourier transform of the norm quadric appearing on the transverse
conjugate Segre chart. Orthogonality in the equation combines a
quadratic-extension norm Gauss sum and a one-dimensional Gauss sum
into an elementary Salié sum. -/

@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

private theorem shellTrace (deg : finrank k E=2) (x : E) :
    algebraMap k E (Algebra.trace k E x)=x+hermitianConj k E x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,deg]
  simp [Finset.sum_range_succ,hermitianConj,Nat.card_eq_fintype_card]

def segreNormLinear (c : E) : E →ₗ[k] k := (Algebra.traceForm k E) (hermitianConj k E c)

private theorem normShift (deg : finrank k E=2) (m : k) (nm : m≠0) (c z : E) :
    m*Algebra.norm k (z+c/algebraMap k E m)=m*Algebra.norm k z+segreNormLinear (k:=k) c z+Algebra.norm k c/m := by
  apply (algebraMap k E).injective
  have fixed (t : k) : hermitianConj k E (algebraMap k E t)=algebraMap k E t := (FiniteField.frobeniusAlgHom k E).commutes t
  change algebraMap k E _=algebraMap k E (m*Algebra.norm k z+Algebra.trace k E (hermitianConj k E c*z)+Algebra.norm k c/m)
  simp only [map_add,map_mul,map_div₀,hermitianConj_norm deg,shellTrace deg,fixed,hermitianConj_involutive deg c]
  field_simp [show algebraMap k E m≠0 from (map_ne_zero_iff _ (algebraMap k E).injective).mpr nm];ring

private theorem shiftedNormSum (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (m : k) (nm : m≠0) (c : E) :
    (∑ z : E,ψ (m*Algebra.norm k z+segreNormLinear (k:=k) c z))=ψ (-(Algebra.norm k c/m))*(-(Fintype.card k:ℂ)) := by
  have value (z : E) : m*Algebra.norm k z+segreNormLinear (k:=k) c z=
      -(Algebra.norm k c/m)+m*Algebra.norm k (z+c/algebraMap k E m) := by rw [normShift deg m nm c z];ring
  simp_rw [value,AddChar.map_add_eq_mul,←Finset.mul_sum]
  rw [show (∑ z : E,ψ (m*Algebra.norm k (z+c/algebraMap k E m)))=∑ z : E,ψ (m*Algebra.norm k z) from
    Equiv.sum_comp (Equiv.addRight (c/algebraMap k E m)) (fun z : E ↦ ψ (m*Algebra.norm k z)),determinantHermitian_normGauss deg ψ nt m,ite_eq_right nm]

def segreNormSurface (a : k) (c : E) (D : k) (ψ : AddChar k ℂ) (cut : Bool) : ℂ :=
  ∑ t : k, ∑ z : E,if a*Algebra.norm k z=t*(1-t) ∧ (cut=true → t≠0 ∧ t≠1) then
    ψ (segreNormLinear (k:=k) c z+D*t) else 0

private theorem shellLinear_ne {c : E} (nc : c≠0) : segreNormLinear (k:=k) c≠0 := by
  intro eq
  apply nc
  exact (map_eq_zero (hermitianConj k E)).mp ((traceForm_nondegenerate k E).1 _ (fun z ↦ DFunLike.congr_fun eq z))

/-- The complete norm quadric has size O(q) at every nonzero linear
frequency, uniformly in the ground field and the quadratic extension. -/
theorem segreHermitian_normSurface_complete (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (a : k) (na : a≠0) (c : E) (D : k) (active : c≠0 ∨ D≠0) :
    ‖segreNormSurface a c D ψ false‖≤2*residueSize k := by
  let q : ℂ := Fintype.card k
  let block (s : k) := (∑ t : k,ψ (s*t^2+(D-s)*t))*
    ∑ z : E,ψ ((s*a)*Algebra.norm k z+segreNormLinear (k:=k) c z)
  have total : q*segreNormSurface a c D ψ false=∑ s : k,block s := by
    let f (t : k) (z : E) (s : k) := ψ ((segreNormLinear (k:=k) c z+D*t)+(a*Algebra.norm k z-t*(1-t))*s)
    calc
      _ = ∑ t : k,∑ z : E,∑ s : k,f t z s := by
        rw [segreNormSurface,Finset.mul_sum]
        apply Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [f,AddChar.map_add_eq_mul,←Finset.mul_sum,sum_char_mul ψ nt,sub_eq_zero]
        split_ifs <;> simp_all [q,mul_comm]
      _ = ∑ t : k,∑ s : k,∑ z : E,f t z s := Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      _ = ∑ s : k,∑ t : k,∑ z : E,f t z s := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [block]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by dsimp only [f];rw [←AddChar.map_add_eq_mul];congr 1;ring
  have zero : block 0=0 := by
    rcases active with nc|nd
    · simp [block,sum_char_linear ψ nt,shellLinear_ne (k:=k) nc]
    · simp [block,sum_char_mul ψ nt,nd]
  let B : k := -(D^2/4+Algebra.norm k c/a)
  let factor : ℂ := (-q)*gauss ψ 1*ψ (D/2)
  have two := Ring.two_ne_zero odd
  have four : (4:k)≠0 := by rw [show (4:k)=2*2 by ring];exact mul_ne_zero two two
  have evalBlock (s : k) : block s=factor*((quadraticChar k s:ℂ)*ψ ((-1/4)*s+B/s)) := by
    by_cases ns : s=0
    · simp [ns,zero]
    have shift := completeSquare ψ odd s (D-s) ns
    change (∑ t : k, ψ (s*t^2+(D-s)*t))=ψ (-((D-s)^2/(4*s)))*gauss ψ s at shift
    have gs : gauss ψ s=(quadraticChar k s:ℂ)*gauss ψ 1 := by
      simpa only [one_mul,χ] using gauss_scale ψ nt odd (c:=1) (r:=s) one_ne_zero ns
    have phase : -( (D-s)^2/(4*s)) + -(Algebra.norm k c/(s*a))=D/2+((-1/4)*s+B/s) := by
      dsimp only [B];field_simp [ns,na,two,four];ring
    change (∑ t : k,ψ (s*t^2+(D-s)*t))*(∑ z : E,ψ ((s*a)*Algebra.norm k z+segreNormLinear (k:=k) c z))=_
    rw [shift,shiftedNormSum deg ψ nt (s*a) (mul_ne_zero ns na) c,gs]
    have χphase := congrArg ψ phase
    simp only [AddChar.map_add_eq_mul] at χphase
    dsimp only [factor,q]
    rw [AddChar.map_add_eq_mul ψ ((-1/4)*s) (B/s)]
    linear_combination -((Fintype.card k:ℂ)*(quadraticChar k s:ℂ)*gauss ψ 1)*χphase
  simp_rw [evalBlock,←Finset.mul_sum] at total
  change q*segreNormSurface a c D ψ false=factor*salieSum ψ (-1/4) B at total
  have h := congrArg norm total
  have qn : ‖q‖=residueSize k := Complex.norm_natCast _
  rw [norm_mul,qn,norm_mul,show ‖factor‖=residueSize k*Real.sqrt (residueSize k) from by
    simp [factor,qn,gauss_norm ψ nt odd (c:=1) one_ne_zero,AddChar.norm_apply]] at h
  have pos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = _ := h
    _ ≤ (residueSize k*Real.sqrt (residueSize k))*(2*Real.sqrt (residueSize k)) :=
      mul_le_mul_of_nonneg_left (salieSum_bound ψ nt odd _ _) (by positivity)
    _ = _ := by rw [show (residueSize k*Real.sqrt (residueSize k))*(2*Real.sqrt (residueSize k))=
        2*residueSize k*(Real.sqrt (residueSize k)*Real.sqrt (residueSize k)) by ring,Real.mul_self_sqrt pos.le];ring

/-- Removing the two scalar endpoints costs at most two: on either
endpoint the norm equation forces z = 0. -/
theorem segreHermitian_normSurface_cut (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (a : k) (na : a≠0) (c : E) (D : k) (active : c≠0 ∨ D≠0) :
    ‖segreNormSurface a c D ψ true‖≤2*residueSize k+2 := by
  let f (t : k) (z : E) := ψ (segreNormLinear (k:=k) c z+D*t)
  have gap : segreNormSurface a c D ψ false-segreNormSurface a c D ψ true=1+ψ D := by
    unfold segreNormSurface
    simp_rw [←Finset.sum_sub_distrib]
    have term (t : k) : (∑ z : E, ((if a*Algebra.norm k z=t*(1-t) ∧ (false=true → t≠0 ∧ t≠1) then f t z else 0)-
        (if a*Algebra.norm k z=t*(1-t) ∧ (true=true → t≠0 ∧ t≠1) then f t z else 0)))=
        (if t=0 then 1 else 0)+(if t=1 then ψ D else 0) := by
      by_cases h0 : t=0
      · simp [h0,na,Algebra.norm_eq_zero_iff,f]
      by_cases h1 : t=1
      · simp [h1,na,Algebra.norm_eq_zero_iff,f]
      simp [h0,h1]
    calc
      _ = ∑ t : k, ((if t=0 then (1:ℂ) else 0)+(if t=1 then ψ D else 0)) :=
        Finset.sum_congr rfl fun t _ ↦ by simpa only [true_implies,eq_self,f] using term t
      _ = _ := by simp [Finset.sum_add_distrib]
  have bound := segreHermitian_normSurface_complete deg ψ nt odd a na c D active
  have two : ‖(1:ℂ)+ψ D‖≤2 := by simpa [AddChar.norm_apply,one_add_one_eq_two] using norm_add_le (1:ℂ) (ψ D)
  have eq : segreNormSurface a c D ψ true=segreNormSurface a c D ψ false-(1+ψ D) := by linear_combination -gap
  rw [eq]
  exact (norm_sub_le ..).trans (add_le_add bound two)

end DimensionGrowth
