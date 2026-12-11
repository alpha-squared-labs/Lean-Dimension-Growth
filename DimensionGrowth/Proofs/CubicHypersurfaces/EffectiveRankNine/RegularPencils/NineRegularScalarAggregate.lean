/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseTrace
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock

/-! Sum all retained scalar pairs on the actual two endpoint opens.
The displacement is arbitrary, and the affine translation and invertible
rescaling act on all nine covectors. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] [Fintype k]

def frequencyEquiv [NeZero (2:k)] (F : Poly k (6+3)) (h : Vec k (6+3)) (σ ρ : k) :
    Vec k (6+3) ≃ Vec k (6+3) :=
  let e := Fin.appendEquiv (α:=k) 6 3
  let scale := LinearEquiv.smulOfUnit (M:=Vec k 6) (Units.mk0 (2:k)⁻¹ (inv_ne_zero (NeZero.ne (2:k))))
  (Equiv.addRight ((σ*ρ*(1-ρ)) • gradientAt F h)).trans <|
    e.symm.trans ((scale.toEquiv.prodCongr (Equiv.refl (Vec k 3))).trans e)

omit [Fintype k] in
theorem frequencyEquiv_apply [NeZero (2:k)] (F : Poly k (6+3)) (h w : Vec k (6+3)) (σ ρ : k) :
    let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
    frequencyEquiv F h σ ρ w=Fin.append ((2:k)⁻¹ • front (n:=3) f) (back (m:=6) f) := rfl

theorem actualPair [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (6+3)} (hom : F.IsHomogeneous 3) (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0)
    (B : Fin 6 → Poly k 2) (c : Poly k 3) (model : ∀ x t, eval (Fin.append x t) F=
      t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec k (6+3)) (σ ρ : k) (ns : σ≠0) :
    let U := σ*ρ*(1-ρ)
    nineRegularScalarPair ψ F h w σ ρ =
      (Fintype.card k:ℂ)⁻¹^2 * ψ (U*(1-2*ρ)*eval h F-ρ*dot w h) * (∑ x : Vec k 6,ψ (quad A x)) *
      extensionSum (phase A⁻¹ B c σ ρ (back (m:=6) h 0)) (Algebra.ofId k (Alg k)) ψ (frequencyEquiv F h σ ρ w) := by
  intro U
  rw [nineRegularScalarPair_formula ψ nt odd hom A sym det B c model h w σ ρ ns,extensionTrace,frequencyEquiv_apply]
  simp only [show ∀ (v : Vec k 6) (l : Vec k 3),front (Fin.append v l)=v from fun v l ↦ funext (Fin.append_left v l),
    show ∀ (v : Vec k 6) (l : Vec k 3),back (Fin.append v l)=l from fun v l ↦ funext (Fin.append_right v l)]
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id]
  congr 2
  ext x
  simp [extendChar]

/-- The normalized physical term has precisely one power of the field
size multiplying the absolute value of the degree-one trace. -/
theorem actualPair_norm [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (6+3)} (hom : F.IsHomogeneous 3) (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0)
    (B : Fin 6 → Poly k 2) (c : Poly k 3) (model : ∀ x t, eval (Fin.append x t) F=
      t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec k (6+3)) (σ ρ : k) (ns : σ≠0) :
    ‖nineRegularScalarPair ψ F h w σ ρ‖=residueSize k*
      ‖extensionSum (phase A⁻¹ B c σ ρ (back (m:=6) h 0)) (Algebra.ofId k (Alg k)) ψ (frequencyEquiv F h σ ρ w)‖ := by
  have gauss : ‖∑ x : Vec k 6,ψ (quad A x)‖=residueSize k^3 := by
    simpa [phaseSum,dot,show (6:ℝ)/2=(3:ℕ) by norm_num,Real.rpow_natCast] using
      nonsingularScaledQuadratic_norm ψ nt odd A sym (A.isUnit_iff_isUnit_det.mpr det.isUnit) 1 one_ne_zero 0
  rw [actualPair ψ nt odd hom A sym det B c model h w σ ρ ns]
  simp only [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,AddChar.norm_apply,mul_one,gauss]
  congr 1
  change (residueSize k)⁻¹^2*(residueSize k)^3=residueSize k
  have pos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

/-- No scalar pair is added or dropped. Both endpoint opens and the
regular-centre open are imposed on each summand before normalization. -/
theorem actualSum (ψ : AddChar k ℂ) (F : Poly k (6+3)) (h w : Vec k (6+3)) :
    let Y := fun z : Vec k (6+3) ↦ back (m:=6) z 0
    scalarPiece ψ F {x | Y x≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)≠0) h w =
      ∑ b : k,∑ r : k,if b*r*(b+r)≠0 then nineRegularScalarPair ψ F h w (b+r) (r/(b+r)) else 0 := by
  intro Y
  unfold scalarPiece
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases keep : b*r*(b+r)≠0
  · have ns : b+r≠0 := right_ne_zero_of_mul keep
    have right : r/(b+r)*(b+r)=r := div_mul_cancel₀ r ns
    have left : (1-r/(b+r))*(b+r)=b := by rw [sub_mul,one_mul,right];ring
    simp [keep,nineRegularScalarPair,right,left,phaseSum,appendMask,and_assoc,Y]
  · simp [keep,phaseSum]

end DimensionGrowth.NineRegular
