/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineModelDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The vanishing of the binary restriction descends with the whole
normal presentation. The split-polar height and the two determinant
estimates give the four-normal height required for counting. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.FiveSingleLine

@[expose] def zeroRestrictionModel {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ G : Poly k 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧ binaryRestriction G=0 ∧
    presents F (fun p : Vec k 5 × Vec k 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)

theorem zeroRestrictionModel_descend {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (model : zeroRestrictionModel (geometric F)) : zeroRestrictionModel F := by
  obtain ⟨G,cubic,smooth,zero,L,sur,form⟩ := model
  have eff := (effective_baseChange (E:=Alg K) F).symm.trans
    (fiveSingleLineRadicalModel_effective (F:=geometric F) ⟨G,cubic,smooth,L,sur,form⟩)
  obtain ⟨S,kernel⟩ := freeSpace_descent F hom G cubic smooth L sur form
  obtain ⟨R,T,flag,_,base⟩ := geometricFrame_polarFlag F G cubic L sur form S kernel
  have van := (binaryRestriction_zero_iff (geometric F) G L sur form base).mp zero
  obtain ⟨G₀,L₀,cubic₀,sur₀,form₀,_,_,base₀⟩ := groundPresentation F hom eff flag
  refine ⟨G₀,cubic₀,groundResidual_nonsingular F hom cod G₀ cubic₀ L₀ sur₀ form₀,
    (binaryRestriction_zero_iff F G₀ L₀ sur₀ form₀ base₀).mpr ?_,L₀,sur₀,form₀⟩
  intro x hx
  let ι := algebraMap K (Alg K)
  apply ι.injective
  rw [map_zero]
  exact (MvPolynomial.map_eval ι x F).trans (van (extendVec ι x) (Submodule.subset_span ⟨x,hx,rfl⟩))

/-- The bounds for the split polar, polar square and nine-row minors have
the same hyperplane factor. Cancelling it gives a ninth power of the
cubic height and keeps the original vertex height. -/
theorem zeroRestriction_heightBudget {a b c f r s t u v : ℝ}
    (ha : 0≤a) (hf : 0<f) (hr : 0≤r) (hs : 0<s) (hu : 0<u) (hv : 0<v)
    (square : u*s^2≤a*f*r^2) (split : r≤b*f*u*t) (budget : u*t^2*s*v≤c*f^6) :
    s^3*v≤a*b^2*c*f^9 := by
  have first : s^2≤a*b^2*f^3*u*t^2 := by
    apply (mul_le_mul_iff_of_pos_left hu).mp
    calc
      _ ≤ a*f*r^2 := square
      _ ≤ a*f*(b*f*u*t)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr split _) (mul_nonneg ha hf.le)
      _ = u*(a*b^2*f^3*u*t^2) := by ring
  calc
    _ = s^2*(s*v) := by ring
    _ ≤ (a*b^2*f^3*u*t^2)*(s*v) := mul_le_mul_of_nonneg_right first (mul_pos hs hv).le
    _ = (a*b^2*f^3)*(u*t^2*s*v) := by ring
    _ ≤ (a*b^2*f^3)*(c*f^6) := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring

theorem zeroRestriction_height_at_cutoff {n : ℕ} (hn : 10≤n) {a b B f s v : ℝ}
    (ha : 1≤a) (hb : 1≤b) (big : 1≤B) (hf : 0≤f) (hs : 0≤s)
    (height : s^3*v≤a*f^9) (vertex : B^(n-9)≤b*v) (low : f≤B^(19/25:ℝ)) :
    s≤(a*b)*B^(((n:ℝ)-6)/2) := by
  have hp := zero_lt_one.trans_le big
  have unit := one_le_mul_of_one_le_of_one_le ha hb
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg hp.le _))
  apply (mul_le_mul_iff_left₀ (pow_pos hp (n-9))).mp
  have en : (19/25:ℝ)*9≤((n:ℝ)-6)/2*3+(n-9:ℕ) := by
    rw [Nat.cast_sub (by omega : 9≤n)]
    have dim : (10:ℝ)≤n := by exact_mod_cast hn
    linarith
  have exp : (B^(19/25:ℝ))^9≤(B^(((n:ℝ)-6)/2))^3*B^(n-9) := by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_natCast B (n-9),←Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le big en
  calc
    s^3*B^(n-9) ≤ s^3*(b*v) := mul_le_mul_of_nonneg_left vertex (pow_nonneg hs _)
    _ = b*(s^3*v) := by ring
    _ ≤ b*(a*f^9) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hb)
    _ ≤ (a*b)*((B^(((n:ℝ)-6)/2))^3*B^(n-9)) := by
        rw [←mul_assoc,mul_comm b a]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hf low 9).trans exp) (zero_le_one.trans unit)
    _ ≤ (a*b)^3*((B^(((n:ℝ)-6)/2))^3*B^(n-9)) := by
        apply mul_le_mul_of_nonneg_right (le_self_pow₀ unit (by decide))
        positivity
    _ = _ := by rw [mul_pow];ring

end DimensionGrowth.FiveSingleLine
