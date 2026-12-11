/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Projective height in the original ground-field coordinates. The whole
central space is counted together with the attained joint-height slopes. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

/-- The central space and all slopes counted by the joint-height estimate
satisfy the projective bound in the original height, for arbitrary H(U). -/
theorem attainedJointSlopes_projective (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+4)} {U : Submodule K (Vec K (m+4))} (M : SquareFrame F U),
      F.IsHomogeneous 3 → finrank K U=3 → ∀ B≥(1:ℝ),CardBound {p∈atHeight (hypersurface F) B |
        M.L p.rep=0 ∨ ∃ s∈M.attainedJointSlopes A B, ∃ a : K,a≠0 ∧ M.L p.rep=a • s.rep} (C*B^(m+2)) := by
  classical
  obtain ⟨a,pa,boxes⟩ := attainedJointSlopes_box K m A ao
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  obtain ⟨e,eo,spaces⟩ := linearSpacePoint_height_count K (m+4) (m+1)
  let d := max 1 c
  have done : 1≤d := le_max_left ..
  have dp := zero_lt_one.trans_le done
  refine ⟨2*e+a*d^(m+2),by positivity [zero_lt_one.trans_le eo],?_⟩
  intro F U M hom three B one
  have bp := zero_lt_one.trans_le one
  have grow := le_mul_of_one_le_left bp.le done
  have cap := boxes M three (d*B) (one_le_mul_of_one_le_of_one_le done one)
  choose r nr bounded using balance (m+4)
  let z (p : Point K (m+4)) := r p • p.rep
  have nz (p) : z p≠0 := smul_ne_zero (nr p) p.rep_ne_zero
  have back (p) : Projectivization.mk K (z p) (nz p)=p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨r p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by intro p q eq;rw [←back p,←back q];congr 1
  let active := {p∈atHeight (hypersurface F) B | ∃ s∈M.attainedJointSlopes A B,∃ b : K,b≠0 ∧ M.L p.rep=b • s.rep}
  have maps : Set.MapsTo z active {x∈zeroBox F (d*B) | ∃ s∈M.attainedJointSlopes A (d*B),∃ b : K,b≠0 ∧ M.L x=b • s.rep} := by
    rintro p ⟨⟨van,height⟩,s,hs,b,nb,eq⟩
    have box : z p∈integralBox K (m+4) (d*B) := ⟨(bounded p).1,fun i v ↦ ((bounded p).2 i v).trans
      (mul_le_mul (le_max_right ..) height p.mulHeight_pos.le dp.le)⟩
    have newWidth := mul_le_mul_of_nonneg_left grow (zero_le_one.trans ao)
    refine ⟨⟨box,by rw [show z p=r p • p.rep from rfl,hom.eval_smul,show eval p.rep F=0 from van,mul_zero]⟩,
      s,⟨hs.1.trans newWidth,hs.2.1.trans newWidth,hs.2.2⟩,r p*b,mul_ne_zero (nr p) nb,?_⟩
    rw [show z p=r p • p.rep from rfl,map_smul,eq,smul_smul]
  have hit : CardBound active (a*(d*B)^(m+2)) := ⟨Set.Finite.of_injOn maps inj.injOn cap.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj.injOn cap.1)).trans cap.2⟩
  have dim := M.L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr M.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel := spaces M.L.ker (by omega) B one
  have centre : CardBound (atHeight (linearPoints M.L.ker) B) ((2*e)*B^(m+2)) := by
    apply kernel.weaken
    have q := div_le_self (show 0≤B^(m+2) by positivity) (Height.one_le_mulHeight _ : 1≤planeHeight M.L.ker)
    have r := pow_le_pow_right₀ one (by omega : m+1≤m+2)
    exact (mul_le_mul_of_nonneg_left (add_le_add r q) (zero_le_one.trans eo)).trans_eq (by ring)
  apply ((centre.union hit).subset ?_).weaken (le_of_eq ?_)
  · rintro p ⟨hp,h|h⟩
    · exact Or.inl ⟨h,hp.2⟩
    · exact Or.inr ⟨hp,h⟩
  · rw [mul_pow];ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
