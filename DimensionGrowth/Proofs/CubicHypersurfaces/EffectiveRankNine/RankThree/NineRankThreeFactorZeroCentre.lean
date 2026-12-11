/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitMarkedRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension

/-! For the product of a common linear factor with the full normal
linear system, the zero-centre endpoint tests exclude every free scalar
family whose tangential shift vanishes. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRegular

private theorem zeroShiftSupport_of_factor {k : Type} [Field k]
    (M : Mat k 6) (B : Fin 6 → Poly k 3) (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3)
    (kill : ∀ x,L (M *ᵥ x)=0) (out : ∀ t,L (quadricZeroCentreOutputs B t)=l t • t)
    (keep : Vec k 3 → Prop) (marked : ∀ p,p 0≠0 → keep p → l p≠0) : zeroShiftSupport M B 4 keep := by
  refine ⟨∅,⟨by decide,[],by simp,by simp,by simp⟩,?_,?_⟩
  · exact (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite
      (Set.finite_empty : (∅ : Set (Vec (Alg k) 9)).Finite))).trans (by decide)
  intro d p hp on hz
  have eq := congrArg L hz
  rw [quadricZeroCentreShift,map_add,map_smul,kill,smul_zero,zero_add,out,map_zero,smul_eq_zero] at eq
  exact (hp (congrFun (eq.resolve_left (marked p hp on)) 0)).elim

/-- When the common factor is the distinguished normal, a nonzero
normal displacement already excludes the free zero-shift family. -/
theorem factorNormal_zeroCentreRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ M : Mat k 6,M.IsSymm →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3), (∀ p,l p=0 ↔ p 0=0) →
      (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        let h : Vec k 9 := front z
        let w : Vec k 9 := back z
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)) A b := by
  obtain ⟨A,b,pos,rows⟩ := zeroCentre_original_rows_of_shiftSupport gauss
  refine ⟨A,b,pos,?_⟩
  intro k _ _ _ size F cub eff M sym B bh rank C model l L same kill out ψ nt
  have support := zeroShiftSupport_of_factor M B l L kill out (fun _ ↦ True) (fun p hp _ ↦ (same p).not.mpr hp)
  exact rows k size F cub eff M sym B bh support rank C model ψ nt

set_option maxHeartbeats 1000000 in
/-- Away from the extra common factor, every retained zero binary
output tests the same factor on the original normal displacement. -/
theorem factorOffNormal_zeroCentreRows :
    ∃ (A : ℝ) (b : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ M : Mat k 6,M.IsSymm →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3), (∃ z : Vec k 2,l (flagTailLift z)≠0) →
      (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        let h : Vec k 9 := front z
        let w : Vec k 9 := back z
        let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
        quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ
          (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)) A b := by
  classical
  obtain ⟨a,zero⟩ := zeroOutput_rows_of_shiftSupport
  obtain ⟨b,C₀,nonneg,nonzero⟩ := nonzeroOutput_rows
  refine ⟨11+C₀,a+b,add_nonneg (by norm_num) nonneg,?_⟩
  intro k _ _ _ size F cub eff M sym B bh C model l L off kill out ψ nt
  let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
  let mask (z : Vec k (9+9)) (_ : k) := quadricZeroCentreEndpointMask O (back (m:=6) (front (m:=9) z))
  have ess := quadricZeroCentre_tangentEssential_of_effective size F cub eff M sym B C model
  have rank := QuadricRegularFactor.commonFactor_binaryOutputRank B bh l off L out
  have support := zeroShiftSupport_of_factor M B l L kill out (fun p ↦ l p≠0) (fun _ _ h ↦ h)
  have first := zero k F cub M sym B bh ess _ support (by omega) C model ψ nt
  have second := nonzero k M sym B bh ess rank C ψ nt mask
  have base (z : Vec k 2) (van : ∀ i,eval z (quadricZeroCentreRestriction B i)=0) : l (flagTailLift z)=0 := by
    have none : quadricZeroCentreOutputs B (flagTailLift z)=0 := funext fun i ↦ by
      change eval (flagTailLift z) (B i)=0
      rw [←eval_linearPullback]
      exact van i
    have eq := out (flagTailLift z)
    rw [none,map_zero,eq_comm,smul_eq_zero] at eq
    exact eq.elim id (fun h ↦ by rw [h,map_zero])
  apply (fitsFifth_add (by norm_num : (0:ℝ)≤11) nonneg first second).of_norm_le
  intro z
  have same := QuadricRegularFactor.zeroCentre_marked_decomposition F M sym B bh C model l l
    (fun v hv ↦ ⟨base v hv,base v hv⟩) ψ nt z
  simp only [and_self] at same
  have nonzeroOn : quadricZeroCentreNonzeroPart M B C ψ mask z =
      let h : Vec k 9 := front z
      let w : Vec k 9 := back z
      let p : Vec k 3 := back h
      if p 0=0 then 0 else quadricZeroCentreScalarPiece F M B O ψ
        (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w) := by
    let h : Vec k 9 := front z
    let w : Vec k 9 := back z
    have read : back (m:=9+6) (n:=3) z=back (m:=6) w :=
      funext fun i ↦ congrArg z (Fin.ext (Nat.add_assoc 9 6 i))
    simp only [quadricZeroCentreNonzeroPart,read,mask]
    change (if (back (m:=6) (n:=3) h) 0=0 then _ else _) =
      (if (back (m:=6) (n:=3) h) 0=0 then _ else _)
    by_cases py : (back (m:=6) (n:=3) h) 0=0
    · rw [ite_eq_left py,ite_eq_left py]
    · rw [ite_eq_right py,ite_eq_right py]
      exact (quadricZeroCentre_scalarPiece_reindex F M B C model O ψ
        (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)).symm
  rw [nonzeroOn]
  refine le_of_eq (congrArg norm (same.trans ?_))
  dsimp only [O]
  split_ifs <;> rfl

end DimensionGrowth.NineRegular
