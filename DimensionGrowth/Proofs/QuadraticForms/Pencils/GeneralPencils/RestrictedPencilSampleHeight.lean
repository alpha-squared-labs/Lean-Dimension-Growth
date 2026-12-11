/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Height of a finite family of forms whose restrictions to S
are scalar multiples of one form. The product retains the scalar
tuple's height and the full original radical height. -/

public noncomputable section
open Height Matrix Module
namespace DimensionGrowth

theorem restrictedPencil_sampleHeight {K ι : Type} [Field K] [NumberField K] [Finite ι]
    {n s r : ℕ} (W : Matrix (Fin s) (Fin n) K) (sur : Function.Surjective W.mulVec)
    (Q : Mat K n) (sym : Q.IsSymm) (z : ι → K) (nz : z≠0) (M : ι → Mat K n)
    (sample : ∀ t x y, W *ᵥ x=0 → W *ᵥ y=0 → x ⬝ᵥ M t *ᵥ y=z t*(x ⬝ᵥ Q *ᵥ y))
    (positive : 0<r)
    (rank : finrank K (restrictedMatrixRadical Q W.mulVecLin.ker)+r=finrank K W.mulVecLin.ker) :
    planeHeight (restrictedMatrixRadical Q W.mulVecLin.ker)^2*mulHeight z^r ≤
      ((s+(s+r)).factorial:ℝ)^finrank ℚ K*planeHeight W.mulVecLin.ker^2*
        mulHeight (fun t : ι × Fin n × Fin n ↦ M t.1 t.2.1 t.2.2)^r := by
  classical
  let S := W.mulVecLin.ker
  let A := restrictedMatrixRadical Q S
  have sub : A≤S := inf_le_left
  obtain ⟨B,G,nG,onto,ker,_,pair⟩ := restrictedMatrix_quotientRows A S sub rank Q sym
    (mem_restrictedMatrixRadical Q S) W sur rfl
  have nt : (fun t : ι × Fin n × Fin n ↦ M t.1 t.2.1 t.2.2)≠0 := by
    intro zero
    obtain ⟨t,nonzero⟩ := Function.ne_iff.mp nz
    have van : M t=0 := Matrix.ext fun i j ↦ congrFun zero (t,i,j)
    have same : S=A := le_antisymm (fun y hy ↦ (mem_restrictedMatrixRadical Q S y).mpr ⟨hy,fun x hx ↦ by
      have h := sample t x y hx hy
      rw [van,zero_mulVec,dotProduct_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left nonzero⟩) sub
    change finrank K A+r=finrank K S at rank
    have bad : finrank K A+r=finrank K A := rank.trans (congrArg (fun T : Submodule K (Vec K n) ↦ finrank K T) same)
    exact (Nat.ne_of_gt (Nat.lt_add_of_pos_right positive)) bad
  let P := fromRows W B
  let p := rowMinor P
  have independent {α : Type} [Fintype α] [DecidableEq α] (T : Matrix α (Fin n) K)
      (full : Function.Surjective T.mulVec) : LinearIndependent K T.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp full])
  obtain ⟨j,hj⟩ := some_minor_ne_zero W (independent W sur)
  have nw : rowMinor W≠0 := fun eq ↦ hj (congrFun eq j)
  obtain ⟨i,hi⟩ := some_minor_ne_zero P (independent P onto)
  have np : p^2≠0 := fun eq ↦ pow_ne_zero 2 hi (congrFun eq i)
  obtain ⟨i,zi⟩ := Function.ne_iff.mp nz
  have nzp : z^r≠0 := fun eq ↦ pow_ne_zero r zi (congrFun eq i)
  let δ := flagBorderUnit K (Fin s)*G.det
  have nδ : δ≠0 := mul_ne_zero (flagBorderUnit_ne_zero K (Fin s)) nG
  let minors (i : ((Fin s ⊕ Fin r) → Fin n) × ι) :=
    (fromBlocks 0 (W.submatrix id i.1) (W.submatrix id i.1)ᵀ ((M i.2).submatrix i.1 i.1)).det
  have eq : minors=δ • (fun i ↦ (p^2) i.1*(z^r) i.2) := by
    funext i
    have h := transverseFlag_border_identity W sur B G (M i.2) (z i.2) (fun x y hx hy ↦
      (sample i.2 x y hx hy).trans (congrArg (z i.2*·) (pair x hx y hy))) i.1
    change minors i=_ at h
    rw [h]
    simp only [δ,p,P,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,Fintype.card_fin]
    ring
  have bound := geometricFlag_borderHeight (R:=r) W nw M nt
  change mulHeight minors≤_ at bound
  rw [eq,mulHeight_smul_eq_mulHeight _ nδ,mulHeight_fun_mul_eq np nzp,mulHeight_pow,mulHeight_pow] at bound
  have ha : planeHeight A=mulHeight p := (congrArg planeHeight ker).symm.trans (sumRows_kernelHeight _ onto)
  change planeHeight A^2*mulHeight z^r≤_
  rw [ha,commonKernel_planeHeight W (independent W sur)]
  exact bound

end DimensionGrowth
