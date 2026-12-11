/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreNonzeroRow

/-! The finite-U nonzero-output row in the actual displacement and
tangential frequency coordinates of the residue-field split model. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

/-- Coordinates of D(d,p)=2 p_y M d+B(p) as homogeneous quadratics
in the original displacement coordinates of the split model. -/
def quadricZeroCentreShiftPolynomials (M : Mat k N) (B : Fin N → Poly k 3) (i : Fin N) : Poly k (N+3) :=
  C 2*(X ((0:Fin 3).natAdd N)*rename (Fin.castAdd 3) (linForm (M i))) + rename (Fin.natAdd N) (B i)

theorem quadricZeroCentre_shiftPolynomials_homogeneous (M : Mat k N) (B : Fin N → Poly k 3)
    (hom : ∀ i, (B i).IsHomogeneous 2) (i : Fin N) : (quadricZeroCentreShiftPolynomials M B i).IsHomogeneous 2 := by
  have linear : (linForm (M i)).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin N) k 1).sum_mem fun j _ ↦ (isHomogeneous_X k j).C_mul _
  exact (((isHomogeneous_X k _).mul linear.rename_isHomogeneous).C_mul _).add (hom i).rename_isHomogeneous

theorem quadricZeroCentre_shiftPolynomials_eval (M : Mat k N) (B : Fin N → Poly k 3)
    (d : Vec k N) (p : Vec k 3) (i : Fin N) :
    eval (Fin.append d p) (quadricZeroCentreShiftPolynomials M B i)=quadricZeroCentreShift M B d p i := by
  have first : Fin.append d p ∘ Fin.castAdd 3 = d := funext fun j ↦ Fin.append_left ..
  have last : Fin.append d p ∘ Fin.natAdd N = p := funext fun j ↦ Fin.append_right ..
  simp only [quadricZeroCentreShiftPolynomials,map_add,map_mul,eval_C,eval_X,Fin.append_right,eval_rename,first,last,
    linForm,map_sum,quadricZeroCentreShift,quadricZeroCentreOutputs,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change 2*(p 0*(∑ j, M i j*d j))+_ = 2*p 0*(∑ j, M i j*d j)+_
  rw [mul_assoc]

private theorem zeroCentre_geometricEval {L : Type} [Field L] (ι : k →+* L) {m : ℕ}
    (y : Vec k m) (P : Poly k m) : eval (extendVec ι y) (MvPolynomial.map ι P)=ι (eval y P) :=
  (eval_map ..).trans (eval₂_comp ι y P).symm

/-- For every nonzero-output scalar family in the original split
frame, the normalized amplitude is bounded by 4 |V| q^(N-1). It
vanishes off one uniformly bounded-complexity set in (d,p,v), of
codimension at least N-3. The same support works for all normal
twists, endpoint masks, scalar families and residual cubic terms. -/
theorem quadricZeroCentre_split_nonzeroRow (N : ℕ) (large : 3 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (M : Mat k N) (B : Fin N → Poly k 3),
      M.IsSymm → (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∃ S : Set (Vec (Alg k) ((N+3)+N)), complexity S b ∧ codimAtLeast S (N-3) ∧
        ∀ (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ), ψ ≠ 1 →
          ∀ (V : Finset k), (∀ U ∈ V, U ≠ 0 ∧ v+U • quadricZeroCentreShift M B d p ≠ 0) →
          ∀ keep : k → k → Vec k 2 → Prop,
            let total := ∑ U ∈ V, quadricZeroCentreFixedUSum M B C d v p l ψ U (keep U)
            ‖total‖ ≤ V.card*(4*(Fintype.card k:ℝ)^(N-1)) ∧
              (¬geomGrid S (Fin.append (Fin.append d p) v) → total=0) := by
  classical
  obtain ⟨b,bound⟩ := quadricZeroCentre_jointSupport_bounds (N+3) N 2 large
  refine ⟨b,?_⟩
  intro k _ _ _ M B sym hom rank
  let ι := algebraMap k (Alg k)
  let D := quadricZeroCentreShiftPolynomials M B
  let Q := quadricZeroCentreRestriction B
  let Y := quadricZeroCentreJointSupport (fun i ↦ geometric (D i)) (fun i ↦ geometric (Q i))
  have quad (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (hom i)
  have geomQ (i) : (geometric (Q i)).IsHomogeneous 2 := (quad i).map ι
  obtain ⟨cy,dy⟩ := bound (Alg k) (fun i ↦ geometric (D i)) (fun i ↦ geometric (Q i))
    (fun i ↦ ((quadricZeroCentre_shiftPolynomials_homogeneous M B hom i).map ι).totalDegree_le) geomQ
  refine ⟨Y,cy,dy,?_⟩
  intro C d v p l ψ nontriv V scalars keep total
  refine ⟨quadricZeroCentre_nonzero_scalar_family (by omega) M sym B hom rank C d v p l ψ nontriv V scalars keep,?_⟩
  intro outside
  apply Finset.sum_eq_zero
  intro U _
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ nontriv,mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro ρ _
  apply Finset.sum_eq_zero
  intro z hz
  let h := Fin.append d p
  let σ := U/(ρ*(1-ρ))
  have compat : v+U • quadricZeroCentreShift M B d p+σ • (fun i ↦ eval z (Q i))=0 := (Finset.mem_filter.mp hz).2.2
  have orig (i : Fin N) : v i + U*eval h (D i) + σ*eval z (Q i)=0 := by
    rw [show eval h (D i) = _ from quadricZeroCentre_shiftPolynomials_eval M B d p i]
    exact congrFun compat i
  have geom : extendVec ι v+ι U • (fun i ↦ eval (extendVec ι h) (geometric (D i)))+
      ι σ • (fun i ↦ eval (extendVec ι z) (geometric (Q i)))=0 := by
    funext i
    change ι (v i)+ι U*eval (extendVec ι h) (MvPolynomial.map ι (D i))+
      ι σ*eval (extendVec ι z) (MvPolynomial.map ι (Q i))=0
    rw [zeroCentre_geometricEval,zeroCentre_geometricEval,←map_mul,←map_add,←map_mul,←map_add,orig,map_zero]
  have point := quadricZeroCentre_compatible_in_support _ _ geomQ (extendVec ι h) (extendVec ι v)
    (ι U) (ι σ) (extendVec ι z) geom
  apply (outside _).elim
  change extendVec ι (Fin.append h v) ∈ Y
  rwa [show extendVec ι (Fin.append h v)=Fin.append (extendVec ι h) (extendVec ι v) from by
    funext j; cases j using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]]

end DimensionGrowth
