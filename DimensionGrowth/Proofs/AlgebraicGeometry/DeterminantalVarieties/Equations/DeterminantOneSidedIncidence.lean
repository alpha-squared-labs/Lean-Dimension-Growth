/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The rank-one-frequency, single-zero-product piece of the finite
level-six row. Projecting to the original frequencies preserves the
dimension-ten bound, since a rank-one frequency has at most five
parameters and either zero product leaves five displacement parameters. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem determinantFrame_rankLtOne {k : Type} [Field k] (M : Mat k 3) : M.rank<1 ↔ M=0 := by
  constructor
  · intro rk
    have nil := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank k M.mulVecLin.range=0 by rw [finrank_range_mulVecLin]; omega))
    simpa using congrArg LinearMap.toMatrix' nil
  · rintro rfl
    simp

private theorem rankOneProduct_complexity (n : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (A H : Vec k n →ₗ[k] Mat k 3), complexity
      {z : Vec k n | (A z).rank=1 ∧ (A z*H z=0 ∨ H z*A z=0)} b := by
  obtain ⟨r,rank⟩ := determinantFrame_rankLtComplexity n 2 1
  obtain ⟨s,zero⟩ := determinantFrame_rankLtComplexity n 1 1
  obtain ⟨t,nonzero⟩ := constructibleComplement_bound n s
  obtain ⟨p,product⟩ := determinantFrame_rankLtComplexity n 1 2
  let d := r+t+r*t
  refine ⟨d+(p+p)+d*(p+p),?_⟩
  intro k _ A H
  have low (A : Vec k n →ₗ[k] Mat k 3) : complexity {z | (A z).rank<2} r := by
    simpa only [determinantLinearMatrix_eval] using rank k _ (determinantLinearMatrix_degree A)
  have positive (A : Vec k n →ₗ[k] Mat k 3) : complexity ({z | (A z).rank<1} : Set (Vec k n))ᶜ t := by
    apply nonzero
    simpa only [determinantLinearMatrix_eval] using zero k _ (determinantLinearMatrix_degree A)
  have van (A H : Vec k n →ₗ[k] Mat k 3) : complexity {z | A z*H z=0} p := by
    simpa only [determinantFrame_matrixProduct,determinantLinearMatrix_eval,determinantFrame_rankLtOne] using
      product k _ (determinantFrame_productDegree _ _ (determinantLinearMatrix_degree A) (determinantLinearMatrix_degree H))
  have both := ((low A).inter (positive A)).inter (complexity_union_add (van A H) (van H A))
  convert both using 1
  ext z
  change ((A z).rank=1 ∧ _) ↔ ((A z).rank<2 ∧ ¬(A z).rank<1) ∧ _
  exact and_congr_left (fun _ ↦ by omega)

/-- This support includes every finite-intersection lift in the E₆
branch with rank-one frequency and at least one zero product. -/
theorem determinantCoset_rankOneProductSupport :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Vec k 8 →ₗ[k] Mat k 3)
      (L : Mat k 3 →ₗ[k] Vec k 8) (N : Mat k 3), Function.Injective U → 2≤N.rank →
      (∀ h, (N*U h).trace=0) → ∃ Y : Set (Vec k (8+8)), complexity Y b ∧ codimAtLeast Y 6 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), A.rank=1 →
        A*U h=0 ∨ U h*A=0 → Fin.append h (L A)∈Y := by
  obtain ⟨s,budget⟩ := rankOneProduct_complexity (8+9)
  obtain ⟨b,project⟩ := determinantFrame_linearImage (8+9) (8+8) s
  refine ⟨b,?_⟩
  intro k _ _ U L N inj high orth
  let K := ternaryMatrixFrame k
  let first : Vec k (8+9) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 9)
  let last : Vec k (8+9) →ₗ[k] Vec k 9 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 8)
  let A := K.toLinearMap.comp last
  let H := U.comp first
  let J := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (first.prod (L.comp A))
  let S := {z : Vec k (8+9) | (A z).rank=1 ∧ (A z*H z=0 ∨ H z*A z=0)}
  have av (z : Vec k (8+9)) : A z=K (z ∘ Fin.natAdd 8) := rfl
  have hv (z : Vec k (8+9)) : H z=U (z ∘ Fin.castAdd 9) := rfl
  have complex : complexity S s := budget k A H
  have family (h : Vec k 8) (v : Vec k 9) :
      Fin.append h v∈S ↔ (K v).rank=1 ∧ (K v*U h=0 ∨ U h*K v=0) := by
    change (A (Fin.append h v)).rank=1 ∧ _ ↔ _
    have left : (fun i : Fin 8 ↦ Fin.append h v (i.castAdd 9))=h := funext fun _ ↦ Fin.append_left .. 
    have right : (fun i : Fin 9 ↦ Fin.append h v (i.natAdd 8))=v := funext fun _ ↦ Fin.append_right .. 
    simp only [av,hv,Function.comp_def,left,right]
  have dim : dimAtMost S 10 := by
    apply incidence_dimension_over_tail (d:=5) (e:=5) S ⟨s,complex⟩
      (K.symm '' {M : Mat k 3 | M.rank≤1}) (determinantRankOne_image_dimension K.symm.toLinearMap)
    · intro z hz
      exact ⟨A z,hz.1.le,(av z) ▸ K.symm_apply_apply (z ∘ Fin.natAdd 8)⟩
    · intro v
      by_cases one : (K v).rank=1
      · obtain ⟨d₁,d₂⟩ := determinantCoset_oneSidedFibre U inj (K v) N one high orth
        let W := (matrixLeftAnnihilator (K v)).comap U
        let V := (matrixRightAnnihilator (K v)).comap U
        apply dimAtMost_subset (T:=(W : Set (Vec k 8)) ∪ V) _
          (dimAtMost_union (Or.inr ⟨_,subspace_affineDim W,by exact_mod_cast d₁⟩)
            (Or.inr ⟨_,subspace_affineDim V,by exact_mod_cast d₂⟩))
        intro h hz
        exact ((family h v).mp hz).2.imp (mem_matrixLeftAnnihilator _ _).mpr (mem_matrixRightAnnihilator _ _).mpr
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun h hz ↦ one ((family h v).mp hz).1)
  have output := project k S J complex
  refine ⟨J '' S,output.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (output.2 10 dim)⟩,?_⟩
  intro h M rank zero
  have mem := (family h (K.symm M)).mpr (by rw [K.apply_symm_apply]; exact ⟨rank,zero⟩)
  refine ⟨Fin.append h (K.symm M),mem,?_⟩
  have head : (fun i : Fin 8 ↦ Fin.append h (K.symm M) (i.castAdd 9))=h := funext fun _ ↦ Fin.append_left .. 
  have tail : (fun i : Fin 9 ↦ Fin.append h (K.symm M) (i.natAdd 8))=K.symm M := funext fun _ ↦ Fin.append_right .. 
  change Fin.append ((Fin.append h (K.symm M)) ∘ Fin.castAdd 9) (L (A (Fin.append h (K.symm M))))=_
  simp only [av,Function.comp_def,head,tail,K.apply_symm_apply]

end DimensionGrowth
