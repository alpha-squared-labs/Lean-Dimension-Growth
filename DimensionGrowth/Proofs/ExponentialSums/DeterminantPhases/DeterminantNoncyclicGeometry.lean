/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicMatrices
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Dimension of noncyclic matrices, of the possible invertible
displacements in a dense noncyclic pencil, and of entire frequency
fibres in the noncyclic locus. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}

theorem determinantNoncyclic_image_dimension (L : Mat k 3 →ₗ[k] Vec k m) :
    dimAtMost (L '' {J : Mat k 3 | ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)}) 6 := by
  let S := L '' {R : Mat k 3 | R.rank≤1}
  let G (i : Fin m) : Poly k (m+1) := X (i.castAdd 1)+X ((0 : Fin 1).natAdd m)*C (L 1 i)
  have cap : dimAtMost (parametrizedImage S G) 6 := dimAtMost_of_affineDim_le _
    ((parametrizedImage_dimension (a:=1) S G).trans (add_le_add_left
      (affineDim_le_of_dimAtMost (determinantRankOne_image_dimension L)) 1))
  apply dimAtMost_subset _ cap
  rintro _ ⟨J,noncyclic,rfl⟩
  obtain ⟨u,low⟩ := determinantNoncyclic_rankOneTranslate J noncyclic
  let R := J-u • (1 : Mat k 3)
  refine ⟨L R,⟨R,low,rfl⟩,fun _ ↦ u,?_⟩
  funext i
  simpa only [G,map_add,map_mul,eval_X,Fin.append_left,Fin.append_right,eval_C,Pi.add_apply,
    map_smul,Pi.smul_apply,smul_eq_mul] using congrFun (congrArg L (sub_add_cancel J (u • 1))) i

theorem determinantNoncyclic_traceImage_dimension [NeZero (3:k)] (L : Mat k 3 →ₗ[k] Vec k m) :
    dimAtMost (L '' {J : Mat k 3 | J.trace=0 ∧ ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)}) 5 := by
  let T : Mat k 3 →ₗ[k] Mat k 3 := LinearMap.id-(Matrix.traceLinearMap (Fin 3) k k).smulRight ((3:k)⁻¹ • 1)
  apply dimAtMost_subset _ (determinantRankOne_image_dimension (L.comp T))
  rintro _ ⟨J,⟨tr,noncyclic⟩,rfl⟩
  obtain ⟨u,low⟩ := determinantNoncyclic_rankOneTranslate J noncyclic
  let R := J-u • (1 : Mat k 3)
  have trace : R.trace= -(u*3) := by simp [R,trace_sub,trace_smul,tr]
  have coef : R.trace*(3:k)⁻¹= -u := by rw [trace,neg_mul,mul_assoc,mul_inv_cancel₀ (NeZero.ne _),mul_one]
  refine ⟨R,low,congrArg L ?_⟩
  change R-R.trace • ((3:k)⁻¹ • 1)=J
  rw [smul_smul,coef,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel ..

/-- The leading coefficient of a dense noncyclic pencil at invertible
displacement has the form normal times displacement. The trace cuts
the scalar coordinate out of the six-dimensional rank-one translate. -/
theorem determinantNoncyclic_leadingDisplacements [NeZero (2:k)] [NeZero (3:k)]
    (V : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective V) (N : Mat k 3) (rank : 2≤N.rank)
    (orth : ∀ h, (N*V h).trace=0) :
    dimAtMost {h : Vec k 8 | (V h).det≠0 ∧
      ¬LinearIndependent k (![1,N*V h,(N*V h)^2] : Fin 3 → Mat k 3)} 5 := by
  obtain ⟨R,left⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  apply dimAtMost_subset _ (determinantNoncyclic_traceImage_dimension (R.comp (LinearMap.mulLeft k N⁻¹)))
  rintro h ⟨invert,dependent⟩
  have rk : 2≤(N*V h).rank := rank.trans_eq (Matrix.rank_mul_eq_left_of_det_ne_zero _ _ invert).symm
  have regular := determinantNoncyclic_traceless_invertible _ rk (orth h) dependent
  rw [det_mul] at regular
  have det : N.det≠0 := left_ne_zero_of_mul regular
  refine ⟨N*V h,⟨orth h,dependent⟩,?_⟩
  change R (N⁻¹*(N*V h))=h
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),one_mul]
  exact DFunLike.congr_fun left h

/-- A quotient whose complete one-dimensional fibres are contained
in a six-dimensional matrix set has dimension at most five. All
fibres and all frequency coordinates here are geometric. -/
theorem determinantCoset_wholeFibre_dimension (L : Mat k 3 →ₗ[k] Vec k 8) (onto : Function.Surjective L)
    (S : Set (Vec k 8)) (Z : Set (Vec k 9)) (zDim : dimAtMost Z 6)
    (covered : ∀ A : Mat k 3, L A∈S → (ternaryMatrixFrame k).symm A∈Z) : dimAtMost S 5 := by
  let K := ternaryMatrixFrame k
  let J := L.comp K.toLinearMap
  have full : Function.Surjective J := onto.comp K.surjective
  have dim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel : finrank k J.ker=1 := Nat.add_left_cancel (show 8+finrank k J.ker=8+1 from dim)
  have inside : J ⁻¹' S⊆Z := fun x hx ↦ K.symm_apply_apply x ▸ covered (K x) hx
  have cylinder := affineDim_surjection_preimage J full S
  have small := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost zDim)
  rw [cylinder,kernel,Nat.cast_one] at small
  have coarse : dimAtMost S 8 := dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ S)).trans (affineDim_univ 8).le)
  rcases coarse with empty|⟨d,actual,_⟩
  · exact Or.inl empty
  rw [actual] at small
  have le : d+1≤6 := by exact_mod_cast small
  exact Or.inr ⟨d,actual,by exact_mod_cast (show d≤5 by omega)⟩

end DimensionGrowth
