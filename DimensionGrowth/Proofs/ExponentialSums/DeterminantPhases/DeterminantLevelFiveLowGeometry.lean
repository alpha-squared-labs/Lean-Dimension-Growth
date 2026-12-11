/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantScalarProducts
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The rank-one frequency and rank-one displacement branches of
level five. All zero-product frequencies at a rank-one displacement
already project to a set of joint dimension at most ten. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem determinantLevelFive_lowGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (V : Vec k 8 →ₗ[k] Mat k 3)
      (L : Mat k 3 →ₗ[k] Vec k 8) (N : Mat k 3), Function.Injective V → N≠0 →
      (∀ h, (N*V h).trace=0) → ∃ S T : Set (Vec k (8+8)),
      complexity S b ∧ codimAtLeast S 2 ∧ complexity T b ∧ codimAtLeast T 6 ∧
      (∀ (h : Vec k 8) (A : Mat k 3), A.rank≤1 → Fin.append h (L A)∈S) ∧
      (∀ (h : Vec k 8) (A : Mat k 3), (V h).rank=1 → A*V h=0 ∨ V h*A=0 → Fin.append h (L A)∈T) := by
  obtain ⟨r,low⟩ := determinantFrame_rankLtComplexity 9 2 1
  obtain ⟨a,project⟩ := determinantFrame_linearImage 9 8 r
  obtain ⟨s,rankOne⟩ := rankOneProduct_complexity (9+8)
  obtain ⟨b,images⟩ := determinantFrame_linearImage (9+8) (8+8) s
  refine ⟨(8+8)+a+b,?_⟩
  intro k _ _ V L N inj nz orth
  let K := ternaryMatrixFrame k
  let W := L '' {M : Mat k 3 | M.rank≤1}
  have rankTest : complexity {x : Vec k 9 | (K x).rank<2} r := by
    simpa only [determinantLinearMatrix_eval,LinearEquiv.coe_toLinearMap] using low k _ (determinantLinearMatrix_degree K.toLinearMap)
  have cW : complexity W a := by
    have eq : (L.comp K.toLinearMap) '' {x : Vec k 9 | (K x).rank<2}=W := by
      ext y
      constructor
      · rintro ⟨x,rk,rfl⟩
        exact ⟨K x,Nat.le_of_lt_succ rk,rfl⟩
      · rintro ⟨M,rk,rfl⟩
        refine ⟨K.symm M,?_,congrArg L (K.apply_symm_apply M)⟩
        change (K (K.symm M)).rank<2
        rw [K.apply_symm_apply]
        exact Nat.lt_succ_of_le rk
    exact eq ▸ (project k _ (L.comp K.toLinearMap) rankTest).1
  let tail : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 8)
  have onto : Function.Surjective tail := fun w ↦ ⟨Fin.append (0 : Vec k 8) w,funext fun _ ↦ Fin.append_right ..⟩
  have kernel : finrank k tail.ker=8 := by
    have d := tail.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at d
    exact Nat.add_left_cancel (show 8+finrank k tail.ker=8+8 from d)
  let S := tail ⁻¹' W
  have dS : codimAtLeast S 2 := by
    refine Or.inr ⟨by decide,?_⟩
    change affineDim (tail ⁻¹' W)≤14
    rw [affineDim_surjection_preimage tail onto W,kernel]
    exact (add_le_add_left (affineDim_le_of_dimAtMost (determinantRankOne_image_dimension L)) 8).trans (by decide)
  let first : Vec k (9+8) →ₗ[k] Vec k 9 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (9+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 9)
  let A := K.toLinearMap.comp first
  let H := V.comp last
  let J := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod (L.comp A))
  let X := {z : Vec k (9+8) | (H z).rank=1 ∧ (H z*A z=0 ∨ A z*H z=0)}
  have cx : complexity X s := rankOne k H A
  have aeq (v : Vec k 9) (h : Vec k 8) : A (Fin.append v h)=K v :=
    congrArg K (funext fun i ↦ Fin.append_left v h i)
  have heq (v : Vec k 9) (h : Vec k 8) : H (Fin.append v h)=V h :=
    congrArg V (funext fun i ↦ Fin.append_right v h i)
  have dim : dimAtMost X 10 := by
    apply incidence_dimension_over_tail (d:=4) (e:=6) X ⟨s,cx⟩ _ (determinantSection_rankOneDisplacements V inj N nz orth)
    · exact fun _ h ↦ h.1.le
    intro h
    by_cases one : (V h).rank=1
    · let P := (matrixLeftAnnihilator (V h)).comap K.toLinearMap
      let Q := (matrixRightAnnihilator (V h)).comap K.toLinearMap
      have cap (D : Submodule k (Mat k 3)) : finrank k (D.comap K.toLinearMap)≤finrank k D :=
        (Submodule.equivMapOfInjective K.toLinearMap K.injective (D.comap K.toLinearMap)).finrank_eq.le.trans
          (Submodule.finrank_mono (Submodule.map_comap_le ..))
      have pd : finrank k P≤6 := (cap _).trans (by rw [matrixLeftAnnihilator_finrank,one])
      let τ := transposeLinearEquiv (Fin 3) (Fin 3) k k
      have sub : (matrixRightAnnihilator (V h)).map τ.toLinearMap≤matrixLeftAnnihilator (V h)ᵀ := by
        rintro _ ⟨M,mem,rfl⟩
        apply (mem_matrixLeftAnnihilator _ _).mpr
        change (V h)ᵀ*Mᵀ=0
        rw [←transpose_mul,(mem_matrixRightAnnihilator M (V h)).mp mem,transpose_zero]
      have qd : finrank k Q≤6 := (cap _).trans
        ((Submodule.equivMapOfInjective τ.toLinearMap τ.injective _).finrank_eq.le.trans
          ((Submodule.finrank_mono sub).trans (by rw [matrixLeftAnnihilator_finrank,rank_transpose,one])))
      apply dimAtMost_subset (T:=(P : Set (Vec k 9))∪Q) _ (dimAtMost_union
        (Or.inr ⟨_,subspace_affineDim P,by exact_mod_cast pd⟩)
        (Or.inr ⟨_,subspace_affineDim Q,by exact_mod_cast qd⟩))
      intro v hz
      have point := hz.2
      change H (Fin.append v h)*A (Fin.append v h)=0 ∨ A (Fin.append v h)*H (Fin.append v h)=0 at point
      rw [aeq,heq] at point
      exact point.imp (mem_matrixLeftAnnihilator _ _).mpr (mem_matrixRightAnnihilator _ _).mpr
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun v hz ↦ one ((heq v h) ▸ hz.1))
  have image := images k X J cx
  refine ⟨S,J '' X,(complexity_linearPullback tail cW).enlarge (by omega),dS,
    image.1.enlarge (by omega),Or.inr ⟨by decide,affineDim_le_of_dimAtMost (image.2 10 dim)⟩,?_,?_⟩
  · intro h M rk
    exact ⟨M,rk,funext fun i ↦ (Fin.append_right h (L M) i).symm⟩
  · intro h M rk van
    let v := K.symm M
    have evalA : A (Fin.append v h)=M := (aeq v h).trans (K.apply_symm_apply M)
    refine ⟨Fin.append v h,?_,?_⟩
    · change (H (Fin.append v h)).rank=1 ∧ _
      simp only [heq,evalA,rk,true_and]
      exact van.symm
    · change Fin.append (last (Fin.append v h)) (L (A (Fin.append v h)))=_
      rw [evalA,show last (Fin.append v h)=h from funext fun _ ↦ Fin.append_right ..]

end DimensionGrowth
