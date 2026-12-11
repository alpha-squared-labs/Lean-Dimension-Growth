/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroShift
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalCone
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssentialBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The quadratic radical imposes its original normal equations on a
vanishing zero-centre displacement. These cut the large scalar fibres. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular

/-- At a zero of the tangential shift its projection to every radical
direction is the corresponding ternary quadratic output at the shift. -/
theorem zeroShift_radicalOutput_zero {k : Type} [Field k] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (d : Vec k N) (p : Vec k 3)
    (zero : quadricZeroCentreShift M B d p=0) : quadricRadicalZeroLevel M B p := by
  intro a
  have kill : a.val ⬝ᵥ M *ᵥ d=0 := by
    rw [sym.dotProduct_mulVec_comm (x:=a.val) (y:=d),show M *ᵥ a.val=0 from a.property,dotProduct_zero]
  have cut := congrArg (fun z : Vec k N ↦ a.val ⬝ᵥ z) zero
  rw [quadricRadicalOutput_eval]
  simpa only [quadricZeroCentreShift,dotProduct_add,dotProduct_smul,kill,smul_zero,zero_add,dotProduct_zero] using cut

private theorem zeroShift_displacements_of_radicalLevel {k : Type} [Field k] [NeZero (2:k)]
    (M : Mat k 6) (sym : M.IsSymm) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    {e : ℕ} (dim : dimAtMost {p : Vec (Alg k) 3 |
      quadricRadicalZeroLevel (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i)) p} e) :
    ∃ H : Set (Vec (Alg k) 9),complexity H 19 ∧ affineDim H≤↑(e+(6-M.rank)) ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) :=
  zeroShift_displacements_over_normalLocus M B bh _ dim
    (fun d p _ h ↦ zeroShift_radicalOutput_zero _ (sym.map _) _ d p h)

/-- A nonzero radical output reduces the three normal dimensions by one.
This suffices for the complete width-six zero-output table at rank four. -/
theorem zeroShift_displacements_of_singular_rank {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank<6) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B) :
    ∃ H : Set (Vec (Alg k) 9),complexity H 19 ∧ affineDim H≤↑(8-M.rank) ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  let K := Alg k
  let A := M.map (algebraMap k K)
  let G := fun i ↦ geometric (B i)
  let V := (quadricRadicalOutputMap A G).range
  have card : finrank K V+M.rank=6 := by
    simpa only [V,A,RegularRadical.matrixRank_map]
      using quadricRadicalOutput_finrank A G (quadricZeroCentre_tangentEssential_geometric M B ess)
  obtain ⟨Q,⟨a,rfl⟩,nQ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V≠⊥ from fun e ↦ by rw [e,finrank_bot] at card;omega)
  have dim : dimAtMost {p | quadricRadicalZeroLevel A G p} 2 :=
    dimAtMost_subset (fun _ v ↦ v a) (hypersurface_dimAtMost (d:=2) nQ)
  have cap : 2+(6-M.rank)=8-M.rank := by omega
  simpa only [cap] using zeroShift_displacements_of_radicalLevel M sym B bh dim

/-- A finite projective base for the ternary radical system leaves only
one normal displacement dimension, even over the geometric field. -/
theorem ternaryQuadrics_affineBase_dimension {k : Type} [Field k] [Infinite k]
    (V : Submodule k (Poly k 3)) (hv : ∀ Q∈V,Q.IsHomogeneous 2)
    (finite : {p : Point k 3 | ∀ Q∈V,p∈hypersurface Q}.Finite) :
    dimAtMost {p : Vec k 3 | ∀ Q∈V,eval p Q=0} 1 := by
  classical
  let P := {p : Point k 3 | ∀ Q∈V,p∈hypersurface Q}
  let _ : Fintype P := finite.fintype
  let e := (Fintype.equivFin P).symm
  let S (j : Fin (Fintype.card P)) := k ∙ (e j).val.rep
  have lines : dimAtMost (⋃ j, (S j : Set (Vec k 3))) 1 := by
    apply dimAtMost_iUnion_fin (fun j ↦ (S j : Set (Vec k 3)))
    intro j
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim,show finrank k (S j)=1 from finrank_span_singleton (e j).val.rep_ne_zero]
  have origin : dimAtMost ({0} : Set (Vec k 3)) 1 := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton 0))).trans (by decide))
  apply dimAtMost_subset _ (dimAtMost_union origin lines)
  intro p hp
  by_cases np : p=0
  · exact Or.inl (Set.mem_singleton_iff.mpr np)
  let z := Projectivization.mk k p np
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k p np
  change (a:k) • p=z.rep at ha
  have hz : z∈P := by
    intro Q hQ
    change eval z.rep Q=0
    rw [←ha,(hv Q hQ).eval_smul,hp Q hQ,mul_zero]
  apply Or.inr
  obtain ⟨j,eq⟩ := e.surjective ⟨z,hz⟩
  apply Set.mem_iUnion.mpr ⟨j,?_⟩
  rw [show S j=k ∙ z.rep from congrArg (fun v : P ↦ k ∙ v.val.rep) eq]
  exact Submodule.mem_span_singleton.mpr ⟨(a:k)⁻¹,by rw [←ha,inv_smul_smul₀ a.ne_zero]⟩

/-- At rank three, a radical system without a common linear factor
gives the extra displacement condition required on the full ray. -/
theorem zeroShift_displacements_of_unfactored_rankThree {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (unfactored : ∀ L : Poly (Alg k) 3, L.IsHomogeneous 1 → L≠0 →
      ∃ Q∈(quadricRadicalOutputMap (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i))).range, ¬L∣Q) :
    ∃ H : Set (Vec (Alg k) 9),complexity H 19 ∧ affineDim H≤4 ∧
      ∀ d p,p 0≠0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  let K := Alg k
  let η := algebraMap k K
  let A := M.map η
  let G := fun i ↦ geometric (B i)
  let V := (quadricRadicalOutputMap A G).range
  have card : finrank K V+M.rank=6 := by
    simpa only [V,A,RegularRadical.matrixRank_map]
      using quadricRadicalOutput_finrank A G (quadricZeroCentre_tangentEssential_geometric M B ess)
  have quad := quadricRadicalOutput_homogeneous A G (fun i ↦ (bh i).map η)
  have points := (ternaryQuadrics_regularBase V (by omega) quad unfactored).1
  have cone := ternaryQuadrics_affineBase_dimension V quad points
  have dim : dimAtMost {p | quadricRadicalZeroLevel A G p} 1 := by
    apply dimAtMost_subset _ cone
    intro p hp
    rintro _ ⟨a,rfl⟩
    exact hp a
  simpa only [rank,Nat.reduceSub,Nat.reduceAdd,Nat.cast_ofNat] using
    zeroShift_displacements_of_radicalLevel M sym B bh dim

end DimensionGrowth.NineRegular
