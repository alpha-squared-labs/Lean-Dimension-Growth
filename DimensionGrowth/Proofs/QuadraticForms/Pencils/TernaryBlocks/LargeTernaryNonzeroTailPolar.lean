/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryLowRankFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Dimension of the low-rank displacement stratum of `Claim.largeTernaryBlock` off the
tangential subspace. The estimate uses the whole binary Jacobian
and the actual cubic in all m+3 effective coordinates. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}

/-- In the opposite-scalar term a nonzero normal displacement and
rank at most two leave at most two geometric parameters, one in the
rank-drop locus of the binary Jacobian and one tangential parameter. -/
theorem largeTernary_nonzeroTail_dimension (hm : 3≤m) {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (rk : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) :
    dimAtMost {h : Vec k (m+3) | back (m:=m) h≠0 ∧ (hessian F h).rank≤2} 2 := by
  let R := splitEndpointCoordinates k m 3
  have value z : eval z F=quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2 :=
    (congrArg (fun v ↦ eval v F) (R.symm_apply_apply z)).symm.trans (model _ _)
  have ranks := largeTernary_displacementRanks hom R.toLinearMap R.surjective M sym det B bh C ch value
  let Q := quadricZeroCentreRestriction B
  let D := {z : Vec k 2 | (jacobian Q z).rank≤1}
  have dim := (largeTernary_binaryDifferential Q (fun i ↦ homogeneous_linearPullback _ (bh i)) rk).1 1
  let N := LinearMap.funLeft k k (Fin.natAdd m : Fin 3 → Fin (m+3))
  let Z := {h : Vec k (m+3) | h∉N.ker ∧ (hessian F h).rank≤2}
  have chart (h : Vec k (m+3)) (hz : h∈Z) :
      let p := back (m:=m) h
      flagTailLift (Fin.tail p)=p ∧ Fin.tail p≠0 ∧
        (largeTernaryMixedColumns M B (front (n:=3) h) p).rank≤1 := by
    intro p
    have first : p 0=0 := by
      by_contra nz
      exact (by omega : ¬m≤2) (((ranks h).1 nz).trans hz.2)
    have recover : flagTailLift (Fin.tail p)=p := by
      ext i
      cases i using Fin.cases with
      | zero => exact first.symm
      | succ j => rfl
    refine ⟨recover,fun z ↦ hz.1 (show N h=0 from recover.symm.trans (by rw [z,map_zero])),?_⟩
    have cap : 2*(largeTernaryMixedColumns M B (front (n:=3) h) p).rank≤2 :=
      ((ranks h).2 first).trans hz.2
    omega
  change dimAtMost Z 2
  apply incidence_dimension_over_tail Z (hessianRank_offSubspace_constructible F N.ker 2)
    (flagTailLift '' D) (d:=1) (e:=1)
    (dimAtMost_of_affineDim_le _ ((linearImage_affineDim_le flagTailLift D).trans (affineDim_le_of_dimAtMost dim)))
  · intro h hz
    let p := back (m:=m) h
    obtain ⟨eq,_,low⟩ := chart h hz
    refine ⟨Fin.tail p,?_,eq⟩
    have bound := largeTernary_mixedBinaryRank M B (front (n:=3) h) (Fin.tail p)
    rw [eq] at bound
    exact bound.trans low
  · intro p
    by_cases existsShift : ∃ d : Vec k m, Fin.append d p∈Z
    · obtain ⟨d,hd⟩ := existsShift
      have read (x : Vec k m) : back (m:=m) (Fin.append x p)=p := funext fun _ ↦ Fin.append_right ..
      obtain ⟨eq,nt,_⟩ := chart (Fin.append d p) hd
      rw [read] at eq nt
      apply dimAtMost_subset _ (largeTernary_lowMixedFibre M det B bh rk (Fin.tail p) nt)
      intro x hx
      have low := (chart (Fin.append x p) hx).2.2
      rw [read,show front (n:=3) (Fin.append x p)=x from funext fun _ ↦ Fin.append_left ..] at low
      exact eq.symm ▸ low
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun d hd ↦ existsShift ⟨d,hd⟩))

end DimensionGrowth
