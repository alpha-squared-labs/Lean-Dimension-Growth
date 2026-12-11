/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroScaleIncidence
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularFrequencyLine
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! A dense line of compatible output scales forces the original frequency
into the binary output cone and the shift into its coefficient space. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- With the first normal displacement nonzero, a one-dimensional
compatible scale fibre costs seven joint conditions before the three
untested normal frequencies are added. -/
theorem denseOutputScales_codim {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] (M : Mat K 6)
    (sym : M.IsSymm) (B : Fin 6 → Poly K 3) (hb : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) :
    let D := quadricZeroCentreShiftPolynomials M B
    let Q := quadricZeroCentreRestriction B
    codimAtLeast {a : Vec K (9+6) | (outputScales D Q a).Nonempty ∧ affineDim (outputScales D Q a)=1} 7 := by
  classical
  intro D Q
  let J := (binaryMomentRows Q).mulVecLin
  let W := J.range
  have sizeW : finrank K W≤3 := J.finrank_range_le.trans_eq (finrank_fin_fun K)
  have qh (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (hb i)
  have inside (z : Vec K 2) : (fun i ↦ eval z (Q i))∈W :=
    ⟨binaryMomentValue z,funext fun i ↦ (binaryMomentRows_eval Q qh z i).symm⟩
  obtain ⟨A,sur,cut⟩ := quadricZeroCentre_displacement_quotient M sym B hb ess W inside
  have dims := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun] at dims
  have quot := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at quot
  change finrank K ((Fin 6 → K) ⧸ W)+finrank K A.ker=9 at dims
  have ker : finrank K A.ker≤6 := by omega
  let P : Fin (9+6) → Poly K (9+2) := Fin.append (fun i ↦ X (i.castAdd 2)) (fun i ↦ rename (Fin.natAdd 9) (Q i))
  let S := parametrizedImage (A.ker:Set _) P
  let E := zeroLocus K (vanishingIdeal K S)
  have equal : vanishingIdeal K E=vanishingIdeal K S :=
    (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S)).antisymm (le_vanishingIdeal_zeroLocus _)
  have closed : algebraicSet E := by change zeroLocus K (vanishingIdeal K E)=E;rw [equal]
  have dimE : affineDim E≤8 := by
    have same : affineDim E=affineDim S := ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq equal)
    have image := parametrizedImage_dimension (A.ker:Set _) P
    rw [subspace_affineDim] at image
    rw [same]
    exact image.trans (by exact_mod_cast (show finrank K A.ker+2≤8 by omega))
  have sub : {a : Vec K (9+6) | (outputScales D Q a).Nonempty ∧ affineDim (outputScales D Q a)=1}⊆E := by
    intro a ha
    let h : Vec K (6+3) := front a
    let v : Vec K 6 := back a
    let delta : Vec K 6 := fun i ↦ eval h (D i)
    let U := (fun x : Vec K 1 ↦ x 0) '' outputScales D Q a
    have infinite : U.Infinite := by
      apply Set.Infinite.image (f:=fun x : Vec K 1 ↦ x 0) ?_
      · intro fin
        have small := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite fin)
        rw [ha.2] at small
        norm_num at small
      · intro x _ y _ eq
        funext i;fin_cases i;exact eq
    have hit (u : K) (hu : u∈U) : (back (m:=6) (n:=3) h) 0≠0 ∧ ∃ z : Vec K 2,v+u • delta=fun i ↦ eval z (Q i) := by
      obtain ⟨x,hx,rfl⟩ := hu
      exact hx
    obtain ⟨u,hu⟩ := infinite.nonempty
    obtain ⟨t,ht,distinct⟩ := infinite.exists_notMem_finite (Set.finite_singleton u)
    have inW (s) (hs : s∈U) : v+s • delta∈W := by obtain ⟨z,eq⟩ := (hit s hs).2;exact eq ▸ inside z
    have dW := (quadricZeroCentre_twoScalars_in_output W v delta (fun eq ↦ distinct (Set.mem_singleton_iff.mpr eq)) (inW t ht) (inW u hu)).2
    have dh : Fin.append (front (n:=3) h) (back (m:=6) h)=h := Fin.append_castAdd_natAdd
    have read : quadricZeroCentreShift M B (front h) (back h)=delta := by
      funext i
      have ev := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
      rw [dh] at ev;exact ev.symm
    have kh : h∈A.ker := by
      rw [←dh,LinearMap.mem_ker,cut _ _ (hit u hu).1,read];exact dW
    let direction : Vec K (9+6) := Fin.append 0 delta
    apply SixRegular.frequencyLine_at_zero closed a direction infinite
    intro s hs
    obtain ⟨z,eq⟩ := (hit s hs).2
    apply zeroLocus_vanishingIdeal_le S
    refine ⟨h,kh,z,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left j => simp [P,direction,h,front,-Fin.natAdd_eq_addNat]
    | right j =>
      change eval (Fin.append h z) (P (j.natAdd 9))=a (j.natAdd 9)+s*(direction (j.natAdd 9))
      rw [show P (j.natAdd 9)=_ from Fin.append_right ..,eval_rename,
        show Fin.append h z ∘ Fin.natAdd 9=z from funext (Fin.append_right h z),
        show direction (j.natAdd 9)=delta j from Fin.append_right ..]
      exact (congrFun eq j).symm
  exact Or.inr ⟨by decide,(affineDim_mono sub).trans dimE⟩

end DimensionGrowth.NineRegular
