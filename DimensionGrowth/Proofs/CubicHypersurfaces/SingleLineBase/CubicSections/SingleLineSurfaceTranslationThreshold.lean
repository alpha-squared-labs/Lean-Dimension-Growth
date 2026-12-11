/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareCodimThreeModerate
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfacePencilRemaining

/-! In the actual sharp `Claim.singleLineSurfaceImage` point-count statement, any original square
translation space of height at most B^(1/3) can now be removed. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open BinaryOutputCoordinates

/-- The height bound is compared with the actual counting parameter. -/
theorem squareDirections_moderateHeight_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F B ↦ 5≤n ∧ singularCodim F 3 ∧ ∃ U,squareDirections F U ∧ planeHeight U^3≤B) := by
  by_cases hn : 5≤n
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+5 := ⟨n-5,by omega⟩
    obtain ⟨c,pc,count⟩ := SquareFrame.codimThree_moderateHeight K m
    refine ⟨c,pc,?_⟩
    rintro F geo B big ⟨_,cod,U,sq,price⟩
    obtain ⟨M⟩ := (squareSpace_iff_nonempty U).mp sq.2
    have cap := count M sq.1 geo cod B big price
    exact cap.weaken (le_of_eq (by rw [←Real.rpow_natCast];push_cast;ring_nf))
  · exact ⟨1,by norm_num,fun _ _ _ _ h ↦ (hn h.1).elim⟩

/-- The remaining counting step of `Claim.singleLineSurfaceImage` has B below the cube of the
Plücker height of every original square translation space, including
when the central linear subspace is contained in the cubic. -/
theorem singleLineSurfaceImage_iff_aboveTranslationThreshold (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (A : ℝ) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F B ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage ∧
        (∀ V,pencilDirections F V → A<planeHeight V) ∧ ∀ U,squareDirections F U → B<planeHeight U^3) ∧
      sharp K n (fun F B ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ M.singleLineSurfaceShapes ∧ M.hasBinarySquareOutputs) ∧
        (∃ U,squareDirections F U) ∧ (∀ U,squareDirections F U → A<planeHeight U) ∧
        (∀ V,pencilDirections F V → A<planeHeight V) ∧ ∀ U,squareDirections F U → B<planeHeight U^3) := by
  rw [singleLineSurfaceImage_iff_largePencilHeight finite five A]
  constructor
  · intro all K _ _ n
    obtain ⟨⟨c,pc,cubic⟩,d,pd,quad⟩ := all K n
    exact ⟨⟨c,pc,fun F g B big ⟨cod,shape,pen,_⟩ ↦ cubic F g B big ⟨cod,shape,pen⟩⟩,
      ⟨d,pd,fun F g B big ⟨cod,shape,ex,hi,pen,_⟩ ↦ quad F g B big ⟨cod,shape,ex,hi,pen⟩⟩⟩
  intro all K _ _ n
  obtain ⟨⟨c,pc,cubic⟩,d,pd,quad⟩ := all K n
  obtain ⟨e,pe,count⟩ := squareDirections_moderateHeight_count K n
  have extract {F : Poly K n} {P : NormalForms (Alg K) 4 4 → Prop} (shape : geomNormal F 4 4 P) : 5≤n := by
    obtain ⟨M,⟨L,sur,_⟩,_⟩ := shape
    have dim := LinearMap.finrank_le_finrank_of_surjective sur
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim;omega
  constructor
  · refine ⟨max e c,pe.trans_le (le_max_left ..),?_⟩
    rintro F g B big ⟨cod,shape,pen⟩
    by_cases low : ∃ U,squareDirections F U ∧ planeHeight U^3≤B
    · exact (count F g B big ⟨extract shape,cod,low⟩).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))
    · exact (cubic F g B big ⟨cod,shape,pen,fun U h ↦ lt_of_not_ge fun p ↦ low ⟨U,h,p⟩⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))
  · refine ⟨max e d,pe.trans_le (le_max_left ..),?_⟩
    rintro F g B big ⟨cod,shape,ex,hi,pen⟩
    by_cases low : ∃ U,squareDirections F U ∧ planeHeight U^3≤B
    · exact (count F g B big ⟨extract shape,cod,low⟩).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))
    · exact (quad F g B big ⟨cod,shape,ex,hi,pen,fun U h ↦ lt_of_not_ge fun p ↦ low ⟨U,h,p⟩⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))

end DimensionGrowth
