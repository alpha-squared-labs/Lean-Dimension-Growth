/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOriginalSquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceCoordinateCount

/-! The fixed-height part of the rank-three quadric image has its sharp
original-field bound. What remains is measured by the Plücker height of
an original translating three-space, even with arbitrary vertices. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace BinaryOutputCoordinates

def squareDirections {k : Type} [Field k] {n : ℕ} (F : Poly k n) (U : Submodule k (Vec k n)) : Prop :=
  finrank k U=3 ∧ squareSpace F U

/-- Every original coefficient three-space below the given height is
covered by one sharp estimate in the original projective coordinates. -/
theorem squareDirections_height_count (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    sharp K n (fun F _ ↦ 6≤n ∧ ∃ U,squareDirections F U ∧ planeHeight U≤A) := by
  by_cases six : 6≤n
  · obtain ⟨m,rfl⟩ : ∃ m,n=(m+3)+3 := ⟨n-6,by omega⟩
    obtain ⟨C,pos,count⟩ := boundedSquareSpace_sharp K m A
    exact ⟨C,pos,fun F geo B big ⟨_,U,⟨dim,sq⟩,height⟩ ↦ count F geo B big ⟨U,dim,height,sq⟩⟩
  · exact ⟨1,by norm_num,fun _ _ _ _ h ↦ (six h.1).elim⟩

end BinaryOutputCoordinates
open BinaryOutputCoordinates

/-- The cubic-image shape is indexed by the degree of its principal
image equation on the very presentation carrying the marked line. -/
def NormalForms.singleLineCubicImage {k : Type} [Field k] (M : NormalForms k 4 4) : Prop :=
  M.singleLineSurfaceShapes ∧ ∃ P : Poly k 4,P.IsHomogeneous 3 ∧ Irreducible P ∧
    RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P}

/-- The remaining rank-three quadric estimates have a genuine original
three-space. Every such space has Plücker height greater than A. -/
theorem singleLineSurfaceImage_iff_largeSquareHeight (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (A : ℝ) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) ∧
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ M.singleLineSurfaceShapes ∧ M.hasBinarySquareOutputs) ∧
        (∃ U,squareDirections F U) ∧ ∀ U,squareDirections F U → A<planeHeight U) := by
  rw [singleLineSurfaceImage_iff_surfaceShapes finite five]
  constructor
  · intro h K _ _ n
    obtain ⟨C,pos,count⟩ := h K n
    exact ⟨⟨C,pos,fun F geo B big ⟨cod,M,mod,spec⟩ ↦ count F geo B big ⟨cod,M,mod,spec.1⟩⟩,
      ⟨C,pos,fun F geo B big ⟨cod,⟨M,mod,spec,_⟩,_⟩ ↦ count F geo B big ⟨cod,M,mod,spec⟩⟩⟩
  intro both K _ _ n
  obtain ⟨⟨C,pC,cubic⟩,D,pD,cone⟩ := both K n
  obtain ⟨E,pE,low⟩ := squareDirections_height_count K n A
  let R := max (max C D) E
  refine ⟨R,pC.trans_le ((le_max_left ..).trans (le_max_left ..)),?_⟩
  rintro F geo B big ⟨cod,M,mod,shape⟩
  have price : 0≤B^((n:ℝ)-2+0) := Real.rpow_nonneg (by linarith) _
  have spec := shape
  obtain ⟨_,d,P,hom,irr,ideal,kind⟩ := spec
  rcases kind with ⟨_,_,sq⟩|⟨rfl,_⟩
  · have orig : ∃ U,squareDirections F U := quadricImage_originalSquare_allVertices geo cod ⟨M,mod,sq⟩
    by_cases bounded : ∃ U,squareDirections F U ∧ planeHeight U≤A
    · obtain ⟨L,sur,_⟩ := mod
      have dims := LinearMap.finrank_le_finrank_of_surjective sur
      rw [finrank_prod,finrank_fin_fun,finrank_fin_fun] at dims
      exact (low F geo B big ⟨by omega,bounded⟩).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) price)
    · have high (U) (h : squareDirections F U) : A<planeHeight U := lt_of_not_ge fun p ↦ bounded ⟨U,h,p⟩
      exact (cone F geo B big ⟨cod,⟨M,mod,shape,sq⟩,orig,high⟩).weaken
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) price)
  · exact (cubic F geo B big ⟨cod,M,mod,shape,P,hom,irr,ideal⟩).weaken
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) price)

end DimensionGrowth
