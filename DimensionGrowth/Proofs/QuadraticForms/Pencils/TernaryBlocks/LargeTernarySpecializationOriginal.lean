/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationComponent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGramFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeFiniteRows
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import Mathlib.Algebra.MvPolynomial.Funext

/-! The given rational tangential plane of `Claim.largeTernaryBlock`, restored in every
original variable, is the span of a maximal geometric singular
component. All possible such spans lie in a finite set determined by F. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {K : Type} [Field K] [CharZero K] {m n : ℕ}

/-- The actual kernel of the three normal coordinates is one of the
finitely many geometric spans of the original cubic, with vertex
coordinates restored. The count is uniform in the cubic and its
presentation, over every characteristic-zero ground field. -/
theorem largeTernary_originalTangentComponent (hm : 6≤m) {F : Poly K n} (hom : F.IsHomogeneous 3)
    (L : Vec K n →ₗ[K] Vec K (m+3)) (onto : Function.Surjective L)
    (M : Mat K m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly K 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly K 3) (ch : c.IsHomogeneous 3)
    (rank : 2≤finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))))
    (form : ∀ x,eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (front (n:=3) (L x)) (back (m:=m) (L x))) :
    let N := (LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
    let spans := (Submodule.span (Alg K)) '' {Z | maxSingularComponent (geometric F) Z}
    singularCodim F 3 ∧ baseSpace N.ker ∈ spans ∧ spans.Finite ∧ spans.ncard≤3*2^n := by
  intro N spans
  let tail := LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))
  have surBase : Function.Surjective N := by
    intro t
    obtain ⟨x,hx⟩ := onto (Fin.append (0:Vec K m) t)
    exact ⟨x,by change tail (L x)=t; rw [hx]; exact funext (Fin.append_right _ _)⟩
  let g := LargeTernaryCoordinates.equation M B c
  have old : F=linearPullback L g := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,form,←LargeTernaryCoordinates.equation_eval M B c,
      show Fin.append (front (n:=3) (L x)) (back (m:=m) (L x))=L x from Fin.append_castAdd_natAdd]
  let ι := algebraMap K (Alg K)
  let P := (L.toMatrix'.map ι).mulVecLin
  have ontoP := geometricQuotient_surjective L onto
  have lift : geometric F=linearPullback P (geometric g) := old ▸ linearPullback_baseChange _ L g
  obtain ⟨J,id⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have retract : linearPullback J F=g := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,old,eval_linearPullback,show L (J x)=x from DFunLike.congr_fun id x]
  have gh : g.IsHomogeneous 3 := retract ▸ homogeneous_linearPullback J hom
  let B' := fun i ↦ map ι (B i)
  have hcol := binaryMomentRows_extensionRank ι (quadricZeroCentreRestriction B)
    (binaryMomentRows_rank _ (fun i ↦ homogeneous_linearPullback _ (bh i)) rank)
  rw [largeTernary_restrict_map ι B] at hcol
  have bound := quadricZeroCentre_binaryColumn_rank (quadricZeroCentreRestriction B')
  rw [finrank_range_mulVecLin] at bound
  have normalized : geometric g=LargeTernaryCoordinates.equation (M.map ι) B' (map ι c) :=
    LargeTernaryCoordinates.equation_map ..
  have ghGeo : (geometric g).IsHomogeneous 3 := gh.map ι
  have sch := largeTernary_tangentMaximalComponent hm ghGeo (M.map ι) (sym.map _)
    (fun h ↦ (map_ne_zero ι).mpr det ((ι.map_det M).trans h)) B' (fun i ↦ (bh i).map ι) _ (ch.map ι)
    (hcol.trans bound) (fun x t ↦ normalized ▸ LargeTernaryCoordinates.equation_eval _ _ _ x t)
  let U := {x : Vec (Alg K) (m+3) | back (m:=m) x=0}
  let Z := U∩singularCone (geometric g)
  obtain ⟨top,span,dim⟩ := sch
  change maxSingularComponent (geometric g) Z at top
  change (Submodule.span (Alg K) Z : Set _) = U at span
  have zd : 0∈Z := by
    obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp (show Z≠∅ from fun empty ↦ top.2.1.ne_top (empty ▸ vanishingIdeal_empty))
    simpa only [zero_smul] using top.1.2 0 x hx
  obtain ⟨allSpan,_⟩ := span_preimage_surjection P ontoP zd
  have original : maxSingularComponent (geometric F) (P ⁻¹' Z) := lift ▸ maxSingularComponent_pullback P ontoP _ top
  have ker := fullMatrix_baseSpace_kernel N.toMatrix' (fun x ↦ (surBase x).imp fun v hv ↦ (N.toMatrix'_mulVec v).trans hv)
  have row (u : Vec (Alg K) n) (i : Fin 3) :
      ((N.toMatrix'.map ι) *ᵥ u) i=(P u) (Fin.natAdd m i) := by
    change (∑ j,ι (N.toMatrix' i j)*u j)=∑ j,ι (L.toMatrix' (Fin.natAdd m i) j)*u j
    rfl
  have plane : Submodule.span (Alg K) (P ⁻¹' Z)=baseSpace N.ker := by
    rw [LinearMap.mulVecLin_toMatrix'] at ker
    rw [ker,allSpan]
    ext u
    change P u∈Submodule.span (Alg K) Z ↔ (N.toMatrix'.map ι) *ᵥ u=0
    rw [show P u∈Submodule.span (Alg K) Z ↔ P u∈U from Set.ext_iff.mp span _]
    change back (m:=m) (P u)=0 ↔ _
    exact Iff.of_eq (congrArg (· = 0) (funext (row u))).symm
  have nKer := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at nKer
  let d := (m-1)+finrank (Alg K) P.ker
  have wholeDim : affineDim (singularCone (geometric F))=↑d := by
    rw [lift,singularCone_surjectivePullback P ontoP,affineDim_surjection_preimage P ontoP,dim,show d=(m-1)+finrank (Alg K) P.ker from rfl,Nat.cast_add]
  have pos : 0<d := by dsimp only [d];omega
  have ambient : 3+d+1=n := by dsimp only [d];omega
  obtain ⟨finite,card⟩ := cubic_maxSingularComponents_card (hom.map ι) (by omega) wholeDim pos
  exact ⟨⟨d,wholeDim,ambient⟩,⟨_,original,plane⟩,finite.image _,(Set.ncard_image_le finite).trans card⟩

end DimensionGrowth
