/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform finiteness of the lines on a non-ruled cubic surface.
A proper cut of the surface first gives finiteness. The finite loci in
the fixed Grassmann charts then give a bound independent of that cut. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- On a non-ruled surface a homogeneous polynomial restricts to zero
on every line without vanishing on the whole cubic. Its degree need
not be controlled to deduce finiteness. -/
theorem nonruledSurfaceLines_finite {k : Type} [Field k] [Infinite k] {F : Poly k 4}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (nr : ¬ruled F) : (surfaceLines F).Finite := by
  classical
  rcases (surfaceLines F).eq_empty_or_nonempty with empty | ⟨W,hW⟩
  · rw [empty]; exact Set.finite_empty
  let S := {x : Vec k 4 | ∃ U : Submodule k (Vec k 4), finrank k U = 2 ∧ x ∈ U ∧ ∀ y ∈ U, eval y F = 0}
  let I := Ideal.span {F}
  have prime := projectiveIdeal_of_irreducibleForm hom irr (by decide : 2 ≤ 3)
  have degree := hypersurface_dimDegree (d := 2) hom irr.ne_zero (by decide : 0 < 3)
  have proper : ¬vanishingIdeal k S ≤ I := by
    intro le
    apply nr
    have bound := ringKrullDim_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
    rw [coneDimension_of_dimDegree I prime degree] at bound
    exact bound
  obtain ⟨g, van, outside⟩ := not_le_iff_exists_mem_notMem.mp proper
  obtain ⟨t, ht⟩ : ∃ t, homogeneousComponent t g ∉ I := by
    by_contra! all
    apply outside
    rw [← sum_homogeneousComponent g]; exact I.sum_mem fun t _ ↦ all t
  let H := homogeneousComponent t g
  have onLines (V : Submodule k (Vec k 4)) (inside : V ∈ surfaceLines F) :
      H ∈ vanishingIdeal k (V : Set (Vec k 4)) := by
    have member : g ∈ vanishingIdeal k (V : Set (Vec k 4)) := fun x hx ↦ van x ⟨V,inside.1,hx,inside.2⟩
    exact (subspaceIdeal_dimension V inside.1).1.1 g member t
  have pos : 0 < t := by
    by_contra! zero
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero
      ((homogeneousComponent_isHomogeneous t g).totalDegree_le.trans zero))
    have val := (onLines W hW) 0 W.zero_mem
    change eval (0 : Vec k 4) H = 0 at val
    change H = C (H.coeff 0) at eq
    rw [eq,eval_C] at val
    exact ht (show H ∈ I by rw [eq,val,map_zero]; exact I.zero_mem)
  have cut := section_dimDegree (d := 1) I prime degree (homogeneousComponent_isHomogeneous t g) ht pos
  obtain ⟨fin, _⟩ := linearComponents_count (I ⊔ Ideal.span {H}) cut
  apply fin.subset
  intro V hV
  exact ⟨hV.1,sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hV.2))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (onLines V hV)))⟩

/-- The ambient vector with fixed pivot coordinates h, polynomial in
the four Grassmann-chart entries of the line. -/
def lineTestVector {k : Type} [CommRing k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (h : Vec k 2) :
    Fin 4 → Poly k 4 := Sum.elim (C ∘ h) (fun j ↦ ∑ i, C (h i)*X (finProdFinEquiv (i,j))) ∘ e.symm

theorem lineTestVector_eval {k : Type} [Field k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (w : Vec k 4)
    (h : Vec k 2) (j) : eval w (lineTestVector e h j) = chartSectionMap e w h j := by
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [lineTestVector, chartSectionMap, chartVector, Matrix.vecMul, dotProduct, entryMatrix]

def lineChart {k : Type} [Field k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (F : Poly k 4) : Chart k 4 :=
  ⟨Finset.univ.toList.map (fun u : Fin 2 → Fin 4 ↦ aeval (lineTestVector e (fun i ↦ ((u i).val : k))) F), []⟩

theorem lineChart_bounded {k : Type} [Field k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (F : Poly k 4)
    (deg : F.totalDegree ≤ 3) : (lineChart e F).bounded 16 := by
  refine ⟨by simp [lineChart], ?_⟩
  intro p hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (by simpa only [lineChart, List.append_nil] using hp)
  have size (h : Vec k 2) (j) : (lineTestVector e h j).totalDegree ≤ 1 := by
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl i => simp [lineTestVector]
    | inr i =>
      simp only [lineTestVector,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
      exact totalDegree_finsetSum_le fun l _ ↦ (totalDegree_mul ..).trans (by simp)
  exact (totalDegree_aeval_le (D := 1) F (fun i _ ↦ size (fun l ↦ ((u l).val : k)) i)).trans (by omega)

theorem lineChart_grid {k : Type} [Field k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (F : Poly k 4) (w : Vec k 4) :
    w ∈ (lineChart e F).carrier ↔ ∀ u : Fin 2 → Fin 4,
      eval (chartSectionMap e w (fun i ↦ ((u i).val : k))) F = 0 := by
  have eq (u : Fin 2 → Fin 4) : eval w (aeval (lineTestVector e (fun i ↦ ((u i).val : k))) F) =
      eval (chartSectionMap e w (fun i ↦ ((u i).val : k))) F := by
    change aeval (R := k) w (aeval _ F) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    exact congrArg (fun z : Vec k 4 ↦ eval z F) (funext (lineTestVector_eval e w _))
  simp only [lineChart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
    true_implies,List.not_mem_nil,false_implies,implies_true,and_true,eq]

theorem lineChart_mem {k : Type} [Field k] [CharZero k] (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    {F : Poly k 4} (hom : F.IsHomogeneous 3) (w : Vec k 4) :
    w ∈ (lineChart e F).carrier ↔ LinearMap.range (chartSectionMap e w) ∈ surfaceLines F := by
  rw [lineChart_grid]
  constructor
  · intro grid
    refine ⟨(LinearMap.finrank_range_of_inj (chartSectionMap_injective e w)).trans (finrank_fin_fun k),?_⟩
    have zero : linearPullback (chartSectionMap e w) F = 0 := by
      by_contra! nz
      obtain ⟨u,ne⟩ := boundedPolynomialValue _ nz (homogeneous_linearPullback _ hom).totalDegree_le
      exact ne ((eval_linearPullback _ _ _).trans (grid u))
    rintro _ ⟨v,rfl⟩
    rw [← eval_linearPullback,zero,map_zero]
  · intro h u
    exact h.2 _ (LinearMap.mem_range_self _ _)

/-- A finite constructible locus of fixed complexity has uniformly
bounded cardinality, even when its coordinates have arbitrary size. -/
theorem finiteConstructible_card (b n : ℕ) : ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k n)), complexity S b → S.Finite → CardBound S C := by
  classical
  obtain ⟨a, grids⟩ := constructibleGrid_bound b n
  refine ⟨max 1 a, le_max_left .., ?_⟩
  intro k _ _ S cx finite
  let G (j : Fin n) := finite.toFinset.image (fun x ↦ x j)
  have fit (x) (hx : x ∈ S) : x ∈ gridSet G := fun j ↦ Finset.mem_image_of_mem _ (finite.mem_toFinset.mpr hx)
  have bound := grids k S G 0 (finite.toFinset.card+1) (by omega) cx (dimAtMost_zero_of_finite finite)
    (fun j ↦ (Finset.card_image_le (s := finite.toFinset)).trans (Nat.le_succ _))
  simpa only [pow_zero,mul_one] using (bound.subset (show S ⊆ _ from fun x h ↦ ⟨h,fit x h⟩)).weaken
    (by simp)

/-- The bound counts all geometric lines and is uniform in the cubic. -/
theorem nonruledSurfaceLines_count : ∃ H : ℝ, 0 < H ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 4), F.IsHomogeneous 3 → Irreducible F → ¬ruled F → CardBound (surfaceLines F) H := by
  classical
  obtain ⟨C,hC,count⟩ := finiteConstructible_card (4+16+1) 4
  let I := Fin 2 ⊕ Fin 2 ≃ Fin 4
  have nonempty : Nonempty I := ⟨finSumFinEquiv⟩
  refine ⟨Fintype.card I*C, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (zero_lt_one.trans_le hC), ?_⟩
  intro k _ _ _ F hom irr nr
  let V (e : I) (w : Vec k 4) := LinearMap.range (chartSectionMap e w)
  let points (e : I) := (lineChart e F).carrier
  let lines (e : I) := V e '' points e
  have finite := nonruledSurfaceLines_finite hom irr nr
  have each (e : I) : CardBound (lines e) C := by
    have inj : Function.Injective (V e) := fun x y eq ↦ chartSection_injective e (by
      rw [← chartSectionMap_range,← chartSectionMap_range]; exact congrArg SetLike.coe eq)
    have fp : (points e).Finite := finite.of_injOn (f := V e) (fun w hw ↦ (lineChart_mem e hom w).mp hw) inj.injOn
    have bound := count k (points e) (Chart.complexity_carrier (lineChart_bounded e F hom.totalDegree_le)) fp
    exact ⟨fp.image _,(Nat.cast_le.mpr (Set.ncard_image_le fp)).trans bound.2⟩
  apply cardBound_of_finite_cover _ lines ?_ each
  intro U hu
  obtain ⟨e,w,span,_⟩ := subspace_frameChart (r := 2) (s := 2) rfl U hu.1
  exact ⟨e,w,(lineChart_mem e hom w).mpr (span ▸ hu),span.symm⟩

theorem baseSpace_vanishesOn {K : Type} [Field K] [Infinite K] {n : ℕ} (U : Submodule K (Vec K n))
    (F : Poly K n) (van : ∀ x ∈ U, eval x F = 0) : ∀ x ∈ baseSpace U, eval x (geometric F) = 0 := by
  let b := Module.finBasis K U
  let L := frameEmbedding b
  let ι := algebraMap K (Alg K)
  let A := L.toMatrix'.map ι
  have zero : linearPullback L F = 0 := MvPolynomial.funext fun z ↦
    (eval_linearPullback L z F).trans ((van _ (b.equivFun.symm z).property).trans (map_zero _).symm)
  have pull : linearPullback A.mulVecLin (geometric F) = 0 := (linearPullback_baseChange ι L F).symm.trans
    (by rw [zero,map_zero])
  intro x hx
  obtain ⟨z,rfl⟩ := (frameEmbedding_baseChange b).2.ge hx
  exact (eval_linearPullback A.mulVecLin z (geometric F)).symm.trans (by rw [pull,map_zero])

theorem rationalPart_baseSpace {K : Type} [Field K] {n : ℕ} (U : Submodule K (Vec K n)) :
    rationalPart (baseSpace U) = U := by
  apply Eq.symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · intro x hx
    change extendVec (algebraMap K (Alg K)) x ∈ baseSpace U
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  have rank := Submodule.finrank_mono (baseSpace_rationalPart_le (baseSpace U))
  simpa only [baseSpace_finrank] using rank

/-- Uniform finiteness for the rational lines on every geometrically
non-ruled cubic surface over any field of characteristic zero. -/
theorem nonruledRationalSurfaceLines_count : ∃ H : ℝ, 0 < H ∧ ∀ (K : Type) [Field K] [CharZero K]
    (F : Poly K 4), geoForm 3 F → ¬ruled (geometric F) → CardBound (surfaceLines F) H := by
  obtain ⟨H,hH,lines⟩ := nonruledSurfaceLines_count
  refine ⟨H,hH,?_⟩
  intro K _ _ F hf nr
  have count := lines (Alg K) _ (hf.1.map _) hf.2 nr
  have maps : (surfaceLines F).MapsTo baseSpace (surfaceLines (geometric F)) := fun U h ↦
    ⟨(baseSpace_finrank U).trans h.1,baseSpace_vanishesOn U F h.2⟩
  have inj : Function.Injective (baseSpace (k := K) (n := 4)) := fun U V eq ↦
    (rationalPart_baseSpace U).symm.trans ((congrArg rationalPart eq).trans (rationalPart_baseSpace V))
  exact ⟨Set.Finite.of_injOn maps inj.injOn count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn baseSpace maps inj.injOn count.1)).trans count.2⟩

/-- The classification of ruled cubic surfaces excludes a ruling on the geometric good surface. -/
theorem goodSurfaceLines_of_ruledGeometry (geometry : Claim.ruledSurfaceGeometry) : goodSurfaceLinesGeometry := by
  obtain ⟨H,hH,lines⟩ := nonruledRationalSurfaceLines_count
  intro K _ _
  refine ⟨H,hH,?_⟩
  intro F hf sing rank
  have geoRank : effective (geometric F) = 4 := (effective_baseChange (E := Alg K) F).symm ▸ rank
  have nr : ¬ruled (geometric F) := fun h ↦ (geometry (Alg K) _ (hf.1.map _) hf.2
    (affineDim_le_of_dimAtMost (d := 1) sing) h).ne geoRank
  exact ⟨nr,lines K F hf nr⟩

end DimensionGrowth
