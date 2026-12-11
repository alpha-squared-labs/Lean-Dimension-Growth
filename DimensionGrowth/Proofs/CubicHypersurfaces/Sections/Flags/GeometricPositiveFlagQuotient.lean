/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotientSaturation
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Algebra.CharP.Algebra

/-! Geometric positive flags and section vertices for the original
ground-field quotient. The hyperplane is extended from the ground
field before its geometric polars and maximal components are tested. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

theorem geometricQuotient_surjective (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) :
    Function.Surjective (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin := by
  let ι := algebraMap k (Alg k)
  have org : Function.Surjective L.toMatrix'.mulVec := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,L.toMatrix'_mulVec x⟩
  obtain ⟨J,id⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp org
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨J.map ι,by rw [←Matrix.map_mul,id,Matrix.map_one _ ι.map_zero ι.map_one]⟩

theorem geometricQuotient_extendVec (L : Vec k n →ₗ[k] Vec k m) (x : Vec k n) :
    (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin (extendVec (algebraMap k (Alg k)) x) =
      extendVec (algebraMap k (Alg k)) (L x) := by
  let ι := algebraMap k (Alg k)
  funext i
  exact (ι.map_mulVec L.toMatrix' x i).symm.trans (congrArg (fun v : Vec k m ↦ ι (v i)) (L.toMatrix'_mulVec x))

theorem baseSpace_quotientComap (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (H : Submodule k (Vec k m)) :
    baseSpace (H.comap L)=(baseSpace H).comap (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin := by
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  change Function.Surjective P at sur
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change P (extendVec (algebraMap k (Alg k)) x)∈baseSpace H
    rw [show P (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
    exact Submodule.subset_span ⟨L x,hx,rfl⟩
  · change finrank (Alg k) ((baseSpace H).comap P) ≤ finrank (Alg k) (baseSpace (H.comap L))
    have raw := quotientComap_finrank L onto H
    have geom := quotientComap_finrank P sur (baseSpace H)
    have rk := L.finrank_range_add_finrank_ker
    have rp := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rp
    change m+finrank k L.ker=n at rk
    change m+finrank (Alg k) P.ker=n at rp
    have kernels := Nat.add_left_cancel (rp.trans rk.symm)
    exact (geom.symm.trans ((congrArg₂ Nat.add (baseSpace_finrank H) kernels).trans
      (raw.trans (baseSpace_finrank (H.comap L)).symm))).le

/-- Containment of all maximal geometric singular components is preserved
in both directions on the *same* quotient hyperplane. -/
theorem maximalComponents_surjectiveQuotient_iff [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (G : Poly k m) (H : Submodule k (Vec k m)) :
    (∀ W,maxSingularComponent (linearPullback L G) W → W ⊆ (H.comap L : Set (Vec k n))) ↔
      ∀ Z,maxSingularComponent G Z → Z ⊆ (H : Set (Vec k m)) := by
  constructor
  · intro all Z top y hy
    obtain ⟨x,rfl⟩ := onto y
    exact all (L ⁻¹' Z) (maxSingularComponent_pullback L onto G top) (show x∈L ⁻¹' Z from hy)
  · intro all W top x hx
    exact all (L '' W) (maxSingularComponent_image L onto G top).1 ⟨x,hx,rfl⟩

/-- The complete transfer needed on a residue quotient. Its only
singularity hypothesis is the codimension measured on the original
cubic. The transverse flag span itself need not be rational. -/
theorem geometricPositiveFlag_surjectiveQuotient [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m}
    (eq : F=linearPullback L G) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (H : Submodule k (Vec k m)) :
    let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    sectionVertexSpace (geometric F) (baseSpace (H.comap L))=
        (sectionVertexSpace (geometric G) (baseSpace H)).comap P ∧
      (positiveBinaryFlag (geometric F) (baseSpace (H.comap L)) ↔ positiveBinaryFlag (geometric G) (baseSpace H)) ∧
      ((∀ W,maxSingularComponent (geometric F) W → W ⊆ (baseSpace (H.comap L) : Set _)) ↔
        ∀ Z,maxSingularComponent (geometric G) Z → Z ⊆ (baseSpace H : Set _)) := by
  intro P
  obtain ⟨d,dimension,size⟩ := cod
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have sur := geometricQuotient_surjective L onto
  have model : (linearPullback P (geometric G)).IsHomogeneous 3 := ground ▸ hom.map _
  rw [ground] at dimension ⊢
  rw [baseSpace_quotientComap L onto H]
  exact ⟨sectionVertexSpace_surjectivePullback P sur _ _,positiveBinaryFlag_surjectiveQuotient_iff P sur _ _
    model (by omega) dimension,maximalComponents_surjectiveQuotient_iff P sur _ _⟩

/-- Membership of an actual residue displacement in the geometric
section vertex is tested by its original image in the quotient. -/
theorem geomGrid_sectionVertex_surjectiveQuotient (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m} (eq : F=linearPullback L G)
    (H : Submodule k (Vec k m)) (v : Vec k n) :
    geomGrid (sectionVertex (geometric F) (baseSpace (H.comap L))) v ↔
      geomGrid (sectionVertex (geometric G) (baseSpace H)) (L v) := by
  let ι := algebraMap k (Alg k)
  let P := (L.toMatrix'.map ι).mulVecLin
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  change extendVec ι v∈sectionVertexSpace (geometric F) (baseSpace (H.comap L)) ↔
    extendVec ι (L v)∈sectionVertexSpace (geometric G) (baseSpace H)
  rw [ground,baseSpace_quotientComap L onto H,sectionVertexSpace_surjectivePullback P
    (geometricQuotient_surjective L onto),Submodule.mem_comap,geometricQuotient_extendVec L v]

/-- If the chosen positive hyperplane was supplied upstairs, its actual
ground-field image is the required quotient hyperplane. Its inverse
image is the original ground-field hyperplane. -/
theorem positiveFlag_originalHyperplaneQuotient [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m}
    (eq : F=linearPullback L G) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (H : Submodule k (Vec k n)) (pos : positiveBinaryFlag (geometric F) (baseSpace H)) :
    H=(H.map L).comap L ∧ positiveBinaryFlag (geometric G) (baseSpace (H.map L)) := by
  let ι := algebraMap k (Alg k)
  let P := (L.toMatrix'.map ι).mulVecLin
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  obtain ⟨d,dimension,size⟩ := (show singularCodim F 3 from cod)
  obtain ⟨A,S,R,flag,width,_,_⟩ := (show positiveBinaryFlag (geometric F) (baseSpace H) from pos)
  have model : (linearPullback P (geometric G)).IsHomogeneous 3 := ground ▸ hom.map _
  rw [ground] at flag dimension
  have kernel := (normalFlag_quotientKernel_le_span P (geometric G) model flag (by omega) dimension).trans flag.2.1
  have original : L.ker≤H := by
    intro x hx
    have mark : extendVec ι x∈P.ker := LinearMap.mem_ker.mpr (by
      rw [show P (extendVec ι x)=_ from geometricQuotient_extendVec L x,LinearMap.mem_ker.mp hx]
      exact funext fun _ ↦ ι.map_zero)
    exact (rationalPart_baseSpace H) ▸ (show x∈rationalPart (baseSpace H) from kernel mark)
  have saturated : H=(H.map L).comap L := by
    apply le_antisymm (Submodule.le_comap_map L H)
    rintro x ⟨v,hv,e⟩
    have diff : x-v∈L.ker := LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])
    simpa only [sub_add_cancel] using H.add_mem (original diff) hv
  have iff := (geometricPositiveFlag_surjectiveQuotient L onto eq hom cod (H.map L)).2.1
  exact ⟨saturated,iff.mp (saturated ▸ pos)⟩

end DimensionGrowth
