/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveProjectionEstimate
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveInduction

/-! The sole remaining curve estimate for the numerical part of `Claim.topDegreeTwists`
may be tested in the affine plane, with its second coordinate as phase. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- Bounded constructible plane curves, with finite geometric fibres for
the fixed second coordinate. -/
def TopTwistPlaneCurveProjection : Prop :=
  ∀ b : ℕ,∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ S : Set (Vec (Alg k) 2),complexity S b → topTwistGroundMask S → affineDim S=1 →
    (∀ y : Alg k,{x | x∈S ∧ x (Fin.last 1)=y}.Finite) → ∀ ψ : AddChar k ℂ,ψ≠1 →
    ‖topTwistMaskedSum S (X (Fin.last 1)) ψ‖≤C*Real.sqrt (residueSize k)

private theorem projection_image {K : Type} [Field K] {n : ℕ} (S : Set (Vec K (n+1))) (t : K) :
    ∃ P : Fin 2 → Poly K (n+1+0),(∀ i,(P i).totalDegree≤1) ∧
      curvePlaneProjection t '' S=parametrizedImage (a:=0) S P := by
  let A := linForm (fun i : Fin (n+1) ↦ t^i.val)
  let P : Fin 2 → Poly K (n+1+0) := ![A,X (Fin.last n)]
  refine ⟨P,?_,?_⟩
  · intro i
    fin_cases i
    · change A.totalDegree≤1
      have hom : A.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 (fun i _ ↦ isHomogeneous_C_mul_X _ _)
      exact hom.totalDegree_le
    change (X (Fin.last n) : Poly K (n+1)).totalDegree≤1
    simp
  · have value (x : Vec K (n+1)) (u : Vec K 0) :
        (fun i ↦ eval (Fin.append x u) (P i))=curvePlaneProjection t x := by
      have same : Fin.append x u=x := funext (Fin.append_left _ _)
      rw [same]
      ext i
      fin_cases i <;> simp [P,A,curvePlaneProjection,linForm,curveProjectionValue,mul_comm]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,0,value x 0⟩
    · rintro ⟨x,hx,u,eq⟩
      exact ⟨x,hx,(value x u).symm.trans eq⟩

private theorem projection_stable {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) (n+1)))
    (stable : topTwistGroundMask S) (t : k) :
    topTwistGroundMask (curvePlaneProjection (algebraMap k (Alg k) t) '' S) := by
  let J := curvePlaneProjection (n:=n) (algebraMap k (Alg k) t)
  have compat (σ : Alg k ≃ₐ[k] Alg k) (x) : extendVec σ.toRingHom (J x)=J (extendVec σ.toRingHom x) := by
    simpa only [J,show σ.toRingHom (algebraMap k (Alg k) t)=algebraMap k (Alg k) t from σ.commutes t] using
      curvePlaneProjection_map σ.toRingHom (algebraMap k (Alg k) t) x
  have maps (σ : Alg k ≃ₐ[k] Alg k) : Set.MapsTo (extendVec σ.toRingHom) (J '' S) (J '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(stable σ x).mpr hx,(compat σ x).symm⟩
  intro σ x
  refine ⟨fun h ↦ ?_,fun h ↦ maps σ h⟩
  have inv : extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x := funext fun i ↦ σ.symm_apply_apply _
  exact inv ▸ maps σ.symm h

private theorem projection_fibres {K : Type} [Field K] {n : ℕ} (S : Set (Vec K (n+1))) (t : K)
    (finite : ∀ y : K,{x | x∈S ∧ x (Fin.last n)=y}.Finite) :
    ∀ y : K,{x | x∈curvePlaneProjection t '' S ∧ x (Fin.last 1)=y}.Finite := by
  intro y
  apply ((finite y).image (curvePlaneProjection t)).subset
  rintro _ ⟨⟨x,hx,rfl⟩,eq⟩
  exact ⟨x,⟨hx,eq⟩,rfl⟩

private theorem projection_dimension {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (Vec K (n+1))) (t : K) (dim : affineDim S=1)
    (finite : ∀ y : K,{x | x∈S ∧ x (Fin.last n)=y}.Finite) :
    affineDim (curvePlaneProjection t '' S)=1 := by
  let U := curvePlaneProjection t '' S
  obtain ⟨P,_,image⟩ := projection_image S t
  have cap : affineDim U≤1 := by rw [show U=parametrizedImage (a:=0) S P from image];simpa [dim] using parametrizedImage_dimension S P
  by_contra ne
  have fU := fourPolar_finite_of_dimZero U (dropDimension U (d:=0) (by simpa using cap) (by simpa using ne))
  have levels := fU.image (fun y ↦ y (Fin.last 1))
  have finiteS : S.Finite := (levels.biUnion (fun y _ ↦ finite y)).subset (by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨x (Fin.last n),Set.mem_iUnion.mpr ⟨?_,hx,rfl⟩⟩
    exact ⟨curvePlaneProjection t x,Set.mem_image_of_mem _ hx,rfl⟩)
  have zero := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finiteS)
  rw [dim] at zero
  exact (by decide : ¬(1:WithBot ℕ∞)≤0) zero

theorem topTwist_finiteProjection_iff_plane :
    TopTwistFiniteCurveProjection ↔ TopTwistPlaneCurveProjection := by
  constructor
  · exact fun h ↦ h 1
  intro plane n b
  obtain ⟨D,approx⟩ := curveProjection_uniform_error n b
  obtain ⟨B,complex⟩ := parametrizedImage_complexity (n+1) 0 2 b 1
  obtain ⟨C,p,cp,estimate⟩ := plane B
  refine ⟨C+D,p,by positivity,?_⟩
  intro k _ _ prime S cx stable dim finite ψ nt
  obtain ⟨t,err⟩ := approx k S cx stable finite
  let z := algebraMap k (Alg k) t
  let U := curvePlaneProjection z '' S
  obtain ⟨P,low,eq⟩ := projection_image S z
  have cu : complexity U B := by change complexity (curvePlaneProjection z '' S) B;rw [eq];exact complex (Alg k) S P cx low
  have save := estimate k prime U cu (projection_stable S stable t) (projection_dimension S z dim finite)
    (projection_fibres S z finite) ψ nt
  have scale : 1≤Real.sqrt (residueSize k) := Real.one_le_sqrt.mpr (by unfold residueSize;exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos))
  calc
    _ ≤ ‖topTwistMaskedSum S (X (Fin.last n)) ψ-topTwistMaskedSum U (X (Fin.last 1)) ψ‖+
        ‖topTwistMaskedSum U (X (Fin.last 1)) ψ‖ := by
          simpa only [sub_add_cancel] using norm_add_le (topTwistMaskedSum S (X (Fin.last n)) ψ-topTwistMaskedSum U (X (Fin.last 1)) ψ) (topTwistMaskedSum U (X (Fin.last 1)) ψ)
    _ ≤ (D:ℝ)+C*Real.sqrt (residueSize k) := add_le_add (err ψ) save
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg D (α:=ℝ))]

theorem topDegreeTwists_of_planeCurveProjection (plane : TopTwistPlaneCurveProjection) : Claim.topDegreeTwists :=
  topDegreeTwists_of_finiteCurveProjection (topTwist_finiteProjection_iff_plane.mpr plane)

end DimensionGrowth
