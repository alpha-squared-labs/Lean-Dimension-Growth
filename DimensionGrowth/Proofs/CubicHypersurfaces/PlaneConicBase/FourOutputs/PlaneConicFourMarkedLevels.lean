/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveSingleTransform
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates

/-! The four-output system through a reduced plane conic in the count for a maximal linear
singular component. The complete five-output map has finite fibres off the marked plane.
Projection to the four chosen outputs has a one-dimensional kernel. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

/-- Every affine output level, including the zero level, has dimension at
most one on the complement of the marked plane. -/
theorem planeConicFour_markedLevels (M : NormalForms k 4 4)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J)
    (plane : ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) (w : Vec k 4) :
    dimAtMost {x | x∉J.range ∧ M.mapValue x=w} 1 := by
  obtain ⟨e,N,marked,injN,outputs⟩ := planeConic_markedProjection M J A inj plane
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj injN,finrank_fin_fun]
  have ker : finrank k N.mulVecLin.ker=1 := by
    have h := N.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at h
    omega
  let S := {x : Vec k 4 | x∉J.range ∧ M.mapValue x=w}
  let D : Chart k 4 := ⟨List.ofFn (fun i ↦ linearPullback e.toLinearMap (M.outputs i)-C (w i)),[X 0]⟩
  have inside (z : Vec k 4) : e z∈J.range ↔ z 0=0 := by
    constructor
    · rintro ⟨u,eq⟩
      have h := e.injective ((marked u).trans eq)
      exact (congrFun h 0).symm
    · intro zero
      exact ⟨Fin.tail z,(marked _).symm.trans (congrArg e (zero ▸ Fin.cons_self_tail z))⟩
  have chart : D.carrier=e.toLinearMap ⁻¹' S := by
    ext z
    change z∈D.carrier ↔ e z∉J.range ∧ M.mapValue (e z)=w
    rw [inside,and_comm]
    simp [D,Chart.carrier,sub_eq_zero,NormalForms.mapValue,funext_iff,eval_linearPullback,Fin.forall_fin_succ]
  let q : Poly k 4 := rename Fin.succ (flagFrameQuadric A)
  let P : Fin 5 → Poly k 4 := Fin.cons q (fun i ↦ X 0*X i)
  have pv (z : Vec k 4) (i : Fin 5) : eval z (P i)=planeConicFiveValues A z i := by
    cases i using Fin.cases with
    | zero =>
      change eval z q=quad A (Fin.tail z)
      simp only [q,eval_rename,flagFrameQuadric_eval]
      exact congrArg (quad A) (funext fun _ ↦ rfl)
    | succ j => simp [P,planeConicFiveValues]
  have dim := constructible_fibre_dimension D.carrier ⟨_,Chart.complexity_carrier D.exists_bound.choose_spec⟩ P
    (e:=0) (fun y ↦ dimAtMost_zero_of_finite ((planeConicFive_openFibre_finite A y).subset (fun z hz ↦ by
      have hs : z∈e.toLinearMap ⁻¹' S := chart ▸ hz.1
      exact ⟨fun h ↦ hs.1 ((inside z).mpr h),funext fun i ↦ (pv z i).symm.trans (hz.2 i)⟩)))
  have sub : ((fun z i ↦ eval z (P i)) '' D.carrier) ⊆ {y | N.mulVecLin y=w} := by
    rintro _ ⟨z,hz,rfl⟩
    have hs : z∈e.toLinearMap ⁻¹' S := chart ▸ hz
    change N*ᵥ(fun i ↦ eval z (P i))=w
    rw [show (fun i ↦ eval z (P i))=planeConicFiveValues A z from funext (pv z),←outputs]
    exact hs.2
  simp only [Nat.cast_zero,add_zero] at dim
  have le := dim.trans ((affineDim_mono sub).trans (affineDim_le_of_dimAtMost (affineLinearFibre_dimension N.mulVecLin w)))
  rw [ker,chart,affineDim_surjection_preimage _ e.surjective,LinearEquiv.ker] at le
  exact dimAtMost_of_affineDim_le S (by simpa using le)

open EllipticArtinSchreier

/-- Geometric endpoint orthogonality bounds the original single transform by O(q^5) on any bounded
endpoint open deleting the marked plane and any further conjugates. -/
theorem planeConicFour_markedSingleTransform (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3),
      LinearIndependent (Alg k) E.H → Function.Injective J →
      (∀ i,∃ c : Alg k,∀ x,eval (J x) (E.H i)=c*quad A x) →
      (∀ x∈E.normalOpen,x∉J.range) → complexity E.openSet b → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 → ‖E.original ψ 0 l false‖≤C*residueSize k^5 := by
  obtain ⟨p,C,positive,bound⟩ := orth (max 8 b)
  refine ⟨max 2 p,C,positive,?_⟩
  rintro k _ _ char E J A ind inj plane off size openSet ψ l nt
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have cx := size.enlarge (le_max_right 8 b)
  have levels (w : Vec (Alg k) 4) : dimAtMost {x | x∈E.normalOpen ∧ (endpointNormalForms E ind).mapValue x=w} 1 := by
    apply dimAtMost_subset _ (planeConicFour_markedLevels (endpointNormalForms E ind) J A inj plane w)
    exact fun x hx ↦ ⟨off x hx.1,hx.2⟩
  have incidence := singleEndpointIncidence_retainedFibres E ind levels size
  have dim := singleEndpoint_reduced_dimension E l 2 (incidence _)
  have ranks (i : ℕ) (hi : i>4) :=
    E.geometricRanks_reduced_above_dimension 0 l false ⟨_,cx⟩ base odd ι ψ dim (show 2*2 < i by omega)
  have est := bound k (by omega) 8 4 4 E (le_max_left ..) cx openSet ψ 0 l false 4 nt ranks
  norm_num [Real.rpow_natCast] at est
  exact est

end DimensionGrowth
