/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOrbit
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointReducedDimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The quarter-scale single transform in the count with a base line and isolated points on the original
eight-dimensional residue grid, including both possible base types. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

/-- Projection to the single scalar leaves finite fibres on the actual
intersection of the two orbit complements. -/
theorem finiteLevelIncidence {k : Type} [Field k] {n f t b : ℕ} (E : Endpoint k n f t)
    (M : NormalForms (Alg k) t f) (equations : E.H=M.outputs) (mask : complexity E.openSet b)
    (levels : ∀ y,{z∈E.normalOpen | M.mapValue z=y}.Finite) (v : Vec (Alg k) f) :
    dimAtMost (singleEndpointIncidence E v) 1 := by
  obtain ⟨c,complex⟩ := singleEndpointIncidence_complexity n f t b
  apply incidence_dimension_over_tail (d:=1) (e:=0) _ ⟨c,complex k E mask v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y (i : Fin f) := -(v i)/(a 0)
  apply dimAtMost_zero_of_finite ((levels y).subset ?_)
  rintro z ⟨nz,inside,eq⟩
  have h : front (Fin.append z a)=z := funext (Fin.append_left z a)
  have tail : Fin.append z a (Fin.last t)=a 0 := Fin.append_right z a 0
  rw [tail] at nz
  rw [h,tail,equations] at eq
  exact ⟨h ▸ inside,funext fun i ↦ (eq_div_iff nz).mpr ((mul_comm ..).trans (eq i))⟩

/-- Uniform O(q^4) for the original masked single transform, with all
residue conjugates retained in the description of its deleted hyperplanes. -/
theorem contractedSingleTransform (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) :
    ∃ (b p : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k → ∀ (F : Poly k 8),
    singularCodim F 3 → ∀ M : NormalForms (Alg k) 4 4,M.hasModel (geometric F) → M.genericallyFinite →
    ∀ (U : Submodule (Alg k) (Vec (Alg k) 4)),finrank (Alg k) U=2 → linearPoints U⊆M.base →
    (M.base \ linearPoints U).Finite → ∀ y≠0,2≤affineDim (M.fiber y) →
    ∃ (E : Endpoint k 8 4 4) (planes : Finset (Submodule (Alg k) (Vec (Alg k) 8))),E.F=F ∧ E.H=M.outputs ∧ E.G=M.residual ∧
      complexity E.openSet b ∧ complexity E.normalOpen b ∧ planes.card≤2*(3*2^8) ∧
      (∀ W∈planes,finrank (Alg k) W=7 ∧ geometricEndpointFreePlane E≤W) ∧
      (∀ z,z∈E.openSetᶜ ↔ ∃ W∈planes,z∈W) ∧ (∀ w,{z∈E.normalOpen | M.mapValue z=w}.Finite) ∧
      contractedMark M U E planes ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ l,‖singleFT ψ (centered F {x | geomGrid E.openSet x}) l‖≤C*residueSize k^4 := by
  obtain ⟨b,build⟩ := contractedEndpoint
  obtain ⟨p,C,pos,bound⟩ := orth (max 8 b)
  refine ⟨b,max 2 p,C,pos,?_⟩
  rintro k _ _ high F cod M ⟨L,sur,form⟩ gen U two line fin y ny surface
  let K := Alg k
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  have dims : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  obtain ⟨E,planes,ef,_,eh,eg,cx,nx,num,props,cover,levels,marked⟩ := build k F M e form cod gen U two line fin y ny surface
  refine ⟨E,planes,ef,eh,eg,cx,nx,num,props,cover,levels,marked,?_⟩
  intro ψ nt l
  have incidence := finiteLevelIncidence E M eh cx levels
  have dim := singleEndpoint_reduced_dimension E l 1 (incidence _)
  have big := cx.enlarge (le_max_right 8 b)
  have ranks (i : ℕ) (hi : i>2) :=
    E.geometricRanks_reduced_above_dimension 0 l false ⟨_,big⟩ base odd ι ψ dim (show 2*1 < i by omega)
  have est := bound k (by omega) 8 4 4 E (le_max_left ..) big (finiteSubspaceUnion_algebraic planes cover)
    ψ 0 l false 2 nt ranks
  norm_num [Real.rpow_natCast] at est
  simpa only [singleEndpoint_original_eq_centeredFT E ψ nt,ef] using est

end DimensionGrowth.LinePoint
