/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The masked single-scalar transform in the count for four normal variables with
positive-dimensional base, for the five quadrics through a plane conic. The finite fibres on the
original open give the diagonal exponent for every residual cubic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]
local notation "Ω" => Alg k

/-- On the complement of the marked plane, the four products with its
linear equation determine a point up to common sign, in every field. -/
theorem planeConicFive_openFibre_eq_or_neg (A : Mat k 3) {x y : Vec k 4}
    (hx : x 0 ≠ 0) (eq : planeConicFiveValues A x = planeConicFiveValues A y) :
    x = y ∨ x = -y := by
  have prod (i : Fin 4) : x 0*x i = y 0*y i := congrFun eq i.succ
  have squares : (x 0)^2 = (y 0)^2 := by simpa only [pow_two] using prod 0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with pos | neg
  · exact Or.inl (funext fun i ↦ mul_left_cancel₀ hx ((prod i).trans (congrArg (·*y i) pos.symm)))
  · refine Or.inr (funext fun i ↦ mul_left_cancel₀ hx ?_)
    change x 0*x i = x 0*(-y i)
    rw [prod,neg,neg_mul_neg]

/-- Each geometric output level on the marked open contains at most two points. -/
theorem planeConicFive_openFibre_finite (A : Mat k 3) (w : Vec k 5) :
    {x : Vec k 4 | x 0≠0 ∧ planeConicFiveValues A x=w}.Finite := by
  let S := {x : Vec k 4 | x 0≠0 ∧ planeConicFiveValues A x=w}
  rcases S.eq_empty_or_nonempty with empty | ⟨y,hy⟩
  · change S.Finite
    rw [empty]; exact Set.finite_empty
  · apply (Set.toFinite ({y,-y} : Set (Vec k 4))).subset
    intro x hx
    simpa using planeConicFive_openFibre_eq_or_neg A hx.1 (hx.2.trans hy.2.symm)

/-- Over the scalar line all fibres of the actual masked incidence
are finite. The normal coordinates and the conic may be geometric. -/
theorem planeConicFive_singleIncidence_dimension {n b : ℕ} (E : Endpoint k n 5 4)
    (A : Mat Ω 3) (outputs : ∀ x, (fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (openMask : ∀ x∈E.normalOpen, x 0≠0) (size : complexity E.openSet b) (v : Vec Ω 5) :
    dimAtMost (singleEndpointIncidence E v) 1 := by
  obtain ⟨B,bounded⟩ := singleEndpointIncidence_complexity n 5 4 b
  apply incidence_dimension_over_tail (d:=1) (e:=0) _ ⟨B,bounded k E size v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  apply dimAtMost_zero_of_finite
  apply (planeConicFive_openFibre_finite A (fun i ↦ -(v i)/(a 0))).subset
  intro x hx
  obtain ⟨nz,on,eq⟩ := hx
  have head : front (Fin.append x a)=x := funext (Fin.append_left x a)
  have last : Fin.append x a (Fin.last 4)=a 0 := Fin.append_right x a 0
  rw [head] at on
  rw [head,last] at eq
  rw [last] at nz
  refine ⟨openMask x on,funext fun i ↦ ?_⟩
  rw [←outputs]
  exact (eq_div_iff nz).mpr ((mul_comm ..).trans (eq i))

/-- The retained hyperplane complement is Zariski open in the original coordinates. -/
theorem planeConicFive_markedComplement {n : ℕ} (E : Endpoint k n 5 4)
    (mask : E.normalOpen={x | x 0≠0}) : algebraicSet E.openSetᶜ := by
  let N := (LinearMap.snd Ω (Vec Ω 5) (Vec Ω 4)).comp E.frame.toLinearMap
  let y := (LinearMap.proj (R:=Ω) (φ:=fun _ : Fin 4 ↦ Ω) 0).comp N
  have ker : E.openSetᶜ=(y.ker : Set (Vec Ω n)) := by
    ext x
    change x ∉ E.openSet ↔ (E.frame x).2 0=0
    rw [E.open_eq,mask]
    exact not_not
  rw [ker]
  exact subspace_zeroLocus _

open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The numbered `Claim.nonsplitOrthogonality` gives the single-scalar bound on the marked open of
the count for four normal variables with positive-dimensional base. -/
theorem planeConicFive_singleTransform (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3),
      (∀ x, (fun i ↦ eval x (E.H i))=planeConicFiveValues A x) →
      E.normalOpen={x | x 0≠0} → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (l : Vec k 9), ψ≠1 →
        ‖E.original ψ 0 l false‖ ≤ C*residueSize k^5 := by
  obtain ⟨p,C,positive,bound⟩ := orth (max 9 b)
  refine ⟨max 2 p,C,positive,?_⟩
  intro k _ _ good E A outputs mask size ψ l nt
  have odd : ringChar k ≠ 2 := by omega
  have cx := size.enlarge (le_max_right 9 b)
  have dim := singleEndpoint_reduced_dimension E l 1
    (planeConicFive_singleIncidence_dimension E A outputs (fun x hx ↦ by rwa [mask] at hx) size _)
  have ranks (i : ℕ) (hi : i>2) := E.geometricRanks_reduced_above_dimension 0 l false ⟨_,cx⟩ base odd ι ψ dim (by omega)
  have est := bound k (by omega) 9 5 4 E (le_max_left ..) cx
    (planeConicFive_markedComplement E mask) ψ 0 l false 2 nt ranks
  norm_num [Real.rpow_natCast] at est
  exact est

end DimensionGrowth
