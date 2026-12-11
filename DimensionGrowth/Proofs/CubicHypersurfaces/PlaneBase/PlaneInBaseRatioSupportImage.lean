/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Dimension and complexity of the original `Claim.planeInBase` support lifted from an
`Claim.cubicRatio` stratum. Eight shifts and one cube scale are free. The inverse of
the marked shift belongs to the graph of one nonzero equation. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Images of the inverse-graph chart times an `Claim.cubicRatio` stratum and one
free scalar have codimension at least 7-r in the original 16 coordinates. -/
theorem ratioSupportImage (n m b : ℕ) (room : 0<n) :
    ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (r : ℕ), r≤n-1 →
      ∀ (S : Set (Vec k (m+1))), complexity S b → dimAtMost S r →
      ∀ (P : Poly k (n+1)), P≠0 → P.totalDegree≤2 →
      ∀ (F : Fin (n+n) → Poly k (((n+1)+(m+1))+1)), (∀ i,(F i).totalDegree≤8) →
      ∃ A : Set (Vec k (n+n)),complexity A B ∧ codimAtLeast A (n-1-r) ∧
        ∀ (h : Vec k (n+1)) (l : Vec k (m+1)) (s : Vec k 1),
          eval h P=0 → l∈S → (fun i ↦ eval (Fin.append (Fin.append h l) s) (F i))∈A := by
  let c := (n+1)+(m+1)+((n+1)+2+1)
  let e := (n+1)+(m+1)+b
  obtain ⟨B,images⟩ := parametrizedImage_complexity ((n+1)+(m+1)) 1 (n+n) (c+e+c*e) 8
  refine ⟨B,?_⟩
  intro k _ _ r cap S cx dim P nz deg F degrees
  let U : Chart k (n+1) := ⟨[P],[]⟩
  have first : complexity U.carrier ((n+1)+2+1) := Chart.complexity_carrier (b:=2) (by simp [U,Chart.bounded,deg])
  let L := LinearMap.funLeft k k (Fin.castAdd (m+1) : Fin (n+1) → Fin ((n+1)+(m+1)))
  let M := LinearMap.funLeft k k (Fin.natAdd (n+1) : Fin (m+1) → Fin ((n+1)+(m+1)))
  let V := (L ⁻¹' U.carrier) ∩ (M ⁻¹' S)
  have present := (complexity_linearPullback L first).inter (complexity_linearPullback M cx)
  have sub (l : Vec k (m+1)) : {h | Fin.append h l∈V} ⊆ {h | eval h P=0} := by
    intro h hv
    have first := hv.1
    have same : L (Fin.append h l)=h := funext (Fin.append_left h l)
    change L (Fin.append h l)∈U.carrier at first
    simpa [same,U,Chart.carrier] using first
  have small := incidence_dimension_over_tail (d:=r) (e:=n) V ⟨_,present⟩ S dim
    (fun _ hz ↦ hz.2) (fun l ↦ dimAtMost_subset (sub l) (hypersurface_dimAtMost nz))
  refine ⟨parametrizedImage V F,images k V F present degrees,Or.inr ⟨by omega,?_⟩,?_⟩
  · have li := parametrizedImage_dimension V F
    have le := add_le_add_left (affineDim_le_of_dimAtMost small) (1:WithBot ℕ∞)
    have ar : (n+n)-(n-1-r)=r+n+1 := by omega
    rw [ar]
    exact li.trans (by simpa only [Nat.cast_add,Nat.cast_one] using le)
  · intro h l s eq mem
    refine ⟨Fin.append h l,⟨?_,?_⟩,s,rfl⟩
    · change L (Fin.append h l)∈U.carrier
      rw [show L (Fin.append h l)=h from funext (Fin.append_left h l)]
      simpa [U,Chart.carrier] using eq
    · change M (Fin.append h l)∈S
      rwa [show M (Fin.append h l)=l from funext (Fin.append_right h l)]

theorem planeBase_ratioSupportImage (m b : ℕ) :
    ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (r : ℕ), r≤7 →
      ∀ (S : Set (Vec k (m+1))), complexity S b → dimAtMost S r →
      ∀ (P : Poly k 9), P≠0 → P.totalDegree≤2 →
      ∀ (F : Fin 16 → Poly k ((9+(m+1))+1)), (∀ i,(F i).totalDegree≤8) →
      ∃ A : Set (Vec k 16),complexity A B ∧ codimAtLeast A (7-r) ∧
        ∀ (h : Vec k 9) (l : Vec k (m+1)) (s : Vec k 1),
          eval h P=0 → l∈S → (fun i ↦ eval (Fin.append (Fin.append h l) s) (F i))∈A :=
  ratioSupportImage 8 m b (by decide)

end DimensionGrowth
