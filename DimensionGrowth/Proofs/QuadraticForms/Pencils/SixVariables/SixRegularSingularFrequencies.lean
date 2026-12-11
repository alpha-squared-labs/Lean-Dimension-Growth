/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeFrequencyDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The two frequency conditions at a rank-four singular ray, after both
scales have remained free. The cone lives in the original six frequencies
and the transverse hyperplane in the two original normal frequencies. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- Here b is a preimage of the pencil's quadratic twist. -/
@[expose] def flatRayFrequencies (A : Mat k 6) (q : Vec k 2) (b : Vec k 6) : Set (Vec k 8) :=
  {w | front (n:=2) w∈oppositeDualZero A ∧ dot (back (m:=6) w) q=dot b (front (n:=2) w)/2}

/-- A rank-four tangent block leaves four dimensions among the eight actual
frequencies when the linear and reciprocal scale coefficients vanish. -/
theorem flatRayFrequencies_rankFour [IsAlgClosed k] [NeZero (2:k)] (A : Mat k 6) (sym : A.IsSymm)
    (rank : A.rank=4) (q : Vec k 2) (nq : q≠0) (b : Vec k 6) :
    complexity (flatRayFrequencies A q b) 275 ∧ codimAtLeast (flatRayFrequencies A q b) 4 := by
  let V : Vec k 8 →ₗ[k] Vec k 6 := LinearMap.funLeft k k (Fin.castAdd 2)
  let L : Vec k 8 →ₗ[k] Vec k 2 := LinearMap.funLeft k k (Fin.natAdd 6)
  have positive : 0<A.rank := by omega
  obtain ⟨Q,hom,valQ,_⟩ := oppositeDualZero_polynomial A sym positive
  let eqn := linearPullback L (linForm q) - C (2:k)⁻¹*linearPullback V (linForm b)
  let U : Chart k 8 := ⟨[linearPullback V Q,eqn],[]⟩
  have linear {n : ℕ} (v : Vec k n) : (linForm v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have he : eqn.IsHomogeneous 1 := (homogeneous_linearPullback L (linear q)).sub
    ((homogeneous_linearPullback V (linear b)).C_mul _)
  have hu : U.bounded 2 := by
    simp [U,Chart.bounded,(homogeneous_linearPullback V hom).totalDegree_le,he.totalDegree_le.trans (by decide : 1≤2)]
  have ev {n : ℕ} (v x : Vec k n) : eval x (linForm v)=dot v x := by simp [linForm,dot]
  have equation (w : Vec k 8) : eval w eqn=0 ↔ dot (back (m:=6) w) q=dot b (front (n:=2) w)/2 := by
    rw [show eqn=_ from rfl,map_sub,map_mul,eval_C,eval_linearPullback,eval_linearPullback,ev,ev,sub_eq_zero]
    change q ⬝ᵥ back (m:=6) w = _ ↔ _
    rw [dotProduct_comm q,div_eq_inv_mul]; rfl
  have support : flatRayFrequencies A q b = (V ⁻¹' (A.mulVecLin.range : Set _)) ∩ U.carrier := by
    ext w
    change (front (n:=2) w∈oppositeDualZero A ∧ _) ↔ V w∈A.mulVecLin.range ∧ w∈U.carrier
    have chart : w∈U.carrier ↔ eval (V w) Q=0 ∧ eval w eqn=0 := by simp [U,Chart.carrier,eval_linearPullback]
    rw [chart,equation]
    constructor
    · rintro ⟨⟨y,hy,zero⟩,line⟩
      exact ⟨⟨y,hy⟩,by rw [show V w=A *ᵥ y from hy.symm,valQ,zero],line⟩
    · rintro ⟨⟨y,hy⟩,zero,line⟩
      exact ⟨⟨y,hy,(valQ y).symm.trans ((congrArg (fun v ↦ eval v Q) hy).trans zero)⟩,line⟩
  have cx : complexity (flatRayFrequencies A q b) 275 := support ▸
    (complexity_linearPullback V (quadricZeroCentre_linearSpace_complexity A.mulVecLin.range)).inter (Chart.complexity_carrier hu)
  refine ⟨cx,Or.inr ⟨by decide,?_⟩⟩
  have base : dimAtMost (oppositeDualZero A) 3 := by simpa [rank] using oppositeDualZero_dimension A sym positive
  apply affineDim_le_of_dimAtMost (d:=4)
  apply incidence_dimension_over_head (m:=6) (n:=2) (a:=3) (d:=1) (flatRayFrequencies A q b) cx
    (oppositeDualZero A) base (fun _ h ↦ h.1)
  intro v
  let f := linForm q-C (dot b v/2)
  have nf : f≠0 := by
    intro zero
    apply nq
    funext i
    have d := congrArg (pderiv i) zero
    simpa [f,pderiv_linForm] using d
  apply dimAtMost_subset (T:={x | eval x f=0}) _ (hypersurface_dimAtMost nf)
  intro l hl
  have value := hl.2
  have bv : back (m:=6) (Fin.append v l)=l := funext fun i ↦ Fin.append_right _ _ i
  have fv : front (n:=2) (Fin.append v l)=v := funext fun i ↦ Fin.append_left _ _ i
  rw [bv,fv] at value
  change eval l f=0
  rw [show f=_ from rfl,map_sub,eval_C,ev,sub_eq_zero]
  exact (dotProduct_comm q l).trans value

end DimensionGrowth.SixRegular
