/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointRadialCubicSums
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight

/-! The residual polynomial on the centre plane of `Claim.descendedSingularPlane` has total degree
at most three in its two plane coordinates and the scalar ratio. The
free nonzero scalar can therefore be summed over the original field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def baseLinePhasePlane (k : Type) [Field k] : Vec k 3 →ₗ[k] Vec k 2 :=
  LinearMap.funLeft k k (Fin.castAdd 1)

/-- The first endpoint of a centre on the base plane. -/
def baseLineEndpointLeft (p : Vec k 4) : Vec k 3 →ₗ[k] Vec k 4 :=
  (baseLineCoordinates k).comp (baseLinePhasePlane k) -
    (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 2).smulRight p

/-- The difference of translates is quadratic, so multiplying it by
the scalar ratio preserves the cubic degree bound. -/
def baseLineEndpointPhase (G : Poly k 4) (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6)
    (c : Vec k 6) : Poly k 3 :=
  let L := baseLineEndpointLeft p
  linearPullback L G + X 2 * linearPullback L (affineTranslate p G - G) +
    (X 2 * (1-X 2)) * functionalPolynomial (((dotProductEquiv k (Fin 6)) c).comp
      (Γ.comp (baseLinePhasePlane k)))

theorem baseLineEndpointPhase_degree (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6) (c : Vec k 6) :
    (baseLineEndpointPhase G p Γ c).totalDegree≤3 := by
  let D := affineTranslate p G-G
  have deg : D.totalDegree≤2 := by
    by_cases zero : G=0
    · simp [D,zero,affineTranslate]
    by_cases noDiff : D=0
    · simp [noDiff]
    have full := hom.totalDegree zero
    obtain ⟨df,top⟩ := affineTranslate_cubic_leading p G full
    have upper : D.totalDegree≤3 := (totalDegree_sub ..).trans (max_le df.le full.le)
    have nr : D.totalDegree≠3 := by
      intro topD
      apply leadingPart_ne_zero noDiff
      rw [topD,show D=_ from rfl,map_sub,top,sub_self]
    omega
  let L := baseLineEndpointLeft p
  have dx : (X (2:Fin 3) : Poly k 3).totalDegree=1 := by simp
  have ox : (1-X (2:Fin 3) : Poly k 3).totalDegree≤1 := (totalDegree_sub ..).trans (by simp)
  have dL := (linearPullback_totalDegree_le L G).trans hom.totalDegree_le
  have dD := (linearPullback_totalDegree_le L D).trans deg
  let l := (((dotProductEquiv k (Fin 6)) c).comp (Γ.comp (baseLinePhasePlane k)))
  have dr := (functionalPolynomial_hom l).totalDegree_le
  exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
    (max_le dL ((totalDegree_mul ..).trans (by dsimp only [L,D] at dD ⊢; omega))))
    ((totalDegree_mul ..).trans ((add_le_add ((totalDegree_mul ..).trans (add_le_add dx.le ox)) dr).trans (by decide))))

theorem baseLineEndpointPhase_eval (G : Poly k 4) (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6)
    (c : Vec k 6) (x : Vec k 3) :
    let z := baseLinePhasePlane k x
    let T := baseLineCoordinates k z
    let ρ := x 2
    eval x (baseLineEndpointPhase G p Γ c) =
      (1-ρ)*eval (T-ρ • p) G + ρ*eval (T+(1-ρ) • p) G + ρ*(1-ρ)*dot c (Γ z) := by
  intro z T ρ
  have left : baseLineEndpointLeft p x=T-ρ • p := rfl
  have shift : T-ρ • p+p=T+(1-ρ) • p := by rw [sub_smul,one_smul]; abel
  simp only [baseLineEndpointPhase,map_add,map_mul,eval_X,map_sub,map_one,
    eval_functionalPolynomial,LinearMap.comp_apply,eval_linearPullback,affineTranslate_eval,left,shift]
  change eval (T-ρ • p) G + ρ*(eval (T+(1-ρ) • p) G-eval (T-ρ • p) G) +
    ρ*(1-ρ)*dot c (Γ z)=_
  ring

/-- Bound for the original masked centre sum with a nonzero polynomial
phase. The leading constant is independent of the residue field and
all frame and equation coefficients. -/
theorem baseLineEndpointPhase_nonzeroSum [Fintype k] [DecidableEq k]
    (G : Poly k 4) (hom : G.IsHomogeneous 3) (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6)
    (c : Vec k 6) (l : Vec k 4) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (nonzero : baseLineEndpointPhase G p Γ c≠0) :
    ‖∑ x : Vec k 3, if baseLinePhasePlane k x≠0 ∧ x 2≠0 ∧ x 2≠1 then
      ψ (dot l (baseLineEndpointLeft p x)) *
        ∑ σ ∈ (Finset.univ : Finset k).erase 0,ψ (σ*eval x (baseLineEndpointPhase G p Γ c))
        else 0‖ ≤ 4*(Fintype.card k:ℝ)^3 := by
  let P := baseLineEndpointPhase G p Γ c
  let keep (x : Vec k 3) := baseLinePhasePlane k x≠0 ∧ x 2≠0 ∧ x 2≠1
  let W (x : Vec k 3) : ℂ := if keep x then ψ (dot l (baseLineEndpointLeft p x)) else 0
  have cap (x) : ‖W x‖≤1 := by dsimp only [W]; split_ifs <;> simp [AddChar.norm_apply]
  have sum := endpointRadialCubic_sum P nonzero (baseLineEndpointPhase_degree G hom p Γ c) ψ nontriv W cap
  simpa only [P,W,keep,ite_mul,zero_mul] using sum

end DimensionGrowth
