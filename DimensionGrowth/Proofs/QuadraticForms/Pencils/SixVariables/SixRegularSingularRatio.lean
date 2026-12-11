/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScaleRatio

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! Free-scale sums at a singular direction of the regular six-variable
pencil. Keep both determinant conditions in the original two normal
coordinates and apply the quartic ratio estimate on this same finite field. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem rayDeterminant (P : Pencil k 6) (reg : P.regular) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) : ∃ D : Poly k 2,D.IsHomogeneous 6 ∧ D≠0 ∧
      ∀ x y : k,eval ![x,y] D=(P.matrix (x • q+y • p)).det := by
  let L : Vec k 2 →ₗ[k] Vec k 2 := LinearMap.pi fun i ↦ dotProductEquiv k (Fin 2) ![q i,p i]
  let D := linearPullback L (pencilPolynomial P).det
  have val (x y : k) : eval ![x,y] D=(P.matrix (x • q+y • p)).det := by
    rw [eval_linearPullback,determinant_eval]
    congr 2
    funext i
    change (![q i,p i] : Vec k 2) ⬝ᵥ ![x,y] = _
    simp [dotProduct,Fin.sum_univ_two,mul_comm]
  refine ⟨D,homogeneous_linearPullback L (determinant_homogeneous P),?_,val⟩
  obtain ⟨s,unit⟩ := reg
  obtain ⟨x,y,rfl⟩ := Pencil.parameterCoordinates q p apart s
  exact fun zero ↦ unit (by rw [←val,zero,map_zero])

theorem singularRay_scaleRows (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k 6) (reg : P.regular) (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0)
    (U c a d l : k) (nu : U≠0) :
    let R := (P.matrix q).rank
    let S := movingEightScalePairSum ψ U c a d l (fun s ↦ (quadraticChar k s : ℂ)^R)
      (fun r x ↦ SixRegularPencil.endpointPair P p r (x • q))
    (c≠0 ∨ a≠0 ∨ l≠0 ∨ d≠0 ∨ Odd R → ‖S‖≤residueSize k*(18+3*Real.sqrt (residueSize k))) ∧
    (c=0 → a=0 → l=0 → d=0 → Even R → ‖S-(Fintype.card k:ℂ)*(Fintype.card k-1)‖≤residueSize k*18) := by
  exact Pencil.singularRay_scaleRows ψ nt odd P reg q p apart U c a d l nu

end DimensionGrowth.SixRegular
