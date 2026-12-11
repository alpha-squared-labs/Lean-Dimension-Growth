/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.TernaryReducedPlaneDirection
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexBoundary
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic

/-! A tangent direction to both normal level constraints has an ordinary
cubic or quadratic restriction, apart from a linear exceptional locus. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

@[expose] def derivativeAt (C : Poly k n) (v : Vec k n) : Dual k (Vec k n) :=
  dotProductEquiv k (Fin n) (gradientAt C v)

omit [Fintype k] in
theorem derivativeAt_apply (C : Poly k n) (v u : Vec k n) : derivativeAt C v u=eval v (polar C u) := by
  rw [eval_polar_eq_dot_gradient]
  exact dotProduct_comm (gradientAt C v) u

theorem normal_cubic_direction (C : Poly k 4) (hom : C.IsHomogeneous 3)
    (sq : Squarefree (geometric (linearPullback (flagTailLift (k:=k) (b:=3)) C)))
    (large : 3<ringChar k) (size : 6<Fintype.card k) (ℓ : Dual k (Vec k 4)) :
    ∃ v : Vec k 4,v 0=0 ∧ ℓ v=0 ∧ (eval v C≠0 ∨ derivativeAt C v≠0) := by
  let J := flagTailLift (k:=k) (b:=3)
  let P := linearPullback J C
  obtain ⟨w,_,zero,one|⟨u,h⟩⟩ := ternaryReduced_planeDirection (homogeneous_linearPullback J hom) sq large size (ℓ.comp J)
  · exact ⟨J w,rfl,zero,Or.inl (by simpa only [eval_linearPullback] using one)⟩
  refine ⟨J w,rfl,zero,Or.inr fun eq ↦ h ?_⟩
  rw [polar_linearPullback,eval_linearPullback,←derivativeAt_apply,eq,LinearMap.zero_apply]

theorem normal_cubic_line [NeZero (2:k)] [NeZero (3:k)] {C : Poly k n} (hom : C.IsHomogeneous 3)
    (large : 3<ringChar k) (ψ : AddChar k ℂ) (nt : ψ≠1) (σ : k) (ns : σ≠0)
    (l v t : Vec k n) (regular : eval v C≠0 ∨ derivativeAt C v t≠0) :
    ‖∑ s : k,ψ (σ*eval (t+s • v) C+dot l (t+s • v))‖≤2*Real.sqrt (residueSize k) := by
  let a := σ*eval v C
  let b := σ*derivativeAt C v t
  let c := σ*eval t (polar C v)+dot l v
  let d := σ*eval t C+dot l t
  have value (s : k) : σ*eval (t+s • v) C+dot l (t+s • v)=cubicValue a b c d s := by
    have scale : polar C (s • v)=s • polar C v := (Fintype.linearCombination k (fun i ↦ pderiv i C)).map_smul s v
    rw [cubicResidue_addPolars hom,hom.eval_smul,scale,smul_eq_C_mul,map_mul,eval_C,(cubicPolar_homogeneous hom t).eval_smul]
    have eq (x y : Vec k n) : dot x y=x ⬝ᵥ y := rfl
    simp only [a,b,c,d,cubicValue,derivativeAt_apply,eq,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  simp_rw [value]
  by_cases na : a≠0
  · exact cubicCharacterSum_bound ψ nt (by omega) a b c d na
  have az : a=0 := not_ne_iff.mp na
  have base : eval v C=0 := (mul_eq_zero.mp az).resolve_left ns
  have nonzero : b≠0 := mul_ne_zero ns (regular.resolve_left (not_ne_iff.mpr base))
  have eq : (∑ s : k,ψ (cubicValue a b c d s))=(∑ s : k,ψ (b*s^2+c*s))*ψ d := by
    simp only [cubicValue,az,zero_mul,zero_add,AddChar.map_add_eq_mul,Finset.sum_mul]
  rw [eq,norm_mul,AddChar.norm_apply,mul_one,squareGaussian_norm ψ nt (by omega) b c nonzero]
  linarith [Real.sqrt_nonneg (residueSize k)]

end DimensionGrowth.QuadricFourNormal
