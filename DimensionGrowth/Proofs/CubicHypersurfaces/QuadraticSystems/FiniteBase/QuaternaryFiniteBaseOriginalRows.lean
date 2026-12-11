/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The five nonopposite scalar rows after restoring all vertex
coordinates over the actual residue field. The full and translated
zero endpoints are retained even for a shift in the vertex. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quaternaryFiniteGroundFrame {k : Type} [Field k] {n : ℕ} (f : ℕ) (F : Poly k n) : Prop :=
  ∃ (A : Matrix (Fin (f+4)) (Fin n) k) (H : NormalForms k 4 f) (M : NormalForms (Alg k) 4 f),
    Function.Surjective A.mulVecLin ∧ F=normalFramePolynomial A H.outputs H.residual ∧
    (∀ i,M.outputs i=geometric (H.outputs i)) ∧ M.base.Finite ∧ M.genericallyFinite

private theorem normalFramePolynomial_eq_pullback {k : Type} [Field k] {n t f : ℕ}
    (A : Matrix (Fin (f+t)) (Fin n) k) (H : NormalForms k t f) :
    normalFramePolynomial A H.outputs H.residual=
      linearPullback A.mulVecLin (normalFramePolynomial 1 H.outputs H.residual) := by
  let φ := algebraMap k (Alg k)
  apply MvPolynomial.map_injective φ φ.injective
  rw [linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,normalFramePolynomial_map,normalFramePolynomial_map]
  apply MvPolynomial.funext
  intro x
  rw [eval_linearPullback,normalFramePolynomial_eval,normalFramePolynomial_eval,Matrix.map_one _ φ.map_zero φ.map_one,
    one_mulVec,mulVecLin_apply]

theorem quaternaryFiniteBase_originalRows (f n : ℕ) (lo : 4≤f) (hi : f≤10) (fit : f+4≤n)
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    let T := quotientFrequencyTable (n-(f+4)) (quaternaryFiniteBaseTable f)
    ∃ (b p : ℕ) (C : ℝ),0<C ∧ (∀ a∈T,(1+(1:ℝ)/5)*a.1-(1/5)*a.2≤(n:ℝ)-3-1/5) ∧
      ∀ (k : Type) [Field k] [Fintype k],p<ringChar k → ∀ (F : Poly k n),quaternaryFiniteGroundFrame f F →
        ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k (n+n) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) T b C := by
  intro T
  obtain ⟨C,d,p,pos,ordinary⟩ := quaternaryFiniteBase_nonoppositeRows f lo endpoint top
  obtain ⟨b,lift⟩ := scalarPiece_quotientRows (f+4) n d
  refine ⟨b,p,C,pos,quotientFrequency_fifthExponent fit _ (fun a ha ↦
    (quaternaryFiniteBaseTable_fifth f lo hi a ha).trans_eq (by push_cast;ring)),?_⟩
  rintro k _ _ high F ⟨A,H,M,onto,rfl,defn,base,gen⟩ ψ nt
  let G : Poly k (f+4) := normalFramePolynomial 1 H.outputs H.residual
  let e := splitEndpointCoordinates k f 4
  have form (a x) : eval (e.symm (a,x)) G=dot a (H.mapValue x)+eval x H.residual := by
    rw [show G=normalFramePolynomial 1 H.outputs H.residual from rfl,normalFramePolynomial_eval,one_mulVec]
    exact congrArg₂ (fun u z ↦ dot u (H.mapValue z)+eval z H.residual)
      (congrArg Prod.fst (e.apply_symm_apply (a,x))) (congrArg Prod.snd (e.apply_symm_apply (a,x)))
  have effectiveRows := ordinary k high G e H M base gen defn form ψ nt
  rw [normalFramePolynomial_eq_pullback A H]
  simpa only [Set.preimage_univ] using lift k A.mulVecLin onto ψ nt G Set.univ
    (fun _ _ a r ↦ a*r*(a+r)≠0) C _ pos.le effectiveRows

end DimensionGrowth
