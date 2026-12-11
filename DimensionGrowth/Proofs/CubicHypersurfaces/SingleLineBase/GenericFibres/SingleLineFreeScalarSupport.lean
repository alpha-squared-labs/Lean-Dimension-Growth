/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitBinaryResidual
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalPlaneZeroCentreSupports
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Joint support of a matched scalar on the four-normal frame. Its
source has the shift, one scale and four free frequency coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.RationalPlaneZeroCentre

theorem freeScalarSupport (f : ℕ) (pos : 1≤f) :
    ∃ B,∀ (k : Type) [Field k] (F : Poly k (f+4)) (_hom : F.IsHomogeneous 3)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)),
      ∃ S : Set (Vec (Alg k) ((f+4)+(f+4))),complexity S B ∧ codimAtLeast S (f-1) ∧
        ∀ (h l : Vec k (f+4)) (u : k), normalCovector e (l+u • gradientAt F h)=0 → geomGrid S (Fin.append h l) := by
  let n := f+4
  obtain ⟨B,images⟩ := imagePair (n+4) (n+n) (by dsimp [n];omega)
  refine ⟨B,?_⟩
  intro k _ F hom e
  let P := endpointDualCoordinates e
  let A := P.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k 4))
  let inc := Fin.castAdd 5 (n:=n)
  let par (j : Fin 5) := j.natAdd n
  let lin (i : Fin n) : Poly k (n+5) := ∑ j : Fin 4, C (A.toMatrix' i j)*X (par j.succ)
  let W (i : Fin n) : Poly k (n+5) := lin i-X (par 0)*rename inc (pderiv i F)
  let out : Fin (n+n) → Poly k (n+5) := Fin.append (fun i ↦ X (inc i)) W
  have freq (h : Vec k n) (u : k) (b : Vec k 4) (i : Fin n) :
      eval (Fin.append h (Fin.cons u b)) (W i)=(A b-u • gradientAt F h) i := by
    have src : Fin.append h (Fin.cons u b) ∘ inc=h := funext (Fin.append_left h (Fin.cons u b))
    have tail (j : Fin 5) : Fin.append h (Fin.cons u b) (par j)=(Fin.cons u b : Vec k 5) j :=
      Fin.append_right h (Fin.cons u b) j
    have linval : eval (Fin.append h (Fin.cons u b)) (lin i)=A b i := by
      rw [←LinearMap.toMatrix'_mulVec A b]
      simp only [lin,map_sum,map_mul,eval_C,eval_X,tail,Fin.cons_succ,Matrix.mulVec,dotProduct]
    simp [W,linval,tail,eval_rename,src,gradientAt]
  have dw (i : Fin n) : (W i).totalDegree≤3 := by
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun j _ ↦ (isHomogeneous_C_mul_X _ _).totalDegree_le.trans (by decide)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le ..).trans (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
  have dout (i) : (out i).totalDegree≤4 := by
    cases i using Fin.addCases (m:=n) (n:=n) with
    | left i => simp [out]
    | right i => exact (show out (i.natAdd n)=W i from Fin.append_right ..) ▸ (dw i).trans (by decide)
  let cut : Poly k (n+5) := 1
  obtain ⟨S,_,sc,sd,_,_,record⟩ := images k cut out one_ne_zero (by simp [cut]) dout
  refine ⟨S,sc,?_,?_⟩
  · simpa only [show n+n-(n+4+1)=f-1 by dsimp [n];omega] using sd
  intro h l u zero
  let v := l+u • gradientAt F h
  let b := (P v).2
  have first : (P v).1=0 := zero
  have av : A b=v := by
    apply P.injective
    change P (P.symm (0,b))=P v
    rw [P.apply_symm_apply]
    exact Prod.ext first.symm rfl
  have recov : A b-u • gradientAt F h=l := by rw [av];exact add_sub_cancel_right .. 
  have raw := record (Fin.append (m:=n) (n:=5) h (Fin.cons u b))
  have outval : (fun i ↦ eval (Fin.append h (Fin.cons u b)) (out i))=Fin.append (m:=n) (n:=n) h l := by
    funext i
    cases i using Fin.addCases (m:=n) (n:=n) with
    | left i => simp [out,inc]
    | right i => simpa only [out,Fin.append_right,freq] using congrFun recov i
  exact outval ▸ raw.1

end DimensionGrowth.RationalPlaneZeroCentre
