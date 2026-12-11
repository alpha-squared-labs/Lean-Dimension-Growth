/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoGeometricRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame

/-! The original residue-field transform on the mixed rank-two branch of
the single-line count with surface image, with the whole quadratic presentation allowed over its algebraic
closure. Reframing transports the open but preserves the original subset in
eight-space, the original cubic and all ground-field Fourier variables. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling

/-- The four nonopposite rows in the original coordinates, including
zero displacement, for any bounded descended open avoiding the zero output
at both endpoints. The base change hypothesis compares ranks on the same
geometric fibres for the given original-field additive character. -/
theorem rankTwo_geometricOriginalRows (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H),
        RankTwoModel (endpointNormalForms E ind) →
        (∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) →
        complexity E.openSet a → algebraicSet E.openSetᶜ → ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true)
          [(7/2,0),(4,2),(9/2,4),(5,6)] d C := by
  obtain ⟨c,d,p,pos,bound⟩ := geometricNonoppositeRows H hEndpointOrthogonality fourier fibre a
  refine ⟨c,d,max p 2,pos,?_⟩
  intro k _ _ high E ind D keep cx closed ψ nt
  let K := Alg k
  have two : ringChar k≠2 := ne_of_gt ((le_max_right ..).trans_lt high)
  let _ : NeZero (2:K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero two)⟩
  let M := endpointNormalForms E ind
  obtain ⟨J,form⟩ := D.standardFrame
  let G := linearPullback J.symm.toLinearMap E.G
  have hg := homogeneous_linearPullback J.symm.toLinearMap E.cubic
  let B := rankTwoNormal G hg
  let U := cotranspose D.output.symm
  let frame := E.frame.trans (U.prodCongr J)
  let A : Endpoint k 8 4 4 := {
    F := E.F
    openSet := E.openSet
    normalOpen := J.symm ⁻¹' E.normalOpen
    frame := frame
    H := B.outputs
    quad := B.quadratic
    G := G
    cubic := hg
    open_eq x := by change x∈E.openSet ↔ J.symm (J (E.frame x).2)∈E.normalOpen;rw [J.symm_apply_apply,E.open_eq]
    descent := E.descent
    eqn x := by
      let z := (E.frame x).2
      let v := (E.frame x).1
      have values : B.mapValue (J z)=D.output (M.mapValue z) := (funext (rankTwoForms_eval (J z))).trans (form z).symm
      change eval x (geometric E.F)=dot (U v) (B.mapValue (J z))+eval (J z) G
      rw [values,cotranspose_dot,D.output.symm_apply_apply,eval_linearPullback]
      rw [show J.symm.toLinearMap (J z)=z from J.symm_apply_apply _]
      exact E.eqn x }
  let N := rankTwoNormal (0 : Poly k 4) (isHomogeneous_zero ..)
  have over (i) : A.H i=geometric (N.outputs i) := by fin_cases i <;> simp [A,B,N,rankTwoNormal,rankTwoForms,geometric]
  have mask (x : Vec K 4) (hx : x∈A.normalOpen) : (endpointNormalForms A B.independent).mapValue x≠0 := by
    have f := form (J.symm x)
    rw [J.apply_symm_apply] at f
    change (fun i ↦ eval x (rankTwoForms K i))≠0
    rw [funext (rankTwoForms_eval x),←f,D.output.map_ne_zero_iff]
    exact keep _ hx
  rw [←ExceptionalFour.traceTable_values]
  exact bound k ((le_max_left ..).trans_lt high) A B.independent N over (rankTwoNormal_model G hg) mask cx closed ψ nt

end DimensionGrowth.SingleLineOrdinaryRuling
