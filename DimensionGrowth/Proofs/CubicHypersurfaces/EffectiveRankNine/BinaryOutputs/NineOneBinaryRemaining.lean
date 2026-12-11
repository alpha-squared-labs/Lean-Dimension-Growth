/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateRankFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineSharedRootLowSelectedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinarySmallVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinaryResidualVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryIndependentMixing
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryDependentMixing
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryTernaryOrdinaryNode
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible

/-! The remaining nine-variable local rows on non-descended flags,
including the single nonsingular binary-output case. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ninePositiveRows_proved {E₀ : EtaleData}
    (ratio : Claim.cubicRatio E₀) (trace : Claim.traceAndWeights E₀) (betti : Claim.uniformBetti E₀)
    (gauss : Claim.quadraticAndScalarSums) (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 := by
  apply (ninePositiveRows_iff_nondescendedFlags gauss twoMoment squareMoment projection).mpr
  obtain ⟨K₁,j₁,t₁,_,sharedLow⟩ := nineSharedRoot_lowSelectedOriginalRows projection
  obtain ⟨K₂,j₂,t₂,_,sharedFive⟩ := nineConjugateRankFive_originalRows projection
  obtain ⟨K₃,j₃,t₃,smallVertex⟩ := quadricOneBinary_nine_smallVertex_originalRows ratio trace betti projection
  let K := max K₁ (max K₂ K₃)
  let j := max j₁ (max j₂ (max 13 j₃))
  let t := max t₁ (max t₂ (max t₃ 7))
  refine ⟨K,j,t,?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low nonsplit
  let value (O : Set (Vec (Alg k) 9)) := fun z : Vec k (9+9) ↦
    if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  have take {O : Set (Vec (Alg k) 9)} {u : ℕ} {A₀ : ℝ}
      (depth : u≤j) (amp : A₀≤K) (adm : admissibleOpen (baseSpace H) O u) (rows : fitsFifth (value O) A₀ u) :
      ∃ V : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) V j ∧ fitsFifth (value V) K j := by
    obtain ⟨cx,W,mem,len,planes,cut,stable⟩ := adm
    exact ⟨O,⟨cx.enlarge depth,W,mem,len.trans depth,planes,cut,stable⟩,(rows.enlarge depth).monoConstant amp⟩
  have high : 7<ringChar k := (show 7≤t by simp [t,le_max_iff]).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (a : ℕ) (pa : 0<a) (cap : a≤7) : (a:k)≠0 := fun z ↦
    (cap.trans_lt high).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  rcases quadricNondescended_binaryAlternatives geo.1 cod flag width pos nonsplit with one | ⟨T,tensor,van⟩
  · have hess := resid.resolve_right (fun no ↦ no ⟨_,S,one,width⟩)
    obtain ⟨D,A',r,vertex,geomVertex,cap,_,_⟩ := quadricOneBinary_nine_residualVertexFlag geo.1 eff flag width one hess
    by_cases small : r≤2
    · have adm : admissibleOpen (baseSpace H) (quadricEndpointOpen (geometric F) A (baseSpace H) R) 13 :=
        quadricMarkedEndpointOpen_admissible geo.1 eff flag width none
      have rows := smallVertex k ((show t₃≤t by simp [t,le_max_iff]).trans_lt char) (by omega)
        F geo.1 eff H A _ S R flag width one D r vertex small ψ nt
      exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) (by
        obtain ⟨cx,W,mem,len,planes,cut,stable⟩ := adm
        exact ⟨cx.enlarge (le_max_left 13 j₃),W,mem,len.trans (le_max_left 13 j₃),planes,cut,stable⟩)
        (rows.enlarge (le_max_right 13 j₃))
    have three : r=3 := by omega
    subst r
    have hom := geo.1.map (algebraMap k (Alg k))
    have dim : finrank (Alg k) (S ⊓ sectionVertexSpace (geometric F) (baseSpace H) : Submodule (Alg k) _)=5 := by
      have w := (oneBinaryOutput_sectionVertex_of_odd hom one).2
      omega
    obtain ⟨p,off⟩ : ∃ p : Vec (Alg k) 9,p∉baseSpace H := by
      by_contra! all
      have eq : baseSpace H=⊤ := top_unique (fun p _ ↦ all p)
      have h := flag.2.2.1
      rw [eq,finrank_top,finrank_fin_fun] at h
      omega
    obtain ⟨a,ha,na,mixed⟩ := oneBinaryOutput_rankThree_dependentMixing hom one dim geomVertex hess p off
    obtain ⟨g,hg⟩ := oneBinaryOutput_dependentMixing_fullHessian hom ((effective_baseChange F).trans eff)
      one dim geomVertex off (geomVertex.1 ha) na mixed
    exact ((hess g).not_ge hg).elim
  by_cases five : R=5
  · subst R
    obtain ⟨adm,rows⟩ := sharedFive k ((show t₂≤t by simp [t,le_max_iff]).trans_lt char) (by omega)
      F geo.1 eff H A S flag width ⟨nonsplit,_,T,tensor,van⟩
    exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)
  obtain ⟨O,adm,rows⟩ := sharedLow k ((show t₁≤t by simp [t]).trans_lt char) geo.1 eff
    flag width tensor van nonsplit rank (by omega)
  exact take (by simp [j]) (by simp [K]) adm (rows ψ nt)

end DimensionGrowth
