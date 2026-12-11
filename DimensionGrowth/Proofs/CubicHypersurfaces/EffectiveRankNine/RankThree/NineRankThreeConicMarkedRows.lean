/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeMarkedConicCases

/-! Complete original nonopposite rows for the remaining marked
conic on a descended tangent six-plane in nine effective variables. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicMarked_originalRows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      noCommonRadicalHyperplane (geometric F) A (baseSpace U) →
      transverseRadicalPolarKernel (geometric F) A (baseSpace U) → ¬transverseRadicalPolarKernel (geometric F) A (baseSpace H) →
      ¬hasSingularLinearSpace (geometric F) 5 →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨D,j,p,Dp,active⟩ := nineRankThree_conicActive_originalRows gauss projection
  obtain ⟨C,b,t,Cp,cubic⟩ := nineRankThree_conicCubic_originalRows gauss projection
  obtain ⟨E,m,s,Ep,silent⟩ := nineRankThree_conicSilent_originalRows gauss projection
  let K := max D (max C E)
  let n := max j (max b m)
  let q := max p (max t s)
  refine ⟨K,n,max q 3,Dp.trans (le_max_left ..),?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width nonzero reg conic marked noSpace O
  let W (ψ : AddChar k ℂ) (z : Vec k (9+9)) := if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
    scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  have take {a : ℕ} {d : ℝ} (dim : a≤n) (cap : d≤K) (data : admissibleOpen (baseSpace H) O a ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (W ψ) d a) :
      admissibleOpen (baseSpace H) O n ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (W ψ) K n := by
    obtain ⟨⟨cx,M,l,len,h,cut,stable⟩,rows⟩ := data
    exact ⟨⟨cx.enlarge dim,M,l,len.trans dim,h,cut,stable⟩,fun ψ nt ↦ ((rows ψ nt).enlarge dim).monoConstant cap⟩
  have high : q<ringChar k := (le_max_left ..).trans_lt char
  rcases nineRankThree_markedConic_cases ((le_max_right ..).trans_lt char) F hom eff H U A flag width conic marked with a|c|l|bad
  · exact take (le_max_left ..) (le_max_left ..) (active k ((le_max_left ..).trans_lt high) F hom eff H U A flag width nonzero reg a)
  · exact take ((le_max_left ..).trans (le_max_right ..)) ((le_max_left ..).trans (le_max_right ..))
      (cubic k (((le_max_left ..).trans (le_max_right ..)).trans_lt high) F hom eff H U A flag width nonzero reg c)
  · exact take ((le_max_right ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
      (silent k (((le_max_right ..).trans (le_max_right ..)).trans_lt high) F hom eff H U A flag width nonzero reg l)
  exact (noSpace bad).elim

end DimensionGrowth
