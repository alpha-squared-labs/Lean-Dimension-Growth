/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricTenRankThreeRegular
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricTenPhysicalIntrinsic

/-! The final descended rank in ten variables. With the corresponding rank-four
ground table the public local statement reduces to genuinely nonrational spans. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem quadricTen_rankThree_originalRows (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=3 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
        scalarPiece ψ F {y | (back (m:=7) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) A b := by
  obtain ⟨z,zero⟩ := quadricZeroCentre_original_rankInput_rows 7 (by decide)
  obtain ⟨A,b,p,nn,regular⟩ := quadricTen_rankThree_regularRows projection
  refine ⟨32+A,z+b,p+1,by linarith,?_⟩
  intro k _ _ _ _ char size F hom full M sym rank B bh pos C model ψ nt
  have ess := quadricZeroCentre_tangentEssential_of_effective size F hom full M sym B C model
  exact quadricCentre_originalRows_add nn F ψ (zero k size F hom full M sym B bh pos (Or.inr gauss) C model ψ nt)
    (regular k (by omega) F hom M sym rank B bh ess C model ψ nt)

theorem quadricTen_rankThree_descended (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    quadricTenDescendedTable (·=3) := by
  obtain ⟨K,a,p,nn,f⟩ := quadricTen_rankThree_originalRows projection gauss
  obtain ⟨b,table⟩ := quadricBlockRows_to_descended_atChar 7 a p K nn (·=3) f
  refine ⟨K,b,p,?_⟩
  intro k _ _ _ _ _ char size F hom full H U A R flag width positive three _ ψ nt
  exact table k char size F hom full H U A R flag width positive (fun _ ↦ three) ψ nt

def quadricNondescendedRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬(∃ U : Submodule k (Vec k n),baseSpace U=S) →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_nondescended (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums)
    (four : quadricTenDescendedTable (·=4)) :
    Claim.quadricLocalRows ↔ quadricNondescendedRemainingRows := by
  let known := (quadricTen_rankSix_descended projection gauss).or (four.or (quadricTen_rankThree_descended projection gauss))
  rw [quadricLocalRows_iff_tenRemaining centre projection gauss _ known]
  constructor
  · intro all n hn
    obtain ⟨C,b,p,row⟩ := all n hn
    refine ⟨C,b,p,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top missing
    exact row k F char geo full cod quad H A S R flag width rk pos top (fun h ↦ missing h.1)
      (fun h ↦ missing h.1) (fun h ↦ missing h.1)
  · intro rest n hn
    obtain ⟨C,b,p,row⟩ := rest n hn
    refine ⟨C,b,p,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top old small common
    apply row k F char geo full cod quad H A S R flag width rk pos top
    intro descended
    have dims : finrank (Alg k) A+R=finrank (Alg k) S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag
      exact eq
    obtain ⟨narrow,rs⟩ := quadricOddUncovered_widthRank (N:=n-3) (by omega) rk (by omega) (fun h ↦ old ⟨descended,h⟩)
    exact small ⟨descended,by omega,by rcases rs with h|h|h <;> simp [h]⟩

end DimensionGrowth
