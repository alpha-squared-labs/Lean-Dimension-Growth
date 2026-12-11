/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroNineRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryEndpoint

/-! The zero-centre bound on the original nine variables for one nondegenerate
binary output, using the marked boundary of its ground section vertex. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open QuadricVertexZero

theorem quadricOneBinary_nine_zero_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀) (trace : Claim.traceAndWeights H₀)
    (betti : Claim.uniformBetti H₀) :
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (H : Submodule k (Vec k 9))
      (A E S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=9 → oneBinaryOutput (geometric F) E S (baseSpace H) →
      ∃ Y : Dual k (Vec k 9),Y.ker=H ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        fitsFifth (fun z : Vec k (9+9) ↦ piece ψ F Y (front z) (back z)) K b := by
  obtain ⟨p,b,K,pos,zero⟩  := nine_rows ratio trace betti
  refine ⟨K,b,p,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one
  obtain ⟨L,M,B,C,sym,_,_,ch,_,hyper,model⟩ := quadricOneBinary_groundVertexFrame hom flag width one (show 5+4=9 from rfl)
  let Y := head L
  have yh : Y.ker=H := Submodule.ext fun x ↦ (hyper x).symm
  obtain ⟨ge,rank⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
  change sectionVertexSpace (geometric F) (baseSpace H)=E at ge
  have dim : finrank k (sectionVertexSpace F H)+1=finrank (Alg k) S := by
    rw [←baseSpace_finrank,sectionVertex_baseChange_of_odd F hom H,ge];exact rank
  have rel : finrank k (sectionVertexSpace F H)+3=finrank k H := by
    have hyp := flag.2.2.1
    rw [baseSpace_finrank] at hyp
    omega
  obtain ⟨_,sq,eff⟩ := groundVertexFrame_ternaryBoundary hom size H rel L M B C ch hyper model
  refine ⟨Y,yh,fun ψ nt ↦ ?_⟩
  exact zero k char L F M B C hom sym (QuadricFourNormal.normalOutput_surjective size hom full L M sym B C model)
    ch sq eff model ψ nt

end DimensionGrowth
