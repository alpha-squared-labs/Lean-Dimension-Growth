/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroAllRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryRegularRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryEndpoint
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation

/-! The complete original nonopposite table for a single nondegenerate
binary output whenever the four-normal regular-centre budget holds
in tangent dimension at least six. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open QuadricVertexZero

private theorem oneBinary_partition {k : Type} [Field k] [Fintype k] {n : ℕ} (ψ : AddChar k ℂ) (F : Poly k n)
    (Y Y' : Dual k (Vec k n)) (same : Y.ker=Y'.ker) (h w : Vec k n) :
    scalarPiece ψ F {x | Y x≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h w = piece ψ F Y h w +
      scalarPiece ψ F {x | Y x≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*Y' x+r*Y' (x+h)≠0) h w := by
  simp only [piece,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases valid : b*r*(b+r)≠0
  swap
  · simp [valid]
  have den : b+r≠0 := (mul_ne_zero_iff.mp valid).2
  have memb (v : Vec k n) : Y v=0 ↔ Y' v=0 := by change v∈Y.ker ↔ v∈Y'.ker;rw [same]
  have scaled : Y (x+(r/(b+r)) • h)=0 ↔ b*Y' x+r*Y' (x+h)=0 := by
    rw [memb,map_add,map_smul,map_add,smul_eq_mul]
    have e : (b+r)*(Y' x+r/(b+r)*Y' h)=b*Y' x+r*(Y' x+Y' h) := by field_simp;ring
    rw [←e,mul_eq_zero,or_iff_right den]
  by_cases zero : Y (x+(r/(b+r)) • h)=0
  · simp [valid,zero,scaled.mp zero,-map_add,-map_smul]
  · have nz : b*Y' x+r*Y' (x+h)≠0 := fun e ↦ zero (scaled.mpr e)
    simp [valid,zero,nz,-map_add,-map_smul]

theorem quadricOneBinary_zero_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀) (trace : Claim.traceAndWeights H₀)
    (betti : Claim.uniformBetti H₀) (N : ℕ) (wide : 6≤N) :
    let n := N+4
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k n),F.IsHomogeneous 3 → effective F=n → ∀ (H : Submodule k (Vec k n))
      (A E S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=n → oneBinaryOutput (geometric F) E S (baseSpace H) →
      ∃ Y : Dual k (Vec k n),Y.ker=H ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        fitsFifth (fun z : Vec k (n+n) ↦ piece ψ F Y (front z) (back z)) K b := by
  intro n
  obtain ⟨p,b,K,pos,zero⟩  := all_rows ratio trace betti N wide
  refine ⟨K,b,p,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one
  obtain ⟨L,M,B,C,sym,_,_,ch,_,hyper,model⟩ := quadricOneBinary_groundVertexFrame hom flag width one (show N+4=n from rfl)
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

theorem quadricOneBinary_originalRows_of_regularBudget {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀) (trace : Claim.traceAndWeights H₀)
    (betti : Claim.uniformBetti H₀) (N : ℕ) (wide : 6≤N) :
    let n := N+4
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k n),F.IsHomogeneous 3 → effective F=n → ∀ (H : Submodule k (Vec k n))
      (A E S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=n → oneBinaryOutput (geometric F) E S (baseSpace H) → 20+3*min R N≤5*N →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  intro n
  obtain ⟨K,b,p,zero⟩ := quadricOneBinary_zero_originalRows ratio trace betti N wide
  refine ⟨max K 0+2,b+(n+n+1),p,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one budget ψ nt
  obtain ⟨Y,yh,first⟩ := zero k char size F hom full H A E S R flag width one
  obtain ⟨Y',hy,reg⟩ := quadricOneBinary_regular_originalRows (show N+4=n from rfl) budget size hom full flag width one
  have both := fitsFifth_add (le_max_right K 0) (by norm_num : (0:ℝ)≤2) ((first ψ nt).monoConstant (le_max_left K 0)) (reg ψ nt)
  apply both.of_norm_le
  intro z
  by_cases drop : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front (m:=n) (n:=n) z)
  · rw [ite_eq_left drop,norm_zero];exact norm_nonneg _
  rw [ite_eq_right drop,ite_eq_right drop]
  have mask : {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}={x | Y x≠0} := by
    rw [quadricOneBinary_endpointOpen hom full flag width one]
    ext x;change x∉planeFieldPoints k (baseSpace H) ↔ x∉Y.ker
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H,yh]
  rw [mask,oneBinary_partition ψ F Y Y' (yh.trans hy.symm)]

end DimensionGrowth
