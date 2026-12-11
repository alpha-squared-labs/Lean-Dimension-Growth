/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryCorankRange
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalTenPair
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryWideRows
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation

/-! The full original nonopposite table for a single nondegenerate
binary output in every dimension at least ten and every flag rank. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open QuadricVertexZero

theorem quadricOneBinary_all_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata)
    (weil : Claim.smoothLeadingFormSum)
    (N : ℕ) (wide : 6≤N) :
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k (N+4)),F.IsHomogeneous 3 → effective F=(N+4) → ∀ (H : Submodule k (Vec k (N+4)))
      (A E S : Submodule (Alg k) (Vec (Alg k) (N+4))) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=(N+4) → oneBinaryOutput (geometric F) E S (baseSpace H) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k ((N+4)+(N+4)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  by_cases large : 7≤N
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_allButCorankOne_originalRows ratio trace betti projection weil N wide
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one
    exact row k char size F hom full H A E S R flag width one (Or.inl large)
  obtain rfl : N=6 := by omega
  obtain ⟨K,b,p,zero⟩ := quadricOneBinary_zero_originalRows ratio trace betti 6 (by decide)
  obtain ⟨K₀,q,nn,pair⟩ := QuadricFourNormal.ten_pair weil
  obtain ⟨C₀,d,p₁,nonneg,physical⟩ := QuadricFourNormal.intrinsic_pair_rows projection 6 12
    (by decide) (by decide) 6 K₀ nn (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max K 0+C₀,b+d,max (max p q) p₁,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one ψ nt
  obtain ⟨Y,yh,first⟩ := zero k (by omega) size F hom full H A E S R flag width one
  obtain ⟨L,M,B,C,sym,_,_,_,_,hyper,model⟩ := quadricOneBinary_groundVertexFrame hom flag width one (show 6+4=6+4 from rfl)
  obtain ⟨ge,width'⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
  change sectionVertexSpace (geometric F) (baseSpace H)=E at ge
  have dim : finrank k (sectionVertexSpace F H)+1=finrank (Alg k) S := by
    rw [←baseSpace_finrank,sectionVertex_baseChange_of_odd F hom H,ge];exact width'
  have rel : finrank k (sectionVertexSpace F H)+3=finrank k H := by
    have hyp := flag.2.2.1;rw [baseSpace_finrank] at hyp;omega
  have bounds := pair k (by omega) F hom H rel L hyper M sym B
    (QuadricFourNormal.normalOutput_surjective size hom full L M sym B C model) C model ψ nt
  have second := physical k (by omega) F L hom ψ nt (fun h w b r yes ↦ bounds h w b r (right_ne_zero_of_mul yes))
  have both := fitsFifth_add (le_max_right K 0) nonneg ((first ψ nt).monoConstant (le_max_left K 0)) second
  apply both.of_norm_le
  intro z
  split_ifs with drop
  · exact norm_zero.le.trans (norm_nonneg _)
  let Y' := head L
  have yh' : Y'.ker=H := Submodule.ext fun x ↦ (hyper x).symm
  have mask : {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}={x | Y x≠0} := by
    rw [quadricOneBinary_endpointOpen hom full flag width one]
    ext x;change x∉planeFieldPoints k (baseSpace H) ↔ x∉Y.ker
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H,yh]
  have co : {x | Y x≠0}={x | (L x).2 0≠0} := by
    ext x;change x∉Y.ker ↔ x∉Y'.ker;rw [yh,yh']
  rw [mask,oneBinary_partition ψ F Y Y' (yh.trans yh'.symm)];rw [co];exact le_rfl
  
end DimensionGrowth
