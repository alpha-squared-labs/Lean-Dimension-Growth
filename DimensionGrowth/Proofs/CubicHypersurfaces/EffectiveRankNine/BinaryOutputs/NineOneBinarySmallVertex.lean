/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinaryZeroOriginal
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalPhysicalRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryWideRows
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation

/-! All original nonopposite pairs when the transverse rank restricted
to the five-dimensional ground section vertex is at most two. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open QuadricVertexZero

theorem quadricOneBinary_nine_smallVertex_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata) :
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (H : Submodule k (Vec k 9))
      (A E S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=9 → oneBinaryOutput (geometric F) E S (baseSpace H) → 
      ∀ (D : Submodule k (Vec k 9)) (r : ℕ),normalFlag F D (sectionVertexSpace F H) H r → r≤2 →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  obtain ⟨K,b,p,zero⟩ := quadricOneBinary_nine_zero_originalRows ratio trace betti
  obtain ⟨C₀,d,q,nonneg,physical⟩ := QuadricFourNormal.physical_rows projection 5 10 (by decide) (by decide) 5
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max K 0+C₀,b+d,max p q,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one D r vertex small ψ nt
  obtain ⟨Y,yh,first⟩ := zero k ((le_max_left ..).trans_lt char) size F hom full H A E S R flag width one
  obtain ⟨ge,rank⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
  change sectionVertexSpace (geometric F) (baseSpace H)=E at ge
  have dim : finrank k (sectionVertexSpace F H)=5 := by
    rw [←baseSpace_finrank,sectionVertex_baseChange_of_odd F hom H,ge]
    omega
  obtain ⟨L,M,B,C,sym,rk,_,_,hyper,model⟩ := sectionVertex_groundNormalFrame (m:=3) hom vertex dim rfl le_rfl
  have bound : 4+(M.rank:ℝ)/2≤5 := by
    rw [rk];linarith [show (r:ℝ)≤2 by exact_mod_cast small]
  have second := physical k ((le_max_right ..).trans_lt char) (fun e ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq e)))
    F L M B C hom sym (QuadricFourNormal.normalOutput_surjective size hom full L M sym B C model) bound model ψ nt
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
