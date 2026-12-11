/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalPhysicalRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryWideRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryWideRows
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation

/-! The original single-output nonopposite rows after the geometric
physical Fourier weight cutoff and projection of the two scalars. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open QuadricVertexZero

theorem quadricOneBinary_originalRows_of_physicalBudget {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata)
    (N j : ℕ) (wide : 6≤N) (pos : 0<j) (top : j≤2*(N+4)) (β : ℝ)
    (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((N+4:ℕ):ℝ)-16)
    (exc : 6*β-(j-(N+4):ℕ)≤5*((N+4:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let n := N+4
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k n),F.IsHomogeneous 3 → effective F=n → ∀ (H : Submodule k (Vec k n))
      (A E S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=n → oneBinaryOutput (geometric F) E S (baseSpace H) → 4+((min R N:ℕ):ℝ)/2≤β →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  intro n
  obtain ⟨K,b,p,zero⟩ := quadricOneBinary_zero_originalRows ratio trace betti N wide
  obtain ⟨C₀,d,q,nonneg,physical⟩ := QuadricFourNormal.physical_rows projection N j pos top β ord exc jump
  refine ⟨max K 0+C₀,b+d,max p q,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one budget ψ nt
  obtain ⟨Y,yh,first⟩ := zero k ((le_max_left ..).trans_lt char) size F hom full H A E S R flag width one
  obtain ⟨L,M,B,C,sym,rk,_,_,_,hyper,model⟩ := quadricOneBinary_groundVertexFrame hom flag width one (show N+4=n from rfl)
  have sm : M.rank ≤ min R N := le_min rk ((Matrix.rank_le_card_width M).trans_eq (by simp))
  have βm : 4+(M.rank:ℝ)/2≤β := by
    have le : (M.rank:ℝ) ≤ ((min R N:ℕ):ℝ) := by exact_mod_cast sm
    linarith
  have second := physical k ((le_max_right ..).trans_lt char) (fun e ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq e)))
    F L M B C hom sym (QuadricFourNormal.normalOutput_surjective size hom full L M sym B C model) βm model ψ nt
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
