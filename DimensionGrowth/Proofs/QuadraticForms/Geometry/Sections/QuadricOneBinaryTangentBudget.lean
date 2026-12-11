/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalBinaryPair
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalIntrinsicPairRows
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

theorem quadricOneBinary_originalRows_of_tangentBudget {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata)
    (weil : Claim.smoothLeadingFormSum)
    (N j : ℕ) (wide : 6≤N) (pos : 0<j) (top : j≤2*(N+4)) (β : ℝ)
    (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((N+4:ℕ):ℝ)-16)
    (exc : 6*β-(j-(N+4):ℕ)≤5*((N+4:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let n := N+4
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k n),F.IsHomogeneous 3 → effective F=n → ∀ (H : Submodule k (Vec k n))
      (A E S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=n → oneBinaryOutput (geometric F) E S (baseSpace H) →
      (∀ r : ℕ,r ≤ min R N → R≤r+2 → (r=N ∧ (N:ℝ)/2+3≤β) ∨ 4+(r:ℝ)/2≤β) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  intro n
  obtain ⟨K,b,p,zero⟩ := quadricOneBinary_zero_originalRows ratio trace betti N wide
  obtain ⟨C₀,d,q,nonneg,physical⟩ := QuadricFourNormal.intrinsic_pair_rows projection N j pos top β 4 (by norm_num) ord exc jump
  refine ⟨max K 0+C₀,b+d,max (max p q) 6,?_⟩
  intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one budget ψ nt
  obtain ⟨Y,yh,first⟩ := zero k (by omega) size F hom full H A E S R flag width one
  obtain ⟨L,M,B,C,sym,rk,hi,ch,_,hyper,model⟩ := quadricOneBinary_groundVertexFrame hom flag width one (show N+4=n from rfl)
  have sm : M.rank ≤ min R N := le_min rk ((Matrix.rank_le_card_width M).trans_eq (by simp))
  have char6 : 6<ringChar k := by omega
  have size6 := char6.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have second := physical k (by omega) F L hom ψ nt
  have bound (h w : Vec k n) (b r : k) (active : b*r*(b+r)≠0) :
      ‖phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ QuadricFourNormal.coeff (L h).2 (L x).2 b r≠0}
        (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖≤4*residueSize k^β := by
    have qone : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
    rcases budget M.rank sm hi with ⟨rank,expo⟩|expo
    · obtain ⟨J,D,dh,same,sep⟩ := QuadricFourNormal.tangent_shear hom L M sym rank B C model
      obtain ⟨ge,width'⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
      change sectionVertexSpace (geometric F) (baseSpace H)=E at ge
      have dim : finrank k (sectionVertexSpace F H)+1=finrank (Alg k) S := by
        rw [←baseSpace_finrank,sectionVertex_baseChange_of_odd F hom H,ge];exact width'
      have rel : finrank k (sectionVertexSpace F H)+3=finrank k H := by
        have hyp := flag.2.2.1;rw [baseSpace_finrank] at hyp;omega
      have hyperJ (x) : x∈H ↔ (J x).2 0=0 := by rw [same,hyper]
      have eq0 (x : Vec k N) : dot x 0=0 := dotProduct_zero _
      obtain ⟨_,sq,_⟩ := groundVertexFrame_ternaryBoundary hom size H rel J M 0 D dh hyperJ
        (fun x t ↦ by simpa only [LinearMap.zero_apply,eq0,mul_zero,add_zero] using sep x t)
      have pair := QuadricFourNormal.separated_pair weil (by omega) size6 F J M sym rank D dh sq sep ψ nt h w b r (right_ne_zero_of_mul active)
      simp only [same] at pair
      exact pair.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qone expo) (by norm_num))
    · have pair := QuadricFourNormal.original_pair F L M sym B (QuadricFourNormal.normalOutput_surjective size hom full L M sym B C model)
        C model {t | t 0≠0} ψ nt (by omega) h w b r (right_ne_zero_of_mul active)
      exact pair.trans (mul_le_mul (by norm_num : (2:ℝ)≤4) (Real.rpow_le_rpow_of_exponent_le qone expo)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
  have both := fitsFifth_add (le_max_right K 0) nonneg ((first ψ nt).monoConstant (le_max_left K 0)) (second bound)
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
