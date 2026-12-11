/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseIndependentBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricPair
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallDiscrepancyCompact
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! At independent output frequencies the one-dimensional boundary of
the nonzero endpoints preserves the fifth and sixth compact ranks. The
two vanishings save a full power in the original unmasked `Claim.nonsplitOrthogonality` sum. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
variable {k : Type} [Field k] {n f : ℕ}

theorem quaternaryFinite_reducedRank_independent [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (mask : E.normalOpen=Set.univ)
    (finite : (endpointNormalForms E ind).base.Finite) (odd : ringChar k≠2)
    (ψ : AddChar k ℂ) (h l : Vec k n) (i : ℕ) (hi : 4 ≤ i) :
    let M := endpointNormalForms E ind
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    M.mapValue p≠0 → v∉(Alg k) ∙ M.mapValue p →
      (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i =
        (base.withGeometricRanks ι).rank (geometricPolynomialPhase (twoEndpointFiber M p v)
          (E.scalarSlicePolynomial h l 0)) ψ 0 i := by
  intro M p v nh nv
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let S := fullEndpointFiber M p v
  let T := twoEndpointFiber M p v
  let P := E.scalarSlicePolynomial h l 0
  have domain : (E.reduced h l true).domain 0=S := quaternaryFinite_reducedDomain E ind mask h l
  have sizeS : ∃ b,complexity S b := domain ▸ E.reducedDomain_constructible h l true ⟨_,(fullMask_complexity E mask).1⟩
  obtain ⟨b,cx⟩ := twoEndpointFamily_complexity 4 f
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  have sizeT : ∃ c,complexity T c := ⟨b,by
    simpa only [endpointFamily_fibre,head,tail] using (cx (Alg k) M).fibre (Fin.append p v)⟩
  have incl : T⊆S := fun _ hx ↦ ⟨hx.1,hx.2.2.2⟩
  have iso := EndpointOrthogonality.geometricPolynomialCompactModule_of_smallDiscrepancy S T (S \ T) sizeS sizeT P
    (fun x outside ↦ ⟨fun hs ↦ Classical.byContradiction fun ht ↦ outside ⟨hs,ht⟩,fun ht ↦ incl ht⟩)
    odd ι ψ 1 i (finiteBase_independentEndpointBoundary M finite p v nh nv) (by omega)
  rw [E.reduced_eq_scalarPolynomial h l true,domain]
  exact (geometricRanks_polynomial S P sizeS base odd ι ψ i).trans
    (iso.some.toLinearEquiv.finrank_eq.trans (geometricRanks_polynomial T P sizeT base odd ι ψ i).symm)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem quaternaryFinite_independentPairAmplitude (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n f : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),E.normalOpen=Set.univ →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,
      let M := endpointNormalForms E ind
      let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
      let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
      M.base.Finite → M.mapValue p≠0 → v∉(Alg k) ∙ M.mapValue p →
        (∀ i : ℕ,i=5 ∨ i=6 → (base.withGeometricRanks ι).rank
          (geometricPolynomialPhase (twoEndpointFiber M p v) (E.scalarSlicePolynomial h l 0)) ψ 0 i=0) →
          ‖E.original ψ h l true‖≤C*residueSize k^(f:ℝ) := by
  obtain ⟨a,C,pos,arith⟩ := orth (n+1)
  refine ⟨max 2 a,C,pos,?_⟩
  intro k _ _ high E ind mask ψ nt h l M p v finite nh nv van
  have odd : ringChar k≠2 := by omega
  obtain ⟨cx,closed⟩ := fullMask_complexity E mask
  have dom := quaternaryFinite_reducedDomain E ind mask h l
  have cut (i : ℕ) (hi : 4 < i) : (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i=0 := by
    by_cases gt : 6 < i
    · exact E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩ base odd ι ψ
        (dom.symm ▸ (finiteBase_fullEndpoint_dimension M finite p v).1) gt
    exact (quaternaryFinite_reducedRank_independent base ι E ind mask finite odd ψ h l i hi.le nh nv).trans (van i (by omega))
  have bound := arith k (by omega) n f 4 E (by omega) cx closed ψ h l true 4 nt cut
  convert bound using 3
  norm_num

end DimensionGrowth
