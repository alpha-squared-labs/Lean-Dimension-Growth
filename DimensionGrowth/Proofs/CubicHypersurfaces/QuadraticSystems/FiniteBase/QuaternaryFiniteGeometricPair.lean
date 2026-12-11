/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseTopSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallDiscrepancyCompact
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The full geometric incidence for `Claim.finiteFourNormalBase`, in a frame over the algebraic
closure. Removing zero endpoints from this incidence preserves its sixth
compact rank off the simultaneous zero locus. `Claim.nonsplitOrthogonality` then bounds the full
sum over the original finite field. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier

variable {k : Type} [Field k] {n f : ℕ}

/-- The finite-base estimate for four normal variables uses the whole affine space at both
endpoints. Its reduced domain is the complete nonopposite incidence in the geometric frame. -/
theorem quaternaryFinite_reducedDomain (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H)
    (mask : E.normalOpen=Set.univ) (h l : Vec k n) :
    (E.reduced h l true).domain 0=fullEndpointFiber (endpointNormalForms E ind)
      (E.frame (extendVec (algebraMap k (Alg k)) h)).2
      (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)) := by
  ext x
  rw [pairedEndpoint_reduced_mem,mask]
  simp only [Set.mem_univ,true_and,scalars,ite_true]
  change (_ ∧ _) ∧ _+_=0 ↔ _*_*_≠0 ∧ _= -_
  simp only [mul_ne_zero_iff,add_eq_zero_iff_eq_neg]
  tauto

private theorem fullMask_complexity (E : Endpoint k n f 4) (mask : E.normalOpen=Set.univ) :
    complexity E.openSet (n+1) ∧ algebraicSet E.openSetᶜ := by
  have all : E.openSet=Set.univ := Set.eq_univ_of_forall (fun x ↦ (E.open_eq x).mpr (mask ▸ Set.mem_univ _))
  let T : Chart (Alg k) n := ⟨[],[]⟩
  rw [all]
  refine ⟨⟨by omega,[T],by simp,by simp [T,Chart.bounded],by simp [T,Chart.carrier]⟩,?_⟩
  rw [Set.compl_univ,algebraicSet,vanishingIdeal_empty]
  exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ one_ne_zero ((map_one (eval x)).symm.trans (hx 1 trivial))

/-- Outside the simultaneous zero locus of codimension at least f+3, the endpoint
boundary has dimension at most two. In every degree from six onward
the full reduced phase has the same compact rank as its restriction
to the two nonzero outputs, at the actual displacement and frequency. -/
theorem quaternaryFinite_reducedRank_nonzeroEndpoints [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (mask : E.normalOpen=Set.univ)
    (finite : (endpointNormalForms E ind).base.Finite) (odd : ringChar k≠2)
    (ψ : AddChar k ℂ) (h l : Vec k n) (i : ℕ) (hi : 6 ≤ i) :
    let M := endpointNormalForms E ind
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    ¬(M.mapValue p=0 ∧ v=0) →
      (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i =
        (base.withGeometricRanks ι).rank (geometricPolynomialPhase (twoEndpointFiber M p v)
          (E.scalarSlicePolynomial h l 0)) ψ 0 i := by
  intro M p v off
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
    odd ι ψ 2 i (endpointRemainder_dimension M finite p v off) (by omega)
  rw [E.reduced_eq_scalarPolynomial h l true,domain]
  exact (geometricRanks_polynomial S P sizeS base odd ι ψ i).trans
    (iso.some.toLinearEquiv.finrank_eq.trans (geometricRanks_polynomial T P sizeT base odd ι ψ i).symm)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The bounds use the original additive character even for moving
free planes. A fibre of dimension d pays q^(f-2+d). At dimension three
the half power is saved whenever the two-nonzero-endpoint rank in
degree six vanishes off the simultaneous zero parameters. -/
theorem quaternaryFinite_geometricPairAmplitude (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n f : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H), E.normalOpen=Set.univ →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l,
      let M := endpointNormalForms E ind
      let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
      let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
      (∀ d : ℕ,dimAtMost (fullEndpointFiber M p v) d →
        ‖E.original ψ h l true‖≤C*residueSize k^((f:ℝ)-2+d)) ∧
      (M.base.Finite → ¬(M.mapValue p=0 ∧ v=0) →
        (base.withGeometricRanks ι).rank (geometricPolynomialPhase (twoEndpointFiber M p v)
          (E.scalarSlicePolynomial h l 0)) ψ 0 6=0 →
        ‖E.original ψ h l true‖≤C*residueSize k^((f:ℝ)+1/2)) := by
  obtain ⟨a,C,pos,arith⟩ := orth (n+1)
  refine ⟨max 2 a,C,pos,?_⟩
  intro k _ _ high E ind mask ψ nt h l M p v
  have odd : ringChar k≠2 := by omega
  obtain ⟨cx,closed⟩ := fullMask_complexity E mask
  have dom := quaternaryFinite_reducedDomain E ind mask h l
  have applyBound (u : ℕ) (cut : ∀ i>u,(base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i=0) :=
    arith k (by omega) n f 4 E (by omega) cx closed ψ h l true u nt cut
  constructor
  · intro d dim
    have bound := applyBound (2*d) (fun i hi ↦ E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩
      base odd ι ψ (dom.symm ▸ dim) hi)
    convert bound using 3
    simp
  intro finite off vanish
  have cap := (finiteBase_fullEndpoint_dimension M finite p v).1
  have bound := applyBound 5 (fun i hi ↦ by
    by_cases large : 6 < i
    · exact E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩ base odd ι ψ (dom.symm ▸ cap) large
    have eq : i=6 := by omega
    subst i
    exact (quaternaryFinite_reducedRank_nonzeroEndpoints base ι E ind mask finite odd ψ h l 6 le_rfl off).trans vanish)
  convert bound using 3
  simp
  ring

end DimensionGrowth
