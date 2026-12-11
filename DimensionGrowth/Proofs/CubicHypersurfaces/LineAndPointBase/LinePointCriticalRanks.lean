/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalRanks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenPolynomialCompactSurjection
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseCompactExcision
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters

/-! At the critical degree the geometric compact rank of the full original
endpoint is bounded above by the rank on its two-nonzero-output open. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier
variable {k : Type} [Field k] {n f : ℕ}

private theorem boundaryClosure (M : NormalForms k 4 f) (O : Set (Vec k 4))
    (p : Vec k 4) (v : Vec k f) :
    let T := retained O p (twoEndpointFiber M p v)
    ∀ x∈T,x∉zeroLocus k (vanishingIdeal k (pairedDomain M O p v \ T)) := by
  intro T x hx close
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1.2.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.1.2.2.1
  let P : Poly k 6 := rename (Fin.castAdd 2) (M.outputs i) * rename (Fin.castAdd 2) (affineTranslate p (M.outputs j))
  have ev (y : Vec k 6) : eval y P = M.mapValue (front (m:=4) (n:=2) y) i * M.mapValue (front (m:=4) (n:=2) y+p) j := by
    simp only [P,map_mul,eval_rename,affineTranslate_eval]
    rfl
  have van : P∈vanishingIdeal k (pairedDomain M O p v \ T) := by
    rintro y ⟨hy,del⟩
    change eval y P=0
    rw [ev]
    by_cases left : M.mapValue (front (m:=4) (n:=2) y)=0
    · rw [left];simp
    by_cases right : M.mapValue (front (m:=4) (n:=2) y+p)=0
    · rw [right];simp
    exact (del ⟨⟨hy.1.1,left,right,hy.1.2⟩,hy.2⟩).elim
  exact (mul_ne_zero hi hj) ((ev x).symm.trans (close P van))

/-- Above twice the dimension of the deleted endpoint boundary the map
on compact cohomology is surjective. This covers degree seven globally
and degree five away from the external-ray, zero-frequency locus. -/
theorem originalRank_le_nonzeroEndpoints [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (odd : ringChar k≠2)
    (cx : ∃ a,complexity E.openSet a) (U : Submodule (Alg k) (Vec (Alg k) 4))
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite) (off : ∀ x∈E.normalOpen,x∉U)
    (ψ : AddChar k ℂ) (h l : Vec k n) (i : ℕ) :
    let M := endpointNormalForms E ind
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    (7 ≤ i ∨ (5 ≤ i ∧ ¬(u.2∈externalRays M U ∧ v=0))) →
    (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i ≤
      (base.withGeometricRanks ι).rank (retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 w)) ψ 0 i := by
  intro M j u v w high
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  let S := pairedDomain M E.normalOpen u.2 v
  let T := retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)
  let P := E.scalarSlicePolynomial h l 0
  have dom : (E.reduced h l true).domain 0=S := reducedDomain E ind h l
  have cs : ∃ b,complexity S b := dom ▸ E.reducedDomain_constructible h l true cx
  obtain ⟨a,mask⟩ := cx
  obtain ⟨b,size⟩ := maskedSize n f a
  obtain ⟨c,read⟩ := QuaternaryFiniteTwists.quadraticParameters M
  let z := Fin.append u.2 v
  have hd : front (n:=f) z=u.2 := funext (Fin.append_left _ _)
  have tl : back (m:=4) z=v := funext (Fin.append_right _ _)
  have freeze := (frozenMask M E c read z).1
  rw [hd,tl] at freeze
  have ct : ∃ b,complexity T b := ⟨b,by
    change complexity (retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)) b
    rw [←freeze]
    exact (maskedFamily k n f E.openSet).baseFibre_complexity (size k E mask) _⟩
  have subs : T⊆S := fun _ h ↦ ⟨⟨h.1.1,h.1.2.2.2⟩,h.2⟩
  have boundary := endpointBoundaryDimension M U fin E.normalOpen off u.2 v
  obtain ⟨d,dim,cut⟩ : ∃ d : ℕ,dimAtMost (S \ T) d ∧ 2*d < i := by
    rcases high with hi|⟨hi,away⟩
    · exact ⟨3,boundary.1,by omega⟩
    · exact ⟨2,boundary.2 away,by omega⟩
  obtain ⟨φ,onto⟩ := EndpointOrthogonality.geometricPolynomialCompactModule_openSurjection S T (S \ T) cs ct P
    (fun x outside ↦ ⟨fun hs ↦ Classical.byContradiction fun ht ↦ outside ⟨hs,ht⟩,fun ht ↦ subs ht⟩)
    (boundaryClosure M E.normalOpen u.2 v) odd ι ψ d i dim cut
  have unit : ∀ x∈T,eval x (1 : Poly (Alg k) 6)≠0 := by simp
  have finite := BettiPhaseGraph.weightedPolynomialCompact_finite T P 1 ct unit odd ι ψ i
  rw [geometricWeightedPolynomialCompactModule,dite_eq_left (by simp)] at finite
  rw [E.reduced_eq_scalarPolynomial h l true,dom,←originalOpenPhase E ind h l,geometricRanks_polynomial S P cs base odd ι ψ i,
    geometricRanks_polynomial T P ct base odd ι ψ i]
  exact LinearMap.finrank_le_finrank_of_surjective (f:=φ.hom) onto

end DimensionGrowth.LinePoint
