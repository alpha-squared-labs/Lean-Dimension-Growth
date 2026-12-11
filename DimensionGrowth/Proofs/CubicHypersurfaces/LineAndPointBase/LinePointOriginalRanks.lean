/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGeometricLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalDimensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallDiscrepancyCompact
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! Excision for the actual scalar transform with two original endpoint
conditions in the count with a base line and isolated points. The deleted zero outputs have dimension at
most two away from the exceptional rays, and at most three everywhere. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier
variable {k : Type} [Field k] {n f : ℕ}

/-- The two retained nonzero outputs omit a subset of dimension at most
three, or at most two off the external-ray, zero-frequency stratum. -/
theorem endpointBoundaryDimension [IsAlgClosed k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) (p : Vec k 4) (v : Vec k f) :
    let Z := pairedDomain M O p v \ retained O p (twoEndpointFiber M p v)
    dimAtMost Z 3 ∧ (¬(p∈externalRays M U ∧ v=0) → dimAtMost Z 2) := by
  intro Z
  let A := retained O p (oneZeroEndpointFiber M p v)
  let B := retained O p (twoZeroEndpointsFiber M p v)
  have sub : Z⊆A∪B := by
    rintro x ⟨hx,del⟩
    have parts := (fullEndpointFiber_partition M p v) ▸ hx.1
    rcases parts with ((hit|one)|both)
    · exact (del ⟨hit,hx.2⟩).elim
    · exact Or.inl ⟨one,hx.2⟩
    · exact Or.inr ⟨both,hx.2⟩
  have ca := oneZero M U fin O off p v
  have cb := twoZero M U fin O off p v
  refine ⟨dimAtMost_subset sub (dimAtMost_union (dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (d:=2) ca).trans (by decide))) cb.1),?_⟩
  intro away
  apply dimAtMost_subset sub (dimAtMost_union ca ?_)
  by_contra large
  exact away (cb.2 (affineDim_ge_succ_of_not_dimAtMost (a:=2) B large))

/-- The actual geometric scalar polynomial on the retained mask is exactly
the Fourier phase frozen on the original displacement, frequency and character. -/
theorem originalOpenPhase (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (h l : Vec k n) :
    let M := endpointNormalForms E ind
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    geometricPolynomialPhase (retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)) (E.scalarSlicePolynomial h l 0)=
      retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro M j u v w
  let z := Fin.append u.2 v
  have p : front (n:=f) z=u.2 := funext (Fin.append_left _ _)
  have freq : back (m:=4) z=v := funext (Fin.append_right _ _)
  have dom : retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)=retained E.normalOpen (front z) (twoEndpointFiber M (front z) (back z)) := by rw [p,freq]
  have eq := quaternaryFinite_openPhase_eq E ind h l
  apply congrArg₂ (fun (D : Set (Vec (Alg k) 6)) (g : Vec (Alg k) 6 → Alg k) ↦
    (⟨fun _ ↦ D,fun _ ↦ g,fun _ _ ↦ 1⟩ : Phase k 0 6)) dom
  exact funext fun x ↦ congrArg (fun A : Phase k 0 6 ↦ A.value 0 x) eq

/-- Degree six and higher outside the exceptional rays, and degree eight
and higher on every fibre, agree with the two-nonzero-output Fourier ranks.
The endpoint and additive character may be nonsplit over the original field. -/
theorem originalRank_nonzeroEndpoints [Fintype k] (base : EtaleData) (ι : Coeff →+* ℂ)
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (odd : ringChar k≠2)
    (cx : ∃ a,complexity E.openSet a) (U : Submodule (Alg k) (Vec (Alg k) 4))
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite) (off : ∀ x∈E.normalOpen,x∉U)
    (ψ : AddChar k ℂ) (h l : Vec k n) (i : ℕ) :
    let M := endpointNormalForms E ind
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    (8 ≤ i ∨ (6 ≤ i ∧ ¬(u.2∈externalRays M U ∧ v=0))) →
    (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i =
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
  obtain ⟨d,dim,cut⟩ : ∃ d : ℕ,dimAtMost (S \ T) d ∧ 2*d+1 < i := by
    rcases high with hi|⟨hi,away⟩
    · exact ⟨3,boundary.1,by omega⟩
    · exact ⟨2,boundary.2 away,by omega⟩
  have iso := EndpointOrthogonality.geometricPolynomialCompactModule_of_smallDiscrepancy S T (S \ T) cs ct P
    (fun x outside ↦ ⟨fun hs ↦ Classical.byContradiction fun ht ↦ outside ⟨hs,ht⟩,fun ht ↦ subs ht⟩) odd ι ψ d i dim cut
  rw [E.reduced_eq_scalarPolynomial h l true,dom,←originalOpenPhase E ind h l]
  exact (geometricRanks_polynomial S P cs base odd ι ψ i).trans
    (iso.some.toLinearEquiv.finrank_eq.trans (geometricRanks_polynomial T P ct base odd ι ψ i).symm)

end DimensionGrowth.LinePoint
