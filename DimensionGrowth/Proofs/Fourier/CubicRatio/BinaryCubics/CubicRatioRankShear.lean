/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphOpenCompact
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphOpenCompact
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Compact cohomology under a linear change of the ambient coordinates
on a principal open in its reduced closure. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients EndpointOrthogonality EllipticArtinSchreier
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n : ℕ}
variable (Xset Yset : Set (Vec (Alg k) n)) (P Q g h : Poly (Alg k) n)
variable (cs : ∃ c, complexity Xset c) (ct : ∃ c, complexity Yset c) (ps : Xset.Nonempty) (pt : Yset.Nonempty)

include ps pt in
/-- An isomorphism of reduced closures that preserves the principal open
and the phase gives an isomorphism of compact modules over the same coefficient field. -/
theorem compact_equiv_on_principal
    (src : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) Xset), z.val ∈ Xset ↔ eval z.val g ≠ 0)
    (tgt : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) Yset), z.val ∈ Yset ↔ eval z.val h ≠ 0)
    (a : (fourierComponentRing Xset) ≃ₐ[Alg k] (fourierComponentRing Yset))
    (mask : a (Ideal.Quotient.mk (vanishingIdeal (Alg k) Xset) g) = Ideal.Quotient.mk (vanishingIdeal (Alg k) Yset) h)
    (phase : a (Ideal.Quotient.mk (vanishingIdeal (Alg k) Xset) P) = Ideal.Quotient.mk (vanishingIdeal (Alg k) Yset) Q)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty (geometricPolynomialCompactModule Xset P cs odd ι ψ i ≅
      geometricPolynomialCompactModule Yset Q ct odd ι ψ i) := by
  let source := polynomialConstructibleModel Xset P cs ps
  let target := polynomialConstructibleModel Yset Q ct pt
  let φ := Spec.map (CommRingCat.ofHom a.toAlgHom.toRingHom)
  let _ : IsIso (CommRingCat.ofHom a.toAlgHom.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr a.bijective
  let _ : IsIso φ := inferInstanceAs (IsIso (Spec.map _))
  have eqs := source.locus_eq_basicOpen_of_principal g src
  have eqt := target.locus_eq_basicOpen_of_principal h tgt
  have ops : IsOpen source.locus := eqs ▸ (PrimeSpectrum.basicOpen _).isOpen
  have opt : IsOpen target.locus := eqt ▸ (PrimeSpectrum.basicOpen _).isOpen
  have opens : (target.interiorOpen : Set (Spec (.of (fourierComponentRing Yset)))) = φ ⁻¹' (source.interiorOpen : Set _) := by
    change interior target.locus = φ ⁻¹' interior source.locus
    rw [ops.interior_eq,opt.interior_eq,eqs,eqt,←mask]
    rfl
  let e := projectedOpenIso φ source.interiorOpen target.interiorOpen opens
  have fac := projectedOpenIso_fac φ source.interiorOpen target.interiorOpen opens
  have overBase : φ ≫ Spec.algebraMap (Alg k) (fourierComponentRing Xset) = Spec.algebraMap (Alg k) (fourierComponentRing Yset) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))
  have base_eq : e.hom ≫ source.interiorOpen.ι ≫ Spec.algebraMap (Alg k) (fourierComponentRing Xset) = target.interiorOpen.ι ≫ Spec.algebraMap (Alg k) (fourierComponentRing Yset) := by
    rw [← Category.assoc,show e.hom ≫ source.interiorOpen.ι = _ from fac,Category.assoc,overBase]
  let C := fourierConstructibleCompactification (vanishingIdeal (Alg k) Xset) source.interiorOpen
  let C' := C.precomp e.hom base_eq
  let _ : Nontrivial (fourierComponentRing Xset) := (evaluation Xset ⟨_,zeroLocus_vanishingIdeal_le Xset ps.choose_spec⟩).toRingHom.domain_nontrivial
  let _ : Nontrivial (fourierComponentRing Yset) := a.toRingEquiv.symm.toRingHom.domain_nontrivial
  let _ := ((algebraMap (Alg k) (fourierComponentRing Xset)).comp (algebraMap k (Alg k))).toAlgebra
  let _ := ((algebraMap (Alg k) (fourierComponentRing Yset)).comp (algebraMap k (Alg k))).toAlgebra
  let D := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) Xset) P)
  let F := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) Yset) Q)
  let coeff := phaseCoordinatePullback a.toAlgHom.toRingHom (fun x ↦ a.commutes (algebraMap k (Alg k) x)) _ _ phase
  let cmp := openCompactTower φ source.interiorOpen target.interiorOpen opens D F coeff C.j i
  exact ⟨(BettiPhaseGraph.onOpen Xset P cs ps ops C odd ι ψ i).some ≪≫
      (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso cmp) ≪≫
      (BettiPhaseGraph.onOpen Yset Q ct pt opt C' odd ι ψ i).some.symm⟩

omit [Fintype k] in
/-- Pullback of functions on two sets carried onto each other by a linear frame. -/
def frameClosure (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) n) (sets : Yset = e ⁻¹' Xset) : (fourierComponentRing Xset) ≃ₐ[Alg k] (fourierComponentRing Yset) := by
  let f : Poly (Alg k) n ≃ₐ[Alg k] Poly (Alg k) n := AlgEquiv.ofAlgHom (linearPullback e.toLinearMap)
    (linearPullback e.symm.toLinearMap) (by
      ext1 p; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
    (by ext1 p; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
  refine Ideal.quotientEquivAlg (vanishingIdeal (Alg k) Xset) (vanishingIdeal (Alg k) Yset) f ?_
  refine Eq.trans ?_ (Ideal.comap_symm (I:=vanishingIdeal (Alg k) Xset) f.toRingEquiv)
  ext p
  constructor
  · intro mem x hx
    have h : e.symm x ∈ Yset := by rw [sets]; change e (e.symm x) ∈ Xset; simpa
    exact (eval_linearPullback ..).trans (mem _ h)
  · intro mem x hx
    have hz : x ∈ e ⁻¹' Xset := sets ▸ hx
    have hh := mem (e x) hz
    change eval (e x) (linearPullback e.symm.toLinearMap p) = 0 at hh
    simpa [eval_linearPullback] using hh

end DimensionGrowth.CubicRatio
