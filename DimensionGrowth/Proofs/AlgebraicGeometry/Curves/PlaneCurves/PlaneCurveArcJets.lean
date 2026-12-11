/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveIntersectionLength
public import TauCeti.RingTheory.PowerSeries.Jet
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Bézout counts points with full jet multiplicity, including in positive
characteristic. Distinct affine centres are separated before the local
parameters are interpolated. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth

variable {k : Type*} [Field k]

private abbrev jetRing (k : Type*) [Field k] (M : ℕ) := AdjoinRoot (Polynomial.X ^ M : k[X])

private theorem planeJet_rank (M : ℕ) : finrank k (jetRing k M) = M := by
  change finrank k (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ M}) = _
  rw [finrank_quotient_span_eq_natDegree,Polynomial.natDegree_X_pow]

private theorem planeJet_finite (M : ℕ) : Module.Finite k (jetRing k M) :=
  (AdjoinRoot.powerBasis' ((Polynomial.monic_X : (Polynomial.X : k[X]).Monic).pow M)).finite

/-- A formal arc containing the parameter in its image surjects onto
every finite jet algebra. -/
theorem planeArc_jet_surjective (γ : Poly k 2 →ₐ[k] k⟦X⟧)
    (param : ∃ z, γ z = PowerSeries.X) (M : ℕ) :
    Function.Surjective ((PowerSeries.jet k M).comp γ) := by
  obtain ⟨z,hz⟩ := param
  intro a
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨Polynomial.aeval z p,?_⟩
  rw [←Polynomial.aeval_algHom_apply,AlgHom.comp_apply,hz,PowerSeries.jet_X,AdjoinRoot.aeval_eq]

/-- Any truncated smooth branch detecting a nonzero function modulo `F`
has intersection order at most `deg F · deg G`. -/
theorem planeArc_jet_detects (F G : Poly k 2) (irr : Irreducible F)
    (γ : Poly k 2 →ₐ[k] k⟦X⟧) (param : ∃ z, γ z = PowerSeries.X)
    (on : γ F = 0) (M : ℕ) (high : F.totalDegree*G.totalDegree < M)
    (jetZero : PowerSeries.jet k M (γ G) = 0) : F ∣ G := by
  by_contra proper
  let := planeJet_finite (k:=k) M
  have bound := planeCurve_finiteQuotient_length F G irr proper ((PowerSeries.jet k M).comp γ)
    (planeArc_jet_surjective γ param M) (by simp [on]) jetZero
  rw [show finrank k (jetRing k M)=M from planeJet_rank M] at bound
  omega

/-- The only polynomials vanishing along a formal branch are the
multiples of the irreducible curve equation. -/
theorem planeArc_kernel (F G : Poly k 2) (irr : Irreducible F) (γ : Poly k 2 →ₐ[k] k⟦X⟧)
    (param : ∃ z, γ z = PowerSeries.X) (on : γ F=0) (vanish : γ G=0) : F ∣ G := by
  exact planeArc_jet_detects F G irr γ param on (F.totalDegree*G.totalDegree+1)
    (Nat.lt_succ_self _) (by rw [vanish,map_zero])

/-- A polynomial with zero constant term on an arc has vanishing `M`-jet
after raising it to the `M`-th power. -/
private theorem arcJet_pow_zero (γ : Poly k 2 →ₐ[k] k⟦X⟧) (P : Poly k 2) {M : ℕ}
    (zero : PowerSeries.constantCoeff (γ P)=0) : PowerSeries.jet k M (γ (P^M)) = 0 := by
  rw [map_pow,PowerSeries.jet_eq_zero_iff]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr zero) M

/-- An affine polynomial over a finite field separating a point from every other rational point. -/
theorem planePoint_separator [Fintype k] (p : Vec k 2) :
    ∃ H : Poly k 2, eval p H=1 ∧ ∀ z : Vec k 2, z ≠ p → eval z H=0 := by
  let H := ∏ j : Fin 2, (1-(X j-C (p j))^(Fintype.card k-1) : Poly k 2)
  have e : Fintype.card k-1 ≠ 0 := by have h : 1<Fintype.card k := Fintype.one_lt_card; omega
  refine ⟨H,by simp [H,zero_pow e],?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  simp only [H,map_prod,map_sub,map_one,map_pow,eval_X,eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hj),sub_self])

/-- Simultaneous arc jets at distinct rational centres are independent.
This is a direct interpolation form of the Chinese remainder theorem. -/
theorem planeArc_jets_surjective [Fintype k] (S : Finset (Vec k 2)) (M : ℕ)
    (γ : S → Poly k 2 →ₐ[k] k⟦X⟧) (centres : ∀ (p:S) P, PowerSeries.constantCoeff (γ p P) = eval p.val P)
    (param : ∀ p, ∃ z, γ p z=PowerSeries.X) :
    Function.Surjective (AlgHom.pi fun p ↦ (PowerSeries.jet k M).comp (γ p)) := by
  choose H atSelf away using fun p : S ↦ planePoint_separator p.val
  let E (p : S) : Poly k 2 := 1-(1-H p^M)^M
  let ev (p : S) := (PowerSeries.jet k M).comp (γ p)
  have atOne (p : S) : ev p (E p)=1 := by
    have h : PowerSeries.constantCoeff (γ p (1-H p^M))=0 := by simp [centres,atSelf]
    change PowerSeries.jet k M (γ p (1-(1-H p^M)^M))=1
    rw [map_sub,map_one,map_sub,map_one,arcJet_pow_zero (γ p) _ h,sub_zero]
  have atZero (p j : S) (different : p≠j) : ev j (E p)=0 := by
    have h : PowerSeries.constantCoeff (γ j (H p))=0 := (centres ..).trans
      (away p j.val (fun z ↦ different (Subtype.ext z.symm)))
    have van : ev j (H p^M)=0 := arcJet_pow_zero (γ j) _ h
    change ev j (1-(1-H p^M)^M)=0
    rw [map_sub,map_one,map_pow,map_sub,map_one,van,sub_zero,one_pow,sub_self]
  intro g
  choose z hz using fun p ↦ planeArc_jet_surjective (γ p) (param p) M (g p)
  refine ⟨∑ p, E p*z p,funext fun j ↦ ?_⟩
  change ev j (∑ p, E p*z p)=g j
  rw [map_sum,Finset.sum_eq_single j (fun p _ neq ↦ by rw [map_mul,atZero p j neq,zero_mul])
    (by simp),map_mul,atOne,one_mul]
  exact hz j

/-- Each marked branch contributes its full prescribed multiplicity. -/
theorem planeCurve_jetBezout [Fintype k] (F G : Poly k 2) (irr : Irreducible F)
    (proper : ¬F ∣ G) (S : Finset (Vec k 2)) (M : ℕ)
    (γ : S → Poly k 2 →ₐ[k] k⟦X⟧)
    (centres : ∀ (p:S) P, PowerSeries.constantCoeff (γ p P) = eval p.val P)
    (param : ∀ p, ∃ z, γ p z=PowerSeries.X)
    (on : ∀ p, γ p F=0) (vanish : ∀ p, PowerSeries.jet k M (γ p G)=0) :
    M*S.card ≤ F.totalDegree*G.totalDegree := by
  let := planeJet_finite (k:=k) M
  let ev := AlgHom.pi fun p ↦ (PowerSeries.jet k M).comp (γ p)
  have h := planeCurve_finiteQuotient_length F G irr proper ev (planeArc_jets_surjective S M γ centres param)
    (funext fun p ↦ by change PowerSeries.jet k M (γ p F)=0; rw [on,map_zero]) (funext vanish)
  change finrank k (S → jetRing k M) ≤ _ at h
  simp only [Module.finrank_pi_fintype,planeJet_rank,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul] at h
  change S.card*M ≤ _ at h
  simpa only [Nat.mul_comm M S.card] using h

end DimensionGrowth
