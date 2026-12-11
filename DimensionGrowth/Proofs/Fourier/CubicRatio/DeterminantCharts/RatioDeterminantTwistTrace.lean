/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantResiduePhase
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantPhaseBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound

/-! On the rational twist with equation U s² = d ρ(1−ρ), the coordinate
y = d s identifies its signed sum with the ground-field trace on the chart
with coefficient U/d³. -/
public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.RatioLeray
open SixRegular SixRegularPencil
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
variable {k : Type} [Field k] [Fintype k]

theorem ratioTrace_eq_residueConicPhase (ψ : AddChar k ℂ) (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2)
    (U d κ c : k) (nd : d ≠ 0) :
    ratioTrace ψ P v l U d (-κ) c =
      ((quadraticChar k (-1) : ℂ)*ψ c) *
        extensionSum (residueConicPhase P v l (U/d^3) κ) (Algebra.ofId k (Alg k)) ψ 0 := by
  let T (x : Vec k 4) : ℂ :=
    if x 2*(1-x 2) ≠ 0 ∧ U/d^3*(x 3)^2 = x 2*(1-x 2) ∧ regularAt P (front (m:=2) (n:=2) x)
    then (quadraticChar k (P.matrix (front (m:=2) (n:=2) x)).det : ℂ) *
      ψ (x 3*pencilPhase P v l (front (m:=2) (n:=2) x)-κ*x 2) else 0
  let e : (Vec k 2 × (k × k)) ≃ Vec k 4 :=
    ((Equiv.refl _).prodCongr (((Equiv.refl k).prodCongr (Equiv.mulLeft₀ d nd)).trans
      (finTwoArrowEquiv k).symm)).trans (Fin.appendEquiv 2 2)
  rw [residueConicPhase_sum]
  change _ = _ * ∑ x, T x
  rw [←e.sum_comp T,Fintype.sum_prod_type,mul_sum]
  unfold ratioTrace
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type,mul_sum]
  simp only [quadricZeroCentreRatios,quadricConicFibreSum,sum_filter]
  by_cases reg : regularAt P t
  · simp only [reg,ite_true,mul_sum]
    apply sum_congr rfl
    intro r _
    have den : r*(1-r) ≠ 0 ↔ r ≠ 0 ∧ r ≠ 1 := mul_ne_zero_iff.trans (and_congr_right fun _ ↦ sub_ne_zero.trans ne_comm)
    by_cases ok : r ≠ 0 ∧ r ≠ 1
    · rw [ite_eq_left ok]
      apply sum_congr rfl
      intro s _
      have head : front (m:=2) (n:=2) (e (t,r,s)) = t := funext (Fin.append_left t ![r,d*s])
      have eq : U/d^3*(d*s)^2 = r*(1-r) ↔ s^2*U=d*r*(1-r) := by
        rw [show U/d^3*(d*s)^2 = s^2*U/d by field_simp,div_eq_iff nd]
        ring_nf
      simp only [T,head,show e (t,r,s) 2=r from rfl,show e (t,r,s) 3=d*s from rfl,
        reg,and_true,eq]
      by_cases fibre : s^2*U=d*r*(1-r)
      · rw [ite_eq_left fibre,ite_eq_left (And.intro (den.mpr ok) fibre)]
        have arg : (d*pencilPhase P v l t)*s+ -κ*r+c = c+(d*s*pencilPhase P v l t-κ*r) := by ring
        rw [arg,AddChar.map_add_eq_mul,show -(P.matrix t).det = (-1)*(P.matrix t).det by ring,map_mul,Int.cast_mul]
        ring
      · rw [ite_eq_right fibre,ite_eq_right (fun h ↦ fibre h.2),mul_zero,mul_zero]
    · simp only [ok,ite_false]
      apply Eq.symm
      apply sum_eq_zero
      intro s _
      simp only [T,show e (t,r,s) 2=r from rfl,den,ok,false_and,ite_false,mul_zero]
  · rw [ite_eq_right reg,mul_sum]
    symm
    apply sum_eq_zero
    intro r _
    rw [mul_sum]
    apply sum_eq_zero
    intro s _
    have head : front (m:=2) (n:=2) (e (t,r,s)) = t := funext (Fin.append_left t ![r,d*s])
    simp only [T,head,reg,and_false,ite_false,mul_zero]

/-- Pointwise estimates on both rational twists of one fixed pencil. -/
@[expose] def RationalTwistBoundsAt (P : Pencil k 6) (C : ℕ) : Prop :=
  ∀ (v : Vec k 6) (l : Vec k 2) (U d κ c : k), U ≠ 0 → d ≠ 0 →
  let G := geometricPencil P
  let V := extendVec (algebraMap k (Alg k)) v
  let L := extendVec (algebraMap k (Alg k)) l
  (¬ ∃ a, ∀ t, regularAt G t → pencilPhase G V L t = a) →
  ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
  ‖ratioTrace ψ P v l U d (-κ) c‖ ≤ C * residueSize k^(5/2:ℝ) ∧
  ((κ ≠ 0 ∨ Fin.append V L ∉ determinantExceptionalSet G ψ) →
    ‖ratioTrace ψ P v l U d (-κ) c‖ ≤ C * residueSize k^2)

private theorem rationalTwists_of_conicCutoffs :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil k 6),
        (∀ (V : Vec (Alg k) 6) (L : Vec (Alg k) 2),
          (¬ ∃ a, ∀ t, regularAt (geometricPencil P) t → pencilPhase (geometricPencil P) V L t = a) →
          ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (U κ : Alg k), U ≠ 0 →
          let F := dilation (determinantPencilFibre (k:=k) (geometricPencil P) V L)
          let A := ratioPullback F U κ true
          (∀ d ≥ 6, referenceEtale.rank A ψ 0 d = 0) ∧
          ((κ ≠ 0 ∨ Fin.append V L ∉ determinantExceptionalSet (geometricPencil P) ψ) →
            ∀ d ≥ 5, referenceEtale.rank A ψ 0 d = 0)) →
        RationalTwistBoundsAt P C := by
  obtain ⟨C,p,bound⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti 12
  refine ⟨C,max p 2,?_⟩
  intro k _ _ large P ranks v l U d κ c nu nd G V L nonconst ψ nt
  let A := residueConicPhase P v l (U/d^3) κ
  let j := Algebra.ofId k (Alg k)
  let emb := algebraMap k (Alg k)
  have nz : emb (U/d^3) ≠ 0 := (map_ne_zero emb).mpr (div_ne_zero nu (pow_ne_zero _ nd))
  have cut := ranks V L nonconst ψ nt _ (emb κ) nz
  have est := (bound k 0 4 A ψ (by omega) (by omega) (residueConicPhase_definedOver P v l (U/d^3) κ)
    (determinantRatio_bounded_twelve G V L (emb (U/d^3)) (emb κ) true) nt k j 0).1
  have z : extendVec j.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim _ _
  rw [z] at est
  rw [ratioTrace_eq_residueConicPhase ψ P v l U d κ c nd,norm_mul,norm_mul]
  have sign : ‖(quadraticChar k (-1) : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:k) ≠ 0)) with h|h <;> rw [h] <;> norm_num
  rw [sign,one_mul,show ‖ψ c‖ = 1 from ψ.norm_apply c,one_mul]
  refine ⟨by simpa using est 5 fun i hi ↦ cut.1 i (by omega),fun ordinary ↦ ?_⟩
  have sharp := cut.2 (ordinary.imp_left (fun h ↦ (map_ne_zero emb).mpr h))
  convert est 4 (fun i hi ↦ sharp i (by omega)) using 1; norm_num

/-- Both degrees from the geometric cutoff give estimates on each rational twist.
The threshold and the constant are uniform in the twist, the pencil and the field. -/
theorem determinantRationalTwist_bounds :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) (U d κ c : k), P.regular → U ≠ 0 → d ≠ 0 →
      let G := geometricPencil P
      let V := extendVec (algebraMap k (Alg k)) v
      let L := extendVec (algebraMap k (Alg k)) l
      (¬ ∃ a, ∀ t, regularAt G t → pencilPhase G V L t = a) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      ‖ratioTrace ψ P v l U d (-κ) c‖ ≤ C * residueSize k^(5/2:ℝ) ∧
      ((κ ≠ 0 ∨ Fin.append V L ∉ determinantExceptionalSet G ψ) →
        ‖ratioTrace ψ P v l U d (-κ) c‖ ≤ C * residueSize k^2) := by
  obtain ⟨C,a,convertRanks⟩ := rationalTwists_of_conicCutoffs
  obtain ⟨b,ranks⟩ := determinantNonconstant_ratioRanks
  refine ⟨C,max a b,fun k _ _ large P v l U d κ c reg ↦ ?_⟩
  refine (convertRanks k (by omega) P ?_) v l U d κ c
  exact fun V L nc ψ nt U κ nz ↦ ranks k (by omega) _ V L
    (geometricPencil_regular_of_regular P reg) nc ψ nt U κ nz true

/-- Rational twist bounds on the geometric minimum-rank-three locus used
in `Claim.sixVariableRegularPencil`, with its given `Claim.ratioDescent` comparison. -/
theorem determinantRationalTwist_bounds_of_ratioDescent (descent : Claim.ratioDescent referenceEtale) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil k 6), P.regular → (geometricPencil P).minRank 3 → RationalTwistBoundsAt P C := by
  obtain ⟨C,a,convertRanks⟩ := rationalTwists_of_conicCutoffs
  obtain ⟨b,ranks⟩ := determinantNonconstant_ratioRanks_of_ratioDescent descent
  refine ⟨C,max a b,fun k _ _ large P reg minimum ↦ convertRanks k (by omega) P ?_⟩
  exact fun V L ↦ ranks k (by omega) _ V L (geometricPencil_regular_of_regular P reg) minimum

end DimensionGrowth.RatioLeray
