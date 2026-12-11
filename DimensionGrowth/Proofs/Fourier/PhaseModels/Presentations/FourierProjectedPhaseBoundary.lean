/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualPhaseProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.CoordinateGrid

/-! On each original parameter component, the bad values of the phase are
cut out by a polynomial of constant degree on one bounded principal open. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Cylinder
variable {K : Type} [Field K] {p : ℕ}

def lastPhasePolynomial :
    Poly K (p+1) →+* Polynomial (Poly K p) :=
  (finSuccEquiv K p).toRingHom.comp (rename (R:=K) (finRotate (p+1))).toRingHom

/-- The prime of a parameter component times the full affine phase line. -/
def phaseCylinderPrime (Q : PrimeSpectrum (Poly K p)) : PrimeSpectrum (Poly K (p+1)) :=
  PrimeSpectrum.comap ((Polynomial.mapRingHom (Ideal.Quotient.mk Q.asIdeal)).comp lastPhasePolynomial)
    (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial (Poly K p ⧸ Q.asIdeal)))

theorem lastPhasePolynomial_eval (F : Poly K (p+1)) (z : Vec K p) (t : K) :
    ((lastPhasePolynomial F).map (eval z)).eval t = eval (Fin.snoc z t) F := by
  rw [Fin.snoc_eq_cons_rotate]
  exact (eval_eq_eval_mv_eval' z t (rename (finRotate (p+1)) F)).symm.trans (eval_rename ..)

theorem phaseCylinderPrime_points (Q : PrimeSpectrum (Poly K p)) (z : Vec K p) (hz : z ∈ zeroLocus K Q.asIdeal)
    (t : K) : Fin.snoc z t ∈ zeroLocus K (phaseCylinderPrime Q).asIdeal := by
  intro F member
  change (lastPhasePolynomial F).map (Ideal.Quotient.mk Q.asIdeal) ∈ (⊥ : Ideal _) at member
  let g := Ideal.Quotient.lift Q.asIdeal (eval z) hz
  have eq : g.comp (Ideal.Quotient.mk Q.asIdeal) = eval z := RingHom.ext (fun _ ↦ rfl)
  have zero := congrArg (Polynomial.map g) (Ideal.mem_bot.mp member)
  rw [Polynomial.map_map,eq,Polynomial.map_zero] at zero
  rw [aeval_eq_eval,←lastPhasePolynomial_eval,zero,Polynomial.eval_zero]

/-- After excluding a single coefficient that survives at the generic
parameter, the specialized phase equation has its generic degree and its
geometric zero set contains at most that many distinct elements. -/
theorem phaseCylinderCut_coefficients (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))
    (live : d ∉ (phaseCylinderPrime Q).asIdeal) :
    ∃ (h : Poly K p) (m : ℕ), h ∉ Q.asIdeal ∧ h.totalDegree ≤ d.totalDegree ∧ m ≤ d.totalDegree ∧
      ∀ z ∈ zeroLocus K Q.asIdeal,eval z h ≠ 0 →
        ((lastPhasePolynomial d).map (eval z)).natDegree = m ∧
        ∃ E : Finset K,E.card ≤ m ∧ ∀ t : K,t ∈ E ↔ eval (Fin.snoc z t) d = 0 := by
  classical
  let F := lastPhasePolynomial d
  let q := Ideal.Quotient.mk Q.asIdeal
  let G := F.map q
  let m := G.natDegree
  have nz : G ≠ 0 := fun e ↦ live (Ideal.mem_bot.mpr e)
  have nh : F.coeff m ∉ Q.asIdeal := by
    intro bad
    apply (Polynomial.leadingCoeff_ne_zero.mpr nz)
    change G.coeff m=0
    rw [Polynomial.coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr bad
  have conz : F.coeff m ≠ 0 := fun e ↦ nh (e ▸ Q.asIdeal.zero_mem)
  have deg := (totalDegree_coeff_finSuccEquiv_add_le (rename (finRotate (p+1)) d) m conz).trans
    (totalDegree_rename_le (finRotate (p+1)) d)
  refine ⟨F.coeff m,m,nh,(Nat.le_add_right _ _).trans deg,(Nat.le_add_left _ _).trans deg,?_⟩
  intro z hz cut
  let f := F.map (eval z)
  have coeff : f.coeff m ≠ 0 := by simpa only [f,Polynomial.coeff_map] using cut
  have bound : f.natDegree = m := by
    apply Nat.le_antisymm _ (Polynomial.le_natDegree_of_ne_zero coeff)
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    have dead : G.coeff r=0 := Polynomial.coeff_eq_zero_of_natDegree_lt hr
    rw [Polynomial.coeff_map] at dead
    exact (Polynomial.coeff_map ..).trans (hz (F.coeff r) (Ideal.Quotient.eq_zero_iff_mem.mp dead))
  have fnz : f ≠ 0 := fun e ↦ coeff (e ▸ Polynomial.coeff_zero m)
  refine ⟨bound,f.roots.toFinset,f.roots.toFinset_card_le.trans (f.card_roots'.trans_eq bound),fun t ↦ ?_⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots fnz]
  change (f.eval t = 0) ↔ _
  rw [show f.eval t = _ from lastPhasePolynomial_eval d z t]
end Cylinder

/-- Over a dense bounded cut in every original parameter component, at
most N phase values per fibre are omitted by the single projected signed
lissity locus. This same locus works over all finite binary algebras. -/
theorem boundedPhase_uniformResidualFiniteBoundary (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ (h : Poly (Alg k) p) (d : Poly (Alg k) (p+1)) (m : ℕ),
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧ d.totalDegree ≤ N ∧ m ≤ N ∧
          (∀ z ∈ zeroLocus (Alg k) Q.asIdeal,eval z h ≠ 0 → ∃ E : Finset (Alg k),E.card ≤ m ∧
            ∀ t : Alg k,t ∈ E ↔ eval (Fin.snoc z t) d = 0) ∧
          ∀ a ∈ s.2,∀ (Λ : Type) [CommRing Λ] [Finite Λ], (ZMod 2 →+* Λ) →
            integralPhaseProjectionSignedLisseOn p n s a Λ θ (phaseCylinderPrime Q) d := by
  obtain ⟨N,all⟩ := boundedPhase_uniformResidualPhaseProjectionCut b
  refine ⟨N,fun k _ _ p n A size odd ↦ ?_⟩
  obtain ⟨s,θ,parts,cuts⟩ := all k p n A size odd
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨d,live,deg,_,loc⟩ := cuts (phaseCylinderPrime Q)
  obtain ⟨h,m,nh,dh,md,on⟩ := phaseCylinderCut_coefficients Q d live
  exact ⟨h,d,m,nh,dh.trans deg,principalCut_complexity h (dh.trans deg),deg,md.trans deg,fun z hz nz ↦ (on z hz nz).2,loc⟩

end DimensionGrowth.Fourier
