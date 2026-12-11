/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.BoundaryFrameCoordinates

/-! The full-degree root chart for the global projection selected by
the height argument. A unit minor and its one forbidden residue slope
work simultaneously at the base prime and all its extensions. -/

public noncomputable section
open NumberField Matrix Polynomial
namespace DimensionGrowth

theorem frameProjectedRoots_fullDegree {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red)
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (W : Matrix (Fin 3) (Fin 3) (Integers K)) (depth : frameBoundaryDepth red I W)
    (u : ℤ × ℤ) (minor : red W.det ≠ 0) (row : red ((boundaryRows (Integers K) u*W.adjugate) 1 2) ≠ 0)
    (G : Poly K 3) {e : ℕ} (pos : 0 < e) (hom : G.IsHomogeneous e)
    (proj : projectionGeometry I (boundaryCentreMatrix u) G)
    (separate : let S := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0) :
    (projectedInfinityPolynomial G).natDegree = e ∧
      projectedBoundaryChart (projectedInfinityPolynomial G) (RingHom.ker red) := by
  let P := RingHom.ker red
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have deg : (projectedInfinityPolynomial G).natDegree = e := by
    apply (projectedInfinity_degree_iff pos hom).mpr
    intro pole
    obtain ⟨w,on,im,_⟩ := rationalBoundary_preimage I hi geom u G proj separate
      (y := ![1,0]) (fun h ↦ one_ne_zero (congrFun h 0)) pole
    obtain ⟨first,pair⟩ := boundaryLift_coordinates u im
    have nw : w ≠ 0 := fun h ↦ (one_ne_zero : (1:K) ≠ 0)
      (by simpa [h,projectedBoundaryPair,Fin.tail] using (congrFun pair 0).symm)
    obtain ⟨t,_,_,unit,a,_,image⟩ := boundaryFrame_primitiveLift (E := K) red I hi W depth u minor row
      P (NeZero.ne P) (by ext v; exact iff_of_eq (congrArg (· ∈ P) (RingOfIntegers.coe_injective rfl)))
      1 le_rfl (fun v hv ↦ by
        rw [pow_one]
        exact (congrArg (· ∈ P) (RingOfIntegers.coe_injective rfl) : _ = (v ∈ P)).mpr hv) w nw first on
    rw [pair] at image
    apply unit
    have zero := congrFun image 1
    simp only [Pi.smul_apply,smul_eq_mul,Fin.isValue,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_zero] at zero
    exact (RingOfIntegers.coe_injective (zero.trans (map_zero (algebraMap (Integers K) K)).symm)) ▸ P.zero_mem
  refine ⟨deg,?_⟩
  have np : projectedInfinityPolynomial G ≠ 0 := fun h ↦ (Nat.ne_of_gt pos) (by simpa [h] using deg.symm)
  obtain ⟨E,fd,split,lifts⟩ := projectedBoundary_commonField I u G proj np
  let : NumberField E := NumberField.of_module_finite K E
  let Q : P.primesOver (Integers E) := Classical.choice inferInstance
  have nQ : Q.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (NeZero.ne P) Q.property
  let j := algebraMap (Integers K) (Integers E)
  have under : Q.val.comap j = P := (Ideal.LiesOver.over (P := Q.val) (p := P)).symm
  let S := Localization.AtPrime Q.val
  let d := algebraMap (Integers E) S
  let ψ := Localization.mapToFractionRing E Q.val.primeCompl S Q.val.primeCompl_le_nonZeroDivisors
  let M := (boundaryRows (Integers K) u*W.adjugate).map j
  obtain ⟨r,hr,power,above⟩ := extendedPrime_localPower P (NeZero.ne P) Q.val nQ
  have localize {s : Integers E} (h : s^2 ∈ Q.val^r) : (d s)^2 ∈ (P.map j).map d := by
    rw [power,← IsLocalization.AtPrime.map_eq_maximalIdeal Q.val S,← Ideal.map_pow,← map_pow]
    exact Ideal.mem_map_of_mem d h
  refine ⟨E,inferInstance,inferInstance,inferInstance,Q.val,inferInstance,inferInstance,nQ,split,M.map d,?_⟩
  intro x root
  obtain ⟨w,on,im⟩ := lifts x root
  obtain ⟨first,pair⟩ := boundaryLift_coordinates u (y := ![x,1]) im
  have nw : w ≠ 0 := fun h ↦ (one_ne_zero : (1:E) ≠ 0)
    (by simpa [h,projectedBoundaryPair,Fin.tail] using (congrFun pair 1).symm)
  obtain ⟨t,h0,h1,den,a,_,image⟩ := boundaryFrame_primitiveLift red I hi W depth u minor row
    Q.val nQ under r hr above w nw first on
  rw [pair] at image
  have val (i : Fin 2) : ψ ((M.map d *ᵥ (d ∘ t)) i) = a*(![x,1] i) := by
    rw [← d.map_mulVec,ψ.commutes]; exact congrFun image i
  refine ⟨d ∘ t,localize h0,localize h1,?_,?_⟩
  · rw [← d.map_mulVec]
    exact IsLocalization.map_units S (⟨(M *ᵥ t) 1,den⟩ : Q.val.primeCompl)
  · change x*ψ ((M.map d *ᵥ (d ∘ t)) 1) = ψ ((M.map d *ᵥ (d ∘ t)) 0)
    rw [val,val]; simp [mul_comm]

end DimensionGrowth
