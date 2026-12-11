/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeRows
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedEndpoint
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The three conditions on a bad translated endpoint, counted in the original
number-field shift lattice, and the resulting masked opposite-scalar error. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The actual small-prime shifts of geometric Hessian rank at most two
save three factors of the short scale, uniformly in the reduced cubic. -/
theorem planeBase_lowShiftCount (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ a ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/3:ℝ)
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(4/3:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → singularCodim F 3 → (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
            let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
            let low := fun h ↦ (hessian (geometric F) (extendVec (algebraMap k (Alg k)) (red h))).rank ≤ 2
            (D.card:ℝ) ≤ a*L^n ∧ ((D.filter low).card:ℝ) ≤ a*L^(n-3) := by
  obtain ⟨c,support⟩ := planeBase_originalOppositeSupport n
  obtain ⟨a,one,B₀,count⟩ := twoPrimeScaleShiftGrid (1/3) (2/3) (4/3) (by norm_num) (by norm_num) (by norm_num) K n c
  refine ⟨a,one,B₀,?_⟩
  intro B large L I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo cod model D sub red low
  let T := {h | (hessian (geometric F) h).rank≤2}
  obtain ⟨complex,codim,_⟩ := support k F char geo cod model
  obtain ⟨allShifts,strata⟩ := count B large I J small big apart
  have few := strata T 3 complex codim
  have filtered : ((D.filter low : Finset _) : Set _) ⊆
      {h ∈ shiftPool (K:=K) n I B | geomGrid T (red h)} :=
    fun _ mem ↦ ⟨sub (Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2⟩
  simpa only [Set.ncard_coe_finset] using And.intro (allShifts.subset sub).2 (few.subset filtered).2

/-- Averaging the two deleted endpoints over the actual shifts at the selected
ideals. Both the members and their hyperplane masks may vary with the prime. -/
theorem planeBase_deletedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 3≤n)
    (A : ℝ) (one : 1≤A) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(4/3:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → singularCodim F 3 → (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
        ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
        ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
        ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
          (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
            ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
          let S := {x | geomGrid O x}
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/3:ℝ))^n ≤
              C*B^((n:ℝ)-10/3) := by
  obtain ⟨a,ha,B₁,shifts⟩ := planeBase_lowShiftCount K n
  obtain ⟨C,B₂,cp,average⟩ := oppositeDeleted_averageAt (1/3) (4/3) 3 (by norm_num) (by norm_num) K n b hn (by omega) A a one (zero_le_one.trans ha)
  refine ⟨C,max B₁ B₂,cp,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char geo cod model H O adm D sub W wt
  obtain ⟨allShifts,few⟩ := shifts B ((le_max_left ..).trans large) I J small big apart F char geo cod model D sub
  simpa only [show ∀ x : ℝ,x-2-4/3=x-10/3 from fun _ ↦ by ring] using
    average B ((le_max_right ..).trans large) J big F geo.1 H O adm D W wt allShifts few

/-- Both deleted endpoints use the actual rank-eight open. The estimate
is uniform in the number field’s pair of selected prime ideals and in F. -/
theorem planeBase_originalDeletedOppositeAverage (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A : ℝ) (one : 1≤A) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(4/3:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → singularCodim F 3 → (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
        ∀ (_E : PlaneBaseEndpointData F),
        ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
        ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
          (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
            ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
          let S := {x | (hessian F x).rank=8}
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/3:ℝ))^n ≤
              C*B^((n:ℝ)-10/3) := by
  by_cases hn : 3≤n
  · obtain ⟨C,B₀,cp,average⟩ := planeBase_deletedOppositeAverage K n (n+14) hn A one
    refine ⟨C,B₀,cp,?_⟩
    intro B large I J sm big apart
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    intro k _ F char geo cod model E D pool W weights red S
    have mask : {x : Vec k n | geomGrid ((baseSpace E.hyperplane : Set (Vec (Alg k) n))ᶜ) x} =
        {x | (hessian F x).rank=8} := by
      ext x
      change x∉rationalPart (baseSpace E.hyperplane) ↔ (hessian F x).rank=8
      rw [rationalPart_baseSpace]
      refine ⟨E.outside x,fun high on ↦ ?_⟩
      have lo := (E.marked x).mp on
      omega
    let value (V : Set (Vec k n)) :=
      (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask V (red h) (red x)
        then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/3:ℝ))^n
    change value S≤_
    apply le_trans (congrArg value mask.symm).le
    exact average B large I J sm big apart F char geo cod model _ _ E.admissible D pool W weights
  · refine ⟨0,0,le_rfl,?_⟩
    intro B large I J sm big apart
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    intro k _ F char geo cod model E
    have total := E.quotient.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr E.onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at total
    omega

end DimensionGrowth
