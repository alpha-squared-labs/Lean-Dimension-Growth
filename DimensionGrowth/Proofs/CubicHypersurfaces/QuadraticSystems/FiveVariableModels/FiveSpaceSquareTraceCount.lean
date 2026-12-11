/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTrace
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.InvariantResidualHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal

/-! Divisibility for the residual quadratic on a square polar trace.
The anchor is an actual integral point of the retained section and all
heights are original relative heights over the fixed number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- If the trace is contained in the cubic and all active restricted
polars are scalar multiples of its squared normal, the residual
quadratic supplies the missing quotient width on the open hyperplane.
The normal, short space and cubic may vary within the height budget. -/
theorem smallRadical_squarePolarOpenImage (flag : Claim.divisibilityOnFlag) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 0 < n) (D η : ℝ) (one : 1 ≤ D) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (W U : Submodule K (Vec K n)) (a : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → 2 ≤ B → a ≠ 0 → finrank K W+1=n →
      let H := LinearMap.ker (dotProductEquiv K _ a)
      U ≤ W ⊓ H → (U:Set _) ⊆ singularCone F → planeHeight W ≤ D*B^D → planeHeight U ≤ D*B^D →
      Height.mulHeight a ≤ D*B^D → coeffHeight F ≤ D*B^D → (∀ x ∈ W ⊓ H, eval x F=0) →
      (∀ u ∈ U, ∃ t : K, ∀ x ∈ W, eval x (polar F u)=t*(a ⬝ᵥ x)^2) →
      (∀ s ∈ W, s ∉ H → s ∈ zeroBox F B → ∃ x ∈ W ⊓ H, eval x (polar F s) ≠ 0) →
      CardBound (U.mkQ '' {x | x ∈ W ∧ x ∉ H ∧ x ∈ zeroBox F B})
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  classical
  obtain ⟨p,hp,height⟩ := traceResidualQuadric_height K n hn
  let M := max (max D (D*2+2)) (p*D^2)
  have dM : D ≤ M := (le_max_left ..).trans (le_max_left ..)
  have eM : D*2+2 ≤ M := (le_max_right ..).trans (le_max_left ..)
  have pM : p*D^2 ≤ M := le_max_right ..
  have mOne := one.trans dM
  obtain ⟨f,count⟩ := flag K n 2 M η mOne pos
  let c := max 1 f
  have cp : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨c,cp,?_⟩
  intro F W U a B cubic big na dim H inside sing wSize uSize aSize fSize van square witness
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  let S := {x | x ∈ W ∧ x ∉ H ∧ x ∈ zeroBox F B}
  change CardBound (U.mkQ '' S) _
  rcases S.eq_empty_or_nonempty with empty | ⟨s,sw,off,point⟩
  · rw [empty,Set.image_empty]
    exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
  have ax (x : Vec K n) : x ∈ H ↔ a ⬝ᵥ x=0 := Iff.rfl
  obtain ⟨x,xt,nonzero⟩ := witness s sw off point
  obtain ⟨openPts,proper,invariant⟩ := squarePolar_residualFlag cubic W U a s sw (fun zero ↦ off ((ax _).mpr zero))
    point.2 (fun u hu ↦ (inside hu).2) sing square (fun x wx hx ↦ van x ⟨wx,(ax x).mpr hx⟩)
    ⟨x,xt.1,(ax x).mp xt.2,nonzero⟩
  let Q := traceResidualQuadric F a s
  have enlarge {z : ℝ} (small : z ≤ D*B^D) : z ≤ M*B^M :=
    small.trans (mul_le_mul dM (Real.rpow_le_rpow_of_exponent_le bo dM) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne))
  have qSize : coeffHeight Q ≤ M*B^M := calc
    _ ≤ p*coeffHeight F*Height.mulHeight a*B^2 := height F a s B cubic na bo point.1
    _ ≤ p*(D*B^D)*(D*B^D)*B^2 := by gcongr
    _ = (p*D^2)*B^(D*2+2) := by
      rw [Real.rpow_add bp (D*2) 2,show B^(D*2)=(B^D)^2 from Real.rpow_mul_natCast bp.le D 2,
        show B^(2:ℝ)=B^(2:ℕ) from Real.rpow_natCast ..]
      ring
    _ ≤ _ := mul_le_mul pM (Real.rpow_le_rpow_of_exponent_le bo eM) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have hd : finrank K H+1=n := by
    simpa [H] using (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  obtain ⟨z,wz,hz,nz⟩ := proper
  have raw := count W H U Q B big inside hd (fun sub ↦ off (sub sw)) (enlarge wSize)
    (enlarge ((hyperplane_height_le_givenNormal H a na rfl).trans aSize)) (enlarge uSize)
    (traceResidualQuadric_homogeneous cubic a s) qSize ⟨z,⟨wz,(ax z).mpr hz⟩,nz⟩
    (fun z hz u hu ↦ invariant z hz.1 ((ax z).mp hz.2) u hu)
  have rank : (finrank K W:ℝ)+1=n := by exact_mod_cast dim
  rw [show (finrank K W:ℝ)-finrank K U-1+η=(n:ℝ)-finrank K U-2+η by linarith] at raw
  apply (raw.subset (S:=U.mkQ '' S) (Set.image_mono ?_)).weaken
  · gcongr; exact le_max_right ..
  · rintro z ⟨zw,zh,box⟩
    exact ⟨zw,zh,box.1,openPts z zw (fun zero ↦ zh ((ax z).mpr zero)) box.2⟩

end DimensionGrowth
