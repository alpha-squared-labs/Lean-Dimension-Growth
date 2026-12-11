/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZero
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.InvariantSmoothFibreCount
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.InvariantVertexFibres

/-! The count from two short directions on an invariant hyperplane section in the original
integral box over every fixed number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The full two-short-direction implication. On the smooth binary
fibres we may use the square-root conic estimate for either positive
rank under the stated successive-minima hypotheses. A zero critical
polynomial forces the rank-zero case or parallel vertex lines. -/
theorem twoShortDirections_of_affineCurves (flag : Claim.divisibilityOnFlag) (lattice : Claim.latticeMinima)
    (curvesIn : CurveCountingInput) : Claim.twoShortDirections := by
  classical
  intro K _ _ n A η hA hη
  by_cases hn : 3 ≤ n
  · obtain ⟨e,pe,frames⟩ := invariantBinary_smoothFibreCount_of_curves curvesIn lattice K n A (η/2) (by positivity)
    obtain ⟨s,ps,smooth⟩ := twoShortDirections_sqrtFibres lattice flag K n hn A η e hA hη pe
    let R := 2*(2:ℝ)^(n*finrank ℚ K)
    have rp : 0 < R := by dsimp [R]; positivity
    obtain ⟨v,pv,vertexLines⟩ := twoShortDirections_smallFibres lattice flag K n hn A η R hA hη rp
    obtain ⟨c,pc,zeroBlock⟩ := twoShortDirections_rankZero lattice flag K n hn A η hA hη
    obtain ⟨h,ph,cutH⟩ := cubicHyperplane_zeroBox K n
    obtain ⟨g,pg,cutQ⟩ := cubicQuadric_zeroBox K n
    let C := c+v+s+h+g
    have cp : 0 < C := by dsimp [C]; positivity
    refine ⟨C,cp,?_⟩
    intro F H E D B cubic normal big coeff inv high free sub rank p q prod short width
    have unit : 1 ≤ B := by linarith
    have bp := zero_lt_one.trans_le unit
    let P := B^((n:ℝ)-2+η)
    have nP : 0 ≤ P := Real.rpow_nonneg bp.le _
    have powers : B^((n:ℝ)-2) ≤ P := Real.rpow_le_rpow_of_exponent_le unit (by linarith)
    obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H inv.1
    obtain ⟨original,eq⟩ := invariantSection_polarFactorMap cubic.1 inv a na ker
    let L := original.comp (Submodule.inclusion sub)
    have factor (u : D) : polar F u = linForm a*linForm (L u) := eq (Submodule.inclusion sub u)
    have onD (u : D) : a ⬝ᵥ (u:Vec K n) = 0 := show (u:Vec K n) ∈ LinearMap.ker (dotProductEquiv K _ a) from
      ker ▸ (sub.trans inv.2.1) u.property
    have off {x : Vec K n} (hx : x ∉ H) : a ⬝ᵥ x ≠ 0 := fun z ↦ hx
      (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from z))
    obtain ⟨b,fibre⟩ := frames D rank
    let Q := invariantBinaryLevelQuadric L (b 0) (b 1)
    have withinH := (cutH F H B cubic inv.1 unit).weaken (mul_le_mul_of_nonneg_left powers ph.le)
    by_cases zero : Q = 0
    · rcases invariantBinary_zeroLevel_cases D b L (invariantPolar_symmetric F D a L na onD factor) zero with
        radical | ⟨u,nu,prop⟩
      · exact (zeroBlock F H E D a L B cubic normal big coeff inv free sub rank prod width ker factor radical).weaken
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : c ≤ C) nP)
      let S := {x | x ∉ H ∧ x ∈ zeroBox F B}
      have main : CardBound S (v*P) := by
        apply vertexLines F H E D B S cubic big coeff inv free sub rank prod (Set.Subset.rfl)
        intro x hx
        have bound := invariantBinary_vertexFibreCount F D a L u x B bp.le free hx.2 (off hx.1) onD factor nu prop
        exact (bound.subset (S := {z ∈ S | D.mkQ z = D.mkQ x}) (fun z hz ↦ ⟨hz.1.2,hz.2⟩)).weaken
          (le_mul_of_one_le_right rp.le (Real.one_le_rpow unit (by positivity)))
      have all := (withinH.union main).subset (S := zeroBox F B) (fun x hx ↦ by
        by_cases inH : x ∈ H
        · exact Or.inl ⟨hx,inH⟩
        · exact Or.inr ⟨inH,hx⟩)
      apply all.weaken
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nP
    · let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ eval x Q ≠ 0}
      have pq : p ≤ q := relMinimum_mono D (by decide) (by omega)
      have main : CardBound S (s*P) := by
        apply smooth F H E D B S cubic big coeff inv free sub rank prod short (fun _ hx ↦ hx.1)
        intro x hx
        have bound := fibre F a L x B big (pq.trans width) na onD factor hx.1.2 (off hx.1.1) hx.2
        exact bound.subset (fun z hz ↦ ⟨hz.1.1.2,hz.2⟩)
      have withinQ := (cutQ F Q B cubic (invariantBinaryLevelQuadric_homogeneous L (b 0) (b 1)) zero unit).weaken
        (mul_le_mul_of_nonneg_left powers pg.le)
      have all := ((withinH.union withinQ).union main).subset (S := zeroBox F B) (by
        intro x hx
        by_cases inH : x ∈ H
        · exact Or.inl (Or.inl ⟨hx,inH⟩)
        by_cases inQ : eval x Q = 0
        · exact Or.inl (Or.inr ⟨hx,inQ⟩)
        exact Or.inr ⟨⟨inH,hx⟩,inQ⟩)
      apply all.weaken
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nP
  · refine ⟨1,zero_lt_one,?_⟩
    intro F H E D B _ _ _ _ _ high
    exact (hn (high.trans (E.finrank_le.trans_eq (finrank_fin_fun K)))).elim

theorem twoShortDirections_of_invariantSection (flag : Claim.divisibilityOnFlag) (lattice : Claim.latticeMinima)
    (pub : Claim.publishedCounting) : Claim.twoShortDirections :=
  twoShortDirections_of_affineCurves flag lattice (curveCountingInput_of_published pub)

end DimensionGrowth
