/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! In the three- and four-heavy cases, five sufficiently narrow original
quotient coordinates already count any points they distinguish in the
actual image of the integral box. All fibres refer to the same box. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def distinguishedByFive {k : Type} (S : Set (Vec k 7)) (w : Vec ℝ 7) (y : Vec k 7) : Prop :=
  ∃ p : Fin 5 → Fin 7, (∑ i, w (p i)) ≤ 5/2 ∧ ∀ z ∈ S, z ∘ p = y ∘ p → z = y

/-- The finite sum runs over coordinate selections; a selection may
distinguish a different set in each parameter fibre. -/
theorem fiveCoordinateImage_count (K : Type) [Field K] [NumberField K] (S : Set (Vec K 7))
    (w : Vec ℝ 7) (H V : ℝ) (hH : 1 ≤ H) (hV : 1 ≤ V) (nonneg : ∀ i, 0 ≤ w i)
    (box : S ⊆ rectBox (fun i ↦ V*H^(w i))) :
    CardBound {y ∈ S | distinguishedByFive S w y}
      (((Fintype.card (Fin 5 → Fin 7):ℝ)*((3:ℝ)^finrank ℚ K)^5)*(V^5*H^(5/2:ℝ))) := by
  classical
  let c := (3:ℝ)^finrank ℚ K
  let pts (p : Fin 5 → Fin 7) := {y ∈ S | (∑ i, w (p i)) ≤ 5/2 ∧ ∀ z ∈ S, z ∘ p = y ∘ p → z = y}
  have bound (p) : CardBound (pts p) (c^5*(V^5*H^(5/2:ℝ))) := by
    by_cases hp : (∑ i, w (p i)) ≤ 5/2
    · let T (i : Fin 5) := V*H^(w (p i))
      have unit (i) : 1 ≤ T i := one_le_mul_of_one_le_of_one_le hV (Real.one_le_rpow hH (nonneg _))
      have grid := (rectangularIntegralGrid K T unit).1
      have maps : Set.MapsTo (fun y : Vec K 7 ↦ y ∘ p) (pts p) (rectBox T) := fun y hy i ↦ box hy.1 (p i)
      have inj : Set.InjOn (fun y : Vec K 7 ↦ y ∘ p) (pts p) := fun _ hx _ hy eq ↦ hy.2.2 _ hx.1 eq
      refine ⟨Set.Finite.of_injOn maps inj grid.1,((Nat.cast_le.mpr
        (Set.ncard_le_ncard_of_injOn _ maps inj grid.1)).trans grid.2).trans ?_⟩
      have volume : (∏ i, T i) = V^5*H^(∑ i, w (p i)) := by
        simp only [T,Finset.prod_mul_distrib,Fin.prod_const,Real.rpow_sum_of_pos (zero_lt_one.trans_le hH)]
      rw [volume]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hp)
        (pow_nonneg (zero_le_one.trans hV) _)) (by positivity)
    · have empty : pts p = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hp hy.2.1
      rw [empty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
  have all := cardBound_of_finite_cover {y ∈ S | distinguishedByFive S w y} pts (by
    rintro y ⟨ys,p,cost,unique⟩
    exact ⟨p,ys,cost,unique⟩) bound
  exact all.weaken (le_of_eq (by dsimp only [c]; ring))

def heavyUndistinguished {K : Type} [Field K] [NumberField K] (F : Poly K 9)
    (L : Vec K 9 →ₗ[K] Vec K 7) (w : Vec ℝ 7) (R : ℝ) : Set (Vec K 9) :=
  {x ∈ zeroBox F R | ¬ distinguishedByFive (L '' zeroBox F R) w (L x)}

theorem fivefoldHeavy_distinguishedCount (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (A M : ℝ) (hA : 1 ≤ A) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (L : Vec K 9 →ₗ[K] Vec K 7) (w : Vec ℝ 7) (B : ℝ),
      Function.Surjective L → (∀ i, 0 ≤ w i) → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      (L '' integralBox K 9 (M*B) ⊆ rectBox (fun i ↦ A*(M*B)*(A*coeffHeight F)^(w i))) →
      B ≤ relMinimum (LinearMap.ker L) 1 →
      CardBound {x ∈ zeroBox F (M*B) | distinguishedByFive (L '' zeroBox F (M*B)) w (L x)} (C*B^7) := by
  obtain ⟨D,hD,fibres⟩ := longVertexFibreBounds lattice K 9
  let c := (Fintype.card (Fin 5 → Fin 7):ℝ)*((3:ℝ)^finrank ℚ K)^5
  have cp : 0 < c := by dsimp [c]; positivity
  let C := c*((A*M)^5*A^(5/2:ℝ))*(D*M^2)
  have ap := zero_lt_one.trans_le hA
  have mp := zero_lt_one.trans_le hM
  have dp := zero_lt_one.trans_le hD
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro F L w B onto nonneg hB low frame long
  have bp := zero_lt_one.trans_le hB
  let H := A*coeffHeight F
  let V := A*(M*B)
  let S := L '' zeroBox F (M*B)
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hM hB)
  have grid := fiveCoordinateImage_count K S w H V ho vo nonneg (by rintro _ ⟨x,hx,rfl⟩; exact frame ⟨x,hx.1,rfl⟩)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have counted := linearImageBox_by_fibres L onto
    (S := {x ∈ zeroBox F (M*B) | distinguishedByFive S w (L x)})
    (I := {y ∈ S | distinguishedByFive S w y}) (fun _ h ↦ h.1.1)
    (fun x hx ↦ ⟨⟨x,hx.1,rfl⟩,hx.2⟩) grid (by positivity : 0 ≤ D*M^2)
    (fun z ↦ by simpa using fibres (LinearMap.ker L) 0 2 (by omega) z M B hM hB long)
  have saving : (coeffHeight F)^(5/2:ℝ) ≤ B^2 := calc
    _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
    _ = B^((19/25:ℝ)*(5/2)) := (Real.rpow_mul bp.le ..).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (19/25:ℝ)*(5/2) ≤ 2)).trans_eq (Real.rpow_two B)
  apply counted.weaken
  change c*(V^5*H^(5/2:ℝ))*(D*M^2) ≤ C*B^7
  have h : H^(5/2:ℝ) ≤ A^(5/2:ℝ)*B^2 := by
    have hf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
    rw [show H = A*coeffHeight F from rfl,Real.mul_rpow ap.le hf]
    gcongr
  calc
    _ ≤ c*(V^5*(A^(5/2:ℝ)*B^2))*(D*M^2) := by gcongr
    _ = _ := by dsimp only [C,V]; ring

end DimensionGrowth
