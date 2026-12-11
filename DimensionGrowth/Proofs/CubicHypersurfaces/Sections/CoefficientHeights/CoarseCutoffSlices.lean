/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySliceFrames
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection

/-! Reduction of the coarse coefficient-height cutoff to an affine three-variable estimate.
Both the complement and its height cost are fixed before the cubic and
the box. The top-height threshold is tested in the enlarged box. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A finite list of ternary frames has completions with one common
height factor, chosen before the equation and the box. -/
theorem finiteTernaryCompletions (K : Type) [Field K] [NumberField K] (s : ℕ)
    (frames : Finset (Fin 3 → Vec ℤ (3+s))) :
    ∃ M ≥ (1 : ℝ), ∀ A ∈ frames,
      let L := ternaryFrameMap (fun i j ↦ (A i j : K))
      Function.Injective L → ∃ e : Vec K (3+s) ≃ₗ[K] Vec K (3+s),
        (∀ x : Vec K 3, e (Fin.append x (0 : Vec K s)) = L x) ∧
        ∀ (F : Poly K (3+s)) (B : ℝ), F.IsHomogeneous 3 → 1 ≤ B →
          (atHeight (hypersurface F) B).ncard ≤
            (zeroBox (linearPullback e.toLinearMap F) (M*B)).ncard := by
  classical
  let cols (A : Fin 3 → Vec ℤ (3+s)) (i j) := (A i j : K)
  let I := {A : frames // Function.Injective (ternaryFrameMap (cols A.val))}
  let _ := Fintype.ofFinite I
  have : Nonempty (Fin (3+s)) := ⟨⟨0, by omega⟩⟩
  choose e complete using fun i : I ↦ completeTernaryFrame _ i.property
  choose m hm transfer using fun i ↦ projectiveBoxInCoordinates (e i)
  let M := 1 + ∑ i, m i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hm i))
  have le (i) : m i ≤ M := (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hm j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨M,hM,?_⟩
  intro A hA
  dsimp only
  intro inj
  let i : I := ⟨⟨A,hA⟩,inj⟩
  refine ⟨e i, complete i, ?_⟩
  intro F B hom hB
  apply (transfer i F hom B hB).trans
  apply Set.ncard_le_ncard _ (zeroBox_finite _ _ (one_le_mul_of_one_le_of_one_le hM hB))
  intro x hx
  exact ⟨⟨hx.1.1, fun j v ↦ (hx.1.2 j v).trans
    (mul_le_mul_of_nonneg_right (le i) (zero_le_one.trans hB))⟩, hx.2⟩

/-- The remaining affine estimate permits any fixed positive constant in the
height threshold. Its counting constant must be uniform in all coefficients,
including those of degree at most two. -/
theorem normalCutoff_of_affineSlices
    (restriction : Claim.retainedTernaryRestriction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) {ν μ : ℝ} (hν : 0 < ν) (νμ : ν < μ)
    (affine : ∀ (c ε : ℝ), 0 < c → 0 < ε → ∃ D > (0 : ℝ),
        ∀ (f : Poly K 3) (T : ℝ), 2 ≤ T → f.totalDegree = 3 → smoothTop f →
          c*T^ν ≤ coeffHeight (homogeneousComponent 3 f) →
          CardBound (zeroBox f T) (D*T^(1+ε))) :
    withEpsilon K n (fun F B ↦ 4 ≤ n ∧ ¬singularCodim F 1 ∧ B^μ ≤ coeffHeight F) := by
  classical
  intro ε hε
  by_cases hn : 4 ≤ n
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ h ↦ (hn h.1).elim⟩
  obtain ⟨s,rfl⟩ : ∃ s, n = 3+s := ⟨n-3,by omega⟩
  have μpos := hν.trans νμ
  let ξ := 1-ν/μ
  have hξ : 0 < ξ := sub_pos.mpr ((div_lt_one μpos).mpr νμ)
  have exponent : 1-ξ = ν/μ := by dsimp [ξ]; ring
  have nonneg : 0 ≤ 1-ξ := exponent ▸ div_nonneg hν.le μpos.le
  obtain ⟨frames,c,hc,select⟩ := restriction K (3+s) ξ hn hξ
  obtain ⟨M,hM,completions⟩ := finiteTernaryCompletions K s frames
  have Mp : 0 < M := zero_lt_one.trans_le hM
  let τ := c/M^ν
  obtain ⟨D,hD,estimate⟩ := affine τ ε (div_pos hc (Real.rpow_pos_of_pos Mp ν)) hε
  let S := (3:ℝ)^Module.finrank ℚ K
  let p := (s:ℝ)+1+ε
  refine ⟨S^s*D*M^p, by dsimp only [S]; positivity, ?_⟩
  intro F geo B hB family
  obtain ⟨_, normal, high⟩ := family
  obtain ⟨A,hA,smooth,retained⟩ := select F geo normal
  let cols (i j) := (A i j : K)
  let G := restricted F cols
  obtain ⟨nz,inj⟩ := smoothCubicRestriction_frame geo.1 cols smooth
  obtain ⟨e,completion,transfer⟩ := completions A hA inj
  let P := linearPullback e.toLinearMap F
  have hom : P.IsHomogeneous 3 := homogeneous_linearPullback _ geo.1
  have hg : G.IsHomogeneous 3 := by
    rw [show G = linearPullback (ternaryFrameMap cols) F from restricted_eq_linearPullback ..]
    exact homogeneous_linearPullback _ geo.1
  let T := M*B
  have Bp : 0 < B := by linarith
  have hT : 2 ≤ T := hB.trans (le_mul_of_one_le_left Bp.le hM)
  have threshold : τ*T^ν ≤ coeffHeight G := calc
    _ = c * B^ν := by dsimp only [τ,T]; rw [Real.mul_rpow Mp.le Bp.le]; field_simp
    _ = c * (B^μ)^(1-ξ) := by
      rw [← Real.rpow_mul Bp.le, exponent, show μ*(ν/μ) = ν by field_simp]
    _ ≤ c * (coeffHeight F)^(1-ξ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.rpow_nonneg Bp.le _) high nonneg) hc.le
    _ ≤ _ := retained
  have each (z : Vec K s) (_ : z ∈ integralBox K s T) :
      CardBound (zeroBox (freezeTrailing z P) T) (D*T^(1+ε)) := by
    have top : homogeneousComponent 3 (freezeTrailing z P) = G := completedTernarySlice_top F geo.1 cols e completion z
    have deg : (freezeTrailing z P).totalDegree = 3 :=
      (cubicSlice_leading P hom z).1.antisymm (le_of_not_gt fun h ↦
        nz (top.symm.trans (homogeneousComponent_eq_zero 3 _ h)))
    apply estimate _ T hT deg
    · change singularCone (atInfinity (freezeTrailing z P)) ⊆ {0}
      change singularCone (atInfinity G) ⊆ {0} at smooth
      simpa only [atInfinity, deg, top, hg.totalDegree nz, homogeneousComponent_eq_self hg] using smooth
    · rwa [top]
  have count := parallelSliceBox_count P (by linarith : 1 ≤ T)
    (mul_nonneg hD.le (Real.rpow_nonneg (by linarith : 0 ≤ T) _)) each
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (transfer F B geo.1 (by linarith))).trans (count.2.trans_eq ?_)⟩
  change (S*T)^s * (D*T^(1+ε)) = S^s*D*M^p * B^(((3+s : ℕ):ℝ)-2+ε)
  have exp : (((3+s : ℕ):ℝ)-2+ε) = p := by dsimp [p]; push_cast; ring
  rw [exp, mul_pow, ← Real.rpow_natCast T s]
  calc
    _ = S^s * D * T^p := by
      rw [show p = (s:ℝ)+(1+ε) by dsimp [p]; ring,
        Real.rpow_add (by linarith : 0 < T) (s:ℝ) (1+ε)]
      ring
    _ = _ := by dsimp only [T]; rw [Real.mul_rpow Mp.le Bp.le]; ring

/-- The coarse coefficient-height argument chooses the intermediate affine exponent strictly
between the determinant threshold and the given coefficient exponent. -/
theorem coarseCutoff_of_affineSlices
    (restriction : Claim.retainedTernaryRestriction)
    (affine : ∀ (K : Type) [Field K] [NumberField K] (ν c ε : ℝ),
      6-3*Real.sqrt 3 < ν → 0 < c → 0 < ε → ∃ D > (0 : ℝ),
        ∀ (f : Poly K 3) (T : ℝ), 2 ≤ T → f.totalDegree = 3 → smoothTop f →
          c*T^ν ≤ coeffHeight (homogeneousComponent 3 f) →
          CardBound (zeroBox f T) (D*T^(1+ε))) :
    Claim.coarseCoefficientCutoff := by
  intro K _ _ n μ hμ
  let κ := 6-3*Real.sqrt 3
  let ν := (κ+μ)/2
  have root : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  change κ < μ at hμ
  have hν : κ < ν := by dsimp [ν]; linarith
  exact normalCutoff_of_affineSlices restriction K n (hκ.trans hν) (by dsimp [ν]; linarith)
    (affine K ν · · hν)

end DimensionGrowth
