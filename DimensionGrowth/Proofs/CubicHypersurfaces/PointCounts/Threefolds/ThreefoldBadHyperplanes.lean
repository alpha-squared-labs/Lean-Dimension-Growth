/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionCertificate
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid

/-! The number of bad hyperplanes in the cubic threefold count. The certificate can have
geometric coefficients. Its grid consists of the images of integral
coordinates of the original number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem normalKernel_baseChange {K : Type} [Field K] {n : ℕ}
    {a : Vec K n} (nz : a ≠ 0) :
    baseSpace (LinearMap.ker (dotProductEquiv K _ a)) =
      LinearMap.ker (dotProductEquiv (Alg K) _ (extendVec (algebraMap K (Alg K)) a)) := by
  let ι := algebraMap K (Alg K)
  have nonzero : extendVec ι a ≠ 0 := fun h ↦ nz (funext fun i ↦
    ι.injective ((congrFun h i).trans ι.map_zero.symm))
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change (∑ i, ι (a i) * ι (x i)) = 0
    simp only [← map_mul, ← map_sum]
    exact (congrArg ι (show a ⬝ᵥ x = 0 from hx)).trans ι.map_zero
  · rw [baseSpace_finrank]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)
    have h' := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv (Alg K) _).map_ne_zero_iff.mpr nonzero)
    simp only [ι, finrank_fin_fun] at h h'
    exact (Nat.add_right_cancel (h'.trans h.symm)).le

/-- A geometric equation of degree at most d on the rational normals
saves a full power of the relative Plücker height. -/
theorem certifiedHyperplanes_count (K : Type) [Field K] [NumberField K] (m d : ℕ) :
    ∃ C > (0:ℝ), ∀ (Q : Poly (Alg K) (m+1)), Q ≠ 0 → Q.totalDegree ≤ d →
      ∀ P : Submodule K (Vec K (m+1)) → Prop,
      (∀ a : Vec K (m+1), a ≠ 0 → P (LinearMap.ker (dotProductEquiv K _ a)) →
        eval (extendVec (algebraMap K (Alg K)) a) Q = 0) → ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (m+1)) | finrank K U = m ∧ planeHeight U ≤ D ∧ P U} (C*D^m) := by
  classical
  obtain ⟨c, hc, balance⟩ := balancedIntegralTuple K
  let A := (3 : ℝ)^finrank ℚ K * c
  have pos : 0 < A := mul_pos (by positivity) (zero_lt_one.trans_le hc)
  refine ⟨((m:ℝ)+1)*((d:ℝ)+1)*A^m, by positivity, ?_⟩
  intro Q nzQ deg P van D hD
  let S := {U : Submodule K (Vec K (m+1)) | finrank K U = m ∧ planeHeight U ≤ D ∧ P U}
  let ι := algebraMap K (Alg K)
  have normal (U : S) : ∃ a : Vec K (m+1), a ≠ 0 ∧ LinearMap.ker (dotProductEquiv K _ a) = U.val ∧
      a ∈ integralBox K (m+1) (c*D) := by
    obtain ⟨b, nb, ker, height⟩ := hyperplane_exists_normal U.val U.property.1
    obtain ⟨s, box⟩ := balance (m+1) b nb
    refine ⟨(s:K) • b, smul_ne_zero s.ne_zero nb, ?_, box.1, fun i v ↦ (box.2 i v).trans ?_⟩
    · rw [← ker]
      ext y
      change ((s:K) • b) ⬝ᵥ y = 0 ↔ b ⬝ᵥ y = 0
      simp only [smul_dotProduct, smul_eq_mul, mul_eq_zero, s.ne_zero, false_or]
    · exact mul_le_mul_of_nonneg_left (height.trans U.property.2.1) (zero_le_one.trans hc)
  choose a na ker box using normal
  obtain ⟨finite, width⟩ := integralWidth_card K (c*D) (one_le_mul_of_one_le_of_one_le hc hD)
  let W := finite.toFinset.image ι
  have wbound : (W.card:ℝ) ≤ A*D := by
    rw [show A*D = (3:ℝ)^finrank ℚ K*(c*D) by dsimp [A]; ring]
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (by rwa [← Set.ncard_eq_toFinset_card _ finite])
  let T := {x | eval x Q = 0} ∩ gridSet (fun _ ↦ W)
  have finT : T.Finite := (Fintype.piFinset (fun _ : Fin (m+1) ↦ W)).finite_toSet.subset
    (fun _ h ↦ Fintype.mem_piFinset.mpr h.2)
  let _ : Finite T := finT
  let f (U : S) : T := ⟨extendVec ι (a U), by
    refine ⟨van _ (na U) ((ker U).symm ▸ U.property.2.2), fun i ↦ ?_⟩
    exact Finset.mem_image_of_mem ι (finite.mem_toFinset.mpr ⟨(box U).1 i, (box U).2 i⟩)⟩
  have inj : Function.Injective f := by
    intro U V eq
    have h : a U = a V := funext fun i ↦ ι.injective (congrFun (congrArg Subtype.val eq) i)
    exact Subtype.ext ((ker U).symm.trans (h ▸ ker V))
  have count : S.ncard ≤ T.ncard := Nat.card_le_card_of_injective f inj
  have grid : T.ncard ≤ (m+1) * d * W.card^m := by
    apply (hypersurfaceGrid_card Q nzQ (fun _ ↦ W)).trans
    calc
      _ ≤ ∑ _i : Fin (m+1), d * W.card^m := Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul ((degreeOf_le_totalDegree Q i).trans deg) (by simp)
      _ = _ := by simp [Nat.mul_assoc]
  refine ⟨Finite.of_injective f inj, ?_⟩
  calc
    (S.ncard:ℝ) ≤ ((m:ℝ)+1)*(d:ℝ)*(W.card:ℝ)^m := by exact_mod_cast count.trans grid
    _ ≤ ((m:ℝ)+1)*((d:ℝ)+1)*(A*D)^m := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

/-- In the dual of the original projective four-space, there are
O_K(D⁴) bad K-hyperplanes of Plücker height at most D. -/
theorem threefold_badHyperplanes_count (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 5), F.IsHomogeneous 3 → Irreducible F →
      4 ≤ effective F → dimAtMost (singularCone F) 2 → ∀ D : ℝ, 1 ≤ D →
      CardBound {U : Submodule K (Vec K 5) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
        badSurfaceSection F (baseSpace U)} (C * D^4) := by
  obtain ⟨d, certificate⟩ := threefold_badHyperplane_certificate
  obtain ⟨C,hC,count⟩ := certifiedHyperplanes_count K 4 d
  refine ⟨C,hC,?_⟩
  intro F hom irr rank sing
  obtain ⟨Q,nz,deg,van⟩ := certificate (Alg K) F hom irr rank sing
  apply count Q nz deg
  intro a na bad
  apply van _ (fun z ↦ na (funext fun i ↦ (algebraMap K (Alg K)).injective
    ((congrFun z i).trans (map_zero _).symm)))
  rw [normalKernel_baseChange na] at bad
  exact bad

end DimensionGrowth
