/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Induction on the number of extra coordinates in a fixed family of cubic equations. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A presentation can kill any prescribed vertex vector when its source has
more coordinates than its target. The target polynomial is kept fixed. -/
theorem presents_killing_vertex {K : Type} [Field K] [CharZero K] {n s : ℕ}
    {F : Poly K n} {G : Poly K s} (extra : s < n)
    (presentation : presents F (fun y ↦ eval y G)) {v : Vec K n} (vertexDir : v ∈ vertex F) :
    ∃ L : Vec K n →ₗ[K] Vec K s, Function.Surjective L ∧ L v = 0 ∧
      ∀ x, eval x F = eval (L x) G := by
  obtain ⟨L, onto, values⟩ := presentation
  by_cases killed : L v = 0
  · exact ⟨L, onto, killed, values⟩
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at rank
  obtain ⟨u, hu, nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K (LinearMap.ker L) by omega))
  have hu0 : L u = 0 := hu
  obtain ⟨α, hα⟩ := Projective.exists_dual_eq_one K killed
  obtain ⟨β, hβ⟩ := Projective.exists_dual_eq_one K nu
  let φ := β + (1 - β v) • α.comp L
  have φu : φ u = 1 := by simp [φ, hu0, hβ]
  have φv : φ v = 1 := by simp [φ, hα]
  let L' := L - φ.smulRight (L v)
  refine ⟨L', ?_, by simp [L', φv], ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨x - φ x • u, by simp [L', hu0, φu]⟩
  · intro x
    calc
      eval x F = eval (x + (-φ x) • v) F := (eval_add_vertex F vertexDir x _).symm
      _ = eval (L (x + (-φ x) • v)) G := values _
      _ = eval (L' x) G := by simp [L', sub_eq_add_neg]

/-- Quotient by the actual short line in the original integral box. The
quotient still presents the very same member of the lower-dimensional family. -/
theorem shortVertexLine_preserves_presentation {K : Type} [Field K] [NumberField K] {m s : ℕ}
    {F : Poly K (m+1)} {G : Poly K s} (hs : s ≤ m)
    (presentation : presents F (fun y ↦ eval y G)) {B : ℝ} (hB : 0 ≤ B)
    (short : ¬ shortFree F B) :
    ∃ (P : Poly K m) (Q : Vec K (m+1) →ₗ[K] Vec K m),
      presents P (fun y ↦ eval y G) ∧ Function.Surjective Q ∧
      (∀ x, eval x F = eval (Q x) P) ∧ relMinimum (LinearMap.ker Q) 1 ≤ B := by
  classical
  obtain ⟨v, hv, nz⟩ : ∃ v ∈ vertex F ∩ integralBox K (m+1) B, v ≠ 0 := by
    simpa only [shortFree, not_forall, exists_prop] using short
  obtain ⟨L, onto, killed, values⟩ := presents_killing_vertex (by omega) presentation hv.1
  let U := Submodule.span K {v}
  have mem : v ∈ U := Submodule.subset_span (Set.mem_singleton v)
  have inside : U ≤ LinearMap.ker L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr killed)
  have rank := U.finrank_quotient_add_finrank
  rw [show finrank K U = 1 from finrank_span_singleton nz, finrank_fin_fun] at rank
  let e := (finBasisOfFinrankEq K (Vec K (m+1) ⧸ U) (Nat.add_right_cancel rank)).equivFun
  let Q := e.toLinearMap.comp U.mkQ
  let R := (U.liftQ L inside).comp e.symm.toLinearMap
  have factors (x) : R (Q x) = L x := by
    change (U.liftQ L inside) (e.symm (e (U.mkQ x))) = L x
    rw [e.symm_apply_apply]
    rfl
  have kernel : LinearMap.ker Q = U := by
    ext x
    change e (U.mkQ x) = 0 ↔ x ∈ U
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  have shortMem : v ∈ integralBoxSpan U B := Submodule.subset_span ⟨mem, hv.2⟩
  refine ⟨linearPullback R G, Q, ⟨R, ?_, fun x ↦ eval_linearPullback R x G⟩,
    e.surjective.comp U.mkQ_surjective, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨Q x, factors x⟩
  · intro x
    rw [eval_linearPullback, factors, values]
  · rw [kernel]
    exact relMinimum_le_of_rank U hB (Submodule.one_le_finrank_iff.mpr
      fun zero ↦ nz ((Submodule.mem_bot K).mp (zero ▸ shortMem)))

/-- The radius for short vertex vectors may be a different fixed multiple
of the height in each ambient dimension. This accommodates the box of
balanced representatives in the projective estimate. -/
theorem fixedFamilyInduction_scaled (quotient : Claim.shortVertexQuotient)
    (K : Type) [Field K] [NumberField K] (s a₀ : ℕ) (P : Poly K s → Prop) (hs : 3 ≤ s) :
    let family := fun n (F : Poly K n) ↦ ∃ G : Poly K s, P G ∧ presents F (fun x ↦ eval x G)
    withEpsilon K (s+a₀) (fun F _ ↦ family _ F) →
    (∀ a ≥ a₀, ∃ M : ℝ, 0 < M ∧
      withEpsilon K (s+a+1) (fun F B ↦ family _ F ∧ shortFree F (M*B))) →
    ∀ a ≥ a₀, withEpsilon K (s+a) (fun F _ ↦ family _ F) := by
  intro family base noShort a ha
  change withEpsilon K (s+a) (fun F _ ↦ family _ F)
  induction a, ha using Nat.le_induction with
  | base => exact base
  | succ a ha ih =>
    let m := s+a
    have allCoords : withEpsilon K m (fun H _ ↦ ∃ H' : Poly K m, family m H' ∧
        ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x H = eval (e x) H') := by
      apply ih.monoFamily
      rintro H _ _ ⟨H', ⟨G, hG, L, onto, values⟩, e, eq⟩
      exact ⟨G, hG, L.comp e.toLinearMap, onto.comp e.surjective, fun x ↦ (eq x).trans (values _)⟩
    obtain ⟨M,positive,freeCount⟩ := noShort a ha
    have lifted := quotient K 1 m (le_trans hs (Nat.le_add_right s a)) (family m) M positive allCoords
    rw [Nat.add_comm 1 m] at lifted
    change withEpsilon K (m+1) (fun F _ ↦ family _ F)
    intro ε hε
    obtain ⟨C, pos, count⟩ := (freeCount.union lifted) ε hε
    refine ⟨C, pos, ?_⟩
    intro F geo B hB member
    apply count F geo B hB
    by_cases free : shortFree F (M*B)
    · exact Or.inl ⟨member, free⟩
    obtain ⟨G, good, presentation⟩ := member
    obtain ⟨H, Q, model, onto, values, small⟩ := shortVertexLine_preserves_presentation
      (Nat.le_add_right s a) presentation (mul_nonneg positive.le (by linarith)) free
    exact Or.inr ⟨H, Q, ⟨G, good, model⟩, onto, values, small⟩

theorem fixedFamilyInduction_of_shortQuotient (quotient : Claim.shortVertexQuotient) :
    Claim.fixedFamilyInduction := by
  intro K _ _ s a₀ P hs family base noShort
  exact fixedFamilyInduction_scaled quotient K s a₀ P hs base noShort

theorem fixedFamilyInduction : Claim.fixedFamilyInduction :=
  fixedFamilyInduction_of_shortQuotient shortVertexQuotient

end DimensionGrowth
