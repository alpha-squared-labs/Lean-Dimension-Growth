/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The initial vertex reduction in the sevenfold count with large Gauss image and the exhaustion
in the cubic sevenfold classification. All point estimates use the relative projective height over
the original field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In at most one inessential direction, a nonzero original integral vertex
vector gives a quotient whose kernel has first minimum at most its actual width. -/
theorem shortVertexLine_quotient {K : Type} [Field K] [NumberField K] {m : ℕ}
    {F : Poly K (m+1)} (rank : m ≤ effective F) {T : ℝ} (hT : 0 ≤ T)
    (short : ¬shortFree F T) :
    ∃ (G : Poly K m) (Q : Vec K (m+1) →ₗ[K] Vec K m), Function.Surjective Q ∧
      (∀ x, eval x F = eval (Q x) G) ∧ relMinimum (LinearMap.ker Q) 1 ≤ T := by
  classical
  obtain ⟨v,hv,nz⟩ : ∃ v ∈ vertex F ∩ integralBox K (m+1) T, v ≠ 0 := by
    simpa only [shortFree, not_forall, exists_prop] using short
  let V := LinearMap.ker (Fintype.linearCombination K fun i ↦ pderiv i F)
  have mem : v ∈ integralBoxSpan V T := Submodule.subset_span ⟨hv.1,hv.2⟩
  have positive : 1 ≤ finrank K (integralBoxSpan V T) :=
    Submodule.one_le_finrank_iff.mpr (fun eq ↦ nz ((Submodule.mem_bot K).mp (eq ▸ mem)))
  have one : finrank K V = 1 := by
    have total : effective F + finrank K V = m+1 := (vertex_kernel_rank F).2
    have upper : m + finrank K V ≤ m+1 := (Nat.add_le_add_right rank _).trans_eq total
    exact le_antisymm (Nat.le_of_add_le_add_left upper)
      (positive.trans (Submodule.finrank_mono (integralBoxSpan_le V T)))
  have dim := V.finrank_quotient_add_finrank
  rw [one,finrank_fin_fun] at dim
  let e := (finBasisOfFinrankEq K (Vec K (m+1) ⧸ V) (Nat.add_right_cancel dim)).equivFun
  let Q := e.toLinearMap.comp V.mkQ
  have onto : Function.Surjective Q := e.surjective.comp V.mkQ_surjective
  have ker : LinearMap.ker Q = V := by
    ext x
    change e (V.mkQ x) = 0 ↔ x ∈ V
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero V
  obtain ⟨G,eq,_⟩ := cubicQuotient_on_kernel F Q onto (ker ▸ (vertex_kernel_rank F).1.symm)
  exact ⟨G,Q,onto,fun x ↦ by rw [eq,eval_linearPullback],ker ▸ relMinimum_le_of_rank V hT positive⟩

/-- The cases removed before the Gauss-rank argument, for any fixed
multiple of the original height box. The bound is uniform in the cubic. -/
theorem sevenfold_vertexAndNonnormalCount (bases : Claim.fivefoldBase)
    (quotient : Claim.shortVertexQuotient) (six : Claim.cubicSixfolds)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (K : Type) [Field K] [NumberField K]
    (A : ℝ) (hA : 0 < A) : withEpsilon K 9
      (fun F B ↦ singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (A*B)) := by
  have allEight : withEpsilon K 8 (fun _ _ ↦ True) :=
    fun ε hε ↦ cubicEstimate_of_variety (d := 6) (six K 7 ε hε)
  have short := quotient K 1 8 (by decide) (fun _ ↦ True) A hA
    (allEight.monoFamily (fun _ _ _ _ ↦ trivial))
  intro ε hε
  obtain ⟨C,hC,count⟩ := ((nonnormal K 9).union ((bases K 9).union short)) ε hε
  refine ⟨C,hC,?_⟩
  intro F geo B hB family
  apply count F geo B hB
  by_cases low : effective F ≤ 7
  · exact Or.inr (Or.inl ⟨by decide,low⟩)
  rcases family with divisorial | lowRank | witness
  · exact Or.inl ⟨by decide,Or.inl divisorial⟩
  · exact (low lowRank).elim
  have nonneg : 0 ≤ A*B := mul_nonneg hA.le (by linarith)
  obtain ⟨G,Q,onto,values,minBound⟩ := shortVertexLine_quotient (m := 8) (by omega) nonneg witness
  exact Or.inr (Or.inr ⟨G,Q,trivial,onto,values,minBound⟩)

/-- A fixed field and epsilon may each use their own short-vertex cutoff.
The residual count is the large Gauss image count after the initial vertex reduction. -/
theorem sevenfoldGaussImage_of_reduced (bases : Claim.fivefoldBase)
    (quotient : Claim.shortVertexQuotient) (six : Claim.cubicSixfolds)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (reduced : ∀ (K : Type) [Field K] [NumberField K] (ε : ℝ), 0 < ε →
      ∃ A > (0:ℝ), cubicEstimate K 9 (fun F B ↦ ¬singularCodim F 1 ∧
        8 ≤ effective F ∧ shortFree F (A*B) ∧
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4)) ε) :
    Claim.sevenfoldGaussImage := by
  intro K _ _ ε hε
  obtain ⟨A,hA,D,hD,remaining⟩ := reduced K ε hε
  obtain ⟨C,hC,removed⟩ := sevenfold_vertexAndNonnormalCount bases quotient six nonnormal K A hA ε hε
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  intro F geo B hB scope
  by_cases easy : singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (A*B)
  · exact (removed F geo B hB easy).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  push Not at easy
  exact (remaining F geo B hB ⟨easy.1,by omega,easy.2.2,scope⟩).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

/-- For a reduced sevenfold, SEC pays for every point on a proper short
section at the cutoff chosen by the nine-variable flag argument. Only
the complement at this same cutoff enters the remaining point estimate. -/
theorem sevenfoldGaussImage_of_outsideSections (bases : Claim.fivefoldBase)
    (quotient : Claim.shortVertexQuotient) (six : Claim.cubicSixfolds)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (flags : Claim.shortFlags)
    (outside : ∀ (K : Type) [Field K] [NumberField K] (ε : ℝ), 0 < ε →
      ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
        2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
        CardBound {p ∈ atHeight (hypersurface F) B | ¬shortIntegralSection F p.rep (A*B^(5/8:ℝ))}
          (C*B^(7+ε))) : Claim.sevenfoldGaussImage := by
  apply sevenfoldGaussImage_of_reduced bases quotient six nonnormal
  intro K _ _ ε hε
  obtain ⟨M,A,C,hM,hA,hC,rest⟩ := outside K ε hε
  obtain ⟨D,hD,proper⟩ := flags.2 K A ε hA hε
  refine ⟨M,hM,C+D,add_pos hC hD,?_⟩
  rintro F geo B hB ⟨normal,rank,free,scope⟩
  have hR := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (by linarith : 1 ≤ B) (by norm_num : 0 ≤ (5/8:ℝ)))
  have both := (rest F B geo hB normal rank free scope).union
    (proper F B _ geo normal (by omega) hB hR le_rfl)
  rw [← add_mul] at both
  have cover := both.subset (show atHeight (hypersurface F) B ⊆ _ from by
    intro p hp
    by_cases hit : shortIntegralSection F p.rep (A*B^(5/8:ℝ))
    · exact Or.inr ⟨hp,hit⟩
    · exact Or.inl ⟨hp,hit⟩)
  simpa only [Nat.cast_ofNat,show (9:ℝ)-2=7 by norm_num] using cover

/-- A coefficient-uniform sharp estimate supplies every positive epsilon. -/
theorem sharp.withEpsilon {K : Type} [Field K] [NumberField K] {n : ℕ} {P : Family K n}
    (bound : sharp K n P) : withEpsilon K n P := by
  intro ε hε
  obtain ⟨C,hC,count⟩ := bound
  refine ⟨C,hC,?_⟩
  intro F geo B hB hP
  exact (count F geo B hB hP).weaken (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le)

private theorem gaussDim_le_five {d : WithBot ℕ∞} (h : ¬6 ≤ d) : d ≤ 5 := by
  cases d with
  | bot => exact bot_le
  | coe r =>
    induction r using ENat.recTopCoe with
    | top => exact (h (WithBot.coe_le_coe.mpr le_top)).elim
    | coe e =>
      have less : ¬6 ≤ e := fun hle ↦ h (WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hle))
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (show e ≤ 5 by omega))

/-- The alternatives of the cubic sevenfold classification before any arithmetic estimate is applied.
Only singular cones of dimension five or six enter the recognition test. -/
theorem sevenfold_modelCases (recognize : Claim.sevenfoldRecognition) {K : Type} [Field K] [CharZero K]
    {F : Poly K 9} (geo : geoForm 3 F) :
    singularCodim F 1 ∨ effective F ≤ 7 ∨
    (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) ∨
    (singularCodim F 3 ∧ spanCase F 0) ∨ detHigh (geometric F) ∨
    determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5 ≤ f) := by
  by_cases divisorial : singularCodim F 1
  · exact Or.inl divisorial
  right
  by_cases low : effective F ≤ 7
  · exact Or.inl low
  right
  by_cases large : 6 ≤ affineDim (gaussCone (geometric F))
  · exact Or.inl (Or.inl large)
  by_cases small : affineDim (singularCone (geometric F)) ≤ 4
  · exact Or.inl (Or.inr small)
  right
  by_cases spans : singularCodim F 3 ∧ spanCase F 0
  · exact Or.inl spans
  right
  obtain ⟨c,pos,e,dim,eq⟩ := cubic_singularCodim_exists geo
  have nc : c ≠ 1 := fun h ↦ divisorial ⟨e,dim,h ▸ eq⟩
  have lower : ¬e ≤ 4 := fun h ↦ small (dim.le.trans (by exact_mod_cast h))
  have sizes : affineDim (singularCone (geometric F)) = 5 ∨ affineDim (singularCone (geometric F)) = 6 := by
    rcases (show e = 5 ∨ e = 6 by omega) with rfl | rfl
    · exact Or.inl dim
    · exact Or.inr dim
  exact recognize K F geo divisorial (by omega) (gaussDim_le_five large) spans sizes

/-- Projection and conjugate intersection transport a uniform nine-coordinate
estimate to integral sevenfolds in every embedding. -/
theorem cubicSevenfolds_of_hypersurfaces (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (all : ∀ (K : Type) [Field K] [NumberField K], withEpsilon K 9 (fun _ _ ↦ True)) :
    Claim.cubicSevenfolds := by
  intro K _ _ N ε hε
  obtain ⟨H,hH,count⟩ := all K ε hε
  obtain ⟨C,hC,transfer⟩ := projectiveBound_of_projection proj desc K N 7 3 (by decide) ε hε
    ⟨H,hH,fun F geo B hB ↦ by
      simpa only [Nat.cast_ofNat,show (9:ℝ)-2=7 by norm_num] using count F geo B hB trivial⟩
  exact ⟨C,hC,fun I d hi hd eq ↦ eq ▸ transfer I hi (eq ▸ hd)⟩

/-- The cubic sevenfold classification, using the sharp estimates of
`Claim.determinantAndSections` and `Claim.ternaryQuadricsOrRankOneSection` on their models. -/
theorem cubicSevenfolds_of_recognition (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (largeGauss : Claim.sevenfoldGaussImage)
    (ambient : Claim.ambientSpanRecognition) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (recognize : Claim.sevenfoldRecognition) (bases : Claim.fivefoldBase)
    (determinant : Claim.determinantAndSections) : Claim.cubicSevenfolds := by
  apply cubicSevenfolds_of_hypersurfaces desc proj
  intro K _ _
  apply ((nonnormal K 9).union <| (bases K 9).union <| (largeGauss K).union <|
    (ambient K 9).2.union <| (determinant K 9).withEpsilon.union (ternary K 9).withEpsilon).monoFamily
  intro F _ geo _
  rcases sevenfold_modelCases recognize geo with divisorial | low | rest
  · exact Or.inl ⟨by decide,Or.inl divisorial⟩
  · exact Or.inr (Or.inl ⟨by decide,low⟩)
  · exact Or.inr (Or.inr rest)

end DimensionGrowth
