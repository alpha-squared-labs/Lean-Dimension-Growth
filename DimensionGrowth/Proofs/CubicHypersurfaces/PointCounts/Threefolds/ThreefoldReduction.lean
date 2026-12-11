/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The deduction of the cubic threefold count from the count on good short sections.
The height cutoff is common to all points of height at most B. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The good-section contribution in the original height in the cubic threefold count. -/
def goodThreefoldSectionEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A ε : ℝ), 1 ≤ A → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 5), geoForm 3 F →
      4 ≤ effective F → dimAtMost (singularCone (geometric F)) 2 →
      ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^4 ≤ A*B →
      CardBound (atHeight {q ∈ hypersurface F | ∃ U : Submodule K (Vec K 5), finrank K U = 4 ∧
        planeHeight U ≤ D ∧ ¬badSurfaceSection (geometric F) (baseSpace U) ∧ q ∈ linearPoints U} B)
        (C*B^(3+ε))

/-- The parameter surfaces of bad hyperplanes are counted in the original dual
projective four-space. Their degrees are fixed before the height varies. -/
def threefoldParameterSurfaceBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ), 2 ≤ δ → ∀ ε : ℝ, 0 < ε →
    varietyEstimate K 4 δ (· = 2) ε

private theorem normalThreefold_of_goodSections (surfaces : threefoldParameterSurfaceBounds)
    (good : goodThreefoldSectionEstimate) (K : Type) [Field K] [NumberField K] :
    withEpsilon K 5 (fun F _ ↦ 4 ≤ effective F ∧ dimAtMost (singularCone (geometric F)) 2) := by
  intro ε hε
  obtain ⟨c, _, through⟩ := shortSectionThroughPoint K 4 1 (by decide)
  let A := max 1 c
  have hA : 1 ≤ A := le_max_left ..
  obtain ⟨E, hE, bad⟩ := cubicThreefold_badSectionPoints K A ε hA hε
    (fun δ hd _ ↦ surfaces K δ hd ε hε)
  obtain ⟨G, hG, regular⟩ := good K A ε hA hε
  refine ⟨E+G, add_pos hE hG, ?_⟩
  intro F hf B hb fam
  have hB : 1 ≤ B := by linarith
  have base : 1 ≤ A*B := one_le_mul_of_one_le_of_one_le hA hB
  let D := (A*B)^((4:ℝ)⁻¹)
  have hD : 1 ≤ D := Real.one_le_rpow base (by norm_num)
  have power : D^4 = A*B := Real.rpow_inv_natCast_pow (zero_le_one.trans base) (by decide)
  have rank : 4 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F).symm ▸ fam.1
  have both := (bad (geometric F) (hf.1.map _) hf.2 rank fam.2 B D hb hD power.le).union
    (regular F hf fam.1 fam.2 B D hb hD power.le)
  refine (both.subset ?_).weaken (le_of_eq (by norm_num; ring))
  rintro q ⟨onF, height⟩
  obtain ⟨U, inside, dim, short⟩ := through q.rep q.rep_ne_zero
  have hr : Height.mulHeight q.rep = q.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight q.mk_rep
  rw [pow_one, hr] at short
  have cap : planeHeight U ≤ D := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (zero_le_one.trans hD)
    (short.trans ((mul_le_mul (le_max_right ..) height q.mulHeight_pos.le (zero_le_one.trans hA)).trans_eq power.symm))
  have r : finrank K U = 4 := by omega
  by_cases test : badSurfaceSection (geometric F) (baseSpace U)
  · let ι := algebraMap K (Alg K)
    have val : eval (extendVec ι q.rep) (geometric F) = 0 :=
      (MvPolynomial.map_eval ι q.rep F).symm.trans ((congrArg ι onF).trans ι.map_zero)
    exact Or.inl ⟨⟨val, U, r, cap, test, inside⟩, height⟩
  · exact Or.inr ⟨⟨onF, U, r, cap, test, inside⟩, height⟩

/-- The vertex cone of a cubic lies in its singular cone. An upper bound
on the latter therefore bounds the number of inessential variables. -/
theorem cubic_variables_le_rank_add_singularDimension {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n e : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (sing : dimAtMost (singularCone F) e) :
    n ≤ effective F + e := by
  let V := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))
  have sub : (V : Set (Vec k n)) ⊆ singularCone F := fun x hx ↦
    (pointOrder_two_iff_singular F x).mp
      (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) ((cubicTriplePoint_iff_vertex hom x).mpr hx))
  have dim := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (d := e) sing)
  rw [subspace_affineDim] at dim
  have upper : finrank k V ≤ e := by exact_mod_cast dim
  have sum : effective F + finrank k V = n := (vertex_kernel_rank F).2
  omega

/-- A bound on the union of good short sections supplies the full
threefold theorem, including all embeddings and geometrically reducible varieties. -/
theorem cubicThreefolds_of_surfaceBounds (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (surfaces : threefoldParameterSurfaceBounds)
    (good : goodThreefoldSectionEstimate) : Claim.cubicThreefolds := by
  intro K _ _ N ε hε
  have regular := normalThreefold_of_goodSections surfaces good K
  have all : withEpsilon K 5 (fun _ _ ↦ True) := by
    apply ((nonnormal K 5).union regular).monoFamily
    intro F _ hf _
    obtain ⟨c, pos, codim⟩ := cubic_singularCodim_exists hf
    by_cases one : c = 1
    · exact Or.inl ⟨by decide, Or.inl (one ▸ codim)⟩
    obtain ⟨e, eq, sum⟩ := codim
    have sing : dimAtMost (singularCone (geometric F)) 2 := dimAtMost_of_affineDim_le (d := 2) _
      (eq.le.trans (by exact_mod_cast (show e ≤ 2 by omega)))
    have lower := cubic_variables_le_rank_add_singularDimension (e := 2) (hf.1.map _) sing
    rw [effective_baseChange (E := Alg K) F] at lower
    by_cases low : effective F = 3
    · exact Or.inl ⟨by decide, Or.inr low⟩
    · exact Or.inr ⟨by omega, sing⟩
  obtain ⟨H, hH, hy⟩ := all ε hε
  obtain ⟨C, hC, result⟩ := projectiveBound_of_projection proj desc K N 3 3 (by decide) ε hε
    ⟨H, hH, fun F hf B hb ↦ by
      simpa only [Nat.cast_ofNat, show (5:ℝ)-2 = 3 by norm_num] using hy F hf B hb trivial⟩
  exact ⟨C, hC, fun I d prime degree eq ↦ eq ▸ result I prime (eq ▸ degree)⟩

theorem cubicThreefolds_of_goodSections (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics)
    (pub : Claim.publishedCounting) (good : goodThreefoldSectionEstimate) : Claim.cubicThreefolds :=
  cubicThreefolds_of_surfaceBounds desc proj nonnormal
    (fun K _ _ δ hd ε hε ↦ parameterSurface_estimate desc proj cubic quad pub K 4 δ hd ε hε) good

end DimensionGrowth
