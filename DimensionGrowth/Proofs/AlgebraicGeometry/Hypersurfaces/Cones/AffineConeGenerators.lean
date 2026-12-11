/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPlaneSectionCounts
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic

/-! The generator lines in the ruled affine cubic estimate which contain two distinct integral
points. Their total contribution is O_K(B), uniformly in the centre and
the cubic of directions. All boxes are in the original coordinates. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The Plücker height of a rank-one subspace is the height of the point
of projective space which parametrizes its direction. -/
theorem planeHeight_pointSpan (p : Point K n) : planeHeight (K ∙ p.rep) = p.mulHeight := by
  let U := K ∙ p.rep
  have rank : finrank K U = 1 := finrank_span_singleton p.rep_ne_zero
  let b := finBasisOfFinrankEq K U rank
  let z := (b 0 : Vec K n)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show z ∈ K ∙ p.rep from (b 0).property)
  have nc : c ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at hc
    exact b.ne_zero 0 (Subtype.ext hc.symm)
  have rep : Height.mulHeight p.rep = p.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
  rw [planeHeight_eq_minors U b]
  simp only [Matrix.det_fin_one,Matrix.of_apply]
  change Height.mulHeight (z ∘ (Equiv.funUnique (Fin 1) (Fin n))) = _
  rw [Height.mulHeight_comp_equiv,← hc,Height.mulHeight_smul_eq_mulHeight _ nc,rep]

/-- Subtraction of two integral vectors of relative width B costs only
2^[K:ℚ] in their common projective height. -/
theorem integralBox_difference_height {B : ℝ} (hB : 1 ≤ B) {x y : Vec K n}
    (hx : x ∈ integralBox K n B) (hy : y ∈ integralBox K n B) :
    Height.mulHeight (x-y) ≤ (2:ℝ)^finrank ℚ K * B := by
  let r := finrank ℚ K
  let R := B^((r:ℝ)⁻¹)
  have hr : 0 < r := finrank_pos
  have rp : 1 ≤ R := Real.one_le_rpow hB (by positivity)
  have powR : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans hB) hr.ne'
  let z (i : Fin n) : 𝓞 K := ⟨x i - y i,(hx.1 i).sub (hy.1 i)⟩
  have size (i) (v : InfinitePlace K) : v (z i : K) ≤ 2*R := by
    have le {a : K} (h : (v a)^r ≤ B) : v a ≤ R :=
      le_of_pow_le_pow_left₀ hr.ne' (zero_le_one.trans rp) (h.trans_eq powR.symm)
    have h := (v.val.sub_le_add (x i) (y i)).trans (add_le_add (le (hx.2 i v)) (le (hy.2 i v)))
    change v (x i - y i) ≤ 2*R
    exact h.trans_eq (two_mul R).symm
  exact (tupleHeight_le_house z (by linarith : 1 ≤ 2*R) size).trans_eq (by rw [mul_pow,powR])

/-- A translated generator with at least two integral box points has
bounded direction height, independently of its affine centre. -/
theorem generatorHeight_of_twoPoints (p : Point K n) (v : Vec K n) {B : ℝ} (hB : 1 ≤ B) {x y : Vec K n}
    (hx : x ∈ translateSet (K ∙ p.rep) v ∩ integralBox K n B)
    (hy : y ∈ translateSet (K ∙ p.rep) v ∩ integralBox K n B) (ne : x ≠ y) :
    p.mulHeight ≤ (2:ℝ)^finrank ℚ K * B := by
  have mem : x-y ∈ K ∙ p.rep := by
    simpa only [sub_sub_sub_cancel_right] using (K ∙ p.rep).sub_mem hx.1 hy.1
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
  have nc : c ≠ 0 := fun zero ↦ ne (sub_eq_zero.mp (by rw [← eq,zero,zero_smul]))
  have h := integralBox_difference_height hB hx.2 hy.2
  rw [← eq,Height.mulHeight_smul_eq_mulHeight _ nc] at h
  exact (show Height.mulHeight p.rep = p.mulHeight by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep) ▸ h

/-- A family indexed by the short directions of an integral plane cubic.
The individual bound may include several parallel affine lines. -/
theorem cubicDirections_boxBudget_of_curves (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (D c : ℝ) (hD : 0 < D) (hc : 0 < c) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 →
      Irreducible G → ∀ B ≥ (2:ℝ), ∀ (V : Point K 3 → Set (Vec K 3)),
      (∀ p ∈ atHeight (hypersurface G) (D*B), CardBound (V p) (c*(1+B/p.mulHeight))) →
      CardBound {x | ∃ p ∈ atHeight (hypersurface G) (D*B), x ∈ V p} (C*B) := by
  classical
  obtain ⟨a,ha,curves⟩ := ternaryCubic_pointCount_of_curves curvesIn K
  obtain ⟨A,hA,recips⟩ := sublinearHeight_reciprocal_sum (α := Point K 3) a ha
  refine ⟨c*(D+1)*A,by positivity,?_⟩
  intro G hom irr B hB V fibres
  let T := (atHeight_finite (hypersurface G) (D*B)).toFinset
  have sum : ∑ p ∈ T, p.mulHeight⁻¹ ≤ A := recips Projectivization.mulHeight
    Projectivization.one_le_mulHeight (hypersurface G) (curves G hom irr) T
    (fun p hp ↦ ((atHeight_finite _ _).mem_toFinset.mp hp).1)
  have per (p : T) : CardBound (V p.val) ((c*(D+1)*B)*p.val.mulHeight⁻¹) := by
    have mem := (atHeight_finite _ _).mem_toFinset.mp p.property
    refine (fibres p.val mem).weaken ?_
    rw [← div_eq_mul_inv,le_div_iff₀ p.val.mulHeight_pos]
    calc
      _ = c*(p.val.mulHeight+B) := by field_simp [p.val.mulHeight_pos.ne']
      _ ≤ c*(D*B+B) := mul_le_mul_of_nonneg_left (add_le_add mem.2 le_rfl) hc.le
      _ = _ := by ring
  let S := {x | ∃ p ∈ atHeight (hypersurface G) (D*B), x ∈ V p}
  have sub : S ⊆ ⋃ p : T, V p.val := by
    rintro x ⟨p,ht,mem⟩; exact Set.mem_iUnion.mpr ⟨⟨p,(atHeight_finite _ _).mem_toFinset.mpr ht⟩,mem⟩
  have finite := Set.finite_iUnion fun p ↦ (per p).1
  refine ⟨finite.subset sub,?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ p : T, ((V p.val).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype (fun p : T ↦ V p.val))
    _ ≤ ∑ p : T, (c*(D+1)*B)*p.val.mulHeight⁻¹ := Finset.sum_le_sum fun p _ ↦ (per p).2
    _ = (c*(D+1)*B)*∑ p ∈ T, p.mulHeight⁻¹ := by
      rw [← Finset.mul_sum,Finset.sum_coe_sort T (fun p : Point K 3 ↦ p.mulHeight⁻¹)]
    _ ≤ (c*(D+1)*B)*A := mul_le_mul_of_nonneg_left sum (by positivity)
    _ = _ := by ring

theorem cubicDirections_boxBudget (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (D c : ℝ) (hD : 0 < D) (hc : 0 < c) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 →
      Irreducible G → ∀ B ≥ (2:ℝ), ∀ (V : Point K 3 → Set (Vec K 3)),
      (∀ p ∈ atHeight (hypersurface G) (D*B), CardBound (V p) (c*(1+B/p.mulHeight))) →
      CardBound {x | ∃ p ∈ atHeight (hypersurface G) (D*B), x ∈ V p} (C*B) :=
  cubicDirections_boxBudget_of_curves (projectiveCurvePointBounds_of_published pub) K D c hD hc

/-- Points of the original integral box on all translated rays in a fixed
linear height range. The directions lie on an integral plane cubic over K. -/
theorem affineCubic_shortGenerators_of_curves (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (D : ℝ) (hD : 0 < D) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → CardBound
      {x ∈ integralBox K 3 B | ∃ p ∈ atHeight (hypersurface G) (D*B), x ∈ translateSet (K ∙ p.rep) v} (C*B) := by
  obtain ⟨c,hc,lines⟩ := subspaceBox_height_count K 3
  obtain ⟨C,hC,budget⟩ := cubicDirections_boxBudget_of_curves curvesIn K D c hD (zero_lt_one.trans_le hc)
  refine ⟨C,hC,?_⟩
  intro G hom irr v B hB
  let V (p : Point K 3) := translateSet (K ∙ p.rep) v ∩ integralBox K 3 B
  have per (p : Point K 3) : CardBound (V p) (c*(1+B/p.mulHeight)) := by
    simpa only [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] using
      lines (K ∙ p.rep) 0 (finrank_span_singleton p.rep_ne_zero) v B (by linarith)
  apply (budget G hom irr B hB V (fun p _ ↦ per p)).subset
  rintro x ⟨hx,p,ht,mem⟩
  exact ⟨p,ht,mem,hx⟩

theorem affineCubic_shortGenerators (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (D : ℝ) (hD : 0 < D) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → CardBound
      {x ∈ integralBox K 3 B | ∃ p ∈ atHeight (hypersurface G) (D*B), x ∈ translateSet (K ∙ p.rep) v} (C*B) :=
  affineCubic_shortGenerators_of_curves (projectiveCurvePointBounds_of_published pub) K D hD

/-- The many-point generator lines in the ruled affine cubic estimate contribute
O_K(B), with the constant fixed before the cubic or its affine vertex. -/
theorem affineCubic_repeatedGenerators_of_curves (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → CardBound
      {x ∈ integralBox K 3 B | ∃ p ∈ hypersurface G, x ∈ translateSet (K ∙ p.rep) v ∧
        ∃ y ∈ translateSet (K ∙ p.rep) v ∩ integralBox K 3 B, x ≠ y} (C*B) := by
  obtain ⟨C,hC,small⟩ := affineCubic_shortGenerators_of_curves curvesIn K ((2:ℝ)^finrank ℚ K) (by positivity)
  refine ⟨C,hC,?_⟩
  intro G hom irr v B hB
  apply (small G hom irr v B hB).subset
  rintro x ⟨hx,p,on,line,y,hy,ne⟩
  exact ⟨hx,p,⟨on,generatorHeight_of_twoPoints p v (by linarith) ⟨line,hx⟩ hy ne⟩,line⟩

theorem affineCubic_repeatedGenerators (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → CardBound
      {x ∈ integralBox K 3 B | ∃ p ∈ hypersurface G, x ∈ translateSet (K ∙ p.rep) v ∧
        ∃ y ∈ translateSet (K ∙ p.rep) v ∩ integralBox K 3 B, x ≠ y} (C*B) :=
  affineCubic_repeatedGenerators_of_curves (projectiveCurvePointBounds_of_published pub) K

end DimensionGrowth
