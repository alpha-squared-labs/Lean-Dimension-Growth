/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineLineBox
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! In the original affine chart a line with two integral points determines
a short point of the leading plane cubic. If that cubic is smooth, at most
six surface lines have any one direction, even on a cone. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem affineChart_sub (x y : Vec k n) :
    Fin.snoc (α := fun _ ↦ k) x 1 - Fin.snoc y 1 = Fin.snoc (α := fun _ ↦ k) (x-y) 0 := by
  funext i
  cases i using Fin.lastCases <;> simp only [Pi.sub_apply,Fin.snoc_last,Fin.snoc_castSucc,sub_self]

private theorem nonzero_atInfinity (p : Point k n) : Fin.snoc (α := fun _ ↦ k) p.rep 0 ≠ 0 := by
  intro h
  apply p.rep_ne_zero
  funext i
  simpa only [Fin.snoc_castSucc,Pi.zero_apply] using congrFun h i.castSucc

/-- The affine part of a projective line through [p:0] is a translate of p
as soon as it has an affine point. -/
theorem affineLine_in_direction (U : Submodule k (Vec k (n+1))) (rank : finrank k U = 2)
    (p : Point k n) (dir : Fin.snoc p.rep 0 ∈ U) {a x : Vec k n}
    (ha : Fin.snoc a 1 ∈ U) (hx : Fin.snoc x 1 ∈ U) : x ∈ translateSet (k ∙ p.rep) a := by
  let π := (LinearMap.proj (Fin.last n)).comp U.subtype
  have onto : Function.Surjective π := fun b ↦ ⟨b • (⟨Fin.snoc a 1,ha⟩ : U),by simp [π]⟩
  have dim := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,rank] at dim
  let w : LinearMap.ker π := ⟨⟨Fin.snoc p.rep 0,dir⟩,by simp [π,LinearMap.mem_ker]⟩
  have nw : w ≠ 0 := fun eq ↦ nonzero_atInfinity p (congrArg (fun u : LinearMap.ker π ↦ u.val.val) eq)
  let z : LinearMap.ker π := ⟨⟨Fin.snoc (x-a) 0,affineChart_sub x a ▸ U.sub_mem hx ha⟩,
    by simp [π,LinearMap.mem_ker]⟩
  obtain ⟨b,eq⟩ := exists_smul_eq_of_finrank_eq_one (show finrank k (LinearMap.ker π) = 1 by omega) nw z
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b,funext fun i ↦ ?_⟩
  have h := congrArg (fun u : LinearMap.ker π ↦ u.val.val i.castSucc) eq
  change b • Fin.snoc (α := fun _ ↦ k) p.rep 0 i.castSucc = Fin.snoc (α := fun _ ↦ k) (x-a) 0 i.castSucc at h
  simpa only [Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul] using h

variable {K : Type} [Field K] [NumberField K]

/-- Affine box points lying on a contained K-line which has another
point of the same original box. -/
def repeatedAffineLinePoints (F : Poly K 4) (B : ℝ) : Set (Vec K 3) :=
  {x ∈ integralBox K 3 B | ∃ U ∈ surfaceLines F, Fin.snoc x 1 ∈ U ∧
    ∃ y ∈ integralBox K 3 B, Fin.snoc y 1 ∈ U ∧ x ≠ y}

/-- A smooth leading plane cubic gives a uniform O_K(B) bound for all
repeated affine lines. The constant is independent of the full equation. -/
theorem affineSurface_repeatedLines_of_curves (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree = 3 → smoothTop f → ∀ B ≥ (2:ℝ),
      CardBound (repeatedAffineLinePoints (affineCubicClosure f 1 0) B) (C*B) := by
  classical
  obtain ⟨c,hc,lines⟩ := subspaceBox_height_count K 3
  let D := (2:ℝ)^finrank ℚ K
  obtain ⟨C,hC,budget⟩ := cubicDirections_boxBudget_of_curves curvesIn K D (6*c) (by dsimp [D]; positivity)
    (mul_pos (by norm_num) (zero_lt_one.trans_le hc))
  refine ⟨C,hC,?_⟩
  intro f deg smooth B hB
  let F := affineCubicClosure f 1 0
  let G := homogeneousComponent 3 f
  have geo := affineCubicClosure_geo deg smooth 1 one_ne_zero 0
  have top := smoothTernaryTop_geo deg smooth
  let L (p : Point K 3) := {U ∈ surfaceLines F | Fin.snoc p.rep (0:K) ∈ U}
  let box (U : Submodule K (Vec K 4)) := {x ∈ integralBox K 3 B | Fin.snoc x 1 ∈ U}
  let V (p : Point K 3) := {x | ∃ U ∈ L p, x ∈ box U}
  have per (p : Point K 3) : CardBound (V p) ((6*c)*(1+B/p.mulHeight)) := by
    let w := Fin.snoc (α := fun _ ↦ K) p.rep 0
    have nv : polar F w ≠ 0 := fun eq ↦ nonzero_atInfinity p
      (affineCubicClosure_vertexAtInfinity deg smooth w eq (Fin.snoc_last ..))
    obtain ⟨finite,count⟩ := cubicLinearSpaces_through_nonvertex (d := 1) geo.1 geo.irreducible w nv
    have sub : L p ⊆ {U : Submodule K (Vec K 4) | finrank K U = 2 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0} :=
      fun _ hu ↦ ⟨hu.1.1,hu.2,hu.1.2⟩
    have six : CardBound (L p) 6 := ⟨finite.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub finite).trans count⟩
    have pos : 0 ≤ c*(1+B/p.mulHeight) := by positivity
    have each (U : L p) : CardBound (box U.val) (c*(1+B/p.mulHeight)) := by
      rcases (box U.val).eq_empty_or_nonempty with empty | ⟨a,ha⟩
      · rw [empty]; exact ⟨Set.finite_empty,by simpa using pos⟩
      have b := lines (K ∙ p.rep) 0 (finrank_span_singleton p.rep_ne_zero) a B (by linarith)
      rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at b
      exact b.subset fun x hx ↦ ⟨affineLine_in_direction U.val U.property.1.1 p U.property.2 ha.2 hx.2,hx.1⟩
    have cover := cardBound_of_set_cover six (V p) (fun U ↦ box U.val)
      (by rintro x ⟨U,hu,mem⟩; exact ⟨⟨U,hu⟩,mem⟩) pos each
    simpa only [mul_assoc] using cover
  apply (budget G top.1 top.irreducible B hB V (fun p _ ↦ per p)).subset
  rintro x ⟨hx,U,line,ux,y,hy,uy,ne⟩
  let p := Projectivization.mk K (x-y) (sub_ne_zero.mpr ne)
  obtain ⟨s,r⟩ := Projectivization.exists_smul_eq_mk_rep K (x-y) (sub_ne_zero.mpr ne)
  change (s:K) • (x-y) = p.rep at r
  have multiple : (s:K) • Fin.snoc (α := fun _ ↦ K) (x-y) 0 = Fin.snoc (α := fun _ ↦ K) p.rep 0 := by
    rw [← r]; funext i
    cases i using Fin.lastCases <;> simp only [Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc,smul_zero]
  have dir : Fin.snoc p.rep (0:K) ∈ U := multiple ▸ U.smul_mem (s:K) (affineChart_sub x y ▸ U.sub_mem ux uy)
  have boundary := congrArg (eval p.rep) (affineCubicClosure_boundary f (1:K) (0 : Vec K 3))
  rw [eval_freezeTrailing,Fin.append_right_eq_snoc,Pi.zero_apply,one_pow,map_one,one_mul] at boundary
  have on : p ∈ hypersurface G := boundary.symm.trans (line.2 _ dir)
  have ht : p.mulHeight ≤ D*B := by rw [Projectivization.mulHeight_mk]; exact integralBox_difference_height (by linarith) hx hy
  exact ⟨p,⟨on,ht⟩,U,⟨line,dir⟩,hx,ux⟩

theorem affineSurface_repeatedLines (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree = 3 → smoothTop f → ∀ B ≥ (2:ℝ),
      CardBound (repeatedAffineLinePoints (affineCubicClosure f 1 0) B) (C*B) :=
  affineSurface_repeatedLines_of_curves (projectiveCurvePointBounds_of_published pub) K

end DimensionGrowth
