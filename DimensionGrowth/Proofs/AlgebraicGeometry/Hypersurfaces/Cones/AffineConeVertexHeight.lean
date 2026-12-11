/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.NumberTheory.Height.MvPolynomial

/-! A range of the translated cubic cone in the ruled affine cubic estimate where the height
of the vertex itself suffices. A singleton generator is counted by its
point at infinity, in the original cubic of directions. -/

public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

/-- The matrix (-I | x) sends (v,1) to x-v. For integral x in the relative
box its whole coefficient tuple has relative height at most B. -/
theorem translatedDirection_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ (v x : Vec K n) (B : ℝ), 1 ≤ B → x ∈ integralBox K n B →
      Height.mulHeight (x-v) ≤ D*B*Height.mulHeight (Fin.snoc v 1) := by
  classical
  let D := ((n+1 : ℕ):ℝ)^Height.totalWeight K
  refine ⟨D,one_le_pow₀ (by exact_mod_cast Nat.succ_pos n),?_⟩
  intro v x B hB hx
  let r := finrank ℚ K
  let R := B^((r:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hB (by positivity)
  have power : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans hB) finrank_pos.ne'
  let z (i) : 𝓞 K := ⟨x i,hx.1 i⟩
  let a (u : Fin n × Fin (n+1)) : 𝓞 K :=
    Fin.snoc (α := fun _ ↦ 𝓞 K) (fun j ↦ if j = u.1 then -1 else 0) (z u.1) u.2
  have last (i) : a (i,Fin.last n) = z i := Fin.snoc_last ..
  have col (i j) : (a (i,j.castSucc) : K) = if j = i then -1 else 0 := by
    have h : a (i,j.castSucc) = (if j = i then -1 else 0 : 𝓞 K) := Fin.snoc_castSucc ..
    rw [h]; split <;> simp
  have size (u) (w : InfinitePlace K) : w (a u : K) ≤ R := by
    obtain ⟨i,j⟩ := u
    cases j using Fin.lastCases with
    | last =>
      rw [last]
      exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt (finrank_pos (R := ℚ) (M := K)))
        (zero_le_one.trans hR) ((hx.2 i w).trans_eq power.symm)
    | cast j =>
      rw [col]; split
      · change w.val (-1) ≤ R; simpa using hR
      · simpa using zero_le_one.trans hR
  have ha := (tupleHeight_le_house a hR size).trans_eq power
  let y := Fin.snoc (α := fun _ ↦ K) v 1
  have image (i : Fin n) : (∑ j, (a (i,j):K)*y j) = (x-v) i := by
    rw [Fin.sum_univ_castSucc]
    simp [col,last,y,z,ite_mul,sub_eq_add_neg]
    exact add_comm _ _
  have height := Height.mulHeight_linearMap_apply_le (fun u ↦ (a u:K)) y
  rw [funext image] at height
  refine height.trans (mul_le_mul_of_nonneg_right ?_ (Height.mulHeight_pos y).le)
  simpa only [Nat.card_fin,D] using mul_le_mul_of_nonneg_left ha (show 0 ≤ D by dsimp [D]; positivity)

/-- A cone with arbitrary rational vertex v of relative height at most
B^(1/2) satisfies the full affine bound. G need only be an integral plane
cubic over the base field. The allowed height includes denominators of v. -/
theorem affineCubic_moderateVertex_of_curves (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → Height.mulHeight (Fin.snoc v 1) ≤ B^(1/2:ℝ) →
      CardBound {x ∈ integralBox K 3 B | eval (x-v) G = 0} (C*B^(1+ε)) := by
  classical
  obtain ⟨M,hM,many⟩ := affineCubic_repeatedGenerators_of_curves curvesIn K
  obtain ⟨D,hD,height⟩ := translatedDirection_height K 3
  have dp := zero_lt_one.trans_le hD
  obtain ⟨a,ha,curves⟩ := curvesIn K 2 (by decide)
  let θ := 2*ε/3
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨L,hL,logs⟩ := logPower_height_bound 12 hθ
  let V := a*9*L*D^(2/3+θ:ℝ)
  have vp : 0 < V := by dsimp [V]; positivity
  refine ⟨1+M+V,by positivity,?_⟩
  intro G hom irr v B hB vertex
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  let R := D*B^(3/2:ℝ)
  have low : 2 ≤ R := hB.trans (calc
    B ≤ B^(3/2:ℝ) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le unit (by norm_num))
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hD)
  have rp : 0 < R := by linarith
  let T := atHeight (hypersurface G) R
  have dirCount : CardBound T (V*B^(1+ε)) := by
    have curve := (curves (Ideal.span {G}) 3 R (projectiveIdeal_of_irreducibleForm hom irr (by decide))
      (hypersurface_dimDegree hom irr.ne_zero (by decide)) low) (by decide)
    rw [idealPoints_span_form] at curve
    refine curve.weaken (calc
      _ ≤ a*9*R^(2/3:ℝ)*(L*R^θ) := by push_cast; norm_num; gcongr; exact logs R low
      _ = a*9*L*R^(2/3+θ:ℝ) := by rw [Real.rpow_add rp]; ring
      _ = _ := by
        dsimp only [R,V]; rw [Real.mul_rpow dp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,
          show (3/2:ℝ)*(2/3+θ) = 1+ε by dsimp [θ]; ring]; ring)
  let line (p : Point K 3) := translateSet (K ∙ p.rep) v ∩ integralBox K 3 B
  let single (p : T) := {x ∈ line p.val | ∀ y ∈ line p.val, y = x}
  let singles := ⋃ p : T, single p
  have singlesCount : CardBound singles (V*B^(1+ε)) := by
    have count (p : T) : CardBound (single p) 1 := by
      have sub : (single p).Subsingleton := fun _ hx _ hy ↦ hy.2 _ hx.1
      exact ⟨sub.finite,by exact_mod_cast (Set.ncard_le_one sub.finite).mpr sub⟩
    simpa only [mul_one] using cardBound_of_set_cover dirCount singles single
      (fun x hx ↦ Set.mem_iUnion.mp hx) (by norm_num : (0:ℝ) ≤ 1) count
  have central : CardBound ({v} : Set (Vec K 3)) 1 := ⟨Set.finite_singleton _,by simp⟩
  have bound := (central.union (many G hom irr v B hB)).union singlesCount
  have total : 1+M*B+V*B^(1+ε) ≤ (1+M+V)*B^(1+ε) := by
    have b : B ≤ B^(1+ε) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
    linarith [mul_le_mul_of_nonneg_left b hM.le]
  apply (bound.weaken total).subset
  intro x hx
  by_cases same : x = v
  · exact Or.inl (Or.inl same)
  let w := x-v
  have nw : w ≠ 0 := sub_ne_zero.mpr same
  let p := Projectivization.mk K w nw
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep K w nw
  change (s:K) • w = p.rep at rep
  have on : p ∈ hypersurface G := by
    change eval p.rep G = 0
    rw [← rep,hom.eval_smul,show eval w G = 0 from hx.2,mul_zero]
  have mem : x ∈ line p := by
    refine ⟨Submodule.mem_span_singleton.mpr ⟨(s:K)⁻¹,?_⟩,hx.1⟩
    rw [← rep,inv_smul_smul₀ s.ne_zero]
  by_cases ex : ∃ y ∈ line p, x ≠ y
  · exact Or.inl (Or.inr ⟨hx.1,p,on,mem.1,ex⟩)
  have ht : p ∈ T := by
    refine ⟨on,?_⟩
    rw [Projectivization.mulHeight_mk]
    calc
      _ ≤ D*B*Height.mulHeight (Fin.snoc v 1) := height v x B unit hx.1
      _ ≤ D*B*B^(1/2:ℝ) := mul_le_mul_of_nonneg_left vertex (by positivity)
      _ = _ := by dsimp only [R]; rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add bp,Real.rpow_one]; ring
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨p,ht⟩,mem,fun y hy ↦ (not_not.mp fun ne ↦ ex ⟨y,hy,ne⟩).symm⟩)

theorem affineCubic_moderateVertex (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → Height.mulHeight (Fin.snoc v 1) ≤ B^(1/2:ℝ) →
      CardBound {x ∈ integralBox K 3 B | eval (x-v) G = 0} (C*B^(1+ε)) :=
  affineCubic_moderateVertex_of_curves (projectiveCurvePointBounds_of_published pub) K ε hε

end DimensionGrowth
