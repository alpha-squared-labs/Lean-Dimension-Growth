/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! The nonzero levels of the binary output at a zero centre in
the quadric-span count in effective rank at least ten. At least two independent outputs cut out at most two
projective directions, with at most two points in each direction. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

private theorem binaryOutput_ratio {Q : Fin N → Poly k 2}
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range Q)))
    (v : Vec k N) (a : Fin N) (unit : v a ≠ 0) :
    ∃ b, v a • Q b - v b • Q a ≠ 0 := by
  classical
  by_contra! vanish
  have cap : Submodule.span k (Set.range Q) ≤ k ∙ Q a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have prop := sub_eq_zero.mp (vanish i)
    refine Submodule.mem_span_singleton.mpr ⟨(v a)⁻¹*v i,?_⟩
    rw [←smul_smul,←prop,inv_smul_smul₀ unit]
  have dim : finrank k (k ∙ Q a) ≤ 1 := by
    simpa using (finrank_span_le_card (R := k) ({Q a} : Set (Poly k 2)))
  exact (by omega : ¬ 2 ≤ 1) (rank.trans ((Submodule.finrank_mono cap).trans dim))

/-- The bound holds over any field, including any algebraically closed
residue field. It also applies when the independent forms share a
linear factor, since the target is nonzero. -/
theorem quadricZeroCentre_nonzeroBinaryFibre (Q : Fin N → Poly k 2)
    (quad : ∀ i, (Q i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range Q)))
    (v : Vec k N) (nonzero : v ≠ 0) :
    CardBound {z : Vec k 2 | ∀ i, eval z (Q i) = v i} 4 := by
  classical
  obtain ⟨a,unit⟩ := Function.ne_iff.mp nonzero
  change v a ≠ 0 at unit
  obtain ⟨b,nz⟩ := binaryOutput_ratio rank v a unit
  let P := v a • Q b - v b • Q a
  let X := {z : Vec k 2 | ∀ i, eval z (Q i) = v i}
  have hom : P.IsHomogeneous 2 :=
    (homogeneousSubmodule (Fin 2) k 2).sub_mem
      ((homogeneousSubmodule (Fin 2) k 2).smul_mem (v a) (quad b))
      ((homogeneousSubmodule (Fin 2) k 2).smul_mem (v b) (quad a))
  obtain ⟨fin,size⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d := 0) hom nz (by decide))
  rw [idealPoints_span_form] at fin size
  let T (p : hypersurface P) := {z : Vec k 2 | z ∈ X ∧ z ∈ k ∙ p.val.rep}
  have cover (z) (hz : z ∈ X) : ∃ p, z ∈ T p := by
    have zn : z ≠ 0 := by
      rintro rfl
      apply unit
      rw [←hz a,eval_zero]
      exact (quad a).coeff_eq_zero (d := 0) (by simp)
    let p := Projectivization.mk k z zn
    obtain ⟨c,rep⟩ := Projectivization.exists_smul_eq_mk_rep k z zn
    change (c:k) • z = p.rep at rep
    have hit : p ∈ hypersurface P := by
      change eval p.rep P = 0
      rw [←rep,hom.eval_smul]
      simp [P,smul_eq_C_mul,hz a,hz b,mul_comm]
    refine ⟨⟨p,hit⟩,hz,Submodule.mem_span_singleton.mpr ⟨(c:k)⁻¹,?_⟩⟩
    rw [←rep,inv_smul_smul₀ c.ne_zero]
  have each (p : hypersurface P) : CardBound (T p) 2 := by
    rcases (T p).eq_empty_or_nonempty with empty | ⟨y,hy⟩
    · simp [CardBound,empty]
    obtain ⟨s,sy⟩ := Submodule.mem_span_singleton.mp hy.2
    have levelY : s^2*eval p.val.rep (Q a) = v a := by
      rw [←(quad a).eval_smul,sy]; exact hy.1 a
    have hit : eval p.val.rep (Q a) ≠ 0 := fun h ↦ unit (by simpa [h] using levelY.symm)
    have sub : T p ⊆ ({y,-y} : Set (Vec k 2)) := by
      intro z hz
      obtain ⟨t,tz⟩ := Submodule.mem_span_singleton.mp hz.2
      have levelZ : t^2*eval p.val.rep (Q a) = v a := by
        rw [←(quad a).eval_smul,tz]; exact hz.1 a
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hit (levelZ.trans levelY.symm)) with h | h
      · exact Or.inl (tz.symm.trans (h ▸ sy))
      · exact Or.inr (by rw [←tz,h,neg_smul,sy]; rfl)
    have fp := (Set.finite_singleton (-y)).insert y
    have cap : ({y,-y} : Set (Vec k 2)).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le y ({-y} : Set (Vec k 2))
    exact ⟨fp.subset sub, Nat.cast_le.mpr ((Set.ncard_le_ncard sub fp).trans cap)⟩
  simpa only [show (2:ℝ)*2=4 by norm_num] using
    cardBound_of_set_cover (a := 2) ⟨fin,by exact_mod_cast size⟩ X T cover (by norm_num) each

end DimensionGrowth
