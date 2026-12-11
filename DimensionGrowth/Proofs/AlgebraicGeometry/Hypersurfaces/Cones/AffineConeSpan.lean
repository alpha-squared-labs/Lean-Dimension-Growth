/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The small-span alternative for the represented directions in the ruled-slice and cubic threefold counts.
No lower bound on the vertex denominator or independent directions is
needed to count points whose directions belong to a proper subspace. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem ternaryCubic_properDirectionSpace {k : Type} [Field k] (G : Poly k 3) (hom : G.IsHomogeneous 3)
    (irr : Irreducible G) (U : Submodule k (Vec k 3)) (pr : U ≠ ⊤) :
    CardBound (hypersurface G ∩ linearPoints U) 3 := by
  obtain ⟨φ,nφ,ker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr pr)
  let L := functionalPolynomial φ
  have nl : L ≠ 0 := by
    intro zero
    apply nφ
    exact LinearMap.ext fun x ↦ (eval_functionalPolynomial φ x).symm.trans (show eval x L = 0 by rw [zero,map_zero])
  let I := Ideal.span {G}
  have proper : L ∉ I := by
    intro mem
    have d := (totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nl).trans
      (functionalPolynomial_hom φ).totalDegree_le
    rw [hom.totalDegree irr.ne_zero] at d
    omega
  obtain ⟨finite,count⟩ := curve_proper_linear_cut I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) L (functionalPolynomial_hom φ) proper
  rw [show I = Ideal.span {G} from rfl,idealPoints_span_form] at finite count
  have sub : hypersurface G ∩ linearPoints U ⊆ hypersurface G ∩ hypersurface L :=
    fun p hx ↦ ⟨hx.1,(eval_functionalPolynomial φ p.rep).trans (ker hx.2)⟩
  exact ⟨finite.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub finite).trans count⟩

/-- All points whose displacements from the affine vertex lie in one
proper K-subspace cost O_K(B), independently of the cubic and centre. -/
theorem affineCone_properDirectionSpace (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (U : Submodule K (Vec K 3)), U ≠ ⊤ → ∀ B ≥ (1:ℝ),
      CardBound {x ∈ integralBox K 3 B | x-v ∈ U ∧ eval (x-v) G = 0} (C*B) := by
  classical
  obtain ⟨c,hc,lines⟩ := subspaceBox_height_count K 3
  have cp := zero_lt_one.trans_le hc
  refine ⟨1+6*c,by positivity,?_⟩
  intro G hom irr v U proper B hB
  have bp := zero_lt_one.trans_le hB
  let T := hypersurface G ∩ linearPoints U
  let line (p : T) := translateSet (K ∙ p.val.rep) v ∩ integralBox K 3 B
  have per (p : T) : CardBound (line p) (2*c*B) := by
    have count := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) v B hB
    rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at count
    have h := div_le_self bp.le (Projectivization.one_le_mulHeight p.val)
    exact count.weaken ((mul_le_mul_of_nonneg_left (add_le_add hB h) cp.le).trans_eq (by ring))
  have cover := cardBound_of_set_cover (ternaryCubic_properDirectionSpace G hom irr U proper)
    (⋃ p : T, line p) line (fun _ hx ↦ Set.mem_iUnion.mp hx) (by positivity : 0 ≤ 2*c*B) per
  have center : CardBound ({v} : Set (Vec K 3)) 1 := ⟨Set.finite_singleton _,by simp⟩
  apply ((center.union cover).weaken (show 1+3*(2*c*B) ≤ (1+6*c)*B by linarith)).subset
  rintro x ⟨hx,mem,zero⟩
  by_cases eq : x = v
  · exact Or.inl eq
  let p := Projectivization.mk K (x-v) (sub_ne_zero.mpr eq)
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (x-v) (sub_ne_zero.mpr eq)
  change (a:K) • (x-v) = p.rep at rep
  have on : p ∈ hypersurface G := by change eval p.rep G = 0; rw [← rep,hom.eval_smul,zero,mul_zero]
  have span : p ∈ linearPoints U := by change p.rep ∈ U; rw [← rep]; exact U.smul_mem (a:K) mem
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨p,on,span⟩,Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹,?_⟩,hx⟩)
  rw [← rep,inv_smul_smul₀ a.ne_zero]

end DimensionGrowth
