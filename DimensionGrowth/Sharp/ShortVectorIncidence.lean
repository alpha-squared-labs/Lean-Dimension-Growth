/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.WeightedHyperplanes
public import DimensionGrowth.Sharp.LineBudget
import Mathlib.Tactic

/-! Count short hyperplanes which contain a shorter vector. Work with
the normal as a projective point, so that no units enter the sum. -/
@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth.SharpCaps

theorem firstRay {K : Type} [Field K] [NumberField K] {r : ℕ} (hr : 1 ≤ r)
    (U : Submodule K (Vec K (r+1))) (rank : finrank K U = r) :
    ∃ V : Submodule K (Vec K (r+1)), finrank K V = 1 ∧ planeHeight V ≤ 2*relMinimum U 1 ∧ V ≤ U := by
  obtain ⟨v,li,span,box⟩ := frame_of_minimumWidths U rank
    (fun i ↦ 2*relMinimum U (i.val+1)) (fun _ ↦ le_rfl)
  let i : Fin r := ⟨0,hr⟩
  let x := v i
  have mem : x ∈ U := span ▸ Submodule.subset_span (Set.mem_range_self i)
  let p := Projectivization.mk K x (li.ne_zero i)
  obtain ⟨a,e⟩ := Projectivization.exists_smul_eq_mk_rep K x (li.ne_zero i)
  change (a:K) • x = p.rep at e
  refine ⟨K ∙ p.rep,finrank_span_singleton p.rep_ne_zero,?_,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by rw [←e]; exact U.smul_mem _ mem))⟩
  rw [planeHeight_pointSpan,Projectivization.mulHeight_mk]
  have le := relMinimum_one_le U le_rfl (hr.trans_eq rank.symm)
  exact height_of_integralWidth x (by linarith) (fun j ↦ ⟨(box i).1 j,(box i).2 j⟩)

theorem incidence (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ X ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (r+1)) |
        finrank K U = r ∧ planeHeight U ≤ D ∧ relMinimum U 1 ≤ X} (C*D^r*X^r) := by
  obtain ⟨A,ha,subspaces⟩ := Result.sharpFrameCount K (r+1) 1
  obtain ⟨M,hm,hyper⟩ := Result.sharpFrameCount K (r+1) r
  obtain ⟨c,hc,normals⟩ := linearSpacePoint_height_count K (r+1) (r-1)
  have cp := zero_lt_one.trans_le hc
  refine ⟨max M (12*c*A*2^r),by positivity,?_⟩
  intro D hd X hx
  have dp := zero_lt_one.trans_le hd
  have xp := zero_lt_one.trans_le hx
  by_cases small : X ≤ D
  case neg =>
    refine ((hyper D hd).subset ?_).weaken ?_
    · exact fun _ h ↦ ⟨h.1,h.2.1⟩
    · rw [pow_succ,←mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
        ((le_of_not_ge small).trans (le_self_pow₀ hx (by omega))) dp.le (by positivity)
  let W := {V : Submodule K (Vec K (r+1)) | finrank K V = 1}
  have high : 1 ≤ 2*X := by linarith
  obtain ⟨fin,_⟩ := subspaces (2*X) high
  let T := fin.toFinset
  have sum := heightInitial r hr ha planeHeight (fun _ ↦ Height.one_le_mulHeight _) W (2*X) high
    (fun R h _ ↦ subspaces R h) T (fun _ h ↦ fin.mem_toFinset.mp h)
  let ker (p : Point K (r+1)) := LinearMap.ker (dotProductEquiv K _ p.rep)
  let parts (V : Submodule K (Vec K (r+1))) := ker '' atHeight (linearPoints (coordinateAnnihilator V)) D
  have each V (h : V ∈ T) : CardBound (parts V) (3*c*D^r*(planeHeight V)⁻¹) := by
    obtain ⟨rank,short⟩ := fin.mem_toFinset.mp h
    have dim := coordinateAnnihilator_rank V
    have bound := normals (coordinateAnnihilator V) (by omega) D hd
    rw [coordinateAnnihilator_height,Nat.sub_add_cancel hr] at bound
    have cap : D^(r-1) ≤ 2*D^r/planeHeight V := by
      apply (le_div_iff₀ (Height.mulHeight_pos _)).mpr
      have eq : D^(r-1)*D = D^r := by rw [←pow_succ,Nat.sub_add_cancel hr]
      exact (mul_le_mul_of_nonneg_left (short.trans (by linarith : 2*X ≤ 2*D))
        (by positivity : 0 ≤ D^(r-1))).trans_eq (by rw [mul_left_comm,eq])
    refine ⟨bound.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans (bound.2.trans ?_)⟩
    exact (mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) cp.le).trans_eq (by simp only [div_eq_mul_inv]; ring)
  have pay := sumCover T parts (fun V ↦ 3*c*D^r*(planeHeight V)⁻¹) each
  refine (pay.subset ?_).weaken ?_
  · rintro U ⟨rank,short,low⟩
    obtain ⟨V,dim,bnd,inU⟩ := firstRay hr U rank
    obtain ⟨a,na,eq,le⟩ := hyperplane_exists_normal U rank
    let p := Projectivization.mk K a na
    obtain ⟨s,e⟩ := Projectivization.exists_smul_eq_mk_rep K a na
    change (s:K) • a = p.rep at e
    refine ⟨V,fin.mem_toFinset.mpr ⟨dim,bnd.trans (by linarith)⟩,p,⟨?_,?_⟩,?_⟩
    · apply (mem_coordinateAnnihilator _ _).mpr
      intro y hy
      have hit : a ⬝ᵥ y = 0 := show y ∈ LinearMap.ker (dotProductEquiv K _ a) from eq.symm ▸ (show y ∈ U from inU hy)
      rw [←e,smul_dotProduct,hit,smul_zero]
    · rw [Projectivization.mulHeight_mk]
      exact le.trans short
    · rw [←eq]
      ext y
      change p.rep ⬝ᵥ y = 0 ↔ a ⬝ᵥ y = 0
      rw [←e,smul_dotProduct,smul_eq_mul,mul_eq_zero]
      simp [s.ne_zero]
  · rw [← Finset.mul_sum]
    calc
      _ ≤ 3*c*D^r*(4*A*(2*X)^r) := mul_le_mul_of_nonneg_left sum (by positivity)
      _ = 12*c*A*2^r*D^r*X^r := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_right ..

end DimensionGrowth.SharpCaps
