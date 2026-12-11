/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisTrace

/-! The determinant of the three endpoint moments both selects a unique
scalar partner off the discriminant and identifies collinear endpoints on it. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.SixOutputDoubleAxis
open SixOutputPureAxis
variable {k : Type} [Field k]

def slope (P W V U T : k) : k := V*W^2-2*U*P*W+T*P^2
def det (V U T : k) : k := V*T-U^2

theorem moments {P W V U T b r x w : k} (h : selected P W V U T b r x w) :
    det V U T=b*r*(x*W-w*P)^2 ∧ slope P W V U T= -(b+r)*(x*W-w*P)^2 := by
  obtain ⟨⟨_,_,_,_,xx,xw⟩,ww⟩ := h
  have hv : V= -(b*x^2+r*(x+P)^2) := by linear_combination xx
  have hu : U= -(b*x*w+r*(x+P)*(w+W)) := by linear_combination xw
  have ht : T= -(b*w^2+r*(w+W)^2) := by linear_combination ww
  rw [hv,hu,ht]; constructor <;> dsimp [det,slope] <;> ring

theorem coupled_resonance {P W V U T b r x w : k} (h : selected P W V U T b r x w) :
    det V U T+b*r/(b+r)*slope P W V U T=0 := by
  rw [(moments h).1,(moments h).2]
  have ns := right_ne_zero_of_mul h.1.1
  field_simp [ns]
  ring

theorem selected_partner_unique {P W V U T b r r' x w x' w' : k}
    (hn : slope P W V U T≠0) (h : selected P W V U T b r x w) (h' : selected P W V U T b r' x' w') : r=r' := by
  have eq := coupled_resonance h
  have eq' := coupled_resonance h'
  have ns := right_ne_zero_of_mul h.1.1
  have ns' := right_ne_zero_of_mul h'.1.1
  have nonzero : det V U T≠0 := by
    intro zero
    exact (mul_ne_zero (div_ne_zero (left_ne_zero_of_mul h.1.1) ns) hn) (by simpa only [zero,zero_add] using eq)
  apply SixOutputBinaryAxis.partner_unique 0 (slope P W V U T) 0 1 (det V U T) b r r' nonzero ns ns' <;>
    simpa [SixOutputBinaryAxis.coefficient] using (by assumption : det V U T+_/(b+_)*slope P W V U T=0)

theorem collinear {P W V U T b r x w : k} (hz : slope P W V U T=0)
    (h : selected P W V U T b r x w) : x*W=w*P := by
  have ns := right_ne_zero_of_mul h.1.1
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ((moments h).2.symm.trans hz)).resolve_left (neg_ne_zero.mpr ns)))

theorem moving_flat {P W V U T b r x w : k} (hp : P≠0) (hz : slope P W V U T=0)
    (h : selected P W V U T b r x w) :
    w=(W/P)*x ∧ U=V*(W/P) ∧ T=V*(W/P)^2 := by
  let a := W/P
  have hw : w=a*x := by dsimp [a];field_simp [hp];linear_combination -(collinear hz h)
  have shift : W=a*P := (div_mul_cancel₀ W hp).symm
  obtain ⟨⟨_,_,_,_,xx,xw⟩,ww⟩ := h
  rw [hw,shift] at xw ww
  exact ⟨hw,by linear_combination xw-a*xx,by linear_combination ww-a^2*xx⟩

theorem stationary_flat {W V U T b r x w : k} (hz : slope 0 W V U T=0)
    (h : selected 0 W V U T b r x w) : W=0 ∧ V≠0 ∧ T=V*(U/V)^2 := by
  have hw : W=0 := (mul_eq_zero.mp (by simpa using collinear hz h : x*W=0)).resolve_left h.1.2.1
  have xx := h.1.2.2.2.2.1
  have eq : (b+r)*x^2= -V := by simpa [add_mul] using xx
  have nv : V≠0 := fun zero ↦ (mul_ne_zero (right_ne_zero_of_mul h.1.1) (pow_ne_zero 2 h.1.2.1)) (by simpa only [zero,neg_zero] using eq)
  have zero : V*T-U^2=0 := by simpa [hz,det] using coupled_resonance h
  refine ⟨hw,nv,?_⟩
  field_simp [nv]
  linear_combination zero

variable [Fintype k]

private theorem fixed_bound (P W V U T b r : k) (ψ : AddChar k ℂ) (g : k → k → k) :
    ‖∑ x : k,∑ w : k,if selected P W V U T b r x w then ψ (g x w) else 0‖≤2 := by
  let S := univ.filter (fun x : k ↦ ∃ w,selected P W V U T b r x w)
  have size : S.card≤2 := by
    by_cases some : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp some];simp
    obtain ⟨a,ha⟩ := some
    obtain ⟨w,hw⟩ := (mem_filter.mp ha).2
    have ns := right_ne_zero_of_mul hw.1.1
    have sub : S⊆{a,-(2*r*P)/(b+r)-a} := by
      intro x hx
      obtain ⟨w',hw'⟩ := (mem_filter.mp hx).2
      have eq : (x-a)*((b+r)*(x+a)+2*r*P)=0 := by linear_combination hw'.1.2.2.2.2.1-hw.1.2.2.2.2.1
      rcases mul_eq_zero.mp eq with h|h
      · simp [sub_eq_zero.mp h]
      · exact mem_insert_of_mem (mem_singleton.mpr (eq_sub_of_add_eq ((eq_div_iff ns).mpr (by linear_combination h))))
    exact (card_le_card sub).trans card_le_two
  have inner (x : k) : ‖∑ w : k,if selected P W V U T b r x w then ψ (g x w) else 0‖≤
      if x∈S then (1:ℝ) else 0 := by
    by_cases hx : x∈S
    · obtain ⟨w,hw⟩ := (mem_filter.mp hx).2
      have only (w' : k) (h : selected P W V U T b r x w') : w'=w := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (b*x+r*(x+P))*(w'-w)=0 by linear_combination h.1.2.2.2.2.2-hw.1.2.2.2.2.2)).resolve_left
        exact hw.1.2.2.2.1
      have hit (w' : k) : selected P W V U T b r x w' ↔ w'=w := ⟨only w',fun h ↦ h ▸ hw⟩
      simp [hit,hx]
    · have no (w : k) : ¬selected P W V U T b r x w := fun h ↦ hx (mem_filter.mpr ⟨mem_univ _,w,h⟩)
      simp [no,hx]
  exact (norm_sum_le ..).trans ((sum_le_sum (fun x _ ↦ inner x)).trans (by simpa using (show (S.card:ℝ)≤2 by exact_mod_cast size)))

theorem scalarTrace_uniform (ψ : AddChar k ℂ) (c d P Z W V U T C D L E : k) :
    ‖scalarTrace ψ c d P Z W V U T C D L E‖≤2*residueSize k^2 := by
  unfold scalarTrace
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ ↦ 2*residueSize k) fun b _ ↦ (norm_sum_le ..).trans
    ((sum_le_sum (fun r _ ↦ fixed_bound P W V U T b r ψ _)).trans_eq ?_)).trans_eq ?_) <;> simp [residueSize] <;> ring

theorem scalarTrace_nonzero_slope (ψ : AddChar k ℂ) (c d P Z W V U T C D L E : k) (hn : slope P W V U T≠0) :
    ‖scalarTrace ψ c d P Z W V U T C D L E‖≤2*residueSize k := by
  let I (b r : k) := ∑ x : k,∑ w : k,if selected P W V U T b r x w then
    ψ (weightedPhase c d P Z W C D L E b r x w) else 0
  have bound (b : k) : ‖∑ r : k,I b r‖≤2 := by
    by_cases some : ∃ r x w,selected P W V U T b r x w
    · obtain ⟨r,x,w,hr⟩ := some
      rw [sum_eq_single r]
      · exact fixed_bound P W V U T b r ψ _
      · intro j _ neq
        have no (x' w' : k) : ¬selected P W V U T b j x' w' := fun h ↦ neq (selected_partner_unique hn h hr)
        simp [I,no]
      · simp
    · have no (r x w : k) : ¬selected P W V U T b r x w := fun h ↦ some ⟨r,x,w,h⟩
      simp [I,no]
  exact (norm_sum_le ..).trans ((sum_le_sum (fun b _ ↦ bound b)).trans_eq (by simp [residueSize,mul_comm]))

end DimensionGrowth.SixOutputDoubleAxis
