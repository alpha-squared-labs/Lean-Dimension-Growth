/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleNormals
public import DimensionGrowth.Sharp.CubicTail
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.Tactic

/-! In the pencil through the double space we separately count the
divisors whose box representatives span them. For all other divisors
each occupied class has at most m-1 free vector coordinates. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpDouble
open SharpCaps
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def wide (F : Poly K (m+3)) (B : ℝ) : Set (Vec K (m+3)) :=
  {x ∈ integralBox K (m+3) B | ∃ U ∈ linearDivisors F, x ∈ U ∧
    m+1 ≤ finrank K (Submodule.span K ((U:Set _) ∩ integralBox K (m+3) B))}

theorem wideCost (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ F : Poly K (m+3), geoForm 3 F → ∀ B ≥ (1:ℝ),
      CardBound (wide F B) (C*B^(m+1)) := by
  obtain ⟨a,ha,pack⟩ := shortVertexFibreBounds K (m+3) (m+1) 1
  obtain ⟨H,hH,num⟩ := cubicDivisorCount K m
  have ap := zero_lt_one.trans_le ha
  refine ⟨a*(8*H/(1/2)),by positivity,?_⟩
  intro F geo B bo
  have bp := zero_lt_one.trans_le bo
  have fin : (wide F B).Finite := (zeroBox_finite (0:Poly K (m+3)) B bo).subset
    (fun _ h ↦ ⟨h.1,map_zero _⟩)
  choose V inside mem full using (show ∀ x : wide F B, ∃ U ∈ linearDivisors F, x.val ∈ U ∧
      m+1 ≤ finrank K (Submodule.span K ((U:Set _) ∩ integralBox K (m+3) B)) from fun x ↦ x.property.2)
  let _ := fin.fintype
  let T := Finset.univ.image V
  have cap := cubicTail hH planeHeight (linearDivisors F) (num F geo) (1/2) (by norm_num) T (by
    intro U hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨inside x,lt_of_lt_of_le (by norm_num) (Height.one_le_mulHeight _)⟩)
  let f (U : Submodule K (Vec K (m+3))) := translateSet U 0 ∩ integralBox K (m+3) B
  have each (U) (h : U ∈ T) : CardBound (f U) (a*B^(m+1)*(planeHeight U)⁻¹) := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    rw [←div_eq_mul_inv]
    exact (pack (V x) (inside x).1 B bo (by rw [one_mul]; exact relMinimum_le_of_rank _ bp.le (full x))).2 0
  refine ((sumCover T f _ each).subset ?_).weaken ?_
  · intro x hx
    let y : wide F B := ⟨x,hx⟩
    exact ⟨V y,Finset.mem_image_of_mem _ (Finset.mem_univ y),by
      change x - 0 ∈ V y
      rw [sub_zero]; exact mem y,hx.1⟩
  · rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ a*B^(m+1))).trans_eq (by ring)

def slice (F : Poly K (m+3)) (S W : Submodule K (Vec K (m+3))) (B : ℝ) :=
  {x ∈ zeroBox F B | x ∈ W ∧ x ∉ S ∧ x ∉ wide F B}

theorem thinRank {F : Poly K (m+3)} (geo : geoForm 3 F) {S W : Submodule K (Vec K (m+3))}
    (dim : finrank K S = m+1) (sing : (S:Set _) ⊆ singularCone F)
    (rank : finrank K W = m+2) (sub : S ≤ W) (B : ℝ)
    (x) (hx : x ∈ slice F S W B) :
    finrank K ((Submodule.span K (slice F S W B)) ⊓ S : Submodule K (Vec K (m+3))) ≤ m-1 := by
  obtain ⟨U,inside,_,all⟩ := slopeDivisor geo dim sing rank sub hx.2.1 hx.2.2.1 hx.1.2
  let P := Submodule.span K (slice F S W B)
  have lim : P ≤ Submodule.span K ((U:Set _) ∩ integralBox K (m+3) B) :=
    Submodule.span_mono (fun y hy ↦ ⟨all y hy.2.1 hy.2.2.1 hy.1.2,hy.1.1⟩)
  have small : finrank K P < m+1 := lt_of_not_ge (fun h ↦ hx.2.2.2
    ⟨hx.1.1,U,inside,all x hx.2.1 hx.2.2.1 hx.1.2,h.trans (Submodule.finrank_mono lim)⟩)
  have lt : P ⊓ S < P := lt_of_le_of_ne inf_le_left (fun e ↦
    hx.2.2.1 ((show x ∈ P ⊓ S from e.ge (Submodule.subset_span hx)).2))
  have r := Submodule.finrank_lt_finrank_of_lt lt
  change finrank K (P ⊓ S : Submodule K _) ≤ m-1
  omega

theorem lowCost (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) (D : ℝ) (hd : 1 ≤ D) :
    ∃ C > (0:ℝ), ∀ F : Poly K (m+3), geoForm 3 F → ∀ S : Submodule K (Vec K (m+3)),
      finrank K S = m+1 → (S:Set _) ⊆ singularCone F → ∀ B ≥ (1:ℝ), planeHeight S ≤ D*B →
      CardBound {x | ∃ W : Submodule K (Vec K (m+3)), S ≤ W ∧ finrank K W = m+2 ∧
        planeHeight W ≤ B ∧ x ∈ slice F S W B} (C*B^(m+1)) := by
  obtain ⟨A,hA,sums⟩ := pencilSum K m D hd
  obtain ⟨a,ha,cosets⟩ := classes K m
  obtain ⟨c,hc,pack⟩ := rankCost K (m+3)
  refine ⟨a*A*c,by positivity,?_⟩
  intro F geo S dim sing B bo small
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,mem,total⟩ := sums S dim B bo small
  let w (W : Submodule K (Vec K (m+3))) := planeHeight S*(1+B/planeHeight W)
  have each W (hw : W ∈ T) : CardBound (slice F S W B) (a*w W*(c*B^(m-1))) := by
    obtain ⟨⟨sub,rank⟩,_⟩ := (mem W).mp hw
    let I := S.mkQ '' slice F S W B
    have outer : CardBound I (a*w W) := by
      dsimp only [w]
      rw [←mul_assoc]
      exact ((cosets S dim B bo).2 W sub rank).subset (Set.image_mono
        (fun x (h : x ∈ slice F S W B) ↦ ⟨h.2.1,h.1.1⟩))
    let Y (i : I) := {x ∈ slice F S W B | S.mkQ x = i.val}
    refine cardBound_of_set_cover outer _ Y (fun x hx ↦ ⟨⟨_,x,hx,rfl⟩,hx,rfl⟩)
      (by positivity : 0 ≤ c*B^(m-1)) ?_
    intro i
    obtain ⟨x,hx,eq⟩ := i.property
    let P := Submodule.span K (slice F S W B)
    refine (pack (P ⊓ S) (m-1) (thinRank geo dim sing rank sub B x hx) x B bo).subset ?_
    rintro y ⟨hy,p⟩
    exact ⟨⟨P.sub_mem (Submodule.subset_span hy) (Submodule.subset_span hx),
      (Submodule.Quotient.mk_eq_zero S).mp (show S.mkQ (y-x) = 0 by rw [map_sub,p,eq,sub_self])⟩,hy.1.1⟩
  refine ((sumCover T (fun W ↦ slice F S W B) _ each).subset ?_).weaken ?_
  · rintro x ⟨W,sub,rank,short,hx⟩
    exact ⟨W,(mem W).mpr ⟨⟨sub,rank⟩,short⟩,hx⟩
  · rw [←Finset.sum_mul,←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total ha.le)
      (by positivity : 0 ≤ c*B^(m-1))).trans_eq ?_
    rw [show m+1 = (m-1)+2 by omega,pow_add]
    ring

end DimensionGrowth.SharpDouble
