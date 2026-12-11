/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalSlopes
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox

/-! If H(U)^3 fits in the box, all slopes outside an explicitly bounded
set give the required total, even when a last lattice minimum misses the box. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)}

def exceptionalSlopes (M : SquareFrame F U) : Set (Point K 2) :=
  {s | relMinimum (M.fibrePlane s.rep) 1<planeHeight U ∨
    normalHeight M.L s*planeHeight (M.fibrePlane s.rep)<planeHeight U^3}

/-- The exceptional set is independent of the box width. -/
theorem exceptionalSlopes_count (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+1)} {U : Submodule K (Vec K (m+1))} (M : SquareFrame F U),
      finrank K U=3 → CardBound M.exceptionalSlopes (C*planeHeight U^2) := by
  obtain ⟨c,co,small⟩ := shortMinimum_slopes K (m+1)
  obtain ⟨b,pb,joint⟩ := jointHeight_slopes K m
  refine ⟨2*c+b,by linarith,?_⟩
  intro F U M three
  let H := planeHeight U
  have unit : 1≤H := Height.one_le_mulHeight _
  have hp := zero_lt_one.trans_le unit
  have first := small M three H unit
  have second := joint M three M.L M.onto (H^3) (one_le_pow₀ unit)
  apply ((first.union second).subset ?_).weaken (le_of_eq ?_)
  · intro s hs
    rcases hs with h|h
    · exact Or.inl h.le
    · exact Or.inr (h.le.trans (by change H^3≤2*H^3;nlinarith [pow_pos hp 3]))
  · change c*(H^2+H^3/H)+b*(H^3)^(2/3:ℝ)=(2*c+b)*H^2
    rw [←Real.rpow_natCast_mul hp.le];norm_num;field_simp [hp.ne'];ring

private theorem conicHeight_sum (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ H≥(1:ℝ), ∀ B≥(1:ℝ),H^3≤B → ∀ D : Finset (Point K 2),
      (∀ s∈D,planeHeight (M.fibrePlane s.rep)≤H*B) → ∑ s∈D,H/planeHeight (M.fibrePlane s.rep)≤C*B := by
  classical
  obtain ⟨c,pc,count⟩ := smallHeight_slopes K
  refine ⟨2*c,by positivity,?_⟩
  intro n F U M three H ho B bo cube D all
  let J (s : Point K 2) := planeHeight (M.fibrePlane s.rep)
  have hp := zero_lt_one.trans_le ho
  have bp := zero_lt_one.trans_le bo
  have hb := (le_self_pow₀ ho (by decide : 3≠0)).trans cube
  let T := B/H
  have to' : 1≤T := (one_le_div hp).mpr hb
  have tp := zero_lt_one.trans_le to'
  let lo := D.filter (fun s ↦ J s≤T)
  let hi := D.filter (fun s ↦ ¬J s≤T)
  have size (D' : Finset (Point K 2)) (R : ℝ) (ro : 1≤R) (h : ∀ s∈D',J s≤R) : (D'.card:ℝ)≤c*R := by
    have cap := count M three R ro
    exact (Nat.cast_le.mpr (by simpa using Set.ncard_le_ncard (show (D':Set _)⊆_ from fun s hs ↦ h s hs) cap.1 : D'.card≤_)).trans cap.2
  have low := size lo T to' fun _ hs ↦ (Finset.mem_filter.mp hs).2
  have high := size hi (H*B) (one_le_mul_of_one_le_of_one_le ho bo) fun s hs ↦ all s (Finset.mem_filter.mp hs).1
  calc _ = (∑ s∈lo,H/J s)+∑ s∈hi,H/J s := (Finset.sum_filter_add_sum_filter_not ..).symm
       _ ≤ (∑ _s∈lo,H)+(∑ _s∈hi,H/T) := add_le_add
              (Finset.sum_le_sum fun s _ ↦ div_le_self hp.le (Height.one_le_mulHeight _))
              (Finset.sum_le_sum fun s hs ↦ div_le_div_of_nonneg_left hp.le tp (le_of_not_ge (Finset.mem_filter.mp hs).2))
       _ = (lo.card:ℝ)*H+(hi.card:ℝ)*(H/T) := by simp
       _ ≤ (c*T)*H+(c*(H*B))*(H/T) := add_le_add (mul_le_mul_of_nonneg_right low hp.le)
             (mul_le_mul_of_nonneg_right high (div_nonneg hp.le tp.le))
       _ = c*B+c*H^3 := by dsimp only [T];field_simp [bp.ne',hp.ne']
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left cube pc.le]

/-- At moderate translation height there are at most O(H(U)^2) exceptional
slopes, and all other noncentral points together satisfy the sharp estimate. -/
theorem nonexceptionalSlopes_box (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+5)} {U : Submodule K (Vec K (m+5))} (M : SquareFrame F U),finrank K U=3 →
      ∀ B≥(1:ℝ),planeHeight U^3≤B → CardBound {x∈zeroBox F B | ∃ s∉M.exceptionalSlopes,
        ∃ a : K,a≠0 ∧ M.L x=a • s.rep} (C*B^(m+3)) := by
  classical
  obtain ⟨a,pa,large⟩ := largeFibrePlanes_box K (m+2) 1 (by norm_num)
  obtain ⟨d,pd,classes⟩ := hyperplane_quotientClasses_twoTerms K m
  obtain ⟨c,co,free⟩ := plane_minimum_box K (m+5)
  obtain ⟨k,pk,tail⟩ := jointHeight_tail K (m+4)
  obtain ⟨j,pj,sums⟩ := conicHeight_sum K
  obtain ⟨v,_,conics⟩ := smallHeight_slopes K
  have pc := zero_lt_one.trans_le co
  refine ⟨a+(d*c)*(j+k),by positivity,?_⟩
  intro F U M three B one cube
  let H := planeHeight U
  let J (s : Point K 2) := planeHeight (M.fibrePlane s.rep)
  let T (s : Point K 2) := normalHeight M.L s
  let slope (s : Point K 2) (x : Vec K (m+5)) := ∃ a : K,a≠0 ∧ M.L x=a • s.rep
  let X (s : Point K 2) := {x∈zeroBox F B | slope s x}
  let low := {s : Point K 2 | J s≤H*B ∧ s∉M.exceptionalSlopes}
  have ho : 1≤H := Height.one_le_mulHeight _
  have bp := zero_lt_one.trans_le one
  have hp := zero_lt_one.trans_le ho
  have hb : H≤B := (le_self_pow₀ ho (by decide : 3≠0)).trans cube
  have fin : low.Finite := (conics M three (H*B) (one_le_mul_of_one_le_of_one_le ho one)).1.subset (fun s h ↦ h.1)
  let D := fin.toFinset
  have inn (s) (hs : s∈D) : s∈low := fin.mem_toFinset.mp hs
  have each (s : Point K 2) (hs : s∈low) : CardBound (X s) ((d*c)*(B^(m+2)*(H/J s)+B^(m+3)*(H/(T s*J s)))) := by
    have good : H≤relMinimum (M.fibrePlane s.rep) 1 := le_of_not_gt (fun h ↦ hs.2 (Or.inl h))
    let W := M.sourceHyperplane s
    have rank := (M.sourceHyperplane_rank_height s).1
    have wh : planeHeight W=T s := (M.sourceHyperplane_rank_height s).2
    have sub : U≤W := fun x hx ↦ (M.sourceHyperplane_eq s x).mpr (by rw [show M.L x=0 from M.ker hx];simp)
    have cap := classes U W sub three (by change finrank K (M.sourceHyperplane s)=m+4;omega) B one
    rw [wh] at cap
    have outer := cap.subset (Set.image_mono (show X s⊆(W:Set _) ∩ integralBox K (m+5) B from by
      rintro x ⟨⟨box,_⟩,a,_,eq⟩;refine ⟨(M.sourceHyperplane_eq s x).mpr ?_,box⟩
      rw [eq];simp only [Pi.smul_apply,smul_eq_mul];ring))
    let I := U.mkQ '' X s
    let Y (i : I) := {x∈X s | U.mkQ x=i.val}
    have jp : 0<J s := Height.mulHeight_pos _
    have side : J s/B≤H := (div_le_iff₀ bp).mpr hs.1
    have inner (i : I) : CardBound (Y i) (c*B^2/J s) := by
      obtain ⟨x,hx,eq⟩ := i.property
      obtain ⟨r,nr,rx⟩ := hx.2
      have same : M.fibrePlane (M.L x)=M.fibrePlane s.rep := by rw [rx,M.fibrePlane_smul _ _ nr]
      have pack := free (M.fibrePlane s.rep) (M.fibrePlane_finrank three s.rep_ne_zero) x (J s/B) B 1
        (div_pos jp bp) one le_rfl (by simpa using side.trans hb) (by simpa using side.trans good)
        (by rw [div_mul_cancel₀ _ bp.ne',one_mul])
      have fitted := pack.subset (show Y i⊆_ from by
        intro y hy;refine ⟨?_,hy.1.1.1⟩;rw [←same,←M.zeroFibre_eq_translate x hx.1.2];exact ⟨hy.2.trans eq.symm,hy.1.1.2⟩)
      exact fitted.weaken (le_of_eq (by field_simp [bp.ne',jp.ne']))
    have bound := cardBound_of_set_cover outer (X s) Y (fun x hx ↦ ⟨⟨U.mkQ x,⟨x,hx,rfl⟩⟩,hx,rfl⟩)
      (div_nonneg (mul_nonneg pc.le (sq_nonneg B)) jp.le) inner
    apply bound.weaken (le_of_eq ?_)
    change d*H*(B^m+B^(m+1)/T s)*(c*B^2/J s)=_
    simp only [pow_add,div_eq_mul_inv,_root_.mul_inv_rev];ring
  let Y := {x | ∃ s∈low,x∈X s}
  have inc : Y⊆⋃ s : D,X s.val := by rintro x ⟨s,hs,hx⟩;exact Set.mem_iUnion.mpr ⟨⟨s,fin.mem_toFinset.mpr hs⟩,hx⟩
  have fy := Set.finite_iUnion fun s : D ↦ (each s.val (inn _ s.property)).1
  have tailBound := tail M three M.L M.onto H ho D (fun s hs ↦ le_of_not_gt (fun h ↦ (inn s hs).2 (Or.inr h)))
  have single := sums M three H ho B one cube D (fun s hs ↦ (inn s hs).1)
  have small : CardBound Y (((d*c)*(j+k))*B^(m+3)) := by
    refine ⟨fy.subset inc,?_⟩
    calc _ ≤ ∑ s : D,((X s.val).ncard:ℝ) := by exact_mod_cast (Set.ncard_le_ncard inc fy).trans (Set.ncard_iUnion_le_of_fintype (fun s : D ↦ X s.val))
         _ ≤ ∑ s : D,(d*c)*(B^(m+2)*(H/J s.val)+B^(m+3)*(H/(T s.val*J s.val))) := Finset.sum_le_sum fun s _ ↦ (each s.val (inn _ s.property)).2
         _ = (d*c)*(B^(m+2)*(∑ s∈D,H/J s)+B^(m+3)*(∑ s∈D,H/(T s*J s))) := by
             rw [Finset.sum_coe_sort D (fun s ↦ (d*c)*(B^(m+2)*(H/J s)+B^(m+3)*(H/(T s*J s)))),←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
         _ ≤ (d*c)*(B^(m+2)*(j*B)+B^(m+3)*k) := mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left single (by positivity)) (mul_le_mul_of_nonneg_left tailBound (by positivity))) (mul_nonneg pd.le pc.le)
         _ = _ := by rw [show m+3=m+2+1 from rfl,pow_succ];ring
  have high := large M three B one (by simpa using hb)
  apply ((high.union small).subset ?_).weaken (le_of_eq (by ring))
  rintro x ⟨box,s,hs,r,nr,eq⟩
  by_cases cut : J s≤H*B
  · exact Or.inr ⟨s,⟨cut,hs⟩,box,r,nr,eq⟩
  · apply Or.inl
    refine ⟨box,eq ▸ smul_ne_zero nr s.rep_ne_zero,?_,?_⟩
    · rw [eq,M.fibrePlane_smul _ _ nr,one_mul];exact le_of_not_gt (fun h ↦ hs (Or.inl h))
    · rw [eq,M.fibrePlane_smul _ _ nr,one_mul];exact (lt_of_not_ge cut).le

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
