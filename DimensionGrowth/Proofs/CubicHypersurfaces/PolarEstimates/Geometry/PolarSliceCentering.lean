/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
public import DimensionGrowth.Statements.Polars
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Centering both original endpoints of a polar slice in the polar estimates in singular
codimension at least five. The constant frequency of the joint intersection and the two individual
cubic errors are treated in the same residue field. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The quadratic difference and the original cubic vanish simultaneously. -/
def polarCenteredIndicator {k : Type} [Field k] [Fintype k] {m : ℕ}
    (q f : Poly k m) (x : Vec k m) : ℂ :=
  (if eval x q = 0 ∧ eval x f = 0 then 1 else 0) - (Fintype.card k : ℂ)⁻¹^2

/-- The subtracted density in physical space removes exactly the field
size to the power m-2 at frequency zero. -/
theorem polarCenteredIndicator_FT {k : Type} [Field k] [Fintype k] {m : ℕ}
    (hm : 2 ≤ m) (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (q f : Poly k m) (v : Vec k m) :
    singleFT ψ (polarCenteredIndicator q f) v =
      phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v) -
        (if v=0 then (Fintype.card k:ℂ)^(m-2) else 0) := by
  let Q : ℂ := Fintype.card k
  have nz : Q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ind (x : Vec k m) :
      (if eval x q=0 ∧ eval x f=0 then (1:ℂ) else 0)*ψ (dot v x) =
        if eval x q=0 ∧ eval x f=0 then ψ (dot v x) else 0 := by split_ifs <;> simp
  have constant : Q⁻¹^2*(if v=0 then Q^m else 0)=(if v=0 then Q^(m-2) else 0) := by
    by_cases zero : v=0
    · rw [ite_eq_left zero,ite_eq_left zero]
      rw [show Q^m=Q^2*Q^(m-2) by rw [←pow_add,Nat.add_sub_of_le hm]]
      field_simp
    · simp [zero]
  simp only [singleFT,polarCenteredIndicator,sub_mul,Finset.sum_sub_distrib,ind,←Finset.mul_sum,sum_char_dot ψ nontriv]
  apply congrArg₂ (fun x y : ℂ ↦ x-y) _ constant
  unfold phaseSum
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : eval x q=0 ∧ eval x f=0 <;> simp [hit]

/-- The Fourier transform of the actual product of the centered
indicators at both endpoints of the slice. -/
theorem polarCenteredEndpoints_FT {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (q f : Poly k m) (v : Vec k m) :
    singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x) v =
      singleFT ψ (polarCenteredIndicator q f) v - (Fintype.card k:ℂ)⁻¹ *
        (singleFT ψ (centered (f+q) Set.univ) v + singleFT ψ (centered f Set.univ) v) := by
  have pair (x : Vec k m) :
      centered (f+q) Set.univ x * centered f Set.univ x =
        polarCenteredIndicator q f x - (Fintype.card k:ℂ)⁻¹ *
          (centered (f+q) Set.univ x + centered f Set.univ x) := by
    have same : eval x q=0 ∧ eval x f=0 ↔ eval x (f+q)=0 ∧ eval x f=0 := by
      rw [map_add]
      constructor <;> rintro ⟨a,b⟩ <;> simp_all
    simp only [polarCenteredIndicator,same]
    by_cases left : eval x (f+q)=0 <;> by_cases right : eval x f=0 <;>
      simp [centered,left,right] <;> ring
  simp only [singleFT,pair,sub_mul,Finset.sum_sub_distrib,mul_assoc,add_mul,←Finset.mul_sum,
    Finset.sum_add_distrib]

/-- Frequency rows for a smooth or isolated-singularity (2,3) section. -/
def polarSliceRows (m : ℕ) (smooth : Bool) : List (ℝ × ℕ) :=
  let regular : List (ℝ × ℕ) := [(((m:ℝ)-2)/2,0),(((m:ℝ)-1)/2,1)]
  if smooth then regular else regular ++ [((m:ℝ)/2,3)]

/-- The joint frequency rows remain valid for the original product.
Deligne's two smooth cubic errors, multiplied by 1/Q, both fit the
smallest row. All constants precede the field, the polynomials and the
choice of frequency. -/
theorem polarSlice_centeredRows (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (m : ℕ) (hm : m ∈ [5,6]) :
    ∃ C ≥ (1:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → Fintype.card k = ringChar k →
      ∀ (q f : Poly k m) (ψ : AddChar k ℂ), ψ≠1 →
        q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
        let Q := atInfinity q
        let F := atInfinity f
        affineDim {x | eval x Q=0 ∧ eval x F=0} = ↑(m-2) →
        dimAtMost (singularCI ![Q,F]) 1 → ∀ smooth : Bool,
        (smooth=true → singularCI ![Q,F] ⊆ {0}) →
        rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x * centered f Set.univ x))
          (polarSliceRows m smooth) b C := by
  obtain ⟨c,b,p,localRows⟩ := slice m hm
  let a := (2:ℝ)^m
  have ap : 0 ≤ a := pow_nonneg (by norm_num) _
  let C := max 1 (c+2*a)
  refine ⟨C,le_max_left ..,b,max p 3,?_⟩
  intro k _ _ large prime q f ψ nontriv qdeg fdeg top Q F dim sing smooth retained
  have char : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      ((le_max_right p 3).trans_lt large).not_ge (Nat.le_of_dvd (by decide) divides)).symm
  have diffdeg : q.totalDegree < f.totalDegree := by omega
  have plusdeg := (totalDegree_add_eq_left_of_totalDegree_lt diffdeg).trans fdeg
  have same : atInfinity (f+q) = atInfinity f := by
    simp only [atInfinity,plusdeg,fdeg,map_add,homogeneousComponent_eq_zero 3 _ (by omega : q.totalDegree<3),add_zero]
  let size := residueSize k
  have pos : 0<size := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤size := Nat.one_le_cast.mpr Fintype.card_pos
  let joint := singleFT ψ (polarCenteredIndicator q f)
  have hm2 : 2≤m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have selected : rows joint (polarSliceRows m smooth) b c := by
    obtain ⟨general,regular⟩ := localRows k ((le_max_left ..).trans_lt large) prime q f ψ nontriv qdeg fdeg top dim sing
    have eq := funext (polarCenteredIndicator_FT hm2 ψ nontriv q f)
    change rows (singleFT ψ (polarCenteredIndicator q f)) _ _ _
    rw [eq]
    cases smooth
    · exact general
    · exact regular (retained rfl)
  obtain ⟨S,geo,cover⟩ := selected
  refine ⟨S,geo,?_⟩
  intro v
  obtain ⟨u,used,loc,amp⟩ := cover v
  refine ⟨u,used,loc,?_⟩
  have base : ((m:ℝ)-2)/2 ≤ u.1 := by
    cases smooth
    · simp [polarSliceRows] at used
      rcases used with rfl|rfl|rfl <;> dsimp <;> linarith
    · simp [polarSliceRows] at used
      rcases used with rfl|rfl <;> dsimp <;> linarith
  have left := smoothCubic_centeredFT weil ψ nontriv (f+q) plusdeg char (same ▸ top) v
  have right := smoothCubic_centeredFT weil ψ nontriv f fdeg char top v
  have scale : size⁻¹*(a*size^((m:ℝ)/2)+a*size^((m:ℝ)/2))=(2*a)*size^(((m:ℝ)-2)/2) := by
    rw [show ((m:ℝ)-2)/2=(m:ℝ)/2-1 by ring,Real.rpow_sub pos,Real.rpow_one]
    ring
  rw [polarCenteredEndpoints_FT]
  calc
    _ ≤ ‖joint v‖ + size⁻¹*(‖singleFT ψ (centered (f+q) Set.univ) v‖ +
          ‖singleFT ψ (centered f Set.univ) v‖) := by
      apply (norm_sub_le ..).trans
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr pos.le))
    _ ≤ c*size^u.1 + size⁻¹*(a*size^((m:ℝ)/2)+a*size^((m:ℝ)/2)) :=
      add_le_add amp (mul_le_mul_of_nonneg_left (add_le_add left right) (inv_nonneg.mpr pos.le))
    _ ≤ (c+2*a)*size^u.1 := by
      rw [scale,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one base) (mul_nonneg (by norm_num) ap))
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pos.le _)

end DimensionGrowth
