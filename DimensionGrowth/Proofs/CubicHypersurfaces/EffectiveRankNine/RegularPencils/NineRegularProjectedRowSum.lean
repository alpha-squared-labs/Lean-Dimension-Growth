/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularCommonAmplitude
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! Summation on a projected scalar stratum, retaining the fifth-scale
displacement budget for each of the possible scalar-fibre dimensions. -/
public noncomputable section
open MvPolynomial Matrix Module Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem wholeSize : complexity (Set.univ : Set (Vec (Alg k) (9+9))) 19 := by
  let U : Chart (Alg k) 18 := ⟨[],[]⟩
  exact ⟨by decide,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩

/-- Each dimension-t scalar fibre contributes its own cardinality factor
q^t to the normalized amplitude. The exceptional loci and actual scalar
points may be given over the fixed algebraic closure. -/
theorem scalarStratum_sumRows (b : ℕ) (u : ℝ) (j : Fin 3 → ℕ) (A B : ℝ) (aPos : 0≤A)
    (budget : ∀ t : Fin 3,6*(u+t.val)-(j t:ℝ)≤29) (cap : ∀ t,j t≤18)
    (S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2))
    (strata : ∀ t : Fin 3,let V := {z | (S z).Nonempty ∧ affineDim (S z)=t.val}
      complexity V b ∧ codimAtLeast V (j t) ∧ ∀ z∈V, CardBound {s : Vec k 2 | geomGrid (S z) s} (B*residueSize k^t.val))
    (T : Vec k (9+9) → Vec k 2 → ℂ)
    (outside : ∀ z s,¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s → T z s=0)
    (pointwise : ∀ z s,‖T z s‖≤A*residueSize k^u) :
    fitsFifth (n:=9) (fun z ↦ ∑ s,T z s) (A*max 0 B) (18+4*(18+max b 19)+4) := by
  classical
  let V (t : Fin 3) := {z | (S z).Nonempty ∧ affineDim (S z)=t.val}
  let row : Option (Fin 3) → ℝ × ℕ := fun i ↦ i.elim (0,0) (fun t ↦ (u+t.val,j t))
  let supp : Option (Fin 3) → Set (Vec (Alg k) (9+9)) := fun i ↦ i.elim Set.univ V
  have nonneg : 0≤A*max 0 B := mul_nonneg aPos (le_max_left ..)
  apply fitsFifth_of_finiteSupports (n:=9) (b:=max b 19) row supp
  · intro i
    cases i with
    | none => norm_num [row]
    | some t =>
      change 6*(u+t.val)-(j t:ℝ)≤5*9-16
      linarith [budget t]
  · intro i;cases i with
    | none => exact Nat.zero_le _
    | some t => exact cap t
  · intro i;cases i with
    | none => exact wholeSize.enlarge (le_max_right ..)
    | some t => exact (strata t).1.enlarge (le_max_left ..)
  · intro i;cases i with
    | none => exact Or.inr ⟨Nat.zero_le _,(affineDim_univ 18).le⟩
    | some t => exact (strata t).2.1
  · intro z
    let y := extendVec (algebraMap k (Alg k)) z
    rcases (S y).eq_empty_or_nonempty with emp|has
    · refine ⟨none,Set.mem_univ _,?_⟩
      have zero (s : Vec k 2) : T z s=0 := outside z s (fun live ↦ Set.notMem_empty _ (emp ▸ live))
      simpa [zero,row] using nonneg
    · have dim := dimAtMost_of_affineDim_le (S y) ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2))
      rcases dim with nil|⟨e,de,low⟩
      · exact (has.ne_empty nil).elim
      let t : Fin 3 := ⟨e,by omega⟩
      have inV : y∈V t := ⟨has,de⟩
      refine ⟨some t,inV,?_⟩
      let X := univ.filter (fun s : Vec k 2 ↦ geomGrid (S y) s)
      have cx : (X:Set (Vec k 2))={s | geomGrid (S y) s} := by ext s;simp [X]
      have cnt := ((strata t).2.2 y inV).2
      rw [←cx,Set.ncard_coe_finset] at cnt
      have off (s) (hs : s∉X) : T z s=0 := outside z s (fun inside ↦ hs (mem_filter.mpr ⟨mem_univ _,inside⟩))
      have sub : ∑ s,T z s=∑ s∈X,T z s := (Finset.sum_subset (Finset.subset_univ X) (fun s _ hs ↦ off s hs)).symm
      let q := residueSize k
      have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
      change ‖∑ s,T z s‖≤(A*max 0 B)*q^(u+t.val)
      rw [sub,Real.rpow_add qp,Real.rpow_natCast]
      calc
        _ ≤ ∑ s∈X,‖T z s‖ := norm_sum_le ..
        _ ≤ ∑ _s∈X,A*q^u := sum_le_sum fun s _ ↦ pointwise z s
        _ = (X.card:ℝ)*(A*q^u) := by simp
        _ ≤ (max 0 B*q^t.val)*(A*q^u) := mul_le_mul_of_nonneg_right
          (cnt.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le _)))
          (mul_nonneg aPos (Real.rpow_nonneg qp.le _))
        _ = _ := by ring

/-- The ordinary pairs have two free scalar coordinates and carry a single
unrestricted row of exponent nine halves. -/
theorem ordinaryPair_sumRows (A : ℝ) (T : Vec k (9+9) → Vec k 2 → ℂ)
    (pointwise : ∀ z s,‖T z s‖≤A*residueSize k^(5/2:ℝ)) :
    fitsFifth (n:=9) (fun z ↦ ∑ s,T z s) A 56 := by
  apply fitsFifth_of_finiteSupports (b:=19) (fun _ : Unit ↦ ((9/2:ℝ),0)) (fun _ ↦ Set.univ)
  · intro i;norm_num
  · intro i;decide
  · intro i;exact wholeSize
  · intro i;exact Or.inr ⟨by decide,by simp [affineDim_univ]⟩
  intro z
  refine ⟨(),Set.mem_univ _,?_⟩
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ s : Vec k 2,‖T z s‖ := norm_sum_le ..
    _ ≤ ∑ _s : Vec k 2,A*residueSize k^(5/2:ℝ) := sum_le_sum fun s _ ↦ pointwise z s
    _ = (residueSize k)^2*(A*residueSize k^(5/2:ℝ)) := by simp [Vec,residueSize]
    _ = A*residueSize k^(9/2:ℝ) := by
      rw [show (9/2:ℝ)=2+5/2 by norm_num,Real.rpow_add qp,Real.rpow_ofNat];ring

end DimensionGrowth.NineRegular
