/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroScaleCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroScaleRational
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeRow

/-! The nonzero binary output at zero centre in the nine-variable fourth-moment argument. The entire
scalar line is charged to a joint support of codimension seven. -/
public noncomputable section
open Matrix MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ordinary row has amplitude q^5; the full scalar row has amplitude
q^6. The supports on the original grid have codimension three and seven. -/
theorem nonzeroOutput_rows : ∃ (b : ℕ) (A : ℝ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 6),M.IsSymm → ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    quadricZeroCentreTangentEssential M B →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (c : Vec k 3 → k) (ψ : AddChar k ℂ),ψ≠1 → ∀ mask,
      fitsFifth (quadricZeroCentreNonzeroPart M B c ψ mask) A b := by
  classical
  obtain ⟨bs,small⟩ := quadricZeroCentre_split_nonzeroRow 6 (by decide)
  obtain ⟨bt,C,scalar⟩ := outputScales_count
  let A := 4*max 1 C
  have four : (4:ℝ)≤A := by dsimp [A];linarith [le_max_left 1 C]
  have pos : 0≤A := (by norm_num : (0:ℝ)≤4).trans four
  obtain ⟨b,rows⟩ := quadricZeroCentre_admissibleTwoRows 6 (max bs bt) (5,3) (6,7) A pos
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨b,A,pos,?_⟩
  intro k _ _ _ M sym B hb ess rank c ψ nt mask
  obtain ⟨S,cS,dS,one⟩ := small k M B sym hb rank
  obtain ⟨T,cT,dT,count⟩ := scalar k M sym B hb ess
  let η := algebraMap k (Alg k)
  let B' := fun i ↦ geometric (B i)
  let U := outputScales (quadricZeroCentreShiftPolynomials (M.map η) B') (quadricZeroCentreRestriction B')
  let q := residueSize k
  let G := quadricZeroCentreNonzeroPart M B c ψ mask
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have estimates (x : Vec k (9+9)) : ‖G x‖≤A*q^6 ∧
      (¬geomGrid T (front (m:=15) (n:=3) x) → ‖G x‖≤A*q^5) ∧
      (¬geomGrid S (front (m:=15) (n:=3) x) → G x=0) := by
    let w : Vec k (9+6) := front (n:=3) x
    let h : Vec k (6+3) := front w
    let d : Vec k 6 := front h
    let p : Vec k 3 := back h
    let v : Vec k 6 := back w
    let l : Vec k 3 := back x
    let V := univ.filter fun u : k ↦ u≠0 ∧ v+u • quadricZeroCentreShift M B d p≠0
    let f (u : k) := quadricZeroCentreFixedUSum M B c d v p l ψ u (mask x u)
    have ok u (hu : u∈V) := (mem_filter.mp hu).2
    have coord : Fin.append (Fin.append d p) v=w := by
      rw [show Fin.append d p=h from Fin.append_castAdd_natAdd];exact Fin.append_castAdd_natAdd
    by_cases zero : p 0=0
    · have vanish : G x=0 := ite_eq_left zero
      rw [vanish,norm_zero];exact ⟨by positivity,fun _ ↦ by positivity,fun _ ↦ rfl⟩
    have val : G x=∑ u∈V,f u := ite_eq_right zero
    rw [val]
    obtain ⟨cap,off⟩ := one c d v p l ψ nt V ok (mask x)
    refine ⟨?_,?_,fun away ↦ off (fun hit ↦ away (show geomGrid S w by rw [←coord];exact hit))⟩
    · calc
        _ ≤ (V.card:ℝ)*(4*q^5) := cap
        _ ≤ q*(4*q^5) := mul_le_mul_of_nonneg_right (by change (V.card:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast V.card_le_univ) (by positivity)
        _ = 4*q^6 := by ring
        _ ≤ A*q^6 := mul_le_mul_of_nonneg_right four (by positivity)
    intro away
    let K := V.filter fun u ↦ (fun _ : Fin 1 ↦ η u)∈U (extendVec η w)
    have only : ∑ u∈V,f u=∑ u∈K,f u := by
      apply (sum_subset (filter_subset _ V) ?_).symm
      intro u hu out
      apply fixedScale_vanishes_off M sym B hb c d v p l zero ψ nt u (mask x u)
      rw [coord]
      exact fun on ↦ out (mem_filter.mpr ⟨hu,on⟩)
    have card := ((count (extendVec η w) away).subset (show (K:Set k)⊆_ from fun u hu ↦ (mem_filter.mp hu).2)).2
    rw [Set.ncard_coe_finset] at card
    rw [only]
    calc
      _ ≤ ∑ u∈K,‖f u‖ := norm_sum_le ..
      _ ≤ ∑ _u∈K,4*q^5 := sum_le_sum fun u hu ↦ quadricZeroCentre_fixedU_nonzero_bound (by decide)
        M sym B hb rank c d v p l ψ nt u (ok u (mem_filter.mp hu).1).1 (ok u (mem_filter.mp hu).1).2 (mask x u)
      _ = (K.card:ℝ)*(4*q^5) := by simp
      _ ≤ (max 1 C)*(4*q^5) := mul_le_mul_of_nonneg_right (card.trans (le_max_right ..)) (by positivity)
      _ = A*q^5 := by dsimp [A];ring
  apply rows k S T G (cS.enlarge (le_max_left ..)) dS (cT.enlarge (le_max_right ..)) dT
  · intro x;simpa only [Real.rpow_ofNat] using (estimates x).1
  · intro x off;simpa only [Real.rpow_ofNat] using (estimates x).2.1 off
  · exact fun x ↦ (estimates x).2.2

end DimensionGrowth.NineRegular
