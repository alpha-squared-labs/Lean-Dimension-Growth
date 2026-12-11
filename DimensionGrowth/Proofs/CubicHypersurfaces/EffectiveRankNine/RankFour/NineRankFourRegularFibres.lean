/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourResidualLine
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The regularity mask restricts compatible normal fibres before their
cardinality is used. This removes the whole common-factor plane when it is y=0. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem regularFibreBound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (s : Vec k 2) :
    let good := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreCoefficient t p (s 0) (s 1)≠0 ∧ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
    ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖ ≤
      good.card*residueSize k^((N:ℝ)-M.rank/2) := by
  intro good
  classical
  let keep (t : Vec k 3) := t 0≠0 ∧ (t+p) 0≠0 ∧ quadricCentreCoefficient t p (s 0) (s 1)≠0
  let term (t : Vec k 3) := if keep t
    then ∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l (s 0) (s 1) x) else 0
  let U := residueSize k^((N:ℝ)-M.rank/2)
  have nu : 0≤U := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases den : s 0*s 1*(s 0+s 1)≠0
  swap
  · rw [quadricPhysicalPair,ite_eq_right den,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) nu
  have value : quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s=∑ t,term t := by
    rw [quadricPhysicalPair,ite_eq_left den]
    unfold phaseSum
    rw [←(Fin.appendEquiv (α:=k) N 3).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    have add (x : Vec k N) : Fin.append x t+Fin.append d p=Fin.append (x+d) (t+p) := by
      funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have tail (x : Vec k N) (a : Vec k 3) : back (Fin.append x a)=a := funext fun i ↦ Fin.append_right ..
    have dual (x : Vec k N) : dot (Fin.append v l) (Fin.append x t)=dot v x+dot l t := by
      simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
    have append (x : Vec k N) : (Fin.appendEquiv (α:=k) N 3) (x,t)=Fin.append x t := rfl
    simp only [append,Set.mem_ofPred_eq,add,tail,model,dual,term,keep,quadricCentrePhase]
    split_ifs with yes
    · apply sum_congr rfl;intro x _;congr 1;ring
    · simp
  rw [value]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ t : Vec k 3,if t∈good then U else 0 := by
      apply sum_le_sum
      intro t _
      by_cases yes : keep t
      · obtain ⟨off,on⟩ := quadricRegularCentre_tangentSum ψ nt odd M sym B C d v t p l (s 0) (s 1) yes.2.2
        by_cases h : quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
        · have mem : t∈good := mem_filter.mpr ⟨mem_univ _,yes.2.2,h⟩
          simp only [term,yes,ite_true,mem,on h,U,le_refl]
        · have miss : t∉good := fun ht ↦ h (mem_filter.mp ht).2.2
          simp only [term,yes,ite_true,miss,ite_false,off h,norm_zero,le_refl]
      · rw [show term t=0 from ite_eq_right yes,norm_zero];split_ifs <;> positivity
    _ = _ := by simp [U]

theorem marked_card [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (div : ∀ P∈(quadricRadicalOutputMap M B).range,X 0∣P)
    (d v : Vec k 6) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    (univ.filter fun t : Vec k 3 ↦ quadricCentreCoefficient t p b r≠0 ∧
      quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤8*Fintype.card k := by
  let Z := univ.filter fun t : Vec k 3 ↦ quadricCentreCoefficient t p b r≠0 ∧ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
  by_cases pos : ∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+b*r/(b+r)*eval p (quadricRadicalOutputMap M B c)≠0
  · exact (card_le_card (fun _ ht ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.2⟩)).trans
      (quadricRegularRadical_nonzeroCard M sym B bh ess (by omega) d v p b r den pos)
  let V := (quadricRadicalOutputMap M B).range
  have dim := quadricRadicalOutput_finrank M B ess
  obtain ⟨W,rW,cover⟩ := residualLine V (by change finrank k (quadricRadicalOutputMap M B).range=2;omega)
    (quadricRadicalOutput_homogeneous M B bh) (X 0) (isHomogeneous_X k _) (X_ne_zero _) div
  let mid (t : Vec k 3) := t+(r/(b+r)) • p
  have incl : (Z.image mid : Set (Vec k 3))⊆W := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨reg,comp⟩ := (mem_filter.mp ht).2
    have hz (g : Poly k 3) (hg : g∈V) : eval (mid t) g=0 := by
      obtain ⟨c,rfl⟩ := hg
      have h := quadricRegularRadical_compatibility M sym B bh d v p t b r den comp c
      have ordinary := not_ne_iff.mp (fun e ↦ pos ⟨c,e⟩)
      apply (mul_eq_zero.mp (show (b+r)*eval (mid t) (quadricRadicalOutputMap M B c)=0 by linear_combination h-ordinary)).resolve_left den
    exact ((cover (mid t)).mp hz).resolve_left (by rw [eval_X];exact mt (quadricCentre_coefficient_zero_iff t p b r den).mpr reg)
  change Z.card≤_
  rw [←card_image_of_injective Z (show Function.Injective mid from fun _ _ h ↦ add_right_cancel h),←Set.ncard_coe_finset]
  have card : (W : Set (Vec k 3)).ncard=Fintype.card k := by
    change Nat.card W=Fintype.card k
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k) (V:=W),rW,pow_one]
  exact (Set.ncard_le_ncard incl).trans (card ▸ by omega)

end DimensionGrowth.NineRankFour
