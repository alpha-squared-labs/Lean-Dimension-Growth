/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeCritical
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeCritical
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! On a one-dimensional critical kernel the two original masks remove
at most two scalar values, unless the entire affine line is deleted. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

def lineMask (a p u : Vec k 3) : Finset k :=
  Finset.univ.filter (fun s ↦ M.ternary.mapValue (a+s • u)≠0 ∧ M.ternary.mapValue (a+s • u+p)≠0)

theorem lineMask_compl_card (a p u : Vec k 3) : M.lineMask a p u=∅ ∨ (M.lineMask a p u)ᶜ.card≤2 := by
  classical
  by_cases empty : M.lineMask a p u=∅
  · exact Or.inl empty
  obtain ⟨s₀,on⟩ := Finset.ne_empty_iff_nonempty.mp empty
  obtain ⟨first,second⟩ := (Finset.mem_filter.mp on).2
  obtain ⟨r,fibre⟩ := fiveTernary_zeroFibre M.ternary (by decide)
  let U := k ∙ r
  have read (z) : M.ternary.mapValue z=0 ↔ z∈U := Set.ext_iff.mp fibre z
  let D (y : Vec k 3) := Finset.univ.filter (fun s : k ↦ y+s • u∈U)
  have single (y : Vec k 3) (away : y+s₀ • u∉U) : (D y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    by_contra ne
    have a₁ := (Finset.mem_filter.mp hs).2
    have a₂ := (Finset.mem_filter.mp ht).2
    have sub : (s-t) • u∈U := by simpa only [sub_smul,add_sub_add_left_eq_sub] using U.sub_mem a₁ a₂
    have inside := (U.smul_mem_iff (sub_ne_zero.mpr ne)).mp sub
    have head : y∈U := by simpa only [add_sub_cancel_right] using U.sub_mem a₁ (U.smul_mem s inside)
    exact away (U.add_mem head (U.smul_mem s₀ inside))
  have incl : (M.lineMask a p u)ᶜ⊆D a ∪ D (a+p) := by
    intro s hs
    have not := Finset.mem_compl.mp hs
    have dis : M.ternary.mapValue (a+s • u)=0 ∨ M.ternary.mapValue (a+s • u+p)=0 := by
      by_cases first : M.ternary.mapValue (a+s • u)=0
      · exact Or.inl first
      exact Or.inr (not_ne_iff.mp (fun other ↦ not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,other⟩)))
    rcases dis with x|x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(read _).mp x⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(read _).mp ((add_right_comm a p (s • u)) ▸ x)⟩
  have left := single a (fun q ↦ first ((read _).mpr q))
  have right := single (a+p) (fun q ↦ second (by rw [add_right_comm a (s₀ • u) p];exact (read _).mpr q))
  exact Or.inr ((Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (by omega)))

/-- Every allowed point of the affine ternary fibre contributes. -/
theorem criticalFiber_iff [NeZero (2:k)] (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2)
    (x : Vec k 3) (b : k) (zero : M.factor p=0) : x∈M.criticalFiber p v h w b ↔
    M.ternary.mapValue x≠0 ∧ M.ternary.mapValue (x+p)≠0 ∧
      b • (M.criticalMap p h x+(M.ternary.mapValue p,M.linearTerm p))=(v,w) := by
  constructor
  · intro mem
    have orig := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2
    exact ⟨orig.1,orig.2.1,M.criticalFiber_equation p v h w zero mem⟩
  rintro ⟨left,right,values⟩
  have Hshift : M.ternary.mapValue (x+p)=M.ternary.mapValue x+M.ternary.mapValue p+
      (jacobian M.ternary.outputs p).mulVecLin x := quadric_shift _ M.ternary.quadratic p x
  have Dshift : M.linearTerm (x+p)=M.linearTerm x+M.linearTerm p+(jacobian M.mixed p).mulVecLin x :=
    quadric_shift _ M.homogeneous p x
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,left,right,?_⟩,?_⟩
  · rw [Hshift]
    funext i
    have eq := congrFun (congrArg Prod.fst values) i
    change b*((jacobian M.ternary.outputs p).mulVecLin x i+M.ternary.mapValue p i)=v i at eq
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
    linear_combination -eq
  funext i
  have eq := congrFun (congrArg Prod.snd values) i
  change b*((jacobian M.mixed p).mulVecLin x i+M.factor x*(2*(M.matrix *ᵥ h) i)+M.linearTerm p i)=w i at eq
  simp only [binaryFrequency,oppositePoint_front,oppositePoint_back,cons_val_zero,cons_val_one,map_add,zero,
    add_zero,Dshift,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul]
  linear_combination -eq

/-- The masked quadratic sum on any affine critical-kernel line takes
the same square-root saving as the complete sum, up to the two possible
deleted endpoints. -/
theorem lineMask_character_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (a p u : Vec k 3) (A B C : k) (active : A≠0 ∨ B≠0) :
    ‖∑ s∈M.lineMask a p u,ψ (A*s^2+B*s+C)‖≤Real.sqrt (residueSize k)+2 := by
  classical
  let U := M.lineMask a p u
  let term (s : k) := ψ (A*s^2+B*s+C)
  have all : ‖∑ s : k,term s‖≤Real.sqrt (residueSize k) := by
    have phase : (∑ s : k,term s)=(∑ s : k,ψ (A*s^2+B*s))*ψ C := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ ψ.map_add_eq_mul _ _
    rw [phase,norm_mul,AddChar.norm_apply,mul_one]
    by_cases nz : A≠0
    · exact (squareGaussian_norm ψ nt odd A B nz).le
    have b := active.resolve_left nz
    have eq0 : ∑ s : k,ψ (B*s)=0 := by
      let L := B • LinearMap.id (R:=k) (M:=k)
      have nb : L≠0 := fun z ↦ b (by simpa [L] using LinearMap.congr_fun z 1)
      exact (sum_char_linear ψ nt L).trans (ite_eq_right nb)
    rw [not_ne_iff.mp nz]
    simpa only [zero_mul,zero_add,eq0,norm_zero] using (Real.sqrt_nonneg (residueSize k))
  rcases M.lineMask_compl_card a p u with empty|card
  · simp only [empty,Finset.sum_empty,norm_zero];positivity
  have exc : ‖∑ s∈Uᶜ,term s‖≤2 := by
    apply (norm_sum_le ..).trans
    simp only [term,AddChar.norm_apply,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card
  have split : (∑ s∈U,term s)+(∑ s∈Uᶜ,term s)=∑ s,term s := Finset.sum_add_sum_compl U term
  have rewrite := eq_sub_of_add_eq split
  change ‖∑ s∈U,term s‖≤_
  rw [rewrite]
  exact (norm_sub_le ..).trans (add_le_add all exc)

end DimensionGrowth.SixPolarBinaryModel
