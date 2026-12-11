/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlaneKernel

/-! The scale of a compatible constant normal plane costs one additional
direction in the nine original centred frequencies. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k] [NeZero (2:k)]

theorem flatFrequencySpace (M : Mat k 6) (L : Vec k 2 →ₗ[k] Vec k 6)
    (Q : Fin 6 → Poly k 2) (qh : ∀ i,(Q i).IsHomogeneous 2)
    (multi : 2≤finrank k (Submodule.span k (Set.range Q)))
    (a : Vec k 6) (na : a≠0) (ma : M *ᵥ a=0)
    (radL : ∀ z,a ⬝ᵥ L z=0) (radQ : ∀ z,a ⬝ᵥ binaryValues Q z=0)
    (f : Vec k 6) (A : Vec k 2 → k) :
    ∃ W : Submodule k (Vec k 9),finrank k W≤5 ∧ ∀ (r : k),r≠0 → ∀ (u : Vec k 6) (l : Vec k 3),
      (∀ z : Vec k 2,2*(Fin.tail l ⬝ᵥ z)=u ⬝ᵥ (L z+binaryValues Q z)+r*A z) →
      Fin.append (M *ᵥ u-r • f) l∈W := by
  obtain ⟨D,dim,dirs⟩ := flatDifferenceSpace M L Q qh multi a na ma radL radQ
  let P (r : k) (u : Vec k 6) (l : Vec k 3) := ∀ z : Vec k 2,
    2*(Fin.tail l ⬝ᵥ z)=u ⬝ᵥ (L z+binaryValues Q z)+r*A z
  by_cases ex : ∃ (r : k) (u : Vec k 6) (l : Vec k 3),r≠0 ∧ P r u l
  swap
  · exact ⟨⊥,by simp,fun r nr u l h ↦ (ex ⟨r,u,l,nr,h⟩).elim⟩
  obtain ⟨r₀,u₀,l₀,nr₀,h₀⟩ := ex
  let v₀ : Vec k 9 := Fin.append (M *ᵥ u₀-r₀ • f) l₀
  let V := k ∙ v₀
  have dv : finrank k V≤1 := (finrank_span_le_card ({v₀} : Set (Vec k 9))).trans (by simp)
  have total := D.finrank_sup_add_finrank_inf_eq V
  refine ⟨D⊔V,(show finrank k ↥(D⊔V)≤5 by omega),?_⟩
  intro r _ u l h
  let s := r/r₀
  have scale : s*r₀=r := div_mul_cancel₀ _ nr₀
  have diff : Fin.append (M *ᵥ (u-s • u₀)) (l-s • l₀)∈D := by
    apply dirs
    intro z
    rw [show Fin.tail (l-s • l₀)=Fin.tail l-s • Fin.tail l₀ from rfl,sub_dotProduct,smul_dotProduct,
      sub_dotProduct,smul_dotProduct]
    simp only [smul_eq_mul]
    linear_combination h z-s*(h₀ z)-(A z)*scale
  apply Submodule.mem_sup.mpr
  refine ⟨_,diff,s • v₀,Submodule.mem_span_singleton.mpr ⟨s,rfl⟩,?_⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    change Fin.append _ _ _+s*(Fin.append _ _ _) = Fin.append _ _ _
    simp only [Fin.append_left,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(f i)*scale
  | right i =>
    change Fin.append _ _ _+s*(Fin.append _ _ _) = Fin.append _ _ _
    simp only [Fin.append_right,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel]

end DimensionGrowth.NineSquarePlane
