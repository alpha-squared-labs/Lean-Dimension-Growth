/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount

/-! Count only original displacements attained in the difference box.
Two anchors in each light fibre suffice to encode every original point
with a nonvertex displacement. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def threeHeavyBaseMap (L : Vec k n →ₗ[k] Vec k 7) (σ : Equiv.Perm (Fin 7)) : Vec k n →ₗ[k] Vec k 4 :=
  LinearMap.pi fun i ↦ (LinearMap.proj (σ (i.castAdd 3))).comp L

def threeHeavyTopMap (L : Vec k n →ₗ[k] Vec k 7) (σ : Equiv.Perm (Fin 7)) : Vec k n →ₗ[k] Vec k 3 :=
  LinearMap.pi fun i ↦ (LinearMap.proj (σ (Fin.natAdd 4 i))).comp L

/-- Every minimum of the span of the vectors in the box is attained
at that width, including when the enclosing subspace has longer directions. -/
theorem shortSubspaceBox_count (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (A : Submodule K (Vec K n)) (R : ℝ), 1 ≤ R →
      let U := integralBoxSpan A R
      CardBound ((A : Set _) ∩ integralBox K n R) (c*R^(finrank K U)/planeHeight U) := by
  obtain ⟨c,hc,est⟩ := lattice K n
  refine ⟨c^2,one_le_pow₀ hc,?_⟩
  intro A R hR U
  have stable : integralBoxSpan U R = U := le_antisymm (integralBoxSpan_le U R)
    (Submodule.span_mono (fun x hx ↦ ⟨Submodule.subset_span hx,hx.2⟩))
  let μ (i : Fin (finrank K U)) := relMinimum U (i.val+1)
  have pos (i) : 0 < μ i := zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
  have cap (i) : μ i ≤ R := relMinimum_le_of_rank U (zero_le_one.trans hR) (by rw [stable]; exact i.isLt)
  have active (i) : max 1 (R/μ i) = R/μ i := max_eq_right ((one_le_div (pos i)).mpr (cap i))
  have pack := (est U).2.2 0 R hR
  change CardBound _ (c*∏ i, max 1 (R/μ i)) at pack
  simp only [active,Finset.prod_div_distrib,Fin.prod_const] at pack
  apply (pack.subset (S := (A : Set _) ∩ integralBox K n R) (fun x hx ↦ ⟨by
    change x-0 ∈ U
    rw [sub_zero]
    exact Submodule.subset_span hx,hx.2⟩)).weaken
  have jac := (est U).1
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  have mp := Finset.prod_pos (s := Finset.univ) (fun i _ ↦ pos i)
  rw [← mul_div_assoc,div_le_div_iff₀ mp jp]
  calc
    _ ≤ (c*R^(finrank K U))*(c*∏ i, μ i) := mul_le_mul_of_nonneg_left jac (by positivity)
    _ = _ := by ring

theorem threeHeavy_shortDisplacements {K : Type} [Field K] [NumberField K] (G : Poly K 7)
    (L : Vec K n →ₗ[K] Vec K 7) (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K n)) (p : Vec K n)
    (R : ℝ) (hR : 0 ≤ R) (box : X ⊆ integralBox K n R) (hp : p ∈ X)
    (big : 1 ≤ finrank K (fibreDifferenceSpan (L '' X) (L p) (fun i : Fin 4 ↦ σ (i.castAdd 3))
      (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))))
    (full : sortedFibreIsKernel (m := 4) (h := 3) G (L '' X) (L p) σ) :
    let Z := threeHeavyBaseMap L σ
    let T := threeHeavyTopMap L σ
    ∃ (tag : Vec K n → Fin 2) (f : Vec K n → Vec K n), Function.Injective (fun x ↦ (tag x,f x)) ∧
      ∀ x ∈ X, Z x = Z p → Z (f x) = 0 ∧ f x ∈ integralBox K n (2^finrank ℚ K*R) ∧ T (f x) ≠ 0 ∧
        eval (L p) (fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) (T (f x))) = 0 := by
  classical
  intro Z T
  let base (i : Fin 4) := σ (i.castAdd 3)
  let top (i : Fin 3) := σ (Fin.natAdd 4 i)
  let W := fibreDifferenceSpan (L '' X) (L p) base top
  have diff (x : Vec K n) : T (x-p) = (L x-L p) ∘ top := funext fun i ↦ congrFun (L.map_sub x p) (top i)
  obtain ⟨p',hp',same,distinct⟩ : ∃ p' ∈ X, Z p' = Z p ∧ T p' ≠ T p := by
    by_contra! only
    have zero : W = ⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨x,hx,rfl⟩,same⟩,rfl⟩
      change (L x-L p) ∘ top = 0
      rw [← diff,map_sub,only x hx same,sub_self]
    change 1 ≤ finrank K W at big
    rw [zero,finrank_bot] at big
    omega
  let tag (x : Vec K n) : Fin 2 := if T x = T p then 1 else 0
  let anchor : Fin 2 → Vec K n := ![p,p']
  let f (x : Vec K n) := x-anchor (tag x)
  have inj : Function.Injective (fun x ↦ (tag x,f x)) := by
    intro x y h
    have a : tag x = tag y := congrArg Prod.fst h
    have b : f x = f y := congrArg Prod.snd h
    simpa only [f,a,sub_left_inj] using b
  refine ⟨tag,f,inj,?_⟩
  intro x hx eq
  have anc : anchor (tag x) ∈ X ∧ Z (anchor (tag x)) = Z p ∧ T (anchor (tag x)) ≠ T x := by
    by_cases t : T x = T p
    · simpa [tag,t,anchor] using And.intro hp' (And.intro same distinct)
    · simpa [tag,t,anchor] using And.intro hp (Ne.symm t)
  have mem (y) (hy : y ∈ X) (eqy : Z y = Z p) : T (y-p) ∈ W := by
    rw [diff]; exact Submodule.subset_span ⟨L y,⟨⟨y,hy,rfl⟩,eqy⟩,rfl⟩
  have value : T (f x) ∈ W := by
    have sub := W.sub_mem (mem x hx eq) (mem _ anc.1 anc.2.1)
    simpa only [f,map_sub,sub_sub_sub_cancel_right] using sub
  exact ⟨by simp only [f,map_sub,eq,anc.2.1,sub_self],integralDifference_mem hR (box hx) (box anc.1),
    fun h ↦ anc.2.2 ((sub_eq_zero.mp ((T.map_sub ..).symm.trans h)).symm),full.le value⟩

end DimensionGrowth
