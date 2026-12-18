/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NearBudget
public import DimensionGrowth.Sharp.DoubleFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.Tactic

/-! One polar suffices for each active type, even if the short vectors
span a proper subspace. The cut is made before choosing any centres. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def exceptional (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ) :=
  {x ∈ zeroBox F B | U ≠ ⊥ ∧ ∀ h ∈ U, eval x (polar F h) = 0}

theorem polarCount (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B R : ℝ),
      geoForm 3 F → 1 ≤ B →
      (∀ h ∈ A, h ∈ integralBox K n R → h ≠ 0 → h ∉ vertex F) →
      CardBound (exceptional F (integralBoxSpan A R) B) (D*B^((n:ℝ)-2)) := by
  obtain ⟨D,hd,cut⟩ := intersectionBox_bound K n
  refine ⟨D,hd,?_⟩
  intro F A B R geo hb free
  by_cases pick : ∃ h ∈ A, h ∈ integralBox K n R ∧ h ≠ 0
  · obtain ⟨h,mem,w,nz⟩ := pick
    have ne : polar F h ≠ 0 := free h mem w nz
    have ng : geometric (polar F h) ≠ 0 :=
      (map_injective (algebraMap K (Alg K)) (algebraMap K (Alg K)).injective).ne ne |>.trans_eq
        (map_zero _)
    have hom := cubicPolar_homogeneous geo.1 h
    have proper : ¬ geometric F ∣ geometric (polar F h) := by
      intro dv
      have deg := totalDegree_le_of_dvd_of_isDomain dv ng
      have ef : (geometric F).totalDegree = 3 := (geo.1.map _).totalDegree geo.2.ne_zero
      have eg : (geometric (polar F h)).totalDegree = 2 := (hom.map _).totalDegree ng
      omega
    exact (cut B hb F (polar F h) geo.2 geo.1.totalDegree_le
      (hom.totalDegree_le.trans (by decide)) proper).subset fun _ e ↦
        ⟨e.1,e.2.2 h (Submodule.subset_span ⟨mem,w⟩)⟩
  · have bot : integralBoxSpan A R = ⊥ := by
      apply eq_bot_iff.mpr
      exact Submodule.span_le.mpr fun h m ↦
        (Submodule.mem_bot ..).mpr (by_contra fun bad ↦ pick ⟨h,m.1,m.2,bad⟩)
    have empty : exceptional F (integralBoxSpan A R) B = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ e ↦ e.2.1 bot
    rw [empty]
    exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩

theorem thinOfPolar {F : Poly K n} {B : ℝ} {U : Submodule K (Vec K n)}
    (hom : F.IsHomogeneous 3) (sing : (U : Set _) ⊆ singularCone F)
    {S : Set (Vec K n)} (sub : S ⊆ zeroBox F B) (good : ∀ x ∈ S, x ∉ exceptional F U B) :
    thin U (finrank K U-1) S := by
  intro a ha
  by_cases trivial : U = ⊥
  · subst U
    exact ⟨⊥,by rw [finrank_bot],fun _ _ h ↦ h⟩
  let d := dotProductEquiv K _ (gradientAt F a)
  have eq (h) : d h = eval a (polar F h) := by
    change gradientAt F a ⬝ᵥ h = _
    rw [dotProduct_comm]
    simp [dotProduct,gradientAt,polar,smul_eq_C_mul]
  have strict : U ⊓ d.ker < U := lt_of_le_of_ne inf_le_left (by
    intro e
    apply good a ha
    exact ⟨sub ha,trivial,fun h hh ↦ (eq h).symm.trans
      (show h ∈ d.ker from (show h ∈ U ⊓ d.ker by rwa [e]).2)⟩)
  refine ⟨U ⊓ d.ker,by have := Submodule.finrank_lt_finrank_of_lt strict; omega,?_⟩
  intro x hx diff
  have hs := sing diff
  have e := cubic_add_polars hom a (x-a)
  rw [add_sub_cancel,(sub hx).2,(sub ha).2,hs.1,SharpDouble.vanish hs] at e
  exact ⟨diff,LinearMap.mem_ker.mpr ((eq _).trans (by simpa using e.symm))⟩

end DimensionGrowth.SharpNear
