/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Exceptional section factors when the residual polar map on the
invariant hyperplane is injective. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- If the residual polar map D → H* is injective, the trace on H of a
second hyperplane identifies that whole hyperplane. A proper cubic trace
has at most three hyperplane components, hence at most three exceptional
second hyperplanes occur over the field of definition. -/
theorem rankZero_finitelyManyPolarHyperplanes {k : Type} [Field k] [Infinite k] {n : ℕ}
    (hn : 3 ≤ n) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (H D : Submodule k (Vec k n)) (dimH : finrank k H + 1 = n) (proper : ∃ x ∈ H, eval x F ≠ 0)
    (L : D →ₗ[k] Vec k n) (inject : ∀ u : D, (∀ x ∈ H, L u ⬝ᵥ x = 0) → u = 0) :
    ∃ X : Set (Submodule k (Vec k n)), CardBound X 3 ∧
      (∀ W ∈ X, finrank k W + 1 = n) ∧
      ∀ u : D, u ≠ 0 → let W := LinearMap.ker (dotProductEquiv k _ (L u))
        (∀ x ∈ W ⊓ H, eval x F = 0) → W ∈ X := by
  classical
  let J (u : D) : Submodule k (Vec k n) := LinearMap.ker (dotProductEquiv k _ (L u))
  have unit (u : D) (nu : u ≠ 0) : ∃ e ∈ H, L u ⬝ᵥ e = 1 := by
    obtain ⟨x,hx,nz⟩ : ∃ x ∈ H, L u ⬝ᵥ x ≠ 0 := by
      by_contra! no
      exact nu (inject u no)
    exact ⟨(L u ⬝ᵥ x)⁻¹ • x,H.smul_mem _ hx,by simp [dotProduct_smul,nz]⟩
  have codim (u : D) (nu : u ≠ 0) : finrank k (J u) + 1 = n := by
    have nz : L u ≠ 0 := fun zero ↦ nu (inject u (by simp [zero]))
    simpa [J] using (dotProductEquiv k _ (L u)).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
  have reconstruct (u v : D) (nu : u ≠ 0) (nv : v ≠ 0) (eq : J u ⊓ H = J v ⊓ H) :
      J u = J v := by
    obtain ⟨e,he,one⟩ := unit v nv
    let t := L u ⬝ᵥ e
    have proportional (x : Vec k n) (hx : x ∈ H) : L u ⬝ᵥ x = t*(L v ⬝ᵥ x) := by
      let w := x - (L v ⬝ᵥ x) • e
      have wv : w ∈ J v := by
        change L v ⬝ᵥ (x - (L v ⬝ᵥ x) • e) = 0
        simp [dotProduct_sub,dotProduct_smul,one]
      have wh := H.sub_mem hx (H.smul_mem (L v ⬝ᵥ x) he)
      have wu : w ∈ J u ⊓ H := eq ▸ (show w ∈ J v ⊓ H from ⟨wv,wh⟩)
      have val : L u ⬝ᵥ w = 0 := wu.1
      rw [show w = _ from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul] at val
      exact (sub_eq_zero.mp val).trans (mul_comm ..)
    have uv : u = t • v := sub_eq_zero.mp (inject _ (fun x hx ↦ by
      rw [map_sub,map_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,proportional x hx,sub_self]))
    have nt : t ≠ 0 := fun eq ↦ nu (uv.trans (by rw [eq,zero_smul]))
    ext x
    change L u ⬝ᵥ x = 0 ↔ L v ⬝ᵥ x = 0
    simp [uv,smul_dotProduct,nt]
  let X := {W : Submodule k (Vec k n) | ∃ u : D, u ≠ 0 ∧ W = J u ∧ ∀ x ∈ W ⊓ H, eval x F = 0}
  let T := sectionLinearComponents F H (n-3)
  obtain ⟨finite,size⟩ := sectionLinearComponents_count F hom H (n-3) (by omega) proper
  let trace (W : Submodule k (Vec k n)) := W ⊓ H
  have maps : Set.MapsTo trace X T := by
    rintro W ⟨u,nu,rfl,van⟩
    obtain ⟨e,he,one⟩ := unit u nu
    have smaller : J u ⊓ H < H := lt_of_le_of_ne inf_le_right (by
      intro equal
      have contained : e ∈ J u ⊓ H := by rw [equal]; exact he
      exact zero_ne_one ((show L u ⬝ᵥ e = 0 from contained.1).symm.trans one))
    let cutRank := finrank k (J u ⊓ H : Submodule k (Vec k n))
    let sumRank := finrank k (J u ⊔ H : Submodule k (Vec k n))
    have upper : cutRank < finrank k H := Submodule.finrank_lt_finrank_of_lt smaller
    have lower : sumRank+cutRank = finrank k (J u)+finrank k H := Submodule.finrank_sup_add_finrank_inf_eq (J u) H
    have ambient : sumRank ≤ n := (Submodule.finrank_le (J u ⊔ H)).trans_eq (finrank_fin_fun k)
    have rankJ := codim u nu
    have dim : cutRank = n-3+1 := by omega
    exact ⟨dim,inf_le_right,van⟩
  have unique : X.InjOn trace := by
    rintro W ⟨u,nu,rfl,_⟩ V ⟨v,nv,rfl,_⟩ eq
    exact reconstruct u v nu nv eq
  refine ⟨X,⟨Set.Finite.of_injOn maps unique finite,?_⟩,?_,fun u nu van ↦ ⟨u,nu,rfl,van⟩⟩
  · exact_mod_cast (Set.ncard_le_ncard_of_injOn trace maps unique finite).trans size
  · rintro W ⟨u,nu,rfl,_⟩
    exact codim u nu

/-- Every proper rational hyperplane costs O(B^(n−2)) on a
geometrically integral cubic, uniformly in its height. -/
theorem cubicHyperplane_zeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → finrank K H + 1 = n → 1 ≤ B →
      CardBound {x ∈ zeroBox F B | x ∈ H} (C*B^((n:ℝ)-2)) := by
  obtain ⟨C,pos,count⟩ := intersectionBox_bound K n
  refine ⟨C,pos,?_⟩
  intro F H B cubic dim unit
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H dim
  let Y := linForm a
  have hom : Y.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X K i).C_mul _
  have nonzero : Y ≠ 0 := by
    intro zero
    apply na
    funext i
    have e := congrArg (eval (Pi.single i (1:K))) zero
    simpa [Y,linForm,Pi.single_apply] using e
  let ι := algebraMap K (Alg K)
  have nongeom : geometric Y ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nonzero
  have nediv : ¬ geometric F ∣ geometric Y := by
    intro dv
    have left := (cubic.1.map ι).totalDegree cubic.2.ne_zero
    have right := (totalDegree_le_of_dvd_of_isDomain dv nongeom).trans (hom.map ι).totalDegree_le
    change (geometric F).totalDegree = 3 at left
    omega
  apply (count B unit F Y cubic.2 cubic.1.totalDegree_le (hom.totalDegree_le.trans (by decide)) nediv).subset
  intro x hx
  have van : a ⬝ᵥ x = 0 := show x ∈ LinearMap.ker (dotProductEquiv K _ a) from ker ▸ hx.2
  exact ⟨hx.1,(show eval x Y = a ⬝ᵥ x by simp [Y,linForm,dotProduct]).trans van⟩

/-- Complete original-box estimate when the binary quadratic block is
zero and the restriction D → H* of the residual polar map has rank
zero or two. The finite exceptional hyperplanes and the invariant
hyperplane themselves are included in the stated point count. -/
theorem twoShortDirections_rankZero_extremeTrace (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      ((∀ u : D, ∀ v ∈ H, L u ⬝ᵥ v = 0) ∨
        (∀ u : D, (∀ v ∈ H, L u ⬝ᵥ v = 0) → u = 0)) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨g,pg,good⟩ := twoShortDirections_regularRankZero lattice flag K n hn A η hA hη
  obtain ⟨h,ph,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨_,_,actual⟩ := rankZero_actualDifference_hyperplane K n (by omega)
  refine ⟨4*h+g,by positivity,?_⟩
  intro F H E D a L B cubic big coeff inv free sub rank prod width ker factor radical cases
  have unit : 1 ≤ B := by linarith
  have proper := cubic_proper_on_hyperplane cubic H inv.1
  let J (u : D) := LinearMap.ker (dotProductEquiv K _ (L u))
  obtain ⟨X,countX,codim,classify⟩ : ∃ X : Set (Submodule K (Vec K n)),
      CardBound X 3 ∧ (∀ W ∈ X, finrank K W + 1 = n) ∧
      ∀ u : D, u ≠ 0 → (∀ v ∈ J u ⊓ H, eval v F = 0) → J u ∈ X := by
    rcases cases with zero | inject
    · refine ⟨∅,⟨Set.finite_empty,by simp⟩,by simp,?_⟩
      intro u _ van
      obtain ⟨x,hx,nz⟩ := proper
      exact (nz (van x ⟨zero u x hx,hx⟩)).elim
    exact rankZero_finitelyManyPolarHyperplanes hn F cubic.1 H D inv.1 proper L inject
  let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ ∀ W ∈ X, x ∉ W}
  have main : CardBound S (g*B^((n:ℝ)-2+η)) := by
    apply good F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical (fun _ hx ↦ hx.1)
    intro x sx z sz hu nv
    by_contra! van
    let u : D := ⟨z-x,hu⟩
    have nu : u ≠ 0 := fun eq ↦ nv (by
      have du : z-x = 0 := congrArg Subtype.val eq
      rw [du]
      simp [vertex])
    have bad := classify u nu van
    have geometry := actual F H D a (L u) x z B cubic.1 unit ker (sub.trans inv.2.1)
      sx.1.2 sz.1.2 sx.1.1 hu nv (factor u) (radical u)
    exact sx.2 (J u) bad geometry.2.2.2.1
  let bad := {x ∈ zeroBox F B | ∃ W ∈ X, x ∈ W}
  have discarded : CardBound bad (3*(h*B^((n:ℝ)-2))) := by
    refine cardBound_of_set_cover countX bad (fun W ↦ {x ∈ zeroBox F B | x ∈ W.val}) ?_ (by positivity) ?_
    · rintro x ⟨box,W,hw,hit⟩
      exact ⟨⟨W,hw⟩,box,hit⟩
    · exact fun W ↦ cut F W B cubic (codim W W.property) unit
  have first := cut F H B cubic inv.1 unit
  have all := ((first.union discarded).union main).subset (S := zeroBox F B) (by
    intro x hx
    by_cases atH : x ∈ H
    · exact Or.inl (Or.inl ⟨hx,atH⟩)
    by_cases atX : ∃ W ∈ X, x ∈ W
    · exact Or.inl (Or.inr ⟨hx,atX⟩)
    · exact Or.inr ⟨⟨atH,hx⟩,fun W hw inside ↦ atX ⟨W,hw,inside⟩⟩)
  apply all.weaken
  have powers := Real.rpow_le_rpow_of_exponent_le unit (show (n:ℝ)-2 ≤ n-2+η by linarith)
  calc
    _ = (4*h)*B^((n:ℝ)-2)+g*B^((n:ℝ)-2+η) := by ring
    _ ≤ (4*h)*B^((n:ℝ)-2+η)+g*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := (add_mul ..).symm

end DimensionGrowth
