/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollBasisChanges
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollDivisors
import Mathlib.RingTheory.Localization.Away.Basic

/-! The two-by-two minors of a parametrized scroll reduce to one
factor on every nonzero chart of its distinguished binary block.
The identity is for the pulled-back ideal of the original component. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.ScrollMinorPresentation

variable {k : Type} [Field k] {n m : ℕ} {J : Ideal (Poly k n)} {Q : Poly k n}
variable {R : Type*} [CommRing R]

/-- Map the original component ideal to a ring in which at least one
of the six scroll entries is invertible. -/
theorem map_eq_minors (M : ScrollMinorPresentation J Q) (φ : Poly k n →+* R)
    (i : Fin 2) (j : Fin 3) (unit : IsUnit (φ (M.entry i j))) :
    J.map φ=(ScrollBlocks.rowMinors M.topRow M.bottomRow).map φ := by
  let U := M.entry i j
  have mask : U∈Ideal.span (Set.range M.topRow ∪ Set.range M.bottomRow) := by
    by_cases z : i=0
    · exact Ideal.subset_span (Or.inl ⟨j,by simp [U,entry,z]⟩)
    · exact Ideal.subset_span (Or.inr ⟨j,by simp [U,entry,z]⟩)
  let lift : Localization.Away U →+* R := IsLocalization.Away.lift U unit
  have back : lift.comp (algebraMap _ (Localization.Away U))=φ := IsLocalization.Away.lift_comp U unit
  have eq := congrArg (fun I : Ideal (Localization.Away U) ↦ I.map lift) (M.charts U mask)
  simpa only [Ideal.map_map,back] using eq.symm

/-- In a rank-one matrix block with columns `w j • v`, the two
remaining minors are the same wedge equation multiplied by `w j`.
An invertible entry makes one of these scalar multipliers a unit. -/
theorem mapped_factor (M : ScrollMinorPresentation J Q) (φ : Poly k n →+* R) (v w : Fin 2 → R)
    (block : ∀ i j, φ (M.entry i j.castSucc)=v i*w j)
    (i₀ j₀ : Fin 2) (unit : IsUnit (v i₀*w j₀)) :
    J.map φ=Ideal.span {v 0*φ (M.bottomRow 2)-v 1*φ (M.topRow 2)} := by
  let b := M.topRow
  let d := M.bottomRow
  let e := v 0*φ (d 2)-v 1*φ (b 2)
  let I := ScrollBlocks.rowMinors b d
  let A := Ideal.span ({e} : Set R)
  have em : e∈A := Ideal.mem_span_singleton_self e
  have top (j : Fin 2) : φ (b j.castSucc)=v 0*w j := block 0 j
  have bot (j : Fin 2) : φ (d j.castSucc)=v 1*w j := block 1 j
  have third (j : Fin 2) : φ (b j.castSucc*d 2-b 2*d j.castSucc)=w j*e := by
    simp only [map_sub,map_mul,top,bot,e]
    ring
  have forward : I.map φ≤A := by
    apply Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change φ (b i*d j-b j*d i)∈A
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp
      | cast j =>
        rw [←neg_sub,map_neg]
        exact A.neg_mem (third j ▸ A.mul_mem_left _ em)
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (third i).symm ▸ A.mul_mem_left _ em
      | cast j =>
        rw [map_sub,map_mul,map_mul,top,top,bot,bot]
        exact (show v 0*w i*(v 1*w j)-v 0*w j*(v 1*w i)=0 by ring) ▸ A.zero_mem
  rw [M.map_eq_minors φ i₀ j₀.castSucc ((block i₀ j₀).symm ▸ unit)]
  apply forward.antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have pair : w j₀*e∈I.map φ := (third j₀) ▸
    Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_range_self (j₀.castSucc,(2:Fin 3))) :
      b j₀.castSucc*d 2-b 2*d j₀.castSucc∈I)
  exact ((I.map φ).unit_mul_mem_iff_mem (isUnit_of_dvd_unit (dvd_mul_left _ _) unit)).mp pair

/-- On each of the four entry charts the polynomial substitution
gives the principal ideal of the third-column equation. Repeating
the parameter vector gives the two diagonal charts of the conic. -/
theorem parameter_chart_factor (M : ScrollMinorPresentation J Q) (P : Fin n → Poly k m)
    (v w : Fin 2 → Poly k m) (block : ∀ i j, aeval P (M.entry i j.castSucc)=v i*w j)
    (i₀ j₀ : Fin 2) :
    let mask := v i₀*w j₀
    (J.map (aeval P).toRingHom).map (algebraMap _ (Localization.Away mask))=
      chartPrincipalIdeal mask (v 0*aeval P (M.bottomRow 2)-v 1*aeval P (M.topRow 2)) := by
  intro mask
  let ρ := algebraMap (Poly k m) (Localization.Away mask)
  let φ := ρ.comp (aeval (R:=k) P).toRingHom
  have entries (i j) : φ (M.entry i j.castSucc)=ρ (v i)*ρ (w j) := by
    change ρ (aeval P (M.entry i j.castSucc))=_
    rw [block,map_mul]
  have unit : IsUnit (ρ (v i₀)*ρ (w j₀)) := by
    rw [←map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away mask) mask
  rw [Ideal.map_map,M.mapped_factor φ (ρ ∘ v) (ρ ∘ w) entries i₀ j₀ unit]
  simp only [chartPrincipalIdeal,Ideal.map_span,Set.image_singleton,map_sub,map_mul,Function.comp_apply]
  rfl

end DimensionGrowth.ScrollMinorPresentation
