/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagTensor
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagFactorHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagCoefficientBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The height of the maximal Hessian minors at a rank-dropping rational
hyperplane, in the original coordinates and with the original vertex. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

private theorem hessian_rank_height {K : Type} [Field K] [NumberField K] {n s : ℕ}
    {C₁ C₂ : ℝ} (factorHeight : ∀ (a : Vec K n) (g : Poly K n) (q : ℕ), a ≠ 0 → g ≠ 0 →
      g.totalDegree ≤ s → (linForm a)^q ∣ g → (Height.mulHeight a)^q ≤ C₁ * coeffHeight g)
    (positive : 0 ≤ C₁)
    (arrayHeight : ∀ F : Poly K n, F.IsHomogeneous 3 → ∀ (u : Type) [Fintype u] (m : u → Fin n →₀ ℕ),
      Height.mulHeight (fun t : ((Fin s → Fin n) × (Fin s → Fin n)) × u ↦
        (Matrix.of (fun i j ↦ pderiv (t.1.1 i) (pderiv (t.1.2 j) F))).det.coeff (m t.2)) ≤ C₂ * (coeffHeight F)^s)
    {F : Poly K n} (hom : F.IsHomogeneous 3) (rank : effective F = s)
    (H : Submodule K (Vec K n)) (dim : finrank K H + 1 = n) (generic : ∃ x, (hessian F x).rank = s)
    (r : ℕ) (low : ∀ x ∈ H, (hessian F x).rank ≤ r) :
    planeHeight (kernelSpace F)^2 * planeHeight H^(s-r) ≤ (C₁*C₂) * coeffHeight F^s := by
  classical
  obtain ⟨a,na,normal,heightH⟩ := hyperplane_normal_height H dim
  obtain ⟨P,g,ng,independent,_,heightV,tensor⟩ := hessianFlag_pluckerTensor hom rank generic
  obtain ⟨c,nc⟩ := some_minor_ne_zero P independent
  let scalar := rowMinor P c * rowMinor P c
  let M (rows cols : Fin s → Fin n) := (Matrix.of (fun i j ↦ pderiv (rows i) (pderiv (cols j) F))).det
  have normalized : g = C scalar⁻¹ * M c c := by
    change g = C scalar⁻¹ * (Matrix.of _).det
    rw [tensor, ← mul_assoc, ← map_mul]
    change g = C (scalar⁻¹ * scalar) * g
    rw [inv_mul_cancel₀ (mul_ne_zero nc nc),map_one,one_mul]
  have degree : g.totalDegree ≤ s := by
    rw [normalized]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    have entry (i j : Fin s) : (pderiv (c i) (pderiv (c j) F)).totalDegree ≤ 1 :=
      (show (pderiv (c i) (pderiv (c j) F)).IsHomogeneous 1 from
        (show (pderiv (c j) F).IsHomogeneous 2 from hom.pderiv).pderiv).totalDegree_le
    simpa [M] using totalDegree_det_le (M := Matrix.of (fun i j ↦ pderiv (c i) (pderiv (c j) F))) entry
  have divides : (linForm a)^(s-r) ∣ g := by
    rw [normalized]
    exact dvd_mul_of_dvd_right (hessianFlag_minor_dvd hom a na
      (fun x hx ↦ low x (normal ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from hx))) c c) _
  have height := (pow_le_pow_left₀ (Height.mulHeight_pos _).le heightH (s-r)).trans
    (factorHeight a g _ na ng degree divides)
  let p := rowMinor P
  have np : p ≠ 0 := fun eq ↦ nc (congrFun eq c)
  let pp (t : (Fin s → Fin n) × (Fin s → Fin n)) := p t.1 * p t.2
  have npp : pp ≠ 0 := fun eq ↦ mul_ne_zero nc nc (congrFun eq (c,c))
  let h (e : g.support) := g.coeff e.val
  have nh : h ≠ 0 := by
    obtain ⟨e,he⟩ := exists_coeff_ne_zero ng
    exact fun eq ↦ he (congrFun eq ⟨e,mem_support_iff.mpr he⟩)
  have prod : planeHeight (kernelSpace F)^2 * coeffHeight g ≤ C₂ * coeffHeight F^s := by
    rw [heightV, sq, ← Height.mulHeight_fun_mul_eq np np]
    change Height.mulHeight pp * Height.mulHeight h ≤ _
    rw [← Height.mulHeight_fun_mul_eq npp nh]
    have eq (t : ((Fin s → Fin n) × (Fin s → Fin n)) × g.support) :
        (M t.1.1 t.1.2).coeff t.2.val = pp t.1 * h t.2 := by
      dsimp only [M,pp,p,h]
      rw [tensor,coeff_C_mul]
    calc _ = Height.mulHeight (fun t : ((Fin s → Fin n) × (Fin s → Fin n)) × g.support ↦
        (M t.1.1 t.1.2).coeff t.2.val) := congrArg Height.mulHeight (funext (fun t ↦ (eq t).symm))
      _ ≤ _ := arrayHeight F hom g.support (fun e ↦ e.val)
  calc _ ≤ planeHeight (kernelSpace F)^2 * (C₁ * coeffHeight g) :=
           mul_le_mul_of_nonneg_left height (sq_nonneg _)
    _ = C₁ * (planeHeight (kernelSpace F)^2 * coeffHeight g) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left prod positive).trans_eq (mul_assoc ..).symm

/-- The original Plücker height of the vertex occurs with exponent two.
The hyperplane exponent is the rank defect, and the constant precedes both
ranks, the cubic equation and the hyperplane. -/
theorem hessianFlagHeight : Claim.hessianFlagHeight := by
  classical
  intro K _ _ n
  choose c₁ lower₁ factor using fun i : Fin (n+1) ↦ hyperplaneFactor_height K n i.val
  choose c₂ lower₂ coefficients using fun i : Fin (n+1) ↦ hessianFlag_coefficients_height K n i.val
  refine ⟨∑ i, c₁ i * c₂ i, ?_⟩
  intro F H s r geo rank dim generic low _
  have size : s ≤ n := by
    obtain ⟨x,full⟩ := generic
    exact full ▸ (show (hessian F x).rank ≤ n by simpa using (hessian F x).rank_le_card_height)
  let i : Fin (n+1) := ⟨s,Nat.lt_succ_of_le size⟩
  have direct := hessian_rank_height (factor i) (zero_le_one.trans (lower₁ i))
    (coefficients i) geo.1 rank H dim generic r low
  refine direct.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Height.mulHeight_pos _).le _))
  exact Finset.single_le_sum (f := fun j ↦ c₁ j * c₂ j)
    (fun j _ ↦ mul_nonneg (zero_le_one.trans (lower₁ j)) (lower₂ j).le) (Finset.mem_univ i)

end DimensionGrowth
