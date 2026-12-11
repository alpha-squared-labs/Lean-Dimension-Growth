/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositivePrimeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankDefectSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Good reduction of the two geometric tests which enter the remaining
rank-nine scalar rows. A singular linear space of maximal dimension
is excluded by a polynomial-norm certificate. Hessian rank deficiency
is an integral polynomial identity. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

/-- On the actual residual original integral cubic, one bounded element
prevents a new maximal linear singular space. If its characteristic-zero
Hessian is everywhere deficient, this remains true in every retained
residue fibre (even without avoiding this element). -/
theorem ninePositive_localGeometryCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A : ℝ) : ∃ d : ℝ,∀ B≥(2:ℝ),∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      PositiveFlagBox F H 9 B A → ¬ninePositiveGlobalCase (map (algebraMap (𝓞 K) K) F) →
      let f := map (algebraMap (𝓞 K) K) F
      ∃ t : 𝓞 K,t≠0 ∧ ((Ideal.span {t}).absNorm:ℝ)≤B^d ∧ ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),
        (ρ t≠0 → ¬hasSingularLinearSpace (geometric (map ρ F)) (n-4)) ∧
        ((∀ x : Vec (Alg K) n,(hessian (geometric f) x).rank<9) →
          ∀ y : Vec (Alg k) n,(hessian (geometric (map ρ F)) y).rank<9) := by
  obtain ⟨p,hp,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨D,models⟩ := singularLinearSpace_reductionCertificate K n (n-4)
  refine ⟨p*D,?_⟩
  intro B big F H data outside f
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have high : 2≤B^p := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo hp)
  have degree := (IsHomogeneous.of_map RingOfIntegers.coe_injective data.geo.1).totalDegree_le
  have width (v) (hit : v∈F.support) : integralWidth (F.coeff v : K) (B^p) := by
    have mem : v∈f.support := by simpa only [f,support_map_of_injective _ RingOfIntegers.coe_injective] using hit
    have val : integralWidth (F.coeff v : K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using data.coeff v mem
    exact ⟨val.1,fun z ↦ (val.2 z).trans (cap B big)⟩
  obtain ⟨t,nt,norm,keep⟩ := models F (B^p) high degree width
  refine ⟨t,nt,by simpa only [Real.rpow_mul_natCast bp.le] using norm,?_⟩
  intro k _ ρ
  constructor
  · intro nonzero found
    exact outside (Or.inl (spanCase_four_of_singularSpace (by omega) data.cod ((keep k ρ nonzero).mp found)))
  · intro deficient y
    let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
    let r := (algebraMap k (Alg k)).comp ρ
    have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
    have phi : map g F=geometric f := (MvPolynomial.map_map ..).symm
    have psi : map r F=geometric (map ρ F) := (MvPolynomial.map_map ..).symm
    exact psi ▸ hessianRankDefect_specializes F g inj r (phi.symm ▸ deficient) y

end DimensionGrowth
