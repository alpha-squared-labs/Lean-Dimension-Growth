/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLocallyClosedSelector
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioBoundaryFamilyRegular

/-! The two complete ratio sources in the original coordinates, for a
fixed locally closed spatial locus on the parameter torus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality Deligne CurveMarkedIdeal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ}
local notation "A" k:arg m:arg => Spec (.of (Poly k m))
local notation "ρ" => (X ((0 : Fin 2).natAdd n) : Poly K (n+2))
local notation "v" => (X ((1 : Fin 2).natAdd n) : Poly K (n+2))
local notation "d₀" => (ρ) * (1 - (ρ))
local notation "pr" => Spec.map (CommRingCat.ofHom (rename (R:=K) (Fin.castAdd 2 : Fin n → Fin (n+2))).toRingHom)

/-- The quadratic or the zero-coordinate equation is imposed on the
principal ratio open in the original ambient affine space. -/
def fixedLocusRatioChart (W : Set (A K n)) (U : K) (cover : Bool) : Set (A K (n+2)) :=
  ((pr) ⁻¹' W) ∩ ((PrimeSpectrum.basicOpen (d₀)).1 ∩
    PrimeSpectrum.zeroLocus {if cover then C U * (v)^2 - (d₀) else (v)})

theorem fixedLocusRatioChart_locallyClosed (W : Set (A K n)) (hW : IsLocallyClosed W) (U : K) (cover : Bool) :
    IsLocallyClosed (fixedLocusRatioChart W U cover) :=
  (hW.preimage (pr).continuous).inter ((PrimeSpectrum.basicOpen (d₀)).isOpen.isLocallyClosed.inter
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed)

private theorem front_coordinates (x : Vec K (n+2)) :
    (pr) (parameterPoint (aeval x)) = parameterPoint (aeval (front x)) := by
  apply PrimeSpectrum.ext
  ext P
  change aeval x (rename (Fin.castAdd 2) P) = 0 ↔ aeval (front x) P = 0
  rw [aeval_rename]
  rfl

variable {k : Type} [Field k]
local notation "Ω" => Alg k

/-- All geometric coordinate points of the locally closed chart are
exactly the original domain of the corresponding `ratioPullback`. -/
theorem fixedLocusRatioChart_points (W : Set (Spec (.of (Poly (Alg k) n)))) (F : Phase k 1 n)
    (fixed : ∀ (t : Alg k), t ≠ 0 → ∀ x : Vec (Alg k) n, parameterPoint (aeval x) ∈ W ↔ x ∈ F.domain ![t])
    (U κ : Alg k) (nz : U ≠ 0) (cover : Bool) (x : Vec Ω (n+2)) :
    parameterPoint (aeval x) ∈ fixedLocusRatioChart W U cover ↔ x ∈ (ratioPullback F U κ cover).domain 0 := by
  let r := back x 0
  let s := back x 1
  have left : parameterPoint (aeval x) ∈ (Spec.map (CommRingCat.ofHom
      (rename (R:=Ω) (Fin.castAdd 2 : Fin n → Fin (n+2))).toRingHom)) ⁻¹' W ↔
      parameterPoint (aeval (front x)) ∈ W := by rw [Set.mem_preimage,front_coordinates]
  let D : Poly Ω (n+2) := X ((0 : Fin 2).natAdd n) * (1 - X ((0 : Fin 2).natAdd n))
  let V : Poly Ω (n+2) := X ((1 : Fin 2).natAdd n)
  have den : aeval x D = r*(1-r) := by
    change aeval x (X ((0 : Fin 2).natAdd n) * (1 - X ((0 : Fin 2).natAdd n)) : Poly Ω (n+2)) = _
    rw [map_mul,map_sub,map_one,aeval_X]
    rfl
  have val : aeval x V = s := aeval_X _ _
  have affine : parameterPoint (aeval x) ∈ PrimeSpectrum.basicOpen D ↔ r*(1-r) ≠ 0 := by
    change aeval x D ≠ 0 ↔ _
    rw [den]
  have closed (P : Poly Ω (n+2)) : parameterPoint (aeval x) ∈ PrimeSpectrum.zeroLocus {P} ↔ aeval x P=0 := by
    rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    rfl
  change (_ ∧ (_ ∧ _)) ↔ r*(1-r) ≠ 0 ∧ (if cover then U*s^2 = r*(1-r) else s=0) ∧
    front x ∈ F.domain ![if cover then s else U/(r*(1-r))]
  refine (and_congr left (and_congr affine (closed (if cover then C U * V^2-D else V)))).trans ?_
  cases cover
  · change (_ ∧ r*(1-r) ≠ 0 ∧ aeval x V=0) ↔ r*(1-r) ≠ 0 ∧ s=0 ∧ _
    rw [val]
    exact ⟨fun h ↦ ⟨h.2.1,h.2.2,(fixed _ (div_ne_zero nz h.2.1) _).mp h.1⟩,
      fun h ↦ ⟨(fixed _ (div_ne_zero nz h.1) _).mpr h.2.2,h.1,h.2.1⟩⟩
  · change (_ ∧ r*(1-r) ≠ 0 ∧ aeval x (C U * V^2-D)=0) ↔ r*(1-r) ≠ 0 ∧ U*s^2=r*(1-r) ∧ _
    rw [map_sub,map_mul,map_pow,aeval_C,val,den,sub_eq_zero]
    have sv (good : r*(1-r) ≠ 0) (eq : U*s^2=r*(1-r)) : s ≠ 0 := by
      intro h
      exact good (by simpa only [h,zero_pow (by decide : 2 ≠ 0),mul_zero] using eq.symm)
    exact ⟨fun h ↦ ⟨h.2.1,h.2.2,(fixed _ (sv h.2.1 h.2.2) _).mp h.1⟩,
      fun h ↦ ⟨(fixed _ (sv h.1 h.2.1) _).mpr h.2.2,h.1,h.2.1⟩⟩

/-- The entire original ratio selector is the scheme selector of that
locally closed chart, at every depth. -/
theorem fixedLocusRatioChart_originalCut (W : Set (Spec (.of (Poly (Alg k) n)))) (F : Phase k 1 n)
    (fixed : ∀ (t : Alg k), t ≠ 0 → ∀ x : Vec (Alg k) n, parameterPoint (aeval x) ∈ W ↔ x ∈ F.domain ![t])
    (U κ : Alg k) (nz : U ≠ 0) (cover : Bool) (hW : IsLocallyClosed W) (d : ℕ) :
    canonicalSupportCut Ω ((ratioPullback F U κ cover).domain 0) d = schemeSupportCut (fixedLocusRatioChart W U cover) d := by
  obtain ⟨O,C,hO,hC,e⟩ := fixedLocusRatioChart_locallyClosed W hW U cover
  have c : IsConstructible (fixedLocusRatioChart W U cover) := by
    rw [e]
    exact ((TopologicalSpace.NoetherianSpace.isCompact O).isConstructible hO).inter
      (((TopologicalSpace.NoetherianSpace.isCompact Cᶜ).isConstructible hC.isOpen_compl).of_compl)
  exact canonicalSupportCut_eq_scheme _ _ c (fixedLocusRatioChart_points W F fixed U κ nz cover) d

end DimensionGrowth.RatioLeray
