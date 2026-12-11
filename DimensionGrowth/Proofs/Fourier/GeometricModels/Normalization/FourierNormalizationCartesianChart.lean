/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationRelativeSmooth
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization

/-! The actual Cartesian complement in the normalization theorem determines
the relative parameter on each pointed chart of a marked affine line. -/
@[expose] public noncomputable section
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S]
local notation "π₀" => Spec.algebraMap S (S[X])

/-- The closed immersion defined by one chart equation. -/
abbrev normalizationChartCut (R : CommRingCat.{0}) (r : R) :
    Spec (.of (R ⧸ Ideal.span {r})) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))

/-- The finite monic marking as an ideal sheaf on the relative affine line. -/
abbrev normalizationLineMark (g : S[X]) := (normalizationChartCut (.of (S[X])) g).ker

private theorem towerProjection (R B C : Type) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C] :
    Spec.algebraMap B C ≫ Spec.algebraMap R B = Spec.algebraMap R C := by
  simp only [Spec.algebraMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R B C).symm)

/-- The relative chart conclusion only uses the inverse image of the marked support. -/
theorem normalizationChart_relativeOfSupport (k : Type) [Field k] [Algebra k S] [_root_.IsReduced S]
    (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (A : CommRingCat.{0}) (h : Spec A ⟶ Spec (.of (S[X]))) (he : Etale h) (v : Spec A)
    (φ : A) (reg : φ ∈ nonZeroDivisors A) (qr : IsRegularRing (A ⧸ Ideal.span {φ}))
    (same : h ⁻¹' ((normalizationLineMark g).support : Set _) = PrimeSpectrum.zeroLocus {φ})
    (m : ℕ) (pos : 0 < m) (tame : IsUnit (m:A)) :
    let p := standardTamelyRamifiedMorphism A φ m ≫ h ≫ (π₀)
    Smooth p ∧ Etale (normalizationChartCut (.of (standardTamelyRamifiedAlgebra A φ m)) (Abhyankar.root A φ m) ≫ p) := by
  intro p
  let : Algebra (S[X]) A := (Spec.preimage h).hom.toAlgebra
  let : Algebra S A := ((algebraMap (S[X]) A).comp (algebraMap S (S[X]))).toAlgebra
  have : IsScalarTower S (S[X]) A := .of_algebraMap_eq' rfl
  have hspec : Spec.algebraMap (S[X]) A=h := Spec.map_preimage _
  have hEt : Etale (Spec.algebraMap (S[X]) A) := hspec ▸ he
  have : Algebra.Etale (S[X]) A :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@Etale)).mp hEt)
  have tameS : IsUnit (m:S) := by
    have := PrimeSpectrum.nontrivial v
    let f := (algebraMap S A).comp (algebraMap k S)
    have nz : (m:k) ≠ 0 := fun z ↦ tame.ne_zero (by simpa only [map_natCast,map_zero] using congrArg f z)
    simpa using (isUnit_iff_ne_zero.mpr nz).map (algebraMap k S)
  have red : _root_.IsReduced (A ⧸ Ideal.span {φ}) :=
    (affine_isReduced_iff _).mp (isReduced_of_isRegular ((isRegular_spec_iff _).mpr qr))
  have support := same.symm
  rw [TameCovers.coe_support_ker_specMap_quotient,←hspec] at support
  change PrimeSpectrum.zeroLocus {φ} = PrimeSpectrum.comap (algebraMap (S[X]) A) ⁻¹' _ at support
  rw [PrimeSpectrum.preimage_comap_zeroLocus,Set.image_singleton] at support
  obtain ⟨sm,et⟩ := normalizationRoot_relativeChart g mon sep φ reg red support m pos tameS
  let C := standardTamelyRamifiedAlgebra A φ m
  let B := C ⧸ Ideal.span {Abhyankar.root A φ m}
  have eq : p=Spec.algebraMap S C := by
    change Spec.algebraMap A C ≫ h ≫ (π₀) = _
    rw [←hspec,towerProjection,towerProjection]
  rw [eq]
  refine ⟨(HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr (RingHom.smooth_algebraMap.mpr sm),?_⟩
  change Etale (Spec.algebraMap C B ≫ Spec.algebraMap S C)
  rw [towerProjection]
  exact (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr et)

/-- For every pointed chart furnished by 0EYH, its standard Kummer
summand is smooth over the parameter ring and its root-zero scheme
is étale over that ring. The unit condition comes from the chart ring
as in 0EYH, and its marking is recovered from the Cartesian square. -/
theorem normalizationChart_cartesianRelative (k : Type) [Field k] [Algebra k S] [_root_.IsReduced S]
    (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (A : CommRingCat.{0}) (h : Spec A ⟶ Spec (.of (S[X]))) (he : Etale h) (v : Spec A)
    (φ : A) (reg : φ ∈ nonZeroDivisors A) (qr : IsRegularRing (A ⧸ Ideal.span {φ}))
    {hU : Spec (.of (Localization.Away φ)) ⟶ (Scheme.Opens.toScheme ((normalizationLineMark g).support.compl : _))}
    (square : IsPullback hU (Spec.algebraMap A (Localization.Away φ))
      (Scheme.Opens.ι ((normalizationLineMark g).support.compl : _)) h)
    (m : ℕ) (pos : 0 < m) (tame : IsUnit (m:A)) :
    let p := standardTamelyRamifiedMorphism A φ m ≫ h ≫ (π₀)
    Smooth p ∧ Etale (normalizationChartCut (.of (standardTamelyRamifiedAlgebra A φ m)) (Abhyankar.root A φ m) ≫ p) := by
  exact normalizationChart_relativeOfSupport k g mon sep A h he v φ reg qr
    (TameCovers.preimage_support_eq_zeroLocus (normalizationLineMark g) h φ square) m pos tame

end DimensionGrowth.Fourier
