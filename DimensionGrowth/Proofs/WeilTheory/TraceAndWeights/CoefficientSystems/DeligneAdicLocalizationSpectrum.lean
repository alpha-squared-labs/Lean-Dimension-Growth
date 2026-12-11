/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticTowerFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTriangleCoefficientTower

/-! Spectral excision after the dyadic limit, additive character projection
and complex realization at a finite-field point. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {k K Ω : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Field Ω]
  [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsAlgebraic K Ω] {Y : Scheme.{0}}
  (c : Spec (.of K) ⟶ Y) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "Sh" => Sheaf Y.smallEtaleTopology (ModuleCat.{0} (Λ))
local notation "P" => rationalGeometricPoint (Ω:=Ω) c
local notation "G" => characterTowerRealization (Ω:=Ω) c ι ψ
local notation "φ" => characterTowerFrobenius (Ω:=Ω) c ι ψ

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
private theorem adicTower_range_ker {A B C : ℕᵒᵖ ⥤ Sh} (a : A ⟶ B) (b : B ⟶ C)
    (h : ∀ r, ∃ z, (ShortComplex.mk (a.app r) (b.app r) z).Exact)
    [∀ r, Finite ((P).sheafFiber.obj (A.obj r) : ModuleCat (Λ))] :
    ((G).map a).hom.range = ((G).map b).hom.ker := by
  have z : a ≫ b = 0 := by apply NatTrans.ext; funext r; exact (h r).choose
  let S := ShortComplex.mk a b z
  have ex (r) : (S.map ((evaluation _ _).obj r)).Exact := (h r).choose_spec
  exact (characterTowerRealization_exact (Ω:=Ω) c ι ψ S ex).moduleCat_range_eq_ker

variable (T : ℕᵒᵖ ⥤ Triangle (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{0} (Integral k))))) (i₀ i i₁ : ℤ) (prev : i₀+1=i) (next : i+1=i₁)
local notation "A" => triangleTowerOpen T
local notation "B" => triangleTowerWhole T
local notation "Z" => triangleTowerClosed T
variable [∀ r, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj (((triangleTowerClosed T) i₀).obj r) : ModuleCat (Integral k))]
  [∀ r, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj (((triangleTowerOpen T) i).obj r) : ModuleCat (Integral k))]
  [∀ r, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj (((triangleTowerWhole T) i).obj r) : ModuleCat (Integral k))]
  [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((triangleTowerClosed T) i₀))] [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((triangleTowerOpen T) i))]
  [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((triangleTowerWhole T) i))] [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((triangleTowerClosed T) i))] [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj ((triangleTowerOpen T) i₁))]

/-- The two corrections are the Frobenius spectra on the images of the actual
specialized connecting maps, with coefficient transition maps in all degrees. -/
theorem adicLocalization_spectra (dist : ∀ r, T.obj r ∈ distTriang _) :
    (realizedFrobenius (G) (φ) ((A) i)).spectrum + (realizedFrobenius (G) (φ) ((Z) i)).spectrum =
    (realizedFrobenius (G) (φ) ((B) i)).spectrum +
      (realizedFrobeniusMap (G) (φ) (triangleTowerBoundary T i₀ i prev)).imageSpectrum +
      (realizedFrobeniusMap (G) (φ) (triangleTowerBoundary T i i₁ next)).imageSpectrum := by
  apply FrobeniusModule.localization_spectra _ (realizedFrobeniusMap (G) (φ) (triangleTowerInclusion T i))
    (realizedFrobeniusMap (G) (φ) (triangleTowerQuotient T i)) _
  · exact adicTower_range_ker (Ω:=Ω) c ι ψ _ _ (triangleTower_inclusion_exact T dist i₀ i prev)
  · exact adicTower_range_ker (Ω:=Ω) c ι ψ _ _ (triangleTower_whole_exact T dist i)
  · exact adicTower_range_ker (Ω:=Ω) c ι ψ _ _ (triangleTower_quotient_exact T dist i i₁ next)

include prev in
omit [∀ r, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj (((triangleTowerWhole T) i).obj r) : ModuleCat (Integral k))] in
/-- To compute on an open subset, its ambient cohomology in the same degree
and the closed complement one degree lower already bound every multiplicity.
Consequently a mixed bound `w ≤ i` passes from those two arithmetic pieces. -/
theorem adicLocalization_open_le (dist : ∀ r, T.obj r ∈ distTriang _) :
    (realizedFrobenius (G) (φ) ((A) i)).spectrum ≤
      (realizedFrobenius (G) (φ) ((Z) i₀)).spectrum + (realizedFrobenius (G) (φ) ((B) i)).spectrum := by
  let δ := realizedFrobeniusMap (G) (φ) (triangleTowerBoundary T i₀ i prev)
  let a := realizedFrobeniusMap (G) (φ) (triangleTowerInclusion T i)
  let b := realizedFrobeniusMap (G) (φ) (triangleTowerQuotient T i)
  have left : δ.hom.range = a.hom.ker := adicTower_range_ker (Ω:=Ω) c ι ψ _ _ (triangleTower_inclusion_exact T dist i₀ i prev)
  have middle : a.hom.range = b.hom.ker := adicTower_range_ker (Ω:=Ω) c ι ψ _ _ (triangleTower_whole_exact T dist i)
  rw [δ.spectrum_of_exact a left, δ.spectrum_eq_kernel_add_image, a.spectrum_of_exact b middle]
  exact add_le_add (Multiset.le_add_left _ _) (Multiset.le_add_right _ _)

end DimensionGrowth.Deligne
