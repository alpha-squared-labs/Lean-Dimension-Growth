/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSelectedRowPullback
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioSpatialTorusCoordinates

/-! Vanishing of a compact row on the unpulled parameter torus implies vanishing of the
corresponding row on both ramified ratio charts. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart CubicRatio EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

variable {k : Type} [Field k] [Fintype k]

/-- Vanishing in the rationalized category of diagrams uses a common
power of two for all integral precisions of this original signed row. -/
@[expose] def signedRowVanishes {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] {Y : Scheme.{0}}
    {f : Spec (.of A) ⟶ Y} (C : TauCeti.Compactification f) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (r v : A) (et : Algebra.Etale A (Cover v)) (q : ℕ) : Prop :=
  let sign := (extendCoeff (Spec (.of A)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf v et (Integral k))
  IsZero ((binaryDenominators _).Q.obj ((orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight sign) ⋙
    chartCompactHigherImage C ↥(characterOrder ι ψ) q))

/-- An additive functor preserves a single dyadic annihilator of a diagram. -/
theorem dyadicZero_postcompose {A D : Type*} [Category A] [Preadditive A] [Category D] [Preadditive D]
    {I : Type*} [SmallCategory I] (H : A ⥤ D) [H.Additive] (T : I ⥤ A)
    (zero : IsZero ((binaryDenominators _).Q.obj T)) :
    IsZero ((binaryDenominators _).Q.obj (T ⋙ H)) := by
  obtain ⟨b,ann⟩ := (binaryLocalization_isZero_iff _ _).mp zero
  apply (binaryLocalization_isZero_iff _ _).mpr
  refine ⟨b,NatTrans.ext (funext fun i ↦ ?_)⟩
  exact coefficientAnnihilator_map H (congrArg (fun f : T ⟶ T ↦ f.app i) ann)

private theorem rewriteSignedRow {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] {Y : Scheme.{0}}
    {f : Spec (.of A) ⟶ Y} (C : TauCeti.Compactification f) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {r r' v v' : A} (phase : r = r') (unit : v = v') (et : Algebra.Etale A (Cover v))
    (et' : Algebra.Etale A (Cover v')) (q : ℕ) :
    signedRowVanishes C ι ψ r v et q → signedRowVanishes C ι ψ r' v' et' q := by
  subst r'
  subst v'
  exact id

variable {K : Type} [Field K] [Algebra k (LaurentPolynomial K)] (U : K)
local notation "R" => LaurentPolynomial K
local notation "v₀" => (LaurentPolynomial.T 1 : R)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

section Binary
variable (P : Poly K 2) (w : Vec K 3)
local notation "S" => ratioTorusSource U false
local notation "α" => MvPolynomial.mapAlgHom (σ:=Fin 2) (IsScalarTower.toAlgHom k (R) (S))
local notation "β" => IsScalarTower.toAlgHom k (S) (Poly (S) 2)
local notation "r₀" => C (v₀) * (lift P) + (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)

/-- For the binary phase, upper-row vanishing is needed only for its
unpulled family. This holds for every linear frequency and cutoff index. -/
theorem binaryUpperRow_of_torus [Nontrivial (ratioTorusSource U false)]
    (C : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (N : TauCeti.Compactification (Spec.algebraMap (S) (Poly (S) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2)))
    (et' : Algebra.Etale (Poly (S) 2) (Cover (1:Poly (S) 2))) (q : ℕ)
    (h : signedRowVanishes C ι ψ (r₀) 1 et q) :
    signedRowVanishes N ι ψ (binaryLinePhase U P w) 1 et' q := by
  let f := Spec.algebraMap (R) (Poly (R) 2)
  let : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let v := (α) (1:Poly (R) 2)
  have ev : v = 1 := map_one (α)
  have et₁ : Algebra.Etale (Poly (S) 2) (Cover v) := ev ▸ et'
  have van := selectedCompactRow_ratioPullback U (w 2) false (α) (β) f C
    (binaryPlane_cartesian U false) N ι ψ (r₀) 1 et et₁ q h
  change signedRowVanishes N ι ψ _ v et₁ q at van
  exact rewriteSignedRow N ι ψ (binaryTorusCoordinates U P w) ev et₁ et' q van

end Binary

section Determinant
variable (c : Bool) (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2) (κ : K)
local notation "S" => ratioTorusSource U c
local notation "d₀" => lift (pencilPolynomial P).det
local notation "d₁" => MvPolynomial.map (algebraMap K (S)) (pencilPolynomial P).det
local notation "A₀" => Localization.Away (d₀)
local notation "A₁" => Localization.Away (d₁)
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly (S) 2) (A₁)
local notation "β" => IsScalarTower.toAlgHom k (S) (A₁)
local notation "r₀" => chartFraction (d₀) (C (v₀) * (lift (pencilNumerator P ν l)))
local notation "r₁" => chartFraction (d₁) (C (lambda U c : S) * MvPolynomial.map (algebraMap K (S)) (pencilNumerator P ν l)) +
  (j₁) (C (algebraMap K (S) (-κ)*rho U c))

/-- The Cartesian determinant-chart map preserves the arithmetic ground field. -/
@[expose] def determinantChangeAlg : (A₀) →ₐ[k] (A₁) :=
  { determinantTorusChange U c P with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k (Poly (R) 2) (A₀),IsScalarTower.algebraMap_apply k (Poly (S) 2) (A₁)]
      change principalChartMap _ _ _ _ ((j₀) (MvPolynomial.C (algebraMap k (R) a))) =
        (j₁) (MvPolynomial.C (algebraMap k (S) a))
      rw [principalChartMap_apply,MvPolynomial.map_C,IsScalarTower.algebraMap_apply k (R) (S)] }

local notation "α" => determinantChangeAlg (k:=k) U c P

/-- For the original determinant unit on each of the two ratio curves,
the unpulled torus already tests every higher relative row of this pencil. -/
theorem determinantUpperRow_of_torus [Nontrivial (A₀)] [Nontrivial (A₁)]
    (C : TauCeti.Compactification (determinantTorusProjection P))
    (N : TauCeti.Compactification (Spec.algebraMap (S) (A₁)))
    (et : Algebra.Etale (A₀) (Cover ((j₀) (d₀)))) (et' : Algebra.Etale (A₁) (Cover ((j₁) (d₁)))) (q : ℕ)
    (h : signedRowVanishes C ι ψ (r₀) ((j₀) (d₀)) et q) :
    signedRowVanishes N ι ψ (r₁) ((j₁) (d₁)) et' q := by
  have : LocallyOfFiniteType (determinantTorusProjection P) := by
    have : IsOpenImmersion (Spec.algebraMap (Poly (R) 2) (A₀)) := IsOpenImmersion.of_isLocalization (d₀)
    exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have : QuasiCompact (determinantTorusProjection P) :=
    inferInstanceAs (QuasiCompact (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have : IsSeparated (determinantTorusProjection P) :=
    inferInstanceAs (IsSeparated (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have co := determinantTorusChange_coefficients U c P ν l κ
  let v := (α) ((j₀) (d₀))
  have ev : v = (j₁) (d₁) := co.1
  have et₁ : Algebra.Etale (A₁) (Cover v) := ev ▸ et'
  have van := selectedCompactRow_ratioPullback U κ c (α) (β) (determinantTorusProjection P) C
    (determinantTorusChange_cartesian U c P) N ι ψ (r₀) ((j₀) (d₀)) et et₁ q h
  change signedRowVanishes N ι ψ _ v et₁ q at van
  exact rewriteSignedRow N ι ψ co.2 ev et₁ et' q van

end Determinant
end DimensionGrowth.RatioLeray
