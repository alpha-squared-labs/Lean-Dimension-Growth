/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralKummerCuts

/-! The actual compact row with its determinant Kummer factor on the
six-variable regular-pencil ratio chart, in the original two variables. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial MonoidalCategory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange DimensionGrowth.Fourier PhasePair
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {n : ℕ} (D : Poly A n) (φ : A →ₐ[k] B)
local notation "loc" f:arg => Localization.Away f
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

/-- The Cartesian change of principal coordinates is over the ground
field used in the Artin–Schreier coefficients. -/
@[expose] def chartChangeAlg : loc D →ₐ[k] loc (MvPolynomial.map φ.toRingHom D) :=
  { chartChange D φ.toRingHom with
    commutes' := fun x ↦ by
      change principalChartMap (MvPolynomial.map φ.toRingHom) D _ rfl (algebraMap k (loc D) x) = _
      rw [IsScalarTower.algebraMap_apply k (Poly A n) (loc D),
        IsScalarTower.algebraMap_apply k (Poly B n) (loc (MvPolynomial.map φ.toRingHom D))]
      rw [show algebraMap k (Poly A n) x = C (algebraMap k A x) from rfl,
        principalChartMap_apply, MvPolynomial.map_C]
      exact congrArg (fun t : B ↦ algebraMap (Poly B n) (loc (MvPolynomial.map φ.toRingHom D)) (C t)) (φ.commutes x) }

theorem chartChangeAlg_apply (x : loc D) : chartChangeAlg D φ x = chartChange D φ.toRingHom x := rfl

/-- The base inclusion in affine coordinates is the spatial projection. -/
theorem chartProjection_eq : chartProjection D = Spec.algebraMap A (loc D) := by
  change sp (algebraMap (Poly A n) (loc D)) ≫ sp (algebraMap A (Poly A n)) = _
  rw [←Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t ↦
    (IsScalarTower.algebraMap_apply A (Poly A n) (loc D) t).symm))

variable {K : Type} [Field K] [Algebra k (LaurentPolynomial K)] [Fintype k] (U κ : K) (c : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "π" => IsScalarTower.toAlgHom k (R) (S)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local notation "v" => (LaurentPolynomial.T 1 : R)
local notation "det₀" P:arg => lift (pencilPolynomial P).det
local notation "det₁" P:arg => MvPolynomial.map (π).toRingHom (det₀ P)
local notation "source" P:arg => loc (det₀ P)
local notation "target" P:arg => loc (det₁ P)
local notation "base" P:arg => chartProjection (det₀ P)
local notation "change" P:arg => chartChangeAlg (det₀ P) (π)
local notation "param" P:arg => IsScalarTower.toAlgHom k (S) (target P)

omit [Fintype k] in
theorem determinantPencil_algebraCartesian (P : Pencil K 6) :
    IsPullback (sp (change P).toRingHom) (sp (param P).toRingHom) (base P) (Spec.algebraMap (R) (S)) := by
  change IsPullback (sp (chartChange (det₀ P) (algebraMap (R) (S)))) (Spec.algebraMap (S) (target P)) _ _
  rw [←chartProjection_eq (det₁ P)]
  exact determinantPencil_cartesian U c P

abbrev determinantTorusProjection (P : Pencil K 6) := chartProjection (MvPolynomial.map (LaurentPolynomial.C : K →+* LaurentPolynomial K) (pencilPolynomial P).det)

local instance pencilChartLFT (P : Pencil K 6) : LocallyOfFiniteType (determinantTorusProjection P) := by
  have : IsOpenImmersion (Spec.algebraMap (Poly (R) 2) (source P)) := IsOpenImmersion.of_isLocalization (det₀ P)
  exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (Poly (R) 2) (source P) ≫ Spec.algebraMap (R) (Poly (R) 2)))

local instance pencilChartSeparated (P : Pencil K 6) : IsSeparated (determinantTorusProjection P) :=
  inferInstanceAs (IsSeparated (Spec.algebraMap (Poly (R) 2) (source P) ≫ Spec.algebraMap (R) (Poly (R) 2)))

local instance pencilChartQC (P : Pencil K 6) : QuasiCompact (determinantTorusProjection P) :=
  inferInstanceAs (QuasiCompact (Spec.algebraMap (Poly (R) 2) (source P) ≫ Spec.algebraMap (R) (Poly (R) 2)))

variable (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2)
    (J : CompactificationOf (Over.mk (determinantTorusProjection (K := K) P))) (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (E : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))

local notation "r₀" => chartFraction (det₀ P) (C (v) * (lift (pencilNumerator P ν l)))
local notation "w₀" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) *
  AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U c)))
local notation "F₀" r:arg => affineFourierPhase k Λ ψ E o r
local notation "row" f:arg j:arg => relativeCompactCohomology Λ f j
local notation "pull" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- Degreewise relative compact base change on the original
determinant-open pencil, for an arbitrary original sheaf and its extra
phase −κρ on either ratio chart. -/
def determinantRelativeCompactIso (G : EtaleModules.{0,0} Λ (Spec (.of (source P)))) (i : ℤ) :
    (row (sp (param P).toRingHom) (J.baseChange (determinantPencil_algebraCartesian (k := k) U c P)))
      (((pull (sp (change P).toRingHom)).obj G) ⊗ F₀ ((change P) (r₀) + (param P) (w₀))) i ≅
      ((pull (Spec.algebraMap (R) (S))).obj ((row (base P) J) (G ⊗ F₀ (r₀)) i)) ⊗ (F₀ (w₀)) :=
  ratioActualRelativeCompactIso U κ c (change P) (param P) (base P) J (determinantPencil_algebraCartesian (k := k) U c P)
    Λ ψ E o G (chartFraction (det₀ P) (C (v) * (lift (pencilNumerator P ν l)))) i

end DimensionGrowth.RatioLeray
