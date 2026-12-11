/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightDeterminantCharacter
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTensorPowerRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientUnitSpectrum

/-! A single rational continuous representation tests the embedding-wise
pure radii of an arithmetic coefficient block, using any closed mark. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {E : Type} [Field E] [Algebra ℚ_[2] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b ρ))
    (pos : 0 < r) (a : closedPoints X)
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)
local notation "deg" y:arg => residueDegree f (y).val
local notation "N" => r * deg a

include ct pos in
/-- For a rank-r block and a mark of degree s, twist its rs-th tensor
power by the inverse of the geometrically constant marked determinant.
After restriction to dyadic coefficients, unit roots are equivalent to
the original radius condition for every coefficient embedding. The
radius may vary with the embedding. -/
theorem exists_determinantNormalizedWeightSystem :
    ∃ (χ : EtaleFundamentalGroup X x →* Eˣ)
      (τ : EtaleFundamentalGroup X x →* GL (Fin (r^(N)*d)) ℚ_[2]),
      τ = restrictScalarsRep b (inverseCharacterTwist χ (tensorPowerRepresentation ρ (N))) ∧ Continuous τ ∧
      (∀ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, χ g = 1) ∧
      (∀ y : closedPoints X, χ (Fr y) = (GeneralLinearGroup.det (ρ (Fr a)))^(deg y)) ∧
      ∀ (ι : ℚ_[2] →+* ℂ) (β : (E →+* ℂ) → ℝ),
        (∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) →
          0 < β θ ∧ ∀ z : ℂ, ((ρ (Fr a)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^(deg a)) →
        ∀ y : closedPoints X,
        (∀ z : ℂ, ((τ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) ↔
          (∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) →
            ∀ z : ℂ, ((ρ (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^(deg y)) := by
  obtain ⟨χ,cχ,geom,frob⟩ := exists_determinantFrobeniusCharacter f x b ρ ct a
  let T := tensorPowerRepresentation ρ (N)
  let Z := inverseCharacterTwist χ T
  let τ := restrictScalarsRep b Z
  have cτ : Continuous τ := continuous_inverseCharacterTwist χ T b cχ
    (continuous_restrictScalarsRep_tensorPowerRepresentation b ct (N))
  refine ⟨χ,τ,rfl,cτ,geom,frob,?_⟩
  intro ι β atMark y
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  have scalar (θ : E →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] E c) = ι c) :
      ‖θ (χ (Fr y))‖ = ((β θ)^(deg y))^(N) := by
    have det : ‖θ ((GeneralLinearGroup.det (ρ (Fr a))) : E)‖ = ((β θ)^(deg a))^r :=
      determinant_norm_of_pureRoots _ θ (atMark θ agree).2
    rw [frob,Units.val_pow_eq_pow_val,map_pow,norm_pow,det,← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  constructor
  · intro unit θ agree z hz
    have one (v : ℂ) (hv : ((Z (Fr y)).val.charpoly.map θ).IsRoot v) : ‖v‖ = 1 := by
      apply unit
      exact (restrictScalarsMatrix_root_iff b (Z (Fr y)).val ι v).mpr ⟨θ,agree,hv⟩
    have powered := inverseCharacterTwist_radius_of_unitRoots χ T θ (Fr y) one
      (matrixTensorPower_root ρ θ (Fr y) hz (N))
    rw [norm_pow,scalar θ agree] at powered
    exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (atMark θ agree).1.le _)
      (Nat.mul_pos pos (residueDegree_pos f a.val a.property)).ne').mp powered
  · intro pure z hz
    obtain ⟨θ,agree,hz'⟩ := (restrictScalarsMatrix_root_iff b (Z (Fr y)).val ι z).mp hz
    apply inverseCharacterTwist_unitRoots χ T θ (Fr y) _ hz'
    intro v hv
    rw [scalar θ agree]
    exact matrixTensorPower_root_norm ρ θ (Fr y) (pow_pos (atMark θ agree).1 _) (pure θ agree) (N) v hv

include ct pos in
/-- A rational unit-radius extension theorem on the given open extends
all the embedding-wise radii of the coefficient block at once. -/
theorem coefficientRadii_of_rationalUnitExtension (U : X.Opens) (mark : a.val ∈ U)
    (ι : ℚ_[2] →+* ℂ) (β : (E →+* ℂ) → ℝ)
    (onOpen : ∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) →
      0 < β θ ∧ ∀ y : closedPoints X, y.val ∈ U → ∀ z : ℂ,
        ((ρ (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^(deg y))
    (extendUnit : ∀ {n : ℕ} (τ : EtaleFundamentalGroup X x →* GL (Fin n) ℚ_[2]), Continuous τ →
      (∀ y : closedPoints X, y.val ∈ U → ∀ z, ((τ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) →
      ∀ y : closedPoints X, ∀ z, ((τ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    ∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) → ∀ y : closedPoints X, ∀ z : ℂ,
      ((ρ (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^(deg y) := by
  obtain ⟨_,τ,_,cont,_,_,compare⟩ := exists_determinantNormalizedWeightSystem f x b ρ ct pos a
  have atMark (θ : E →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] E c) = ι c) := (onOpen θ agree).2 a mark
  let eq := compare ι β (fun θ agree ↦ ⟨(onOpen θ agree).1,atMark θ agree⟩)
  have full := extendUnit τ cont (fun y hy ↦ (eq y).mpr (fun θ agree ↦ (onOpen θ agree).2 y hy))
  exact fun θ agree y ↦ (eq y).mp (full y) θ agree

end DimensionGrowth
