/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualPrecisionFamily
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedFiniteTowerRealization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedPrecisionTower
import Mathlib.CategoryTheory.Abelian.ShortExact

/-! The first precision generates every positive precision of the signed
source tower by extensions in the category of finite type lisse sheaves. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf Opposite
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- A tower built by extensions of its first level has a singleton family
of residual generators, with the annihilator of that first level. -/
theorem residualPrecisionFamily_of_successor {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme.{0}}
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X)
    (lc : ∀ t, IsFiniteTypeLocallyConstant R X.smallEtaleTopology (D.obj t)) (m : ℕ) (ann : m • 𝟙 (D.obj (op 0)) = 0)
    (seq : ∀ n : ℕ, ∃ (a : D.obj (op 0) ⟶ D.obj (op (n+1))) (b : D.obj (op (n+1)) ⟶ D.obj (op n))
      (w : a ≫ b = 0), (ShortComplex.mk a b w).ShortExact) :
    ResiduallyGeneratedPrecisionFamily R m (fun _ : Unit ↦ D) := by
  let P := ftlcProperty X R
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits P.ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits P.ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  let T (n : ℕ) : P.FullSubcategory := ⟨D.obj (op n),lc _⟩
  refine ⟨fun _ ↦ lc,1,fun _ ↦ T 0,fun _ ↦ ann,?_⟩
  intro Q _ _ _ base _ t
  have all (n : ℕ) : Q (T n) := by
    induction n with
    | zero => exact base 0
    | succ n ih =>
      obtain ⟨a,b,w,ex⟩ := seq n
      let a' : T 0 ⟶ T (n+1) := ObjectProperty.homMk a
      let b' : T (n+1) ⟶ T n := ObjectProperty.homMk b
      have w' : a' ≫ b' = 0 := ObjectProperty.hom_ext _ w
      let S := ShortComplex.mk a' b' w'
      have e : S.ShortExact := ShortExact.reflects_shortExact_of_faithful (S:=S) P.ι ex
      exact Q.prop_X₂_of_shortExact e (base 0) ih
  exact all t.unop

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r

include unit two in
/-- The actual signed precision diagram has residual exponent two on the
source, before any compactification or parameter shrink. -/
theorem signedSource_residualPrecisionFamily (odd : ringChar k ≠ 2) :
    ResiduallyGeneratedPrecisionFamily (O) 2 (fun _ : Unit ↦ (D)) := by
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have levels := signedPrecision_lisseExponent ι ψ r u unit two et
  apply residualPrecisionFamily_of_successor (D) (fun t ↦ (levels t).1) 2 (by simpa using (levels (op 0)).2)
  intro n
  obtain ⟨a,w,seq⟩ := signedPrecisionDiagram_successor ι ψ u et r unit odd (n+1)
  exact ⟨a,_,w,seq⟩

end DimensionGrowth.Deligne
