/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineOutput
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase

/-! The signed degree and the full phase in the original bounded twist
family, after freezing its parameters on an affine geometric chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus Sheaf.monoidalCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (blockProjection Ω m)))

local notation "U" => blockIntegrand k Ω m Λ ψ B o ⋙ derivedLowerShriek.{0,0} (blockProjection Ω m) j Λ
/-- Compact integration of the relative vector kernel commutes with shifts. -/
@[instance_reducible] def relativeVectorIntegralCommShift : (U).CommShift ℤ := by
  let h := affineFourierPhase_exact k Λ ψ B o (blockPair Ω m)
  have := h.1
  have := h.2.1
  have := h.2.2
  have s₁ : (etaleModuleDerivedInverseImagePlus.{0,0} Λ (Spec.map (CommRingCat.ofHom (blockInput k Ω m).toRingHom))).CommShift ℤ := by infer_instance
  have s₂ : (affineFourierTwist k Λ ψ B o (blockPair Ω m)).CommShift ℤ := by
    unfold affineFourierTwist etaleModuleDerivedTensorRight
    infer_instance
  have s₃ : (derivedLowerShriek.{0,0} (blockProjection Ω m) j Λ).CommShift ℤ := by infer_instance
  unfold blockIntegrand
  infer_instance

attribute [local instance] relativeVectorIntegralCommShift
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "F" => relativeVectorTransform k Ω m Λ ψ B o j

/-- The additional input shift e acts on ordinary degrees of the transform. -/
def relativeVector_shiftedDegree (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (MvPolynomial (Fin m) Ω)))))
    (q e : ℤ) : (H q).obj ((F).obj (M⟦e⟧)) ≅ (H (e+q)).obj ((F).obj M) :=
  ((H 0).shiftIso (m:ℤ) q (m+q) rfl).app _ ≪≫
    (H ((m:ℤ)+q)).mapIso (((U).commShiftIso e).app M) ≪≫
    ((H 0).shiftIso e ((m:ℤ)+q) ((m:ℤ)+(e+q)) (by omega)).app _ ≪≫
    (((H 0).shiftIso (m:ℤ) (e+q) ((m:ℤ)+(e+q)) rfl).app ((U).obj M)).symm

end DimensionGrowth.Fourier
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
    {S : Type} [CommRing S] [Algebra (Alg k) S] (z : Vec (Alg k) p) (x : Fin n → S)
local notation "Ω" => Alg k
local notation "ev" => (MvPolynomial.aeval x : Poly (Alg k) n →ₐ[Alg k] S)

/-- The frozen output polynomials evaluated in an affine source chart. -/
@[expose] def chartOutput (i : Fin m) : S :=
  (ev) (MvPolynomial.aeval (Fin.append (MvPolynomial.C ∘ z) (MvPolynomial.X : Fin n → Poly (Alg k) n))
    (geometric (T.outputs i)))

/-- Adding the specialized pairing to the zero-frequency phase recovers
the original polynomial phase as an element of the chart algebra. -/
theorem chartOutput_fullPhase (w : Fin m → Alg k) :
    (ev) (T.phasePolynomial z 0) + ∑ i, T.chartOutput z x i * algebraMap (Alg k) S (w i) =
      (ev) (T.phasePolynomial z w) := by
  simp [phasePolynomial,chartOutput,mul_comm]

variable [Fintype k] [Algebra k S] [IsScalarTower k (Alg k) S] [Algebra.FiniteType (Alg k) S]
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => MvPolynomial (Fin m) (Alg k)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "out" => (MvPolynomial.aeval (T.chartOutput z x) : (V) →ₐ[Alg k] S).restrictScalars k
local notation "h" => sp (out)
local notation "F" j:arg => relativeVectorTransform k (Alg k) m Λ ψ B o j
local notation "phase" s:arg => affineFourierTwist k Λ ψ B o s
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q

/-- Before passing to adic coefficients, the stalk in degree i-m-e of the
normalized transform of the e-shifted compact output equals the original
source's degree i compact cohomology with the full frozen twist phase. -/
def chartOutput_fourierStalk
    (jh : CompactificationOf (Over.mk (h))) (j : CompactificationOf (Over.mk (blockProjection (Alg k) m)))
    (js : CompactificationOf (Over.mk (Spec.algebraMap (Alg k) S)))
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of S)))) (w : Fin m → Alg k) (i e : ℤ) :
    let input := (Cpt (h) jh).obj ((phase ((ev) (T.phasePolynomial z 0))).obj K)
    let atW := etaleModuleInverseImage.{0,0} Λ (sp (MvPolynomial.aeval w : (V) →ₐ[Alg k] (Alg k)))
    (etaleModuleGlobalSections.{0,0} Λ (Spec (.of (Alg k)))).obj
      (atW.obj ((H (i-m-e)).obj ((F j).obj (input⟦e⟧)))) ≅
    (H i).obj ((compactlySupportedCohomology.{0,0} (Alg k) (Spec.algebraMap (Alg k) S) js Λ).obj
      ((phase ((ev) (T.phasePolynomial z w))).obj K)) := by
  dsimp only
  let K₀ := (Cpt (h) jh).obj ((phase ((ev) (T.phasePolynomial z 0))).obj K)
  let atW := etaleModuleInverseImage.{0,0} Λ (sp (MvPolynomial.aeval w : (V) →ₐ[Alg k] (Alg k))) ⋙
    etaleModuleGlobalSections.{0,0} Λ (Spec (.of (Alg k)))
  let s := relativeVector_shiftedDegree k (Alg k) m Λ ψ B o j K₀ (i-m-e) e
  let f := affineOutput_stalk k Λ ψ B o (T.chartOutput z x) jh j js w ((ev) (T.phasePolynomial z 0)) K (e+(i-m-e))
  have n_eq : (m:ℤ) + (e+(i-m-e)) = i := by omega
  exact atW.mapIso s ≪≫ f ≪≫ eqToIso (by rw [n_eq,T.chartOutput_fullPhase])

end DimensionGrowth.Twists
