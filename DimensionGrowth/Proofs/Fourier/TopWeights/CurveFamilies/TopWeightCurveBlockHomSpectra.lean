/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurvePureBlockSystems
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientStrict
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientTopNorm

/-! The actual compact degree-one and degree-two spectra of all ordered
pairs of equal-weight blocks from the same lisse mixed representation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)

variable [SmoothOfRelativeDimension 1 f] [IsAffine U.obj]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
local notation "Γ" => EtaleFundamentalGroup U.obj x
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "R" u:arg => ((p^n:ℕ):ℝ)^(((u):ℝ)/2)

/-- A single finite coefficient extension realizes all graded blocks from
the original mixed representation. For every pair of equal weight in the
chosen embedding their actual compact H¹ spectrum lies in the √q disk,
their H² spectrum lies on the q circle, and each diagonal has the Tate root. -/
theorem curveFrobenius_pureBlockHomSpectra (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
    {m : ℕ} (ρ : Γ →* GL (Fin m) ℚ_[2]) (cont : Continuous ρ) (ι : ℚ_[2] →+* ℂ) (w : ℤ)
    (mixed : IsPointwiseMixedOfWeightLE f x (p^n) ι w ρ) (realizable : IsIotaRealizable f x ι ρ) :
    ∃ (E : IntermediateField ℚ_[2] ℂ_[2]) (d : ℕ) (b : Module.Basis (Fin d) ℚ_[2] E)
      (θ : E →+* ℂ) (J : Finset ℤ) (r : J → ℕ) (σ : (t : J) → Γ →* GL (Fin (r t)) E)
      (ct : ∀ t, Continuous (restrictScalarsRep b (σ t))) (β : J → ℤ),
      (∀ a, θ (algebraMap ℚ_[2] E a) = ι a) ∧
      (∀ g, (ρ g).val.charpoly.map (algebraMap ℚ_[2] E) = ∏ t, (σ t g).val.charpoly) ∧
      (∀ t, 0 < r t ∧ β t ≤ w ∧ ∀ y z, ((σ t (Fr y)).val.charpoly.map θ).IsRoot z →
        ‖z‖ = (R (β t)) ^ residueDegree f y.val) ∧
      let P := fun (a c : J) (i : ℤ) ↦ coefficientCompactPolynomial B U f j p n hcard hp x E b
        (kroneckerRepresentation (contragredient (σ a)) (σ c))
        (continuous_restrictScalarsRep_kroneckerRepresentation b
          (continuous_restrictScalarsRep_contragredient b (ct a)) (ct c)) θ i
      (∀ a c : J, β a = β c →
        (∀ z ∈ (P a c 1).roots, ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k) ∧
        ∀ z ∈ (P a c 2).roots, ‖z‖ = Fintype.card k) ∧
      ∀ a : J, (Fintype.card k : ℂ) ∈ (P a a 2).roots := by
  classical
  obtain ⟨E,d,b,J,r,σ,blocks,pol,weights⟩ := curveFrobenius_pureBlockSystems B U 2 f j (Alg k) p n
    hcard hp x ρ cont ι w mixed realizable
  let : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  let : Algebra ℚ_[2] ℂ := ι.toAlgebra
  let θₐ := (IsAlgClosed.lift : E →ₐ[ℚ_[2]] ℂ)
  let θ := θₐ.toRingHom
  have agree (a : ℚ_[2]) : θ (algebraMap ℚ_[2] E a) = ι a := θₐ.commutes a
  choose β ub norm using fun t ↦ weights t θ agree
  refine ⟨E,d,b,θ,J,r,σ,fun t ↦ (blocks t).2,β,agree,pol,fun t ↦ ⟨(blocks t).1,ub t,norm t⟩,?_,?_⟩
  · intro a c eq
    have qpos : 0 < ((p^n:ℕ):ℝ) := by rw [← hcard]; positivity
    have common (t : J) : ∀ z, ((σ t (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = R (β t) :=
      fun z hz ↦ by simpa only [one,pow_one] using norm t s z hz
    have both := fun (e : E →+* ℂ) (he : ∀ v, e (algebraMap ℚ_[2] E v) = ι v) ↦
      And.intro (weights a e he) (weights c e he)
    constructor
    · apply coefficientHom_degreeOne_strictAtEmbedding B U f j p n hcard hp x E b (σ a) (blocks a).2
        ι θ agree (σ c) (blocks c).2 (blocks a).1 (blocks c).1 s one
      · intro e he
        obtain ⟨⟨u,_,hA⟩,⟨v,_,hC⟩⟩ := both e he
        exact ⟨_,_,Real.rpow_pos_of_pos qpos _,Real.rpow_pos_of_pos qpos _,hA,hC⟩
      · exact ⟨_,Real.rpow_pos_of_pos qpos _,common a,eq ▸ common c⟩
    · intro z hz
      apply coefficientCompact_degreeTwo_radius B U f j p n hcard hp x E b _ _ θ s _ z (Polynomial.isRoot_of_mem_roots hz)
      intro v hv
      have h := matrixHom_root_norm θ (σ a) (σ c) (Fr s)
        (Real.rpow_pos_of_pos qpos _) (Real.rpow_pos_of_pos qpos _) (common a) (common c) hv
      simpa only [eq,div_self (Real.rpow_pos_of_pos qpos _).ne'] using h
  · intro a
    exact coefficientEnd_degreeTwo_tateRoot B U f j p n hcard hp x E b (σ a) (blocks a).2 θ (blocks a).1

end DimensionGrowth
