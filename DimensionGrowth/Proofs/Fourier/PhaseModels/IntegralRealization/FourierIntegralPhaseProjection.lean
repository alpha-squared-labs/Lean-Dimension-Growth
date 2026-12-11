/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedIntegralKummerCuts
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseTwist

/-! The signed compact image on the space of parameters and the phase
value has one common dense cut for every finite additive character and
every accepted graph cell. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Stacks.ArtinSchreier
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def integralSignedGraphPhaseIndices (p n : ℕ) : Fin (p+1) → Fin (p+n+2) :=
  Fin.lastCases ((0 : Fin 2).natAdd (p+n)) (integralSignedGraphParameterIndex p n)

/-- The retained coordinates on the joint graph are precisely the original
parameters and the value of the original additive phase at that point. -/
theorem integralSignedGraphPhaseIndices_coordinates {k : Type} [Field k] {p n : ℕ}
    (A : Phase k p n) (y : Vec (Alg k) (p+n+2)) (hy : y ∈ jointSignedGraph A) :
    (∀ i : Fin p, y (integralSignedGraphPhaseIndices p n i.castSucc) = front (front y) i) ∧
    y (integralSignedGraphPhaseIndices p n (Fin.last p)) = A.value (front (front y)) (back (front y)) := by
  constructor
  · intro i
    simp only [integralSignedGraphPhaseIndices,Fin.lastCases_castSucc]
    rfl
  · rw [integralSignedGraphPhaseIndices,Fin.lastCases_last]
    exact congrFun hy.2 (0 : Fin 2)

/-- A finite locally free twist from the retained base preserves lissity
of each compact cohomology sheaf on that same base. -/
theorem relativeCompactLisse_tensorOfBase (Λ : Type) [CommRing Λ] [Finite Λ]
    {Z V : Scheme.{0}} (f : Z ⟶ V) (J : CompactificationOf (Over.mk f))
    (F : EtaleModules.{0,0} Λ Z) (M : EtaleModules.{0,0} Λ V) (free : IsLocallyFreeEtaleModule Λ M) (i : ℤ)
    (loc : IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology (PhasePair.relativeCompactCohomology Λ f J F i)) :
    IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ f J (F ⊗ (etaleModuleInverseImage.{0,0} Λ f).obj M) i) := by
  apply isFiniteTypeLocallyConstant_congr _ Λ (PhasePair.relativeCompactTensorIso Λ f J F M free i).symm
  have tensor := isLocallyConstantWith_tensor Λ (ModuleCat.isFG Λ)
    (fun E ↦ Module.Free Λ E ∧ Module.Finite Λ E) loc free
  intro V₀
  obtain ⟨idx,W,g,cov,triv⟩ := tensor V₀
  refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
  obtain ⟨_,⟨E₁,E₂,fg,ff,rfl⟩,e⟩ := triv i
  have := (ModuleCat.isFG_iff E₁).mp fg
  have := ff.2
  exact ⟨_,(ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite Λ (TensorProduct Λ E₁ E₂))),e⟩

section ProjectedCell
variable {k : Type} [Field k] [Fintype k] {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b)
  (a : Finset (Fin s.1.val)) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "j" => integralSignedGraphWeightIndex p n
local notation "h" => integralSignedGraphPhaseIndices p n
local notation "T" => integralSignedCellRing s (p+n+2) a (j)
local notation "π" => integralSignedCellProjection s a (j) (h)
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (j) (j)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (j)).1
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "Ω" => Alg k

/-- The Artin–Schreier coefficient is evaluated at the last projected
coordinate. The quadratic coefficient remains on the integral source. -/
def integralPhaseProjectionSignedLisseOn (θ : IntegralPatternRing (p+n+2) b s →+* Ω)
    (P : PrimeSpectrum (Poly Ω (p+1))) (d : Poly Ω (p+1)) : Prop :=
  ∀ (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly Ω (p+1)))),
    (∀ z : V,P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
    ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V)
      (sq : IsPullback t f (π) (c ≫ sp (MvPolynomial.map (σ:=Fin (p+1)) θ))) (i : ℤ),
      IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology
        (PhasePair.relativeCompactCohomology Λ f ((integralProjectedCellCompactification p n s a (h)).baseChange sq)
          (((I t).obj (finiteKummerCoefficient (u) (et) Λ)) ⊗
            (I f).obj ((I c).obj (affineFourierPhase k Λ ψ B o (X (Fin.last p) : Poly Ω (p+1))))) i)

theorem integralPhaseProjectionSignedLisseOn_ofKummer (θ : IntegralPatternRing (p+n+2) b s →+* Ω)
    (P : PrimeSpectrum (Poly Ω (p+1))) (d : Poly Ω (p+1))
    (loc : integralProjectedCellKummerLisseOn p n s a (h) Λ θ P d) :
    integralPhaseProjectionSignedLisseOn p n s a Λ θ P d := by
  intro ψ B o V _ c on Z t f sq i
  let M := (I c).obj (affineFourierPhase k Λ ψ B o (X (Fin.last p) : Poly Ω (p+1)))
  have free : IsLocallyFreeEtaleModule Λ M := isLocallyFreeEtaleModule_inverseImage Λ c
    (isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))
  let F := (I t).obj (finiteKummerCoefficient (u) (et) Λ)
  let J := (integralProjectedCellCompactification p n s a (h)).baseChange sq
  exact relativeCompactLisse_tensorOfBase Λ f J F M free i (loc V c on Z t f sq i)
end ProjectedCell

/-- Uniform in the original moving family, the odd finite field, character,
component, cell and cohomological degree. The cut lies in the affine
space of the original parameters together with one phase coordinate. -/
theorem boundedPhase_uniformSignedPhaseProjectionCut (b : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) (p+1)), ∃ d : Poly (Alg k) (p+1),d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} (p+1+(N+1)+1) ∧
            ∀ a ∈ s.2, integralPhaseProjectionSignedLisseOn p n s a Λ θ P d := by
  obtain ⟨N,cuts⟩ := boundedPhase_uniformKummerProjectionCut b 1 integralSignedGraphPhaseIndices Λ
  refine ⟨N,fun k _ _ p n A size odd ↦ ?_⟩
  obtain ⟨s,θ,parts,all⟩ := cuts k p n A size odd
  refine ⟨s,θ,parts,fun P ↦ ?_⟩
  obtain ⟨d,nd,degree,cx,loc⟩ := all P
  exact ⟨d,nd,degree,cx,fun a ha ↦ integralPhaseProjectionSignedLisseOn_ofKummer p n s a Λ θ P d (loc a ha)⟩

end DimensionGrowth.Fourier
