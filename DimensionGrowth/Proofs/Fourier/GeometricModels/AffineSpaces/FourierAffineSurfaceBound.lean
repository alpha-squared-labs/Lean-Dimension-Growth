/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceFormalAlgebraization
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit

/-! Cohomological dimension for binary-power coefficients in dimension at most two. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over an algebraically closed field of characteristic different from two, 
every binary abelian sheaf on the plane has vanishing cohomology above degree two. -/
theorem fourierAffinePlane_binaryBound
    (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 :=
  fourierPlane_binaryBound_of_properSpecialization properHenselianFiniteEtaleEquivalence k

/-- Affine schemes of finite type of dimension at most two over a separably closed field of
characteristic different from two have cohomological dimension at most two for each binary-power exponent. -/
theorem fourierAffineSurface_binaryPowerBound
    {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {S : Scheme.{0}} [IsAffine S] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim S ≤ 2) (a : ℕ) : FourierAnnihilatorBound S (2^a) 2 :=
  fourierAffineSurface_binaryPowerBound_of_properSpecialization properHenselianFiniteEtaleEquivalence p dim a

/-- The ordinary cohomology of a quasi-compact quasi-separated surface over the same field
vanishes above degree four for binary-power coefficients. -/
theorem fourierSurface_binaryPowerBound
    {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim X ≤ 2) (a : ℕ) :
    FourierAnnihilatorBound X (2^a) 4 :=
  fourierSurface_binaryPowerBound_of_properSpecialization properHenselianFiniteEtaleEquivalence p dim a

/-- On a proper compactification of dimension at most two, compactly supported cohomology
with binary-power coefficients vanishes above degree four. -/
theorem fourierSurface_compactVanishing
    {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {X U : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim X ≤ 2)
    (j : U ⟶ X) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (q : ℕ) (high : 4 < q) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj F) q) :=
  fourierSurface_compactVanishing_of_properSpecialization properHenselianFiniteEtaleEquivalence p dim j F a ann q high

variable (k : Type) [Field k] {V : Scheme.{0}}
    (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
local notation "g" => (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k)))
local notation "Y" b:arg => pullback b (t ≫ (g))
local notation "p" b:arg => pullback.fst b (t ≫ (g))

/-- Closed-fibre comparison in every degree on finite projective-line models over any
henselian local base, for abelian sheaves of fixed positive exponent. -/
theorem fourierFiniteProperModel_closedComparison (R : Type) [CommRing R] [HenselianLocalRing R]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k)))
    (m : ℕ) [NeZero m] (q : ℕ) (F : Sheaf (Y b).smallEtaleTopology AddCommGrpCat.{1})
    (ann : m • 𝟙 F = 0) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (closedFibreInclusion R (p b)) F q) := by
  apply fourierFiniteProperModel_comparison_of_coverLifting k t R b _ m q F ann
  intro T f _ _
  exact fourierClosedFibre_modelLifting_of_properSpecialization properHenselianFiniteEtaleEquivalence R _ f

/-- For the geometric ranks in `Claim.fourierSupport` it suffices to check the ordinary
finite-model critical groups starting in dimension three and the compact top tests starting in
dimension two. -/
theorem geometricRanks_fourierSupport_of_higherFiniteModels (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+3))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_finiteModelConstant E ι fourier _ top
  intro k _ _ odd e
  cases e with
  | zero =>
    have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
      (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
    intro T f _ _
    exact (fourierAffineBinaryBound_iff_finiteModelConstant (Alg k) 1 fourierAffineLine_binaryBound).1
      (fourierAffinePlane_binaryBound (Alg k)) f
  | succ n => exact constant k odd n

end DimensionGrowth
