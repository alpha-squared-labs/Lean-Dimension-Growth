/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateLow
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityArtinSchreierAffineLine
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleFunctionFieldHigherUnits

/-! All higher compact groups of the free line, and all specializations of the
regular group-ring coefficients at nontrivial binary characters. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "j" => parameterLineChart K
local notation "point" => Scheme.pointSmallEtale (𝟙 (Spec (.of K)))
local notation "Tate" m:arg => compactAbelianSheaf (j) (openIntegralModel (j) (etaleRoots P m))
local instance (priority := 3000) : IsIntegral P := lineIntegral K
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
private theorem compact_of_proper {X Y : Scheme} (p : X ⟶ Y) [IsProper p] [CompactSpace Y] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace p
local instance (priority := 3000) : CompactSpace P := compact_of_proper (lineBase K)

/-- Compact cohomology in degree three and above of the geometric affine
line with any invertible Tate modulus. -/
theorem affineLineTate_higher (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) (n : ℕ) :
    Subsingleton (affineLineTateGroup K m (n+3)) := by
  have := geometricCurve_roots_H_ge_three (lineBase K) (lineDimension K) m pos (lineOrderUnit K m unit) n
  exact (affineLineCompactRestriction K (etaleRoots P m) (n+1)).injective.subsingleton

theorem affineLineTate_higherImage (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) (n : ℕ) :
    IsZero ((point).sheafFiber.obj (((abelianEtalePush (lineBase K)).rightDerived (n+3)).obj (Tate m))) := by
  have := affineLineTate_higher K m pos unit n
  exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (affineLineTateGroup K m (n+3)))).of_iso
    (geometricPointCompactHigher (lineBase K) (Tate m) (n+3))

variable (k : Type) [Field k] [Fintype k] [Algebra k K] [NeZero (2:K)]
local notation "D" => (1 : K[X])
local notation "J" => generatorCompactOpen K k D
local notation "Λ" => FiniteCoefficients.Ring k (ZMod 2)

/-- Compact Shapiro for the whole additive torsor gives higher vanishing
of the regular group-ring coefficient module before character specialization. -/
theorem affineCharacter_higher (n : ℕ) :
    Subsingleton (affineCharacterGroup K k (n+3)) := by
  let idx := generatorCompactOpen_boundaryEquiv K k D one_ne_zero
  have : IsEmpty {b : K // b ∈ (D).roots} := ⟨fun b ↦ by simpa using b.property⟩
  have : Finite {x // x ∉ Set.range (J)} := Finite.of_equiv _ idx
  let z := ((Sheaf.functorH.{0} (P).smallEtaleTopology (n+3)).mapIso
    (etaleModTwoRootsIso P (twoUnit_of_base (lineBase K)))).addCommGroupIsoToAddEquiv
  have van := geometricCurve_roots_H_ge_three (lineBase K) (lineDimension K) 2 (by decide)
    (twoUnit_of_base (lineBase K)) n
  let e := AddEquiv.ofBijective (Sheaf.H.map (compactModTwoInclusion (J)) (n+3))
    (compactConstantCohomology_finiteBoundary (J) (lineBase K) _ (n+1))
  let cmp := (affineCharacter_generator K k (n+3)).trans (e.trans z)
  exact ⟨fun x y ↦ cmp.injective (van.elim _ _)⟩

open scoped TensorProduct in
/-- All cohomological degrees of the geometric standard line after
specializing at any nontrivial characteristic-two character. -/
theorem affineCharacter_specialization (S : Type) [Field S] [Algebra Λ S]
    (nontriv : ∃ a : k, algebraMap Λ S (universal k (ZMod 2) a) ≠ 1) (d : ℕ) :
    Subsingleton (S ⊗[Λ] affineCharacterGroup K k d) := by
  rcases d with _ | _ | _ | n
  · have := affineCharacter_degreeZero K k
    infer_instance
  · have := affineCharacter_degreeOne K k
    infer_instance
  · exact affineCharacter_degreeTwo_specialization K k S nontriv
  · have := affineCharacter_higher K k n
    infer_instance

end DimensionGrowth.EndpointOrthogonality
