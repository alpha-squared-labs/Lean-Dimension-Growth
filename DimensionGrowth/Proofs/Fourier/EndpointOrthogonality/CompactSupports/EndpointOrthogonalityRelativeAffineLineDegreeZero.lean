/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeFibreSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactDegreeZero
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero

/-! Degree-zero compact integration on a line over any parameter ring. It suffices
that the interior coefficients are locally constant. No smoothness or reducedness
of the parameter scheme and no comparison-isomorphism hypothesis is needed. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "π" W:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : W →+* Polynomial W))

private theorem polynomialLine_not_proper (K : Type) [Field K] : ¬ IsProper (π K) := by
  intro proper
  have : IsProper (parameterLineChart K ≫ lineBase K) := (chart_over K) ▸ proper
  have := lineProper K
  have := lineIntegral K
  have : IsProper (parameterLineChart K) := IsProper.of_comp (parameterLineChart K) (lineBase K)
  have dense := (parameterLineChart K).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace
  have full := (parameterLineChart K).isClosedMap.isClosed_range.closure_eq.symm.trans dense.closure_eq
  exact (notMem_parameterLineChart_iff K _).mpr rfl (full ▸ Set.mem_univ _)

variable (K : Type) [CommRing K] (T : TauCeti.Compactification (π K))
  {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
variable (F : Sheaf (Spec (.of (Polynomial K))).smallEtaleTopology (ModuleCat.{0} Λ))

/-- Over an arbitrary parameter ring the ordinary compact direct image of a locally
constant module sheaf on its affine line is zero, for every chosen compactification. -/
theorem affineLine_compactPush_zero {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P) :
    IsZero ((EtaleBaseChange.push T.p Λ).obj ((extensionByZero T.j Λ).obj F)) := by
  apply directImage_zero_of_geometricSections
  intro Ω field sep s
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let : Algebra K Ω := φ.hom.toAlgebra
  let W := standardLineBaseCompactification K Ω T
  let a := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.hom))
  let G := (arithmeticPullback a M).obj F
  have lisse' : G.IsLocallyConstantIn _ P := arithmeticPullback_locallyConstant M a F lisse
  have : PreirreducibleSpace (Spec (.of (Polynomial Ω))) :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (Polynomial Ω)))
  have z := extensionByZero_globalSections_isZero W.j
    (exists_boundary_specialization W (polynomialLine_not_proper Ω)) G lisse'
  let e := (extensionByZeroArithmeticIso (standardLineOpenCartesian K Ω T) Λ).app F
  exact z.of_iso (((sheafSections W.Xbar.smallEtaleTopology M).obj (op (baseObject W.Xbar))).mapIso e)

/-- The degree-zero higher compact image of any lisse line coefficient vanishes. -/
theorem affineLine_relativeCompactDegreeZero {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P) :
    IsZero (((EtaleBaseChange.push T.p Λ).rightDerived 0).obj ((extensionByZero T.j Λ).obj F)) := by
  have := etaleDirectImage_rightAdjoint T.p M
  exact (affineLine_compactPush_zero K T F lisse).of_iso ((EtaleBaseChange.push T.p Λ).rightDerivedZeroIsoSelf.app _)

variable {k : Type} [Field k] [Fintype k] [Algebra k K] [Nontrivial K]
  (ψ : AddChar k Λ)

/-- The normalized Artin–Schreier line has zero degree-zero compact higher direct
image on every parameter scheme of the form Spec K, including the pivot chart rings. -/
theorem standardLine_relativeDegreeZero :
    IsZero (((EtaleBaseChange.push T.p Λ).rightDerived 0).obj ((extensionByZero T.j Λ).obj
      (characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial K) Polynomial.X).1 ψ))) :=
  affineLine_relativeCompactDegreeZero K T _ (characterSheaf_isLocallyConstant _ _ ψ)

/-- In degree zero the canonical standard-line base change morphism is an
isomorphism for every parameter algebra over K. -/
theorem standardLineHigherComparison_degreeZero (S : Type) [CommRing S] [Nontrivial S]
    [Algebra K S] [Algebra k S] [IsScalarTower k K S] :
    IsIso (standardLineHigherComparison K S T ψ 0) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K S))
  have src := (arithmeticPullback g M).map_isZero (standardLine_relativeDegreeZero K T ψ)
  have tgt := standardLine_relativeDegreeZero S (standardLineBaseCompactification K S T) ψ
  exact ⟨⟨0, src.eq_of_src _ _, tgt.eq_of_src _ _⟩⟩

end DimensionGrowth.EndpointOrthogonality
