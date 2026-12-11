/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineFieldCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineHigherDegrees
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveCoverDegree

/-! Compact cohomology of the standard closed-family affine line with arbitrary
finite-dimensional constant coefficients over a finite characteristic-two field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "U" => Spec (.of K[X])
local notation "j" => parameterLineChart K
local notation "T" => standardLineProjectiveCompactification K
local notation "f" => lineBase K
local instance (priority := 3000) : IsIntegral P := lineIntegral K
local instance (priority := 3000) : IsProper (f) := lineProper K
local instance (priority := 3000) : LocallyOfFiniteType (f) := (lineProper K).toLocallyOfFiniteType
private theorem compact_of_proper {X Y : Scheme} (p : X ⟶ Y) [IsProper p] [CompactSpace Y] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace p
local instance (priority := 3000) : CompactSpace P := compact_of_proper (f)
local instance (priority := 3000) : SmoothOfRelativeDimension 1 (f) := lineSmooth K

omit [IsAlgClosed K] [NeZero (2:K)] in
/-- Transporting the parameter compactification from D=1 exposes precisely the
standard projective chart on the polynomial affine line. -/
theorem standardLineProjective_chart :
    (T).j = (j) := by
  let A := Localization.Away (1 : K[X])
  let e := (IsLocalization.atOne K[X] A).symm
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  have left : s ≫ parameterInclusion (1 : K[X]) = 𝟙 _ := by
    rw [parameterInclusion, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  change s ≫ parameterInclusion _ ≫ (j) = (j)
  rw [← Category.assoc,left,Category.id_comp]

private def boundary : Option Empty ≃ {x : P // x ∉ Set.range (j)} := by
  letI : Unique {x : P // x ∉ Set.range (j)} :=
    ⟨⟨⟨parameterInfinity K,(notMem_parameterLineChart_iff K _).mpr rfl⟩⟩,
      fun x ↦ Subtype.ext ((notMem_parameterLineChart_iff K _).mp x.property)⟩
  exact Equiv.ofUnique _ _

private theorem modTwo_off (d : ℕ) (off : d ≠ 2) :
    Subsingleton (compactCohomology (j) (constantModTwoModule U) d) := by
  have : Finite {x : P // x ∉ Set.range (j)} := Finite.of_equiv _ (boundary K)
  rcases d with _ | _ | _ | n
  · let dense := (j).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace
    exact compactDegreeZero (j)
      ⟨parameterInfinity K,dense _,(notMem_parameterLineChart_iff K _).mpr rfl⟩
      (constantModTwoModule U) («P» :=fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
  · exact (projectiveLine_compactFirst_coordinates K (j) (boundary K)).injective.subsingleton
  · contradiction
  · let z := ((Sheaf.functorH.{0} (P).smallEtaleTopology (n+3)).mapIso
      (etaleModTwoRootsIso P (twoUnit_of_base (f)))).addCommGroupIsoToAddEquiv
    have h := geometricCurve_roots_H_ge_three (f) (lineDimension K) 2 (by decide)
      (twoUnit_of_base (f)) n
    let e := AddEquiv.ofBijective (Sheaf.H.map (compactModTwoInclusion (j)) (n+3))
      (compactConstantCohomology_finiteBoundary (j) (f) _ (n+1))
    exact ⟨fun x y ↦ (e.trans z).injective (h.elim _ _)⟩

private theorem modTwo_model_off (a : U ⟶ P) [IsOpenImmersion a] (eq : a = (j)) (d : ℕ) (off : d ≠ 2) :
    Subsingleton (compactCohomology a (constantModTwoModule U) d) := by
  subst a
  exact modTwo_off K d off

variable (Λ : Type) [Field Λ] [Finite Λ] [CharP Λ 2]
variable (N : ModuleCat.{0} Λ) [Module.Finite Λ N]
local notation "L" V:arg => (constantSheaf (U).smallEtaleTopology (ModuleCat.{0} Λ)).obj V

/-- The compact cohomology of a finite-dimensional coefficient module is the
finite product of its coordinates in a basis over the coefficient field. -/
def closedLineConstant_coordinates (d : ℕ) :
    compactCohomology (T).j (L N) d ≃+ (Fin (Module.finrank Λ N) →
      compactCohomology (T).j (L (ModuleCat.of Λ Λ)) d) := by
  let F := constantCompacts (T).j Λ d
  let b := (Module.finBasis Λ N).equivFun
  letI : (extensionByZero (T).j Λ).IsLeftAdjoint := (extensionByZeroAdjunction (T).j).isLeftAdjoint
  letI : PreservesBinaryBiproducts (extensionByZero (T).j Λ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : (extensionByZero (T).j Λ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : F.Additive := inferInstanceAs (constantCompacts (T).j Λ d).Additive
  let v (_ : Fin (Module.finrank Λ N)) := ModuleCat.of Λ Λ
  exact (F.mapIso b.toModuleIso ≪≫ cohomologyProduct F v).addCommGroupIsoToAddEquiv

/-- Compact cohomology of the closed-family free line vanishes away from
degree two, including for a general finite-dimensional coefficient module. -/
theorem closedLineConstant_compact_off (d : ℕ) (off : d ≠ 2) :
    Subsingleton (compactCohomology (T).j (L N) d) := by
  let : Algebra (ZMod 2) Λ := ZMod.algebra _ _
  have : Subsingleton (compactCohomology (T).j (constantModTwoModule U) d) :=
    modTwo_model_off K (T).j (standardLineProjective_chart K) d off
  have : Subsingleton (compactCohomology (T).j (L (ModuleCat.of Λ Λ)) d) :=
    (compactBinaryFieldCoordinates (T).j Λ d).injective.subsingleton
  exact (closedLineConstant_coordinates K Λ N d).injective.subsingleton

/-- In degree two the geometric compact group has the additive coordinates
of the original coefficient module. -/
@[no_expose] def closedLineConstant_compact_top :
    compactCohomology (T).j (L N) 2 ≃+ N := by
  have : Finite {x : P // x ∉ Set.range (T).j} := by
    rw [standardLineProjective_chart]
    exact Finite.of_equiv _ (boundary K)
  let e := geometricCurve_compactBinaryFieldDegree (f) (lineDimension K) (T).j Λ
  exact (closedLineConstant_coordinates K Λ N 2).trans
    ((AddEquiv.piCongrRight fun _ ↦ e).trans (Module.finBasis Λ N).equivFun.toAddEquiv.symm)

end DimensionGrowth.EndpointOrthogonality
