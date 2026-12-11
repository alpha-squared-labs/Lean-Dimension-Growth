/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzSingleBranchDegree
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyCover
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology
public import StacksFrontier.AlgebraicGeometry.Curves.SeparableClosedPoint
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ExtendedEtale.PointwiseEtale
import StacksFrontier.AlgebraicGeometry.Properties.ConnectedNormalIsIntegral
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible

/-! The smooth proper model over the projective line of the regular
monodromy cover of each cyclic row. Its degree is computed on the same
principal open on which the sheaf is locally constant. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open EllipticArtinSchreier DimensionGrowth.Fourier
open scoped IntermediateField
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem quasiSeparated_open {U S : Scheme.{0}} (j : U ⟶ S) [IsOpenImmersion j] : QuasiSeparated j := by
  have : Mono j := IsOpenImmersion.mono j
  have : IsIso (pullback.diagonal j) := inferInstance
  exact ⟨MorphismProperty.of_isIso (@QuasiCompact) _⟩

variable {K : Type} [Field K] [IsAlgClosed K] {D : Polynomial K}
local notation "P" => binaryProjectiveLine K
local notation "c" => parameterCompactification K D
local instance : IsIntegral (P) := lineIntegral K
local instance : IsProper (lineBase K) := lineProper K
local instance : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
local instance : Smooth (lineBase K) := SmoothOfRelativeDimension.smooth 1 _
local instance : IsCurve K (lineBase K) := { topologicalKrullDim_eq_one := lineDimension K }
variable {V : Scheme.{0}} (h : V ⟶ parameterOpen D)
local notation "v" => (h) ≫ (c).j
local notation "N" => (v).normalization
local notation "bar" => (v).fromNormalization
local notation "incl" => (v).toNormalization

/-- The compactified map, with the original open cover specified by a
cartesian square, and with its function-field degree fixed. -/
structure RowCoverCompletion (r : ℕ) where
  carrier : Scheme.{0}
  projection : carrier ⟶ P
  inclusion : V ⟶ carrier
  square : IsPullback inclusion (h) projection (c).j
  [finite : IsFinite projection]
  [curve : IsCurve K (projection ≫ lineBase K)]
  [smooth : Smooth (projection ≫ lineBase K)]
  [dominant : IsDominant projection]
  [rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank projection r]
  degree : degreeOver projection = r
  overOpen : ∀ x, projection x ∈ Set.range (c).j → EtaleAt projection x

/-- Complete a connected finite étale cover of the principal open by
relative normalization. The local degree on the open is also the
degree of the morphism of complete curves. -/
theorem rowCoverCompletion_nonempty [NeZero (2 : K)] [IsFinite h] [Etale h] [ConnectedSpace V] (r : ℕ)
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (h) r) :
    Nonempty (RowCoverCompletion h r) := by
  have := parameterStructure_smoothCurve D
  have : Smooth (parameterStructure D) := SmoothOfRelativeDimension.smooth 1 _
  have : IsOpenImmersion (c).j := inferInstance
  have : QuasiCompact (c).j := inferInstance
  have jsep := quasiSeparated_open (c).j
  have : Smooth h := inferInstance
  have : Flat h := inferInstance
  have : LocallyOfFinitePresentation h := inferInstance
  have : UniversallyOpen h := UniversallyOpen.of_flat h
  have : QuasiSeparated (v) := MorphismProperty.comp_mem (@QuasiSeparated) h (c).j inferInstance jsep
  have : QuasiCompact (v) := MorphismProperty.comp_mem (@QuasiCompact) h (c).j inferInstance inferInstance
  have : UniversallyOpen (v) := MorphismProperty.comp_mem (@UniversallyOpen) h (c).j inferInstance inferInstance
  have : IsIntegral (c).Xbar := lineIntegral K
  have pSmooth : Smooth ((h) ≫ parameterStructure D) := inferInstance
  have : IsNormal V := isNormal_of_smooth_over_field ((h) ≫ parameterStructure D)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian ((h) ≫ parameterStructure D)
  have : IsIntegral V := isIntegral_of_isNormal_of_connectedSpace _
  have : IsDominant (v) := (v).isDominant_of_isOpenMap (v).isOpenMap
  have : IsFinite (bar) := parameterCover_normalization_finite K D (h)
  have : IsIntegral (N) := inferInstanceAs (IsIntegral (Scheme.Hom.normalization (X := V) (v)))
  have : IsDominant ((incl) ≫ (bar)) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have : IsDominant (bar) := IsDominant.of_comp (incl) (bar)
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D (h)
  have : SmoothOfRelativeDimension 1 ((bar) ≫ lineBase K) := sm
  have : Smooth ((bar) ≫ lineBase K) := SmoothOfRelativeDimension.smooth 1 _
  have : IsCurve K ((bar) ≫ lineBase K) := { topologicalKrullDim_eq_one := dim }
  have : IsNormal (P) := isNormal_of_smooth_over_field (lineBase K)
  have square := finiteCoverNormalization_isPullback (h) (c).j
  have sur : Surjective (bar) := surjective_of_isDominant_of_isClosed_range _ (bar).isClosedMap.isClosed_range
  have nonconstant : ¬ ∃ y : P, ∀ x : N, (bar).base x = y := by
    rintro ⟨y,hy⟩
    have all (z : P) : z = y := by
      obtain ⟨x,rfl⟩ := (bar).surjective z
      exact hy x
    have : Subsingleton (P : Type) := ⟨fun x z ↦ (all x).trans (all z).symm⟩
    have zero := topologicalKrullDim_eq_zero_of_nonempty_subsingleton (Z := (P : Type))
    rw [lineDimension K] at zero
    exact one_ne_zero zero
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (bar) (degreeOver (bar)) :=
    isFiniteLocallyFreeOfRank_degreeOver_of_not_constant ((bar) ≫ lineBase K) (lineBase K) (bar) rfl
      nonconstant
  have onOpen : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (h) (degreeOver (bar)) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback square
  let z := (h) (genericPoint V)
  have degrees := ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (h) _).mp onOpen z).symm.trans
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (h) r).mp rank z)
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (bar) r := degrees ▸ ‹Stacks.Morphisms.IsFiniteLocallyFreeOfRank (bar) (degreeOver (bar))›
  refine ⟨⟨_,bar,incl,square,degrees,?_⟩⟩
  intro x hx
  obtain ⟨z,rfl⟩ := not_not.mp (fun hn ↦ (finiteCoverNormalization_boundary (h) (c).j x).mp hn hx)
  have : IsOpenImmersion (incl) := finiteCoverNormalization_open (h) (c).j
  apply Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp (incl)
  rw [Scheme.Hom.toNormalization_fromNormalization]
  exact (etale_iff_forall_etaleAt _).mp inferInstance z

namespace RowCoverCompletion
variable {h} {r : ℕ} (C : RowCoverCompletion h r)
attribute [local instance] finite curve smooth dominant rank
local notation "p" => C.projection
local notation "∞ₚ" => (infinityClosedPoint K).val

/-- The structure map from the field gives all regular functions on the completed row curve. -/
theorem constants_isIso :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ ((p) ≫ lineBase K).appTop) := by
  let α := (Scheme.ΓSpecIso (.of K)).inv ≫ ((p) ≫ lineBase K).appTop
  let : Algebra K Γ(C.carrier, ⊤) := α.hom.toAlgebra
  exact (ConcreteCategory.isIso_iff_bijective α).mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_globalSections_eq_one K ((p) ≫ lineBase K)))

omit [IsAlgClosed K] in
/-- The chosen binary parameter line has genus zero for its specified structure map. -/
theorem parameterLine_genus (K : Type) [Field K] : genus (lineBase K) = 0 := by
  let π := Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K 1
  have eq : π = lineBase K := by
    refine congrArg (fun φ ↦ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫ Spec.map φ) ?_
    refine CommRingCat.hom_ext (RingHom.ext fun t ↦ Subtype.ext ?_)
    change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.C t)) 0 :
      MvPolynomial (Fin 2) K) = MvPolynomial.C t
    exact DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ t))
  rw [← eq]
  exact Stacks.Curves.genus_projToSpecCoeff_one K

omit [IsAlgClosed K] in
/-- A single point of the finite étale cover supplies a nonempty étale
open of the compact curve, hence a nonzero differential in the genus formula. -/
theorem differential_ne_zero [Nonempty V] :
    Scheme.Hom.relativeDifferentialsMap (p) (lineBase K) ((p) ≫ lineBase K)
      (𝟙 _) (by simp) ≠ 0 := by
  obtain ⟨z⟩ := ‹Nonempty V›
  have eq : (p) (C.inclusion z) = (c).j (h z) :=
    congrArg (fun u : V ⟶ P ↦ u z) C.square.w
  have et := C.overOpen (C.inclusion z) ⟨h z,eq.symm⟩
  obtain ⟨U,_,hz,het⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt (p) _ et
  have hgen : ∃ U : C.carrier.Opens, Nonempty U ∧ Etale (U.ι ≫ C.projection) := ⟨U,⟨⟨_,hz⟩⟩,het⟩
  exact ((genericallyEtale_tfae ((p) ≫ lineBase K) (lineBase K) (p) rfl).out 4 1).mp hgen

/-- Only finite points omitted by the common parameter open need an
étaleness check. At infinity the residue extension is automatically separable. -/
theorem differentDegree_lt (nz : D ≠ 0)
    (punctures : ∀ a ∈ D.roots, ∀ x, (p) x = parameterLineChart K (parameterClosedPoint K a) → EtaleAt (p) x)
    (tame : ∀ x, (p) x = ∞ₚ → ¬ ringChar ((P).residueField ((p) x)) ∣ curveLocalIndex (p) x) :
    (∑ᶠ x : {x : C.carrier // IsClosed ({x} : Set C.carrier)},
      letI : Algebra K (C.carrier.presheaf.stalk x.val) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ ((p) ≫ lineBase K).appTop ≫ C.carrier.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
      curveDifferentMultiplicity (p) x.val * Module.finrank K (IsLocalRing.ResidueField (C.carrier.presheaf.stalk x.val))) < r := by
  have : Surjective (p) := surjective_of_isDominant_of_isClosed_range _ (p).isClosedMap.isClosed_range
  obtain ⟨z,hz⟩ := (p).surjective ∞ₚ
  have : Nonempty ((p).fiber ∞ₚ) := ⟨((p).fiberHomeo ∞ₚ).symm ⟨z,hz⟩⟩
  have hy : IsClosed ({∞ₚ} : Set P) := (infinityClosedPoint K).property
  apply singleBranchDifferentDegree_lt ((p) ≫ lineBase K) (lineBase K) (p) rfl r ∞ₚ hy
  · intro x hx
    by_cases mem : (p) x ∈ Set.range (c).j
    · exact C.overOpen x mem
    · obtain ⟨a,ha⟩ := (boundaryOfRoot_bijective K D nz).surjective ⟨(p) x,mem⟩
      cases a with
      | none => exact (hx (congrArg Subtype.val ha).symm).elim
      | some a => exact punctures a.val a.property x (congrArg Subtype.val ha).symm
  · intro x hx
    refine ⟨?_,tame x hx⟩
    let y := (p) x
    have closed : IsClosed ({y} : Set P) := by
      change IsClosed ({(p) x} : Set P)
      rwa [hx]
    let : Algebra K ((P).presheaf.stalk y) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (lineBase K).appTop ≫ (P).presheaf.germ ⊤ y (by simp)).hom.toAlgebra
    have : IsAlgClosed ((P).residueField y) := IsAlgClosed.of_ringEquiv K _
      (RingEquiv.ofBijective _ (closedPointResidue_bijective (lineBase K) y closed))
    let := ((p).residueFieldMap x).hom.toAlgebra
    have : Module.Finite ((P).residueField y) (C.carrier.residueField x) :=
      (finrank_residueField_le_of_isFiniteLocallyFreeOfRank (p) r x).1
    change Algebra.IsSeparable ((P).residueField y) (C.carrier.residueField x)
    infer_instance

end RowCoverCompletion

section Principal
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of (Polynomial K))) [IsProper f]
local notation "D₀" => (properLine_towerPrincipalLisse f 2).choose
local notation "j₀" => (parameterCompactification K (D₀)).j
local instance : IsDomain (Localization.Away (D₀)) :=
  Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1

/-- The actual regular Galois set of each row has a smooth proper curve
model of degree equal to the degree of its exact monodromy field. -/
theorem exists_cyclicRowProperCover [NeZero (2 : K)] (m q : ℕ) :
    let E := cyclicRowMonodromyField f m q
    ∃ (Y : FiniteEtaleOver (parameterOpen (D₀)))
      (e : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K (j₀))).obj Y ≃ Gal(E/RatFunc K)),
      ConnectedSpace Y.left ∧ Nonempty (RowCoverCompletion Y.hom (Module.finrank (RatFunc K) E)) ∧
      ∀ (σ : GeometricGroup K) y, e (curveGenericMonodromy K (j₀) σ • y) = AlgEquiv.restrictNormalHom E σ * e y := by
  obtain ⟨Y,e,conn,rank,action⟩ := exists_cyclicRowMonodromyCover f m q
  have : IsFinite Y.hom := Y.prop.1
  have : Etale Y.hom := Y.prop.2
  exact ⟨Y,e,conn,rowCoverCompletion_nonempty (V := Y.left) Y.hom _ rank,action⟩
end Principal
end DimensionGrowth.Katz
