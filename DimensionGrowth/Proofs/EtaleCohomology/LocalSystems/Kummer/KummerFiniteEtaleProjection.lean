/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerPermutationSliceTensor
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverSmallAdjunction
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerTopCoefficientProjection
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSimultaneousValueTensor

/-! Coefficient projection for a finite étale sheet and application to
the quadratic cover on the original constructible parameter locus. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth
open ArtinSchreierTwist EtaleCompactSections EtaleBaseChange EtaleLinearHom EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KummerSign
variable {X : Scheme.{0}} (V : X.Etale) [IsFinite V.hom] (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "P" => (freeSections R X).obj V
local notation "J" => X.smallEtaleTopology
local notation "res" => (J).overPullback (M) V
local notation "pb" => arithmeticPullback V.hom (M)
local notation "pf" => push V.hom R
local notation "sh" => presheafToSheaf (J) (M)
local notation "raw" => sheafToPresheaf (J) (M) ⋙ tensorRight (P)

local instance : (etaleBaseChange V.hom).IsContinuous (J) V.left.smallEtaleTopology :=
  instIsContinuousEtaleEtaleBaseChangeSmallEtaleTopology V.hom

local instance : ((etaleBaseChange V.hom).sheafPushforwardContinuous (M) (J)
    V.left.smallEtaleTopology).IsRightAdjoint := etaleDirectImage_rightAdjoint V.hom (M)

/-- Tensor with the permutation sheaf of a finite étale cover computes
the direct image of restriction, naturally in arbitrary small module sheaves. -/
def finiteEtalePermutationTensorIso :
    tensorRight (coverPermutationSheaf R V) ≅ (pb) ⋙ (pf) := by
  let E := sliceSheafEquiv (M) V
  let c := coverDirectImage (M) V
  let toSlice : (pb) ⋙ (pf) ≅ (res) ⋙ c :=
    Functor.isoWhiskerRight (arithmeticPullbackOverIso (M) V) _ ≪≫
      Functor.isoWhiskerLeft ((res) ⋙ E.functor) (arithmeticDirectImageOverIso (M) V).symm ≪≫
      Functor.isoWhiskerLeft (res) (Functor.isoWhiskerRight E.unitIso.symm c)
  let forward : (pb) ⊣ (pf) := (etaleBaseChange V.hom).sheafAdjunctionContinuous (M) (J) V.left.smallEtaleTopology
  let reverse := finiteEtaleSmallDirectImageAdj V.hom R
  let e := (sheetTensorSliceAdjunction (R := R) V).leftAdjointUniq
    ((forward.comp reverse).ofNatIsoRight toSlice)
  let rawIso : (raw) ⋙ (sh) ≅ (sheafToPresheaf (J) (M) ⋙ (sh)) ⋙ tensorRight ((sh).obj (P)) :=
    NatIso.ofComponents (fun F ↦ (Functor.Monoidal.μIso (sh) F.obj (P)).symm)
      (fun f ↦ (Functor.OplaxMonoidal.δ_natural_left (sh) f.hom (P)).symm)
  exact (rawIso ≪≫ Functor.isoWhiskerRight (sheafificationNatIso (J) (M)).symm _).symm ≪≫ e

/-- The comparison is an isomorphism of the entire input diagram, so it
preserves its precision reductions before passing to the inverse limit. -/
def finiteEtalePermutationDiagramIso (D : ℕᵒᵖ ⥤ ModSheaf X R) :
    (tensorDiagram D).obj (coverPermutationSheaf R V) ≅
      (D ⋙ (pb)) ⋙ (pf) :=
  Functor.isoWhiskerLeft D (Deligne.coefficientTensorSheafIso (coverPermutationSheaf R V) ≪≫
    finiteEtalePermutationTensorIso V R)

/-- The square-root algebra is finite also over a trivial base ring. -/
def squareRootDiagramProjection {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
    (D : ℕᵒᵖ ⥤ AffineModules A R) :
    let π := Spec.algebraMap A (Cover u)
    (tensorDiagram D).obj (permutationSheaf u et R) ≅ (D ⋙ arithmeticPullback π (ModuleCat.{0} R)) ⋙ push π R := by
  let W := siteObject u et
  have mon : (equation u).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  let : Module.Finite A (Cover u) := mon.finite_adjoinRoot
  have : IsFinite W.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  exact finiteEtalePermutationDiagramIso W R D

end KummerSign

/-- On a fibre with a nontrivial quadratic unit, the original permutation
coefficient computes the ordinary compact module on the double cover in
every degree, with the original frequency and character. -/
theorem Twists.kummerPermutationCompactIso {k : Type} [Field k] [Fintype k] {p n m b c : ℕ}
    (T : Twists k p n m) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
    (size : T.size b) (cover : T.kummerCover.size c) (odd : ringChar k ≠ 2)
    (nt : ¬ ∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty (T.weightedPermutationCompactModule size z w odd ι ψ i nt ≅
      T.kummerCover.ordinaryPolynomialCompactModule cover z w odd ι ψ i) := by
  let U := polynomialConstructibleModel (T.domain z) (T.kummerUnitPolynomial z)
    ⟨b,T.baseFibre_complexity size z⟩ (inhabited_of_nontrivialUnit _ _ nt)
  exact T.kummerPermutationCompactIso_of_projection z w size cover odd nt
    (KummerSign.squareRootDiagramProjection _ _ (U.unitChartEtale odd (T.kummerUnitPolynomial_nonzero z size)) _) ι ψ i

/-- The triviality test is made once per geometric base fibre. The same
ordinary family then bounds all its weighted stalks at all frequencies. -/
theorem Twists.geometricRanks_kummerCoverAlternatives {k : Type} [Field k] [Fintype k]
    {p n m b : ℕ} (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p)
    (odd : ringChar k ≠ 2) (base : EtaleData) (ι : Coeff →+* ℂ) :
    let E := base.withGeometricRanks ι
    (∀ ψ w i, E.rank T.family ψ (Fin.append z w) i =
      E.rank T.withoutKummer.family ψ (Fin.append z w) i) ∨
    (∀ ψ w i, E.rank T.family ψ (Fin.append z w) i ≤
      E.rank T.kummerCover.family ψ (Fin.append z w) i) := by
  by_cases one : ∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1
  · exact Or.inl fun ψ w i ↦ T.geometricRanks_eq_withoutKummer size z w odd ι ψ i base one
  refine Or.inr fun ψ w i ↦ ?_
  obtain ⟨c,good⟩ := Twists.kummerCover_sizes b
  let cover := (good k p n m T size).2
  obtain ⟨e⟩ := T.kummerPermutationCompactIso z w size cover odd one ι ψ i
  have := T.kummerCover.ordinaryPolynomialCompactModule_finite cover z w odd ι ψ i
  have := Module.Finite.equiv e.symm.toLinearEquiv
  exact (T.geometricRanks_le_permutationCompact size z w odd ι ψ i one base).trans_eq
    (e.toLinearEquiv.finrank_eq.trans
      (T.kummerCover.geometricRanks_of_unit_onDomain cover z w odd ι ψ i base
        (fun x _ ↦ Twists.kummerUnitPolynomial_one z (F := T.kummerCover) rfl x)).symm)

/-- Compact Shapiro and finiteness for the actual quadratic permutation
module on every top-dimensional fibre tested in the eight-variable endpoint estimates. -/
theorem kummerTopCompactComparison (ι : Coeff →+* ℂ) : KummerTopCompactComparison ι :=
  kummerTopCompactComparison_of_coefficientProjection ι fun _ _ u et R _ D ↦
    ⟨KummerSign.squareRootDiagramProjection R u et D⟩

end DimensionGrowth
