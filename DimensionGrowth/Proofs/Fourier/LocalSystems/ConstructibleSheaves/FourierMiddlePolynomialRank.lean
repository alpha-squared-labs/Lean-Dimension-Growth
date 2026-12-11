/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleExtensionLine
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameTwistCohomology
import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! First compact rank of the ordinary middle extension of a polynomial
Artin–Schreier twist, with the boundary on the original projective line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MonoidalCategory
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover
attribute [local instance] Sheaf.monoidalCategory MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}} [IrreducibleSpace U]
    (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u]
local notation "v" => parameterLineChart K
local notation "ju" => u ≫ (v)
local instance : IsProper (lineBase K) := lineProper K
local instance : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K

/-- The actual rational section of the projective line at a missing point. -/
def polynomialPuncturePoint [Finite (punctures K (ju))] (x : punctures K (ju)) :
    Spec (.of K) ⟶ binaryProjectiveLine K := by
  let Z : Set (binaryProjectiveLine K) := (Set.range (ju))ᶜ
  have hZ : IsClosed Z := (ju).isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace (binaryProjectiveLine K) := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding hZ.isClosedEmbedding_subtypeVal
  have : Finite Z := inferInstanceAs (Finite (punctures K (ju)))
  have closed : IsClosed ({x.val} : Set (binaryProjectiveLine K)) := by
    simpa only [Set.image_singleton] using hZ.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := (x : Z)))
  exact pointOfClosedPoint (lineBase K) x.val closed

omit [IrreducibleSpace U] in
private theorem puncturePoint_apply [Finite (punctures K (ju))] (x : punctures K (ju)) :
    polynomialPuncturePoint u x default = x.val := by
  unfold polynomialPuncturePoint
  exact pointOfClosedPoint_apply ..

private instance [Finite (punctures K (ju))] (x : punctures K (ju)) :
    IsClosedImmersion (polynomialPuncturePoint u x) := by
  unfold polynomialPuncturePoint
  exact isClosedImmersion_of_comp_eq_id (lineBase K) _ (pointOfClosedPoint_comp ..)

variable {S : Type} [Field S]

/-- Sum of the ranks of the untwisted boundary stalks on the polynomial line. -/
def polynomialBoundaryRank [Fintype (punctures K (ju))]
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) : ℕ :=
  ∑ x : punctures K (ju), finrank S (((Scheme.pointSmallEtale (polynomialPuncturePoint u x)).sheafFiber
    (A := ModuleCat.{0} S)).obj ((extensionByZero (v) S).obj ((push u S).obj F)))

/-- First compact rank after filling the missing affine points. -/
def polynomialMiddleRank (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) : ℕ :=
  finrank S ((fourierCompactModuleFunctor (v) S 1).obj ((push u S).obj F))

variable [Finite S] [CharP S 2] {V : Type} [AddCommGroup V] [Module S V]
    {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {τ : Representation S (GeometricGroup K) V} (A : GenericCurveLocalSystem K j τ)

/-- Local cancellation for the sheaf realizing the generic representation. -/
theorem GenericCurveLocalSystem.firstRank_lineCorrection [Fintype (punctures K (ju))]
    (factor : u ≫ parameterLineChart K = j)
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (L : Sheaf (Spec (.of (Polynomial K))).smallEtaleTopology (ModuleCat.{0} S))
    (lL : L.IsLocallyConstantIn _ (fun E ↦ Nonempty (E ≅ ModuleCat.of S S)))
    (e : A.F ≅ F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj L) :
    finrank S ((fourierCompactModuleFunctor j S 1).obj A.F) =
      polynomialBoundaryRank u F + polynomialMiddleRank u A.F := by
  subst j
  have outer : ∃ x ∈ closure (Set.range (ju)), x ∉ Set.range (v) :=
    ⟨parameterInfinity K, (ju).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace (ju) _,
      (notMem_parameterLineChart_iff K _).mpr rfl⟩
  have dist : Function.Injective fun x : punctures K (ju) ↦ polynomialPuncturePoint u x default :=
    fun x y h ↦ Subtype.ext (by simpa only [puncturePoint_apply] using h)
  have bd (y : binaryProjectiveLine K) : y ∉ Set.range (ju) ↔ ∃ x, polynomialPuncturePoint u x default = y :=
    ⟨fun h ↦ ⟨⟨y,h⟩,puncturePoint_apply ..⟩, fun ⟨x,h⟩ ↦ by rw [puncturePoint_apply] at h; exact h ▸ x.property⟩
  have eq := middleExtension_firstRank (polynomialPuncturePoint u) u (v) outer A.F
    (Deligne.smallModule_locallyConstant_of_lift U S A.F _ (Iso.refl _) A.lisse) dist bd (A.compactFinite 1)
  apply eq.trans
  apply congrArg (· + polynomialMiddleRank u A.F)
  apply Finset.sum_congr rfl
  intro x _
  exact (((Scheme.pointSmallEtale (polynomialPuncturePoint u x)).sheafFiber (A := ModuleCat.{0} S)).mapIso
    ((extensionByZero (v) S).mapIso ((push u S).mapIso e)) ≪≫
    middleExtension_lineStalk u (v) F L lL (polynomialPuncturePoint u x)).toLinearEquiv.finrank_eq

/-- GOS on the punctured line computes the middle extension with the
untwisted boundary correction at all punctures, for the original
residual coefficient field and every positive prime-to-characteristic pole order. -/
theorem GenericCurveLocalSystem.middleRank_of_polynomialTwist [NeZero (2 : K)] [Fintype (punctures K (ju))] [Fintype (punctures K j)]
    (factor : u ≫ parameterLineChart K = j)
    {k : Type} [Field k] [Fintype k] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) (pos : 0 < P.natDegree) (cop : p.Coprime P.natDegree)
    {z : GenericPoint K} (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ : Representation S (GeometricGroup K) V) (twist : ∀ g x, τ g x = (character ψ root g : S) • ρ g x)
    (coord : punctures K j → Point K 2) (inf : punctures K j) (hinf : coord inf = kloostermanInfinity K)
    (O : punctures K j → ValuationSubring (GenericPoint K))
    (above : ∀ x, (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) =
      (FixedSquareEllipticOpen.parameterPlace (coord x)).valuationSubring)
    (tame : ∀ x, coord x = kloostermanInfinity K → ∀ t : ℝ, 0 < t → upperAt (RatFunc K) (O x) t ≤ ρ.ker)
    (gos : A.eulerPoincare O) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (iso : A.F ≅ F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj (characterSheaf P (finiteEtale_fibre k _ P).1 ψ)) :
    (polynomialBoundaryRank u F : ℝ) + (polynomialMiddleRank u A.F : ℝ) =
      (finrank S V : ℝ) * (Nat.card (punctures K j) - 2) +
        ∑ x : punctures K j, (if coord x = kloostermanInfinity K then (finrank S V : ℝ) * P.natDegree
          else (coefficientSwan (O x) ρ).toReal) := by
  let L := characterSheaf P (finiteEtale_fibre k _ P).1 ψ
  have eq := A.firstRank_lineCorrection u factor F L (characterSheaf_isLocallyLine P _ ψ) iso
  have re := congrArg (fun n : ℕ ↦ (n : ℝ)) eq
  push_cast at re
  exact re.symm.trans (A.firstRank_of_polynomialTwist ψ nt P pos cop root ρ twist coord inf hinf O above tame gos)

end DimensionGrowth.Fourier
