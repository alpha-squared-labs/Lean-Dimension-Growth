/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilWild
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameTwistCohomology
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! The residual top compact group in Katz, Corollary 14. The
representation being twisted is the actual generic direct-image stalk.
Excision allows arbitrary stalks at the omitted finite parameters. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct WithZero
namespace DimensionGrowth.Katz.ProjectivePencil
open AffineEtaleStalk EtaleSpecialization EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open DimensionGrowth.Fourier EllipticArtinSchreier ArtinSchreierInfinity KloostermanPolynomialCover
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
  {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ) {p : ℕ} [Fact p.Prime] [CharP k p]
variable (S : Type) [Field S] [Finite S] [CharP S 2]
local instance : Algebra ℤ_[2] S := ((ZMod.castHom (by decide : 2 ∣ 2) S).comp (PadicInt.toZMod (p := 2))).toAlgebra
local notation "L" => RatFunc K
local notation "E" => GenericPoint K
local notation "param" => Polynomial.eval₂RingHom (algebraMap k (L)) RatFunc.X
local notation "T" => ((directImageTower 2 P.projection i).obj (op 0))
local notation "ρ" => extendLattice S (stalkAction (Ω := E) (param) (T))

omit [Fintype k] [IsAlgClosed K] [Finite S] in
/-- Every positive upper group at a normalized place fixes the geometric
mod-two pencil stalk after extension to the given characteristic-two field. -/
theorem hasTrivialFiniteWildAction.residualUpper [NeZero (2 : E)] (h : P.hasTrivialFiniteWildAction p)
    (v : Valuation (L) ℤᵐ⁰) (nv : Function.Surjective v) (O : ValuationSubring (E))
    (above : O.comap (algebraMap (L) (E)) = v.valuationSubring) (t : ℝ) (pos : 0 < t) :
    upperAt (L) O t ≤ (ρ).ker := by
  have : CharP (L) p := charP_of_injective_algebraMap (algebraMap k (L)).injective p
  intro g hg
  change (stalkAction (Ω := E) (param) (T) g).baseChange S = 1
  rw [h (L) (E) (param) _ (upperAt_proP v nv O above pos) i 0 ⟨g,hg⟩,LinearMap.baseChange_one]

variable [NeZero (2 : K)] [NeZero (2 : GenericPoint K)] [Algebra (ZMod p) k]
variable {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "V" => S ⊗[ℤ_[2]] (((geometricPoint (Ω := E) (param)).sheafFiber (A := ModuleCat.{0} ℤ_[2])).obj (T))

/-- The lisse realization of the linearly twisted residual pencil stalk
has vanishing second compact cohomology on its original open curve. -/
theorem hasTrivialFiniteWildAction.residualCompactTwo [Finite (punctures K j)] (h : P.hasTrivialFiniteWildAction p)
    (ψ : AddChar k S) (nt : ψ ≠ 1) {z : E}
    (root : z^Fintype.card k-z = algebraMap (L) (E) (value (Polynomial.X : Polynomial K)))
    {τ : Representation S (GeometricGroup K) (V)} (A : GenericCurveLocalSystem K j τ)
    (twist : ∀ g v, τ g v = (ArtinSchreierTwist.character ψ root g : S) • (ρ) g v) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  obtain ⟨O,above⟩ := existsProlongation («E» := E) (infinity K).valuationSubring
  exact A.compactTwo_of_polynomialTwist ψ nt Polynomial.X (by simp) (by simp) root (ρ) twist O above
    (h.residualUpper P i S (infinity K) infinity_surjective O above)

/-- The same vanishing holds on the whole affine parameter line for any
extension of the specified lisse sheaf through the omitted finite points. -/
theorem hasTrivialFiniteWildAction.residualLineCompactTwo (h : P.hasTrivialFiniteWildAction p)
    (u : U ⟶ Spec (CommRingCat.of (Polynomial K))) [IsOpenImmersion u]
    [Finite {x : Spec (CommRingCat.of (Polynomial K)) // x ∉ Set.range u}]
    [Finite (punctures K (u ≫ parameterLineChart K))] (ψ : AddChar k S) (nt : ψ ≠ 1) {z : E}
    (root : z^Fintype.card k-z = algebraMap (L) (E) (value (Polynomial.X : Polynomial K)))
    {τ : Representation S (GeometricGroup K) (V)} (A : GenericCurveLocalSystem K (u ≫ parameterLineChart K) τ)
    (twist : ∀ g v, τ g v = (ArtinSchreierTwist.character ψ root g : S) • (ρ) g v)
    (F : Sheaf (Spec (CommRingCat.of (Polynomial K))).smallEtaleTopology (ModuleCat.{0} S))
    (e : (arithmeticPullback u (ModuleCat.{0} S)).obj F ≅ A.F) :
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) S 2).obj F) := by
  have := h.residualCompactTwo P i S (u ≫ parameterLineChart K) ψ nt root A twist
  let J := fourierCompactModuleFunctor (u ≫ parameterLineChart K) S 2
  have : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
  let eq := (compactCohomology_cofiniteInterior u (parameterLineChart K) (lineBase K) F 0).trans
    (J.mapIso e).toLinearEquiv.toAddEquiv
  exact eq.toEquiv.subsingleton

end DimensionGrowth.Katz.ProjectivePencil
