/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteFreeSpaceShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChosenCompactification
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveBaseChange

/-! The closed-incidence shift on prescribed compactifications of the
initial phase and the residual phase, using all the original reductions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2))
local notation "Ω" => Alg k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "A" => chartRing (Z)
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "π" => freeChartProjection (Z) f
local notation "Λ" => Integral k
local notation "H" a:arg d:arg => fourierCompactModuleFunctor a (Λ) d
local notation "levels" => fourierIntegralLevelDiagram (k := k) (P)
local notation "residual" => fourierIntegralLevelDiagram (k := k) (r)

/-- The two marked models may be fixed independently. Finite projective-line
coordinates and successive proper two-chart maps suffice on both sides. -/
theorem closedIncidence_chosenTowerShift [Nontrivial (A)] [NeZero (2 : Ω)] :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (A))) (M : TauCeti.Compactification ((π) ≫ Spec.algebraMap Ω (A))),
      CompactModelTower Ω C.p → CompactModelTower Ω M.p →
      (∀ d < 2*f, IsZero ((levels) ⋙ H M.j d)) ∧
        ∀ q : ℕ, Nonempty ((levels) ⋙ H M.j (2*f+q) ≅ (residual) ⋙ H C.j q) := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  intro C M hC hM
  obtain ⟨N,cert,low,shift⟩ := E.closedIncidence_absoluteCompactShift h l D C
  let F := levels
  let e (d : ℕ) := (towerModels_compactGroups M.p M.j F (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) (P) z.unop⟩) N.p N.j
    (M.obj.ι_π.trans N.obj.ι_π.symm) hM (cert hC) d).some
  exact ⟨fun d hd ↦ (low d hd).of_iso (e d),fun q ↦ ⟨e _ ≪≫ (shift q).some⟩⟩

/-- Under field-extension invariance for proper curves (Stacks 0A59), the
two prescribed compactifications may be arbitrary. -/
theorem closedIncidence_chosenShift_of_curveBaseChange [Nontrivial (A)] [NeZero (2 : Ω)]
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0}) :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (A))) (M : TauCeti.Compactification ((π) ≫ Spec.algebraMap Ω (A))),
      (∀ d < 2*f, IsZero ((levels) ⋙ H M.j d)) ∧
        ∀ q : ℕ, Nonempty ((levels) ⋙ H M.j (2*f+q) ≅ (residual) ⋙ H C.j q) := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  intro C M
  obtain ⟨N,_,low,shift⟩ := E.closedIncidence_absoluteCompactShift h l D C
  let F := levels
  let e (d : ℕ) := (compactModels_of_baseChange M N F (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) (P) z.unop⟩) (fun p _ ↦ properBaseChange_of_curves curves p)
    (fun p _ ↦ properBaseChange_of_curves curves p) d).some
  exact ⟨fun d hd ↦ (low d hd).of_iso (e d),fun q ↦ ⟨e _ ≪≫ (shift q).some⟩⟩

end DimensionGrowth.Endpoint
