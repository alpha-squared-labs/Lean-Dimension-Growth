/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilDeformationCompactFibres
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatGeometricFibre

/-! Comparing with the actual Fermat fibre at residue-field precision
suffices to obtain rational vanishing degree by degree in Deligne (8.10). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open DimensionGrowth.PhasePair
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m d ℓ : ℕ) [Fact ℓ.Prime] (B : BigEtaleSite.{0})
  (x : GeometricPoint (Spec (.of (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap (CoeffRing k (m+1) (d+1)) (Poly (CoeffRing k (m+1) (d+1)) (m+1)))))
  (z : GeometricPoint (Spec (.of (Poly k (m+1)))))
  (jF : CompactificationOf (Over.mk (Spec.algebraMap k (Poly k (m+1)))))
  (F : Poly k (m+1)) (deg : F.totalDegree = d+1) (smooth : singularCone (atInfinity F) ⊆ {0})
  (tame : ((d+1 : ℕ) : k) ≠ 0)
local notation "R" => ZMod (ℓ^(0+1))
local notation "site" => schemeSizeBelow_spec_mvPolynomial k B (Fin (m+1))
local notation "π" => Spec.algebraMap k (Poly k (m+1))
local notation "lisse" ψ₀:arg i:arg => Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
  (parameterOpen k m d).toScheme.smallEtaleTopology (openCompactImage k m d (R) ψ₀ B x jc i)
include deg smooth tame

/-- Residue-field vanishing of a smooth-leading-term polynomial follows
from local constancy of the compact direct image in this single degree. -/
theorem residueConcentrationOfLisse (ψ₀ : AddChar k (R)) (nt : ψ₀ ≠ 1) (aux : ℓ ≠ ringChar k)
    (i : ℤ) (off : i ≠ ↑(m+1 : ℕ)) (loc : lisse ψ₀ i) :
    IsZero ((compactSupportSheafCohomology (R) (π) jF (Alg k) i).obj
      (phaseLevelSheaf (R) ψ₀ B (site) z F)) := by
  let e := geometricComparisonOfLisse k m d (R) ψ₀ B x jc z jF F deg smooth tame i loc
  have primeTo : ¬ ringChar k ∣ d+1 := fun h ↦ tame ((CharP.cast_eq_zero_iff k (ringChar k) _).2 h)
  apply IsZero.of_iso _ e
  simpa only [separatedPolynomial, map_pow, Polynomial.aeval_X, fermatForm] using
    separatedPhase_residueCohomology k ℓ B ψ₀ nt aux (m+1) (fun _ ↦ (Polynomial.X : Polynomial k)^(d+1))
      (fun _ ↦ by simpa only [Polynomial.natDegree_X_pow] using And.intro (Nat.succ_pos d) primeTo) z jF i off

variable [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
local notation "U" => B.obj (Spec (.of (Poly k (m+1)))) (site)
local notation "phase" ψ:arg => LAdicSheaf.representationSheaf B (U) z (phaseRepresentation F ψ z)
  (phaseRepresentation_input F ψ z (fun _ : Unit ↦ 1) (ringChar k)).1

/-- A single residue-field local constancy condition gives vanishing for
the original rational geometric group, with no tower of chosen paths. -/
theorem rationalConcentrationOfLisse (ψ : AddChar k ℚ_[ℓ]) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k)
    (i : ℤ) (off : i ≠ ↑(m+1 : ℕ)) (loc : lisse (phaseResidueCharacter ℓ ψ 0) i) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) ℓ (π) jF (Alg k) (phase ψ) i) :=
  phaseRationalCompact_zero_of_residue B k ℓ ψ (site) z F jF i
    (residueConcentrationOfLisse k m d ℓ B x jc z jF F deg smooth tame (phaseResidueCharacter ℓ ψ 0)
      (phaseResidueCharacter_ne_one ℓ ψ 0 nt aux) aux i off loc)

end DimensionGrowth.WeilDeformation
