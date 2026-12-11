/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.SeparatedPhaseMiddleCohomology
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseAdicCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing

/-! From residue-field concentration to concentration of the specific
rational Artin–Schreier representation on affine space in Deligne (8.10). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier CategoryTheory.LAdicTower
namespace DimensionGrowth.PhasePair
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (k : Type) [Field k] [Fintype k]
  (ℓ : ℕ) [Fact ℓ.Prime]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]

variable (ψ : AddChar k ℚ_[ℓ]) {A : Type} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  [ConnectedSpace (Spec (.of A))] (hA : B.Contains (Spec (.of A))) (x : GeometricPoint (Spec (.of A))) (F : A)
local notation "U" => B.obj (Spec (.of A)) hA
local notation "ρ" => phaseRepresentation F ψ x
local notation "cont" => (phaseRepresentation_input F ψ x (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "S" => LAdicSheaf.representationSheaf B (U) x (ρ) (cont)
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

/-- At every precision the actual representation tower has the finite
phase sheaf as coefficient, after restriction to the integral ring. -/
def phaseAdicTowerLevelIso (n : ℕ) :
    (LAdicSheaf.padicTower B (U) ℓ (S)).obj (op n) ≅
      (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n+1)) (U).obj).obj
        (phaseLevelSheaf (ZMod (ℓ^(n+1))) (phaseResidueCharacter ℓ ψ n) B hA x F) :=
  padicTowerRepresentationLAdicSheafIso B (U) x (integralModel (ρ) (cont)) (continuous_integralModel (ρ) (cont)) n ≪≫
    (etaleModuleRestrictScalars (PadicInt.toZModPow (p := ℓ) (n+1)) (U).obj).mapIso
      ((lisseEtaleSheaf B (U) x _).mapIso (phaseRepresentationLevelIso ℓ ψ F x n))

variable (jc : CompactificationOf (Over.mk (Spec.algebraMap k A))) (i : ℤ)
local notation "π" => Spec.algebraMap k A
local notation "K" => AlgebraicClosure k
local notation "L₀" => phaseLevelSheaf (ZMod (ℓ^(0+1))) (phaseResidueCharacter ℓ ψ 0) B hA x F

/-- Vanishing in a fixed degree at level zero suffices for vanishing
at every level of the integral representation tower. -/
theorem phaseAdicTower_zero_of_residue (h : IsZero ((compactSupportSheafCohomology (ZMod (ℓ^(0+1))) (π) jc (K) i).obj (L₀)))
    (n : ℕ) : IsZero ((LAdicSheaf.geometricCompactlySupportedCohomologySystem B (U) ℓ (π) jc (K) (S) i).obj (op n)) := by
  let hF := powExact_etaleLevel_representationLAdicSheaf B (U) x (integralModel (ρ) (cont)) (continuous_integralModel (ρ) (cont))
  let red := PadicInt.toZModPow (p := ℓ) (0+1)
  have hz := ((ModuleCat.restrictScalars.{1} red).map_isZero h).of_iso
    (compactSupportSheafCohomologyRestrictScalarsIso red (π) jc (K) (L₀) i).symm
  let co := compactSupportSheafCohomology ℤ_[ℓ] (π) jc (K) i
  have bottom := hz.of_iso (co.mapIso (phaseAdicTowerLevelIso B k ℓ ψ hA x F 0))
  exact @LAdicSheaf.isZero_compactSupportSheafCohomology_padicTower B (U) ℓ adj shV shT _ _ (S) hF
    k _ _ (π) jc (K) _ _ i bottom n

theorem phaseRationalCompact_zero_of_residue (h : IsZero ((compactSupportSheafCohomology (ZMod (ℓ^(0+1))) (π) jc (K) i).obj (L₀))) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) ℓ (π) jc (K) (S) i) := by
  have integral : IsZero (LAdicSheaf.geometricCompactlySupportedCohomology B (U) ℓ (π) jc (K) (S) i) :=
    (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun n ↦
      (phaseAdicTower_zero_of_residue B k ℓ ψ hA x F jc i h n.unop).eq_of_tgt _ _)
  exact ModuleCat.subsingleton_of_isZero (Functor.map_isZero _ integral)

variable (m : ℕ) (z : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k))))
  (j : CompactificationOf (Over.mk (Spec.algebraMap k (MvPolynomial (Fin m) k))))
local notation "Sizem" => schemeSizeBelow_spec_mvPolynomial k B (Fin m)
local notation "Um" => B.obj (Spec (.of (MvPolynomial (Fin m) k))) (Sizem)
local notation "phase" t:arg => LAdicSheaf.representationSheaf B (Um) z (phaseRepresentation t ψ z)
  (phaseRepresentation_input t ψ z (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "H" t:arg q:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (Um) ℓ
  (Spec.algebraMap k (MvPolynomial (Fin m) k)) j (K) (phase t) q

/-- For separated phases of arbitrary tame positive degrees, the original
rational geometric compact cohomology vanishes outside the middle. -/
theorem separatedPhase_rationalMiddle (P : Fin m → k[X])
    (degree : ∀ a, 0 < (P a).natDegree ∧ ¬ringChar k ∣ (P a).natDegree)
    (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k) (q : ℤ) (off : q ≠ m) :
    Subsingleton (H (separatedPolynomial k P) q) := by
  exact phaseRationalCompact_zero_of_residue B k ℓ ψ (Sizem) z _ j q
    (separatedPhase_residueCohomology k ℓ B (phaseResidueCharacter ℓ ψ 0)
      (phaseResidueCharacter_ne_one ℓ ψ 0 nt aux) aux m P degree z j q off)

/-- The actual Fermat fibre, in every characteristic prime to d. -/
theorem fermatPhase_rationalMiddle (d : ℕ) (pos : 0 < d) (tame : ¬ringChar k ∣ d)
    (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k) (q : ℤ) (off : q ≠ m) :
    Subsingleton (H (∑ a : Fin m, (MvPolynomial.X a : MvPolynomial (Fin m) k)^d) q) := by
  simpa only [separatedPolynomial, map_pow, aeval_X] using
    separatedPhase_rationalMiddle B k ℓ ψ m z j (fun _ ↦ (X : k[X])^d)
      (fun _ ↦ by simpa only [natDegree_X_pow] using And.intro pos tame) nt aux q off

end DimensionGrowth.PhasePair
