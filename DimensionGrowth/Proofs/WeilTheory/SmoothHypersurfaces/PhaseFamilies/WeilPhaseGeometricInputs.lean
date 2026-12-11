/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilDeformationMiddleRank
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilCharacterCoefficientField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.LimitCategory.ModuleRingEquiv
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-! Deligne's geometric inputs for a given complex exponential sum.
The site, geometric basepoints and compactifications are supplied here. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def parameterSite : BigEtaleSite.{0} := BigEtaleSite.ofSet (∅ : Set Scheme.{0})
local notation "B₀" => parameterSite
local instance (ℓ n : ℕ) (S T : (B₀).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B₀) g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology (B₀) S.obj S.property) (SmallEtale.topology (B₀) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance (ℓ n : ℕ) (T : (B₀).Scheme) (V : SmallEtale (B₀) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B₀) T.obj T.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _
local instance (ℓ n : ℕ) (T : (B₀).Scheme) :
    HasWeakSheafify (SmallEtale.topology (B₀) T.obj T.property)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))) := by infer_instance

def parameterBasepoint {A : Type} [CommRing A] (k : Type) [Field k] (v : A →+* k) :
    GeometricPoint (Spec (.of A)) where
  residueField := Alg k
  hom := Spec.map (CommRingCat.ofHom ((algebraMap k (Alg k)).comp v))

def affineCompactification (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    CompactificationOf (Over.mk (Spec.algebraMap R (Poly R n))) := by
  have : LocallyOfFiniteType (Spec.algebraMap R (Poly R n)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact IsCofiltered.nonempty.some

variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "A" => Poly k (m+1)
local notation "R" => CoeffRing k (m+1) (d+1)
local notation "x" => parameterBasepoint k ((eval (fun _ : AffineTerms (m+1) (d+1) ↦ (0:k))).comp
  (eval (fun _ : Fin (m+1) ↦ (0:R))))
local notation "z" => parameterBasepoint k (eval (fun _ : Fin (m+1) ↦ (0:k)))
local notation "jc" => affineCompactification (R) (m+1)
local notation "jf" => affineCompactification k (m+1)
local notation "U" => (B₀).obj (Spec (.of (A))) (schemeSizeBelow_spec_mvPolynomial k (B₀) (Fin (m+1)))
local notation "π" => Spec.algebraMap k (A)
local instance : LocallyOfFiniteType (Spec.algebraMap k (Poly k (m+1))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] (θ : AddChar k ℚ_[ℓ])
/-- Finite local constancy on the smooth parameter open for the given
residue character. This condition concerns the whole polynomial family. -/
def residueFamilyLisse : Prop :=
  ∀ i : ℤ, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ^(0+1)))
    (parameterOpen k m d).toScheme.smallEtaleTopology
    (openCompactImage k m d _ (phaseResidueCharacter ℓ θ 0) (B₀) (x) (jc) i)

local notation "a" => (FiniteField.card k (ringChar k)).choose
local notation "card" => (FiniteField.card k (ringChar k)).choose_spec.2
local notation "S" F:arg => LAdicSheaf.representationSheaf (B₀) (U) (z) (phaseRepresentation F θ (z))
  (phaseRepresentation_input F θ (z) (fun _ : Unit ↦ 1) (ringChar k)).1

/-- The weight bound on the middle compact group of the original polynomial,
at the specified embedding of its coefficient field. -/
def originalMiddleWeight (aux : ℓ ≠ ringChar k) (ι : ℚ_[ℓ] →+* ℂ) (F : A) : Prop :=
  letI := (affineSpacePhase_middleFinite (B₀) k ℓ θ (ringChar k) (a) (card) (m+1) (z) (jf) F aux).1
  let Fr := LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (B₀) (U) ℓ (π) (jf) (Alg k)
    (ringChar k) (a) (card) (S F) ((m+1:ℕ):ℤ)
  ∀ w ∈ (Fr.hom.charpoly.map ι).roots, ‖w‖ ≤ residueSize k^(((m+1:ℕ):ℝ)/2)

/-- For a given complex character one compatible coefficient realization
with the two geometric properties suffices. -/
def phaseGeometricInputs (F : A) (ψ : AddChar k ℂ) : Prop :=
  ∃ ℓ : ℕ, ∃ pr : Fact ℓ.Prime, letI := pr
    ∃ (aux : ℓ ≠ ringChar k) (ι : ℚ_[ℓ] →+* ℂ) (θ : AddChar k ℚ_[ℓ]),
      ι.toMonoidHom.compAddChar θ = ψ ∧ residueFamilyLisse k m d ℓ θ ∧ originalMiddleWeight k m ℓ θ aux ι F

theorem estimateOfPhaseGeometry (F : A) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (deg : F.totalDegree = d+1)
    (smooth : singularCone (atInfinity F) ⊆ {0}) (tame : ((d+1:ℕ):k) ≠ 0)
    (h : phaseGeometricInputs k m d F ψ) : SmoothPhaseEstimate F ψ := by
  obtain ⟨ℓ,pr,aux,ι,θ,eq,loc,weight⟩ := h
  let := pr
  have nt' : θ ≠ 1 := by rintro rfl; apply nt; ext; simp [←eq]
  rw [←eq]
  exact smoothPhaseEstimateOfLisseWeight k m d ℓ (B₀) (x) (jc) (z) (jf) F deg smooth tame
    θ nt' (ringChar k) (a) (card) aux ι loc weight

end DimensionGrowth.WeilDeformation
