/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilGeometricPhaseTower

/-! Transfer of the middle rank in Deligne (8.10) from the Fermat
fibre using only finite local systems on the parameter open. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.InverseSystem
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


variable (ψ : AddChar k ℚ_[ℓ]) (nt : ψ ≠ 1) (p a : ℕ) [Fact p.Prime] [CharP k p]
  (card : Fintype.card k = p^a) (aux : ℓ ≠ p)
local notation "θ₀" => phaseResidueCharacter ℓ ψ 0
local notation "D" => fermatForm k (m+1) d
local notation "mid" => ((m+1 : ℕ) : ℤ)
local notation "V" G:arg j:arg => (compactSupportSheafCohomology (R) (π) jF (Alg k) j).obj
  (phaseLevelSheaf (R) (θ₀) B (site) z G)
local notation "T" G:arg => phasePerfectTower B k ℓ ψ (site) z G jF p a card aux
local notation "S" G:arg => LAdicSheaf.representationSheaf B (U) z (phaseRepresentation G ψ z)
  (phaseRepresentation_input G ψ z (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "H" G:arg j:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) ℓ (π) jF (Alg k) (S G) j
local notation "Fr" => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (U) ℓ (π) jF
  (Alg k) p a card (S F) (mid)
local instance : LocallyOfFiniteType (Spec.algebraMap k (Poly k (m+1))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
include nt card aux

/-- Local constancy modulo ℓ in the middle and its two neighbours
identifies the rational middle groups of the original and Fermat phases. -/
def rationalMiddleComparisonOfLisse (low : lisse (θ₀) ((mid)-1))
    (central : lisse (θ₀) (mid)) (high : lisse (θ₀) ((mid)+1)) :
    H F (mid) ≅ H (D) (mid) := by
  have aux' : ℓ ≠ ringChar k := (ringChar.eq k p).symm ▸ aux
  have nt₀ := phaseResidueCharacter_ne_one ℓ ψ 0 nt aux'
  let fibre (j : ℤ) (loc : lisse (θ₀) j) :=
    geometricComparisonOfLisse k m d (R) (θ₀) B x jc z jF F deg smooth tame j loc
  have zero (j : ℤ) (off : j ≠ (mid)) (loc : lisse (θ₀) j) : IsZero (V F j) :=
    residueConcentrationOfLisse k m d ℓ B x jc z jF F deg smooth tame (θ₀) nt₀ aux' j off loc
  let bottom (G : Poly k (m+1)) (j : ℤ) := phaseTowerResidueIso B k ℓ ψ (site) z G jF p a card aux j
  have left := zero ((mid)-1) (by omega) low
  have right := zero ((mid)+1) (by omega) high
  let c := integralTowerComparison ℓ (T F) (T (D)) (mid)
    (left.of_iso (bottom F _)) (right.of_iso (bottom F _))
    ((left.of_iso (fibre _ low).symm).of_iso (bottom (D) _))
    ((right.of_iso (fibre _ high).symm).of_iso (bottom (D) _))
    (bottom F _ ≪≫ fibre _ central ≪≫ (bottom (D) _).symm)
  let rat (G : Poly k (m+1)) := phaseTowerRationalIso B k ℓ ψ (site) z G jF p a card aux (mid)
  exact rat F ≪≫ (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mapIso c.some ≪≫ (rat (D)).symm

/-- The actual middle rank is the Fermat rank under the same three
finite-coefficient local constancy hypotheses. -/
theorem middleRankOfLisse (ι : ℚ_[ℓ] →+* ℂ) (low : lisse (θ₀) ((mid)-1))
    (central : lisse (θ₀) (mid)) (high : lisse (θ₀) ((mid)+1)) :
    Module.finrank ℚ_[ℓ] (H F (mid)) = d^(m+1) :=
  (rationalMiddleComparisonOfLisse k m d ℓ B x jc z jF F deg smooth tame ψ nt p a card aux low central high).toLinearEquiv.finrank_eq.trans
    (fermatSpace_middleRankWeight B k ℓ ψ p a card (m+1) z jF d aux nt tame ι).1

/-- The geometric inputs still needed for Deligne (8.4) are local
constancy of the residue direct images and the weight bound on the
original middle Frobenius. -/
theorem smoothPhaseEstimateOfLisseWeight (ι : ℚ_[ℓ] →+* ℂ) (loc : ∀ j : ℤ, lisse (θ₀) j)
    (weight : letI := (affineSpacePhase_middleFinite B k ℓ ψ p a card (m+1) z jF F aux).1
              ∀ w ∈ ((Fr).hom.charpoly.map ι).roots, ‖w‖ ≤ residueSize k^(((m+1:ℕ):ℝ)/2)) :
    SmoothPhaseEstimate F (ι.toMonoidHom.compAddChar ψ) := by
  apply smoothPhaseEstimate_of_geometricMiddle B k ℓ ψ p a card (m+1) z jF F aux ι _ _ weight
  · intro j off
    exact rationalConcentrationOfLisse k m d ℓ B x jc z jF F deg smooth tame ψ nt
      ((ringChar.eq k p).symm ▸ aux) j off (loc j)
  · rw [middleRankOfLisse k m d ℓ B x jc z jF F deg smooth tame ψ nt p a card aux ι (loc _) (loc _) (loc _),deg]
    simp

end DimensionGrowth.WeilDeformation
