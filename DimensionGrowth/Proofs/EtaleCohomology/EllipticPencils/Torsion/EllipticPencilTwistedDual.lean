/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactification
public import TauCeti.CategoryTheory.Sites.CoverLifting
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.CategoryTheory.Sites.Adjunction

/-! Coefficient extension, the finite-level dual with the original additive
character, and its compactly supported degree-zero cohomology. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  ArtinSchreierTwist.sliceLocallyBijective

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L]

/-- Tensoring a two-vector basis gives a two-vector basis after extension of scalars. -/
theorem extendScalars_hasRankTwo (h : R →+* L) (M : ModuleCat.{0} R) (b : HasRankTwo M) :
    HasRankTwo ((ModuleCat.extendScalars.{0,0,0} h).obj M) := by
  let := h.toAlgebra
  let A := (ModuleCat.restrictScalars h).obj (ModuleCat.of L L)
  have : IsScalarTower R L A := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let c : L ≃ₗ[L] A := LinearEquiv.refl L L
  let t := TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl R M)
  exact ⟨(b.some.baseChange L).map t⟩

/-- Extension of coefficient sheaves has the expected rank-two local frames. -/
theorem extendScalars_rankTwo (h : R →+* L) (F : ModSheaf S R)
    (frames : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo) :
    ((Sheaf.composeAndSheafify S.smallEtaleTopology (ModuleCat.extendScalars.{0,0,0} h)).obj F).IsLocallyConstantIn
      S.smallEtaleTopology HasRankTwo := by
  let J := S.smallEtaleTopology
  let E := ModuleCat.extendScalars.{0,0,0} h
  rw [Sheaf.isLocallyConstantIn_iff] at frames ⊢
  intro X
  refine J.superset_covering ?_ (frames X)
  intro U f hf
  obtain ⟨M,b,⟨e⟩⟩ := (Sheaf.locallyConstantSieve_apply _ F f).mp hf
  apply (Sheaf.locallyConstantSieve_apply _ _ f).mpr
  let A := Sheaf.composeAndSheafify (J.over U) E
  have : (J.over U).PreservesSheafification E :=
    Sheaf.preservesSheafification_of_adjunction (J.over U) (ModuleCat.extendRestrictScalarsAdj.{0,0,0} h)
  let i := (Over.forget U).sheafPushforwardContinuousPresheafToSheafIso (J.over U) J (F.obj ⋙ E)
  exact ⟨E.obj M, extendScalars_hasRankTwo h M b,⟨i ≪≫
    A.mapIso (e ≪≫ (ArtinSchreierTwist.restrictConstant U M).symm) ≪≫
    (Sheaf.constantSheafCompComposeAndSheafifyIso (J.over U) E).app M ≪≫
    ArtinSchreierTwist.restrictConstant U (E.obj M)⟩⟩

end DimensionGrowth.EtaleLinearHom

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K]
  [NeZero (2 : K)] [NeZero (3 : K)] (m d e : K) (n : ℕ)

local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e)))

/-- At finite torsion level, the dual of the scalar-extended sheaf twisted by the original field's
Artin–Schreier character. Its local sections are module sheaf maps into the character line. -/
def levelTwistedDual (F : Sheaf J (ModuleCat.{0} (ZMod (2^n)))) :
    Sheaf J (ModuleCat.{0} (Level k n)) :=
  linearHomSheaf ((Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0}
    (algebraMap (ZMod (2^n)) (Level k n)))).obj F)
    (levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) n)

theorem levelTwistedDual_rankTwo (F : Sheaf J (ModuleCat.{0} (ZMod (2^n))))
    (frames : F.IsLocallyConstantIn J HasRankTwo) :
    (levelTwistedDual k m d e n F).IsLocallyConstantIn J HasRankTwo := by
  let : IsDomain (FixedSquareEllipticOpen.Ring m d e) := Localization.Away.isDomain (by
    intro h
    have deg := fixedSquareDiscriminant_degree m d e
    simp [h] at deg)
  exact linearHomSheaf_rankTwo _ _ (extendScalars_rankTwo _ F frames)
    (characterSheaf_isLocallyLine (parameter m d e) (parameterCover_etale_over k m d e)
      (universal k (ZMod (2^n))))

/-- The geometric H_c^0 of the character-twisted dual at every finite coefficient level, whenever
the input module sheaf has étale local bases of two elements. -/
theorem levelTwistedDual_compactDegreeZero (F : Sheaf J (ModuleCat.{0} (ZMod (2^n))))
    (frames : F.IsLocallyConstantIn J HasRankTwo)
    (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e))) :
    Subsingleton (Sheaf.H.{0} ((sheafCompose C.Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} (Level k n)) AddCommGrpCat.{0})).obj ((extensionByZero C.j (Level k n)).obj
      (levelTwistedDual k m d e n F))) 0) :=
  compactDegreeZero m d e C _ (levelTwistedDual_rankTwo k m d e n F frames)

/-- Specialization to the projective line compactification of the geometric parameter open. -/
theorem projectiveLine_levelTwistedDual_compactDegreeZero (F : Sheaf J (ModuleCat.{0} (ZMod (2^n))))
    (frames : F.IsLocallyConstantIn J HasRankTwo) :
    Subsingleton (compactCohomology (parameterCompactification K (fixedSquareDiscriminant m d e)).j
      (levelTwistedDual k m d e n F) 0) :=
  levelTwistedDual_compactDegreeZero k m d e n F frames _

end DimensionGrowth.FixedSquareEllipticOpen
