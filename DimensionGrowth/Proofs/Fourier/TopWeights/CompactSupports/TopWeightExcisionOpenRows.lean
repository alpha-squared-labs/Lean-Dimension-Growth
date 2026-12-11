/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightExcisionParameterRows

/-! Excision after shrinking the parameter base. The cartesian diagrams,
complementary cover and compactifications on the new open are canonical. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian

private theorem openNoetherian {X : Scheme.{0}} [IsNoetherian X] (V : X.Opens) : AlgebraicGeometry.IsNoetherian V.toScheme := by
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  exact { __ := isLocallyNoetherian_of_isOpenImmersion V.ι }

private theorem range_restrict {U Z X : Scheme.{0}} (u : U ⟶ X) (z : Z ⟶ X)
    (cover : Set.range u.base = (Set.range z.base)ᶜ) (V : X.Opens) :
    Set.range (u ∣_ V).base = (Set.range (z ∣_ V).base)ᶜ := by
  have point {A : Scheme.{0}} (t : A ⟶ X) (v : V.toScheme) : v ∈ Set.range (t ∣_ V).base ↔ v.val ∈ Set.range t.base := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a.val,(morphismRestrict_base_coe t V a).symm.trans (congrArg Subtype.val ha)⟩
    · rintro ⟨a,ha⟩
      have mem : t a ∈ V := ha.symm ▸ v.property
      let w : (t ⁻¹ᵁ V).toScheme := ⟨a,mem⟩
      exact ⟨w,Subtype.ext ((morphismRestrict_base_coe t V w).trans ha)⟩
  ext v
  rw [point,Set.mem_compl_iff,point,cover]
  rfl

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {U Z X Y : Scheme.{0}} [IsNoetherian U] [IsNoetherian Z] [IsNoetherian X] [IsNoetherian Y]
    (u : U ⟶ X) [IsOpenImmersion u] (z : Z ⟶ X) [IsClosedImmersion z]
    (cover : Set.range u.base = (Set.range z.base)ᶜ) (g : X ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g]
    (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (u ≫ g))) (M : CompactificationOf (Over.mk (z ≫ g)))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
    (V : Y.Opens) [IrreducibleSpace V.toScheme] (unib : IsGeometricallyUnibranch V.toScheme) (y : GeometricPoint V.toScheme)
    (f : V.toScheme ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" => etaleModuleInverseImage.{0,0} (O) V.ι
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ y (T)
local notation "real" T:arg => isRealizableCharacterTower ι ψ y f (T)
local notation "left" q:arg => restrictedCompactRow u g L D (q) ⋙ (pull)
local notation "right" q:arg => restrictedCompactRow z g M D (q) ⋙ (pull)
local notation "total" q:arg => (D ⋙ lowerShriekHomology (O) g J (q)) ⋙ (pull)

include unib cover tors in
/-- Finite lissity and the two companions on the parameter open give the
original ambient row on that open by the compact localization sequence. -/
theorem characterExcision_onOpen (lo : ∀ q : ℤ, lf (left q)) (lc : ∀ q : ℤ, lf (right q))
    (i : ℤ) (ro : real (left i)) (rc : real (right i)) : lf (total i) ∧ real (total i) := by
  let W := g ⁻¹ᵁ V
  have := openNoetherian V
  have := openNoetherian W
  have := openNoetherian (u ⁻¹ᵁ W)
  have := openNoetherian (z ⁻¹ᵁ W)
  let U' := (isPullback_morphismRestrict u W).flip
  let Z' := (isPullback_morphismRestrict z W).flip
  let G' := (isPullback_morphismRestrict g V).flip
  exact characterExcision_onParameter ι ψ unib y f (range_restrict u z cover W) U' Z' G' J L M
    (J.baseChange G') (L.baseChange (U'.paste_vert G')) (M.baseChange (Z'.paste_vert G')) D tors lo lc i ro rc

end DimensionGrowth.Deligne
