/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionPhaseRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionGysinArithmetic
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionPhaseModels
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! On a geometric affine section, ordinary weak Lefschetz for the actual
contragredient sheaf gives the complementary inequality for the arithmetic
section ranks, including the chart with a marked invertible coordinate. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology MvPolynomial Matrix Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k M L : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field M] [Fintype M] [Algebra k M] [Field L] [Fintype L] [Algebra k L] {d c : ℕ}
local notation "K" => ↥(characterCoefficientField ι ψ)
local notation "B" => parameterSite
local instance sectionRestrictionPush (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance sectionRestrictionSheaf (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

local instance restrictionPolyIntegrallyClosed {F : Type} [Field F] (n : ℕ) : IsIntegrallyClosed (Poly F n) :=
  UniqueFactorizationMonoid.instIsIntegrallyClosed

section Affine
local notation "s" F:arg t:arg => schemeSizeBelow_spec_mvPolynomial F (B) (Fin t)
local notation "V" F:arg t:arg => (B).obj (Spec (.of (Poly F t))) (s F t)
local notation "π" F:arg t:arg => Spec.algebraMap F (Poly F t)
local notation "x" F:arg t:arg => parameterBasepoint F (MvPolynomial.eval (fun _ : Fin t ↦ (0:F)))
local notation "j" F:arg t:arg => affineCompactification F t
local notation "E" F:arg t:arg P:arg => orderPhaseAdicSheaf (L:=F) ι ψ P (x F t) (B) (s F t)
local notation "H" F:arg t:arg P:arg i:arg =>
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (V F t) 2 (π F t) (j F t) (AlgebraicClosure F) (E F t P) i
local instance sectionRestrictionPolyNoeth {F : Type} [Field F] [Fintype F] (t : ℕ) : IsNoetherian (V F t).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (Poly F t))))
local instance sectionRestrictionPolyFiniteType {F : Type} [Field F] (t : ℕ) : LocallyOfFiniteType (π F t) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)


variable (P : Poly M (d+1)) (Q : Poly M d) (φ : Poly M (d+1) →ₐ[M] Poly M d) (eqP : φ P = Q)
  (odd : ringChar k ≠ 2) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra M Ω] [IsAlgClosure M Ω]
  {U Z : Scheme.{0}} [IsAffine U] [IrreducibleSpace U] [IsAffine Z] [IrreducibleSpace Z]
  (a : U ⟶ Spec (.of (Poly M (d+1)))) (b : Z ⟶ Spec (.of (Poly M d))) (i : Z ⟶ U)
  (u : U ⟶ Spec (.of Ω)) [SmoothOfRelativeDimension (d+1) u] [SmoothOfRelativeDimension d (i ≫ u)]
  [QuasiCompact u] [QuasiCompact (i ≫ u)]
  (sqX : IsPullback a u (π M (d+1)) (specAlgebraMap M Ω)) (sqY : IsPullback b (i ≫ u) (π M d) (specAlgebraMap M Ω))
  (comm : b ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = i ≫ a)

local notation "ρ" => orderPhaseRepresentation (L:=M) ι ψ P (x M (d+1))
local notation "cont" => orderPhaseRepresentation_continuous (L:=M) ι ψ P (x M (d+1))
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "dual" n:arg => (lisseEtaleSheaf (B) (V M (d+1)) (x M (d+1)) (Λ n)).obj
  (levelModule.{1,1} (contragredient (ρ)) (continuous_contragredient (cont)) (n+1))

include eqP odd sqX sqY comm in
theorem sectionPhaseRank_of_weakRestriction (q : ℕ) (low : q ≤ d) (weak : ∀ n : ℕ,
    Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i ((etaleModuleUnderlyingAbelian U (Λ n)).obj
      ((etaleModuleInverseImage.{0,0} (Λ n) a).obj (dual n))) q)) :
    sectionPhaseRank ι ψ P (2*(d+1)-q) ≤ sectionPhaseRank ι ψ Q (2*d-q) := by
  apply sectionPhaseRank_le_of_compactSurjection
  apply arithmeticChartCompactSurjection (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance) (B) (V M (d+1)) (V M d) (x M (d+1)) (x M d)
    (ρ) (cont) (orderPhaseRepresentation (L:=M) ι ψ Q (x M d))
    (orderPhaseRepresentation_continuous (L:=M) ι ψ Q (x M d)) (π M (d+1)) (π M d) (j M (d+1)) (j M d)
    a b i d u sqX sqY q low _ weak
  have : IsNormal (Spec (.of (Poly M (d+1)))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (Poly M d))) := isNormal_spec_of_isIntegrallyClosed _
  exact fun n ↦ ⟨phaseSectionGeometricLevels (L:=M) ι ψ φ P Q eqP odd (x M (d+1)) (x M d)
    (B) (s M (d+1)) (s M d) a b i comm n⟩

local notation "HC" level:arg mapToField:arg compac:arg deg:arg => compactlySupportedCohomologyGroup.{0,0} Ω mapToField compac (Λ level) (deg:ℤ)
local notation "Fₙ" n:arg => (etaleModuleInverseImage.{0,0} (Λ n) a).obj
  (LAdicSheaf.etaleLevel (B) (V M (d+1)) 2 (E M (d+1) P) n)

include eqP odd sqX sqY comm in
omit [IsAlgClosed Ω] [NeZero (2:Ω)] [IsAffine U] [IrreducibleSpace U] [IsAffine Z] [IrreducibleSpace Z]
    [SmoothOfRelativeDimension (d+1) u] [SmoothOfRelativeDimension d (i ≫ u)] in
/-- A finite-level compact surjection on the geometric hyperplane bounds
the original affine character ranks in the corresponding degrees. -/
theorem sectionPhaseRank_of_geometricSurjections
    (J : CompactificationOf (Over.mk u)) (JZ : CompactificationOf (Over.mk (i ≫ u))) (p q : ℕ)
    (levels : ∀ n : ℕ, ∃ t :
      (HC n (i ≫ u) JZ q).obj ((DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj
        ((etaleModuleInverseImage.{0,0} (Λ n) i).obj (Fₙ n))) ⟶
      (HC n u J p).obj ((DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj (Fₙ n)), Function.Surjective t) :
    sectionPhaseRank ι ψ P p ≤ sectionPhaseRank ι ψ Q q := by
  apply sectionPhaseRank_le_of_compactSurjection
  have : IsSeparated u := MorphismProperty.of_isPullback (P := @IsSeparated) sqX inferInstance
  have : IsSeparated (i ≫ u) := MorphismProperty.of_isPullback (P := @IsSeparated) sqY inferInstance
  have : LocallyOfFiniteType u := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sqX inferInstance
  have : LocallyOfFiniteType (i ≫ u) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sqY inferInstance
  apply arithmeticChartSurjection_of_geometricGroups (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance) (B) (V M (d+1)) (V M d) (x M (d+1)) (x M d)
    (ρ) (cont) (orderPhaseRepresentation (L:=M) ι ψ Q (x M d))
    (orderPhaseRepresentation_continuous (L:=M) ι ψ Q (x M d)) (π M (d+1)) (π M d) (j M (d+1)) (j M d)
    a b i u sqX sqY J JZ p q _ levels
  have : IsNormal (Spec (.of (Poly M (d+1)))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (Poly M d))) := isNormal_spec_of_isIntegrallyClosed _
  exact fun n ↦ ⟨phaseSectionGeometricLevels (L:=M) ι ψ φ P Q eqP odd (x M (d+1)) (x M d)
    (B) (s M (d+1)) (s M d) a b i comm n⟩

end Affine
section Marked
local notation "A" F:arg z:arg => signedCoordinateRing F z
local notation "V" F:arg z:arg => (B).obj (Spec (.of (A F z))) (signedCoordinate_small (M:=F) z (B))
local notation "π" F:arg z:arg => Spec.algebraMap F (A F z)
local notation "mark" F:arg z:arg => algebraMap (Poly F _) (A F z) (X z)
local notation "u" F:arg z:arg => IsLocalization.Away.algebraMap_isUnit (S:=A F z) (X z : Poly F _)
local notation "phase" F:arg z:arg P:arg => algebraMap (Poly F _) (A F z) P
local notation "two" z:arg h:arg => signedCoordinate_two z h
local notation "E" F:arg z:arg P:arg x:arg h:arg => signedOrderAdicSheaf (L:=F) ι ψ (phase F z P)
  (mark F z) (u F z) (two z h) x (B) (signedCoordinate_small z (B))
local notation "H" F:arg z:arg j:arg P:arg x:arg h:arg i:arg =>
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (V F z) 2 (π F z) j (AlgebraicClosure F) (E F z P x h) i
local instance restrictionMarkedIntegrallyClosed {F : Type} [Field F] {n : ℕ} (v : Fin n) : IsIntegrallyClosed (A F v) :=
  isIntegrallyClosed_of_isLocalization (A F v) (Submonoid.powers (X v : Poly F n))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero v))
local instance sectionRestrictionMarkedNoeth {F : Type} [Field F] [Fintype F] {n : ℕ} (z : Fin n) : IsNoetherian (V F z).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (A F z))))
local instance sectionRestrictionMarkedAlgFinite {F : Type} [Field F] {n : ℕ} (z : Fin n) : Algebra.FiniteType F (A F z) :=
  Algebra.FiniteType.trans (S:=Poly F n) inferInstance inferInstance
local instance sectionRestrictionMarkedFiniteType {F : Type} [Field F] {n : ℕ} (z : Fin n) : LocallyOfFiniteType (π F z) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

variable (v : Fin (d+1)) (w : Fin d) (P : Poly M (d+1)) (Q : Poly M d)
  (φ : (A M v) →ₐ[M] (A M w)) (eqP : φ (phase M v P) = phase M w Q) (eqU : φ (mark M v) = mark M w)
  (odd : ringChar k ≠ 2) (oddM : ringChar M ≠ 2)
  (x : GeometricPoint (Spec (.of (A M v)))) (y : GeometricPoint (Spec (.of (A M w))))
  (j : CompactificationOf (Over.mk (π M v))) (l : CompactificationOf (Over.mk (π M w)))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra M Ω] [IsAlgClosure M Ω]
  {U Z : Scheme.{0}} [IsAffine U] [IrreducibleSpace U] [IsAffine Z] [IrreducibleSpace Z]
  (a : U ⟶ Spec (.of (A M v))) (b : Z ⟶ Spec (.of (A M w))) (i : Z ⟶ U)
  (u₀ : U ⟶ Spec (.of Ω)) [SmoothOfRelativeDimension (d+1) u₀] [SmoothOfRelativeDimension d (i ≫ u₀)]
  [QuasiCompact u₀] [QuasiCompact (i ≫ u₀)]
  (sqX : IsPullback a u₀ (π M v) (specAlgebraMap M Ω)) (sqY : IsPullback b (i ≫ u₀) (π M w) (specAlgebraMap M Ω))
  (comm : b ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = i ≫ a)

local notation "ρ" z:arg p:arg x:arg => signedOrderRepresentation (L:=M) ι ψ (phase M z p) (mark M z) (u M z) (two z oddM) x
local notation "cont" z:arg p:arg x:arg => signedOrderRepresentation_continuous (L:=M) ι ψ (phase M z p) (mark M z) (u M z) (two z oddM) x
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "dual" n:arg => (lisseEtaleSheaf (B) (V M v) x (Λ n)).obj
  (levelModule.{1,1} (contragredient (ρ v P x)) (continuous_contragredient (cont v P x)) (n+1))

include eqP eqU odd sqX sqY comm in
theorem signedCoordinateCompactRank_of_weakRestriction (q : ℕ) (low : q ≤ d) (weak : ∀ n : ℕ,
    Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i ((etaleModuleUnderlyingAbelian U (Λ n)).obj
      ((etaleModuleInverseImage.{0,0} (Λ n) a).obj (dual n))) q)) :
    signedCoordinateCompactRank v (B) ι ψ x j oddM P ((2*(d+1)-q:ℕ):ℤ) ≤
      signedCoordinateCompactRank w (B) ι ψ y l oddM Q ((2*d-q:ℕ):ℤ) := by
  apply signedCoordinateCompactRank_le_of_compactSurjection
  apply arithmeticChartCompactSurjection (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance) (B) (V M v) (V M w) x y (ρ v P x) (cont v P x) (ρ w Q y) (cont w Q y)
    (π M v) (π M w) j l a b i d u₀ sqX sqY q low _ weak
  have : IsNormal (Spec (.of (A M v))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (A M w))) := isNormal_spec_of_isIntegrallyClosed _
  exact fun n ↦ ⟨signedSectionGeometricLevels (L:=M) ι ψ φ (phase M v P) (phase M w Q) eqP odd x y (B)
    (signedCoordinate_small v (B)) (signedCoordinate_small w (B)) a b i comm (mark M v) (mark M w)
    (u M v) (u M w) (two v oddM) (two w oddM) eqU n⟩

local notation "HC" level:arg mapToField:arg compac:arg deg:arg => compactlySupportedCohomologyGroup.{0,0} Ω mapToField compac (Λ level) (deg:ℤ)
local notation "Fₙ" n:arg => (etaleModuleInverseImage.{0,0} (Λ n) a).obj
  (LAdicSheaf.etaleLevel (B) (V M v) 2 (E M v P x oddM) n)

include eqP eqU odd sqX sqY comm in
omit [IsAlgClosed Ω] [NeZero (2:Ω)] [IsAffine U] [IrreducibleSpace U] [IsAffine Z] [IrreducibleSpace Z]
    [SmoothOfRelativeDimension (d+1) u₀] [SmoothOfRelativeDimension d (i ≫ u₀)] in
/-- A finite-level compact surjection on the geometric hyperplane bounds
the original quadratically twisted character ranks in the corresponding degrees. -/
theorem signedCoordinateCompactRank_of_geometricSurjections
    (J : CompactificationOf (Over.mk u₀)) (JZ : CompactificationOf (Over.mk (i ≫ u₀))) (p q : ℕ)
    (levels : ∀ n : ℕ, ∃ t :
      (HC n (i ≫ u₀) JZ q).obj ((DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj
        ((etaleModuleInverseImage.{0,0} (Λ n) i).obj (Fₙ n))) ⟶
      (HC n u₀ J p).obj ((DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj (Fₙ n)), Function.Surjective t) :
    signedCoordinateCompactRank v (B) ι ψ x j oddM P (p:ℤ) ≤
      signedCoordinateCompactRank w (B) ι ψ y l oddM Q (q:ℤ) := by
  apply signedCoordinateCompactRank_le_of_compactSurjection
  have : IsSeparated u₀ := MorphismProperty.of_isPullback (P := @IsSeparated) sqX inferInstance
  have : IsSeparated (i ≫ u₀) := MorphismProperty.of_isPullback (P := @IsSeparated) sqY inferInstance
  have : LocallyOfFiniteType u₀ := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sqX inferInstance
  have : LocallyOfFiniteType (i ≫ u₀) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sqY inferInstance
  apply arithmeticChartSurjection_of_geometricGroups (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance) (B) (V M v) (V M w) x y (ρ v P x) (cont v P x) (ρ w Q y) (cont w Q y)
    (π M v) (π M w) j l a b i u₀ sqX sqY J JZ p q _ levels
  have : IsNormal (Spec (.of (A M v))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (A M w))) := isNormal_spec_of_isIntegrallyClosed _
  exact fun n ↦ ⟨signedSectionGeometricLevels (L:=M) ι ψ φ (phase M v P) (phase M w Q) eqP odd x y (B)
    (signedCoordinate_small v (B)) (signedCoordinate_small w (B)) a b i comm (mark M v) (mark M w)
    (u M v) (u M w) (two v oddM) (two w oddM) eqU n⟩

end Marked
end DimensionGrowth.BettiPhaseGraph
