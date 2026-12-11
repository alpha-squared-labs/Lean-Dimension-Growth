/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSectionFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderRepresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticChart
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

/-! Cancellation of the common character-field degree in complementary rank
inequalities for the arithmetic polynomial chart and the marked open chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology MvPolynomial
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
local instance rankComparisonPush (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance rankComparisonSheaf (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

section Affine
local notation "s" F:arg t:arg => schemeSizeBelow_spec_mvPolynomial F (B) (Fin t)
local notation "V" F:arg t:arg => (B).obj (Spec (.of (Poly F t))) (s F t)
local notation "π" F:arg t:arg => Spec.algebraMap F (Poly F t)
local notation "x" F:arg t:arg => parameterBasepoint F (MvPolynomial.eval (fun _ : Fin t ↦ (0:F)))
local notation "j" F:arg t:arg => affineCompactification F t
local notation "E" F:arg t:arg P:arg => orderPhaseAdicSheaf (L:=F) ι ψ P (x F t) (B) (s F t)
local notation "H" F:arg t:arg P:arg i:arg =>
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (V F t) 2 (π F t) (j F t) (AlgebraicClosure F) (E F t P) i
local instance rankPolyNoeth {F : Type} [Field F] [Fintype F] (t : ℕ) : IsNoetherian (V F t).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (Poly F t))))
local instance rankPolyFiniteType {F : Type} [Field F] (t : ℕ) : LocallyOfFiniteType (π F t) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem sectionPhaseRank_le_of_compactSurjection (P : Poly M d) (Q : Poly L c) (i h : ℕ)
    (surj : ∃ t : H L c Q (h:ℤ) ⟶ H M d P (i:ℤ), Function.Surjective t) :
    sectionPhaseRank ι ψ P i ≤ sectionPhaseRank ι ψ Q h := by
  have fin : Module.Finite ℚ_[2] (H L c Q (h:ℤ)) :=
    arithmeticRestrictionRationalFinite (B) (V L c) (π L c) (j L c) (E L c Q)
      (powExact_etaleLevel_representationLAdicSheaf (B) (V L c) (x L c)
        (orderPhaseRepresentation (L:=L) ι ψ Q (x L c)) (orderPhaseRepresentation_continuous (L:=L) ι ψ Q (x L c))) h
  obtain ⟨t,ht⟩ := surj
  have bound := LinearMap.finrank_le_finrank_of_surjective (f:=t.hom) ht
  rw [orderPhaseAdicSheaf_finrank (L:=M) ι ψ P (x M d) (B) (s M d) (j M d) i,
    orderPhaseAdicSheaf_finrank (L:=L) ι ψ Q (x L c) (B) (s L c) (j L c) h] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < Module.finrank ℚ_[2] (K) from Module.finrank_pos)

end Affine
section Marked
variable (v : Fin d) (w : Fin c)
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
local instance rankMarkedNoeth {F : Type} [Field F] [Fintype F] {n : ℕ} (z : Fin n) : IsNoetherian (V F z).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (A F z))))
local instance rankMarkedAlgFinite {F : Type} [Field F] {n : ℕ} (z : Fin n) : Algebra.FiniteType F (A F z) :=
  Algebra.FiniteType.trans (S:=Poly F n) inferInstance inferInstance
local instance rankMarkedFiniteType {F : Type} [Field F] {n : ℕ} (z : Fin n) : LocallyOfFiniteType (π F z) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
variable (x : GeometricPoint (Spec (.of (A M v)))) (y : GeometricPoint (Spec (.of (A L w))))
  (j : CompactificationOf (Over.mk (π M v))) (l : CompactificationOf (Over.mk (π L w)))
  (oddM : ringChar M ≠ 2) (oddL : ringChar L ≠ 2)

theorem signedCoordinateCompactRank_le_of_compactSurjection (P : Poly M d) (Q : Poly L c) (i h : ℤ)
    (surj : ∃ t : H L w l Q y oddL h ⟶ H M v j P x oddM i, Function.Surjective t) :
    signedCoordinateCompactRank v (B) ι ψ x j oddM P i ≤ signedCoordinateCompactRank w (B) ι ψ y l oddL Q h := by
  have fin : Module.Finite ℚ_[2] (H L w l Q y oddL h) :=
    arithmeticRestrictionRationalFinite (B) (V L w) (π L w) l (E L w Q y oddL)
      (powExact_etaleLevel_representationLAdicSheaf (B) (V L w) y
        (signedOrderRepresentation (L:=L) ι ψ (phase L w Q) (mark L w) (u L w) (two w oddL) y)
        (signedOrderRepresentation_continuous (L:=L) ι ψ (phase L w Q) (mark L w) (u L w) (two w oddL) y)) h
  obtain ⟨t,ht⟩ := surj
  have bound := LinearMap.finrank_le_finrank_of_surjective (f:=t.hom) ht
  rw [signedOrderAdicSheaf_finrank (L:=M) ι ψ (phase M v P) (mark M v) (u M v) (two v oddM) x
    (B) (signedCoordinate_small v (B)) j i, signedOrderAdicSheaf_finrank (L:=L) ι ψ (phase L w Q)
    (mark L w) (u L w) (two w oddL) y (B) (signedCoordinate_small w (B)) l h] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < Module.finrank ℚ_[2] (K) from Module.finrank_pos)

end Marked
end DimensionGrowth.BettiPhaseGraph
