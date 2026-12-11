/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryTateGeneration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTateProperIso
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTateProperIso

/-! In a positive degree over any affine parameter, the only Stacks input
needed for all finite binary coefficient groups is its comparison for the
one compactified constant mod-two sheaf over the geometric ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (S : Type) [CommRing S] [Algebra K S]
local notation "Ab" => AddCommGrpCat.{0}
local notation "R" => ZMod 2
local notation "M" => ModuleCat.{0} (R)
local notation "Z" => AddCommGrpCat.of (R)
local notation "N" => ModuleCat.of (R) (R)
local notation "C" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)
local notation "CA" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj (Z)
local notation "T" => standardLineProjectiveCompactification K
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => pullback.fst (T).p (g)
local notation "W" => standardLineBaseCompactification K S (T)
local notation "B" A:arg => Spec (.of A)
local notation "E" => (extensionByZero (T).j (R)).obj (C (B (Polynomial K)))
local notation "H" d:arg => (chartCompactHigherImage (W) (R) d).obj (C (B (Polynomial S)))
local notation "P" d:arg => ((abelianEtalePush (W).p).rightDerived d).obj (CA (W).Xbar)

/-- The single coefficient sheaf on the absolute projective line for Tag
095T; neither the positive precision nor the original character occurs. -/
abbrev binaryCompactProperComparison (d : ℕ) :=
  largeAbelianProperComparison (T).p (g) (a) (W).p (E) d

private def positiveBinaryProjective (d : ℕ) : underlyingAbelian (H (d+1)) ≅ P (d+1) := by
  let t := (chartCompactHigherImage (W) (R) (d+1)).mapIso
    (arithmeticPullbackConstant M (standardCompactLineProjection S) (N)).symm ≪≫
    standardLineRelative_compactEqProjective_pos K S (C (B S)) d ≪≫
    ((push (W).p (R)).rightDerived (d+1)).mapIso (arithmeticPullbackConstant M (W).p (N))
  exact (sheafCompose (B S).smallEtaleTopology (forget₂ M Ab)).mapIso t ≪≫
    moduleHigherUnderlyingIso (W).p (C (W).Xbar) (d+1) ≪≫
    ((abelianEtalePush (W).p).rightDerived (d+1)).mapIso (constantUnderlyingAbelian (X := (W).Xbar) (N))

/-- The degree-two binary comparison gives at most two classes at every
geometric point of the relative projective line. -/
theorem binaryProper_topBound (cmp : binaryCompactProperComparison K S 2) : binaryHigherBound (W).p 2 1 := by
  intro x
  let i := (positiveBinaryProjective K S 1).symm ≪≫
    compactTate_topIsoOfProper K S 2 (by simpa using (NeZero.ne (2:K))) (RingHom.id _) (N) cmp
  let Φ := Scheme.pointSmallEtale (geometricPoint x)
  let e := (Φ.sheafFiber.mapIso i ≪≫ Φ.sheafFiberConstantSheafIso (Z)).addCommGroupIsoToAddEquiv.toEquiv
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans_le (by simp)⟩

/-- Every other positive degree has zero binary stalks under its one
corresponding proper-square comparison. -/
theorem binaryProper_offBound (d : ℕ) (off : d+1 ≠ 2) (cmp : binaryCompactProperComparison K S (d+1)) :
    binaryHigherBound (W).p (d+1) 0 := by
  have z := moduleHigher_vanish_of_largeComparison (T).p (g) (a) (W).p (E) (d+1) cmp
    (closedLineConstant_higher_off K (R) (N) (d+1) off)
  have z' : IsZero (H (d+1)) := z.of_iso (((push (W).p (R)).rightDerived (d+1)).mapIso
    (compactModelCoefficients K S (N))).symm
  have hz := ((sheafCompose (B S).smallEtaleTopology (forget₂ M Ab)).map_isZero z').of_iso
    (positiveBinaryProjective K S d).symm
  intro x
  have van := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero hz
  have := AddCommGrpCat.isZero_iff_subsingleton.mp van
  exact ⟨inferInstance,Finite.card_le_one_iff_subsingleton.mpr this⟩

end DimensionGrowth.EndpointOrthogonality
