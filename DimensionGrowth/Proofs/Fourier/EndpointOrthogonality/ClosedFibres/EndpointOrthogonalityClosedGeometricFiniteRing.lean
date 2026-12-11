/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricResidual
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricPointConstantModule

/-! All finite coefficient rings of invertible exponent on the geometric
closed line, including the regular coefficient ring at every binary precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] (m : ℕ)
    (unit : (m : K) ≠ 0) (h : ZMod m →+* Λ) (N : ModuleCat.{0} Λ) [Finite N]
local notation "T" => standardLineProjectiveCompactification K
local notation "U" => Spec (.of (Polynomial K))
local notation "B" => Spec (.of K)
local notation "M" => ModuleCat.{0} Λ
local notation "C" => (constantSheaf (U).smallEtaleTopology M).obj N
local notation "H" d:arg => (chartCompactHigherImage (T) Λ d).obj (C)
local notation "Ab" => AddCommGrpCat.{0}
local notation "W" => (ModuleCat.restrictScalars h).obj N
local notation "Φ" => (Scheme.pointSmallEtale (𝟙 (B))).sheafFiber (A := M)
local instance : Finite (W) := inferInstanceAs (Finite N)
include unit h in

/-- The geometric compact higher module sheaf for *any* finite module over
a ring accepting an invertible-modulus residue ring has no other degrees. -/
theorem closedFiniteRing_compactHigher_off (d : ℕ) (off : d ≠ 2) : IsZero (H d) := by
  have van := closedLineFiniteModule_compact_off K m unit (W) d off
  let i := (constantCompactRestriction (T).j h N d).addCommGroupIsoToAddEquiv
  exact geometricModuleHigher_isZero (T).p _ d i.injective.subsingleton

/-- The additive group in the surviving geometric stalk is the coefficient
module itself, before character specialization. -/
@[no_expose] def closedFiniteRing_compactTopStalk :
    (forget₂ M Ab).obj ((Φ).obj (H 2)) ≅ (forget₂ M Ab).obj N :=
  geometricPointModuleHigher (T).p ((extensionByZero (T).j Λ).obj (C)) 2 ≪≫
    constantCompactRestriction (T).j h N 2 ≪≫ (closedLineFiniteModule_compact_top K m unit (W)).toAddCommGrpIso

/-- For a cyclic residue coefficient ring the additive identification is
linear over that ring, also when the module has smaller exponent. -/
@[no_expose] def closedResidue_compactHigher_top (E : ModuleCat.{0} (ZMod m)) [Finite E] :
    (chartCompactHigherImage (T) (ZMod m) 2).obj
        ((constantSheaf (U).smallEtaleTopology (ModuleCat.{0} (ZMod m))).obj E) ≅
      (constantSheaf (B).smallEtaleTopology (ModuleCat.{0} (ZMod m))).obj E := by
  let V := (Scheme.pointSmallEtale (𝟙 (B))).sheafFiber.obj ((chartCompactHigherImage (T) (ZMod m) 2).obj
    ((constantSheaf (U).smallEtaleTopology (ModuleCat.{0} (ZMod m))).obj E))
  let a : V ≃+ E := (closedFiniteRing_compactTopStalk K m unit (RingHom.id _) E).addCommGroupIsoToAddEquiv
  let e : V ≃ₗ[ZMod m] E := { __ := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }
  exact ((geometricPointConstantModule K (ZMod m)).app _).symm ≪≫ (constantSheaf _ _).mapIso e.toModuleIso

end DimensionGrowth.EndpointOrthogonality
