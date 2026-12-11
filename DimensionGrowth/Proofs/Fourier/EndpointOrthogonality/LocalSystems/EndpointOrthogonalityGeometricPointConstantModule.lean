/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import Mathlib.CategoryTheory.Monad.Adjunction
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-! Every étale module sheaf on a separably closed field is the constant
sheaf associated with its geometric stalk. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K R : Type) [Field K] [IsSepClosed K] [CommRing R]
local notation "S" => Spec (.of K)
local notation "M" => ModuleCat.{0} R
local notation "P" => Scheme.pointSmallEtale (𝟙 (S))
local notation "C" => constantSheaf (S).smallEtaleTopology M

/-- The counit from the constant module on the geometric stalk to the given
sheaf is an isomorphism on the whole small étale site of the geometric field. -/
def geometricPointConstantModule : (P).sheafFiber (A := M) ⋙ (C) ≅ 𝟭 _ := by
  let T := baseObject (S)
  let t : IsTerminal T := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let adj := (constantSheafAdj (S).smallEtaleTopology M t).ofNatIsoRight
    (EtaleBaseChange.geometricPointSections (R:=R) (Ω:=K)).symm
  have : IsIso adj.unit := adj.isIso_unit_of_iso ((P).sheafFiberConstantSheafNatIso M)
  have hc (F : Sheaf (S).smallEtaleTopology M) : IsIso (adj.counit.app F) := by
    have : IsIso ((P).sheafFiber.map (adj.counit.app F)) := by
      rw [IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components F)]
      infer_instance
    have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ 𝟙 (S)) (by ext s; simp)
    apply ((pts.jointlyReflectIsomorphisms M).isIso_iff _).mpr
    rintro ⟨_,⟨i⟩⟩
    exact this
  exact NatIso.ofComponents (fun F ↦ asIso (adj.counit.app F)) (fun h ↦ adj.counit.naturality h)

end DimensionGrowth.EndpointOrthogonality
