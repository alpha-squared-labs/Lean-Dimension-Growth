/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveTateSummand
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFiniteModules

/-! Finite abelian coefficients in the absolute geometric projective Tate
line, including additive groups of the finite character coefficient fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "Ab" => AddCommGrpCat.{0}
local notation "P" => (standardLineProjectiveCompactification K).Xbar
variable (A : AddCommGrpCat.{0}) [Finite A] (m : ℕ) (unit : (m : K) ≠ 0) (ann : ∀ x : A, m • x = 0)
local notation "Z" => ModuleCat.{0} ℤ
local notation "H" => forget₂ Z Ab ⋙ constantSheaf (P).smallEtaleTopology Ab ⋙ Sheaf.functorH.{0} (P).smallEtaleTopology 2

/-- A finite abelian group killed by an integer invertible in the base field
is the additive coordinate group of the ordinary geometric second cohomology. -/
@[no_expose] def projectiveTate_finiteTrace :
    AddCommGrpCat.of (Sheaf.H.{0} ((constantSheaf (P).smallEtaleTopology Ab).obj A) 2) ≅ A := by
  classical
  apply Classical.choice
  obtain ⟨I, hI, s, pos, ⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let e := a.trans (DirectSum.addEquivProd _)
  have nz (i : I) : (s i : K) ≠ 0 := by
    let v : ∀ i, ZMod (s i) := Pi.single i 1
    have h := congrArg (fun x ↦ e x i) (ann (e.symm v))
    have d : s i ∣ m := (ZMod.natCast_eq_zero_iff m (s i)).mp (by simpa [v,Nat.smul_one_eq_cast] using h)
    obtain ⟨r,hr⟩ := d
    intro hz
    exact unit (by rw [hr,Nat.cast_mul,hz,zero_mul])
  let v (i : I) := ModuleCat.of ℤ (ZMod (s i))
  let l : ModuleCat.of ℤ A ≅ ModuleCat.of ℤ (∀ i, v i) := e.toIntLinearEquiv.toModuleIso
  let z := ((H).mapIso l ≪≫ cohomologyProduct (H) v).addCommGroupIsoToAddEquiv
  let k := AddEquiv.piCongrRight fun i ↦ (projectiveTate_constantTrace K (s i) ((pos i).trans' Nat.zero_lt_one) (nz i)).addCommGroupIsoToAddEquiv
  exact ⟨(z.trans (k.trans e.symm)).toAddCommGrpIso⟩
end DimensionGrowth.EndpointOrthogonality
