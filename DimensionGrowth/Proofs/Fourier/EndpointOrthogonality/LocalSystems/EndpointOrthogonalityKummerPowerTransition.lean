/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityKummerLineTrace

/-! The transition from `μ_{m s}` to `μ_m` is the genuine power morphism.
The projective line trace at these levels commutes with reduction. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (m s : ℕ) (pos : 0 < m) (unit : IsUnit (m : Γ(X,⊤)))
local notation "low" => smallKummerComplex X m
local notation "high" => smallKummerComplex X (m*s)

/-- Morphism of Kummer sequences whose units maps are the `s`th power and the identity. -/
def kummerPowerSequence : high ⟶ low := by
  let v := s • 𝟙 (etaleUnits X)
  have comp : v ≫ (low).g = (high).g := by
    rw [smallKummer_powHom,smallKummer_powHom]
    simp only [v,Preadditive.nsmul_comp,Category.id_comp,smul_smul,Nat.mul_comm s m]
  have zero : ((high).f ≫ v) ≫ (low).g = 0 := by rw [Category.assoc,comp,(high).zero]
  let ex := smallKummer_shortExact X m pos unit
  have : Mono (low).f := ex.mono_f
  exact { τ₁ := ex.exact.lift _ zero
          τ₂ := v
          τ₃ := 𝟙 _
          comm₁₂ := ex.exact.lift_f _ zero
          comm₂₃ := comp.trans (Category.comp_id _).symm }

/-- In particular the map between the torsion sheaves has the expected `s`th power on units. -/
theorem kummerPowerSequence_first :
    (kummerPowerSequence X m s pos unit).τ₁ ≫ (low).f = (high).f ≫ (s • 𝟙 (etaleUnits X)) :=
  (kummerPowerSequence X m s pos unit).comm₁₂

variable (K : Type) [Field K] [IsAlgClosed K]
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
variable (mn : (m : K) ≠ 0) (sn : 0 < s) (nz : ((m*s : ℕ) : K) ≠ 0)
local notation "φ" => kummerPowerSequence P m s pos (lineOrderUnit K m mn)
local notation "source" => projectiveLineKummerTrace K (m*s) (Nat.mul_pos pos sn) nz
local notation "target" => projectiveLineKummerTrace K m pos mn

/-- Trace commutes with the usual coefficient quotient at every pair of divisible orders. -/
theorem projectiveLineKummerTrace_reduce (z : Sheaf.H.{0} (etaleRoots P (m*s)) 2) :
    (target) (Sheaf.H.map (φ).τ₁ 2 z) = ZMod.castHom (dvd_mul_right m s) (ZMod m) ((source) z) := by
  let big := smallKummer_shortExact P (m*s) (Nat.mul_pos pos sn) (lineOrderUnit K (m*s) nz)
  let small := smallKummer_shortExact P m pos (lineOrderUnit K m mn)
  obtain ⟨a,rfl⟩ := smallKummer_boundary_surjective P (m*s) (Nat.mul_pos pos sn) (lineOrderUnit K (m*s) nz)
    (fun b _ ↦ (projectiveLineBrauer_zero K).elim b 0) z
  have natural := Sheaf.H.δ_naturality 1 2 rfl big small (φ) a
  change Sheaf.H.δ small 1 2 rfl (Sheaf.H.map (𝟙 _) 1 a) = _ at natural
  rw [← natural,Sheaf.H.map_id_apply,projectiveLineKummerTrace_chern,projectiveLineKummerTrace_chern,map_intCast]

end DimensionGrowth.EndpointOrthogonality
