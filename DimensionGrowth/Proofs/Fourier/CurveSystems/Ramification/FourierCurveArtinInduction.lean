/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveGrothendieckConductor
public import TauCeti.RepresentationTheory.Induction.Artin.Spanning

/-! Modular Artin induction for the geometric Euler formula on the original
marked curve. The tests involve every module of the odd cyclic subgroups. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "F₀" => RatFunc (Alg k)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(F₀))
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := GenericPoint (Alg k)) C.N)

/-- On this finite quotient, it suffices to evaluate the actual geometric
conductor on classes induced from finite representations of odd cyclic groups. -/
theorem CommonConductorCover.eulerDefect_eq_zero_iff_induced
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) :
    C.eulerDefect D descends odd = 0 ↔
      ∀ H : Subgroup (Γ), IsCyclic H → ¬ 2 ∣ Nat.card H → ∀ A : FDRep (κ) H,
        C.eulerDefect D descends odd (indK0 (κ) H (residualClass A)) = 0 := by
  constructor
  · intro h H _ _ A
    rw [h]
    rfl
  · intro h
    apply eq_of_comp_indK0_eq_of_cyclic_coprime 2
    intro H hH
    apply hom_ext_fdRep
    intro A
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, residualClass] using h H hH.1 hH.2 A

/-- For the given descended integral lattice, the induced-character tests give the
Grothendieck–Ogg–Shafarevich formula with the original cohomology and Swan conductors. -/
theorem DescendedCurveCohomology.curveFormula_of_oddCyclicInduction
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (tests : ∀ H : Subgroup (Γ), IsCyclic H → ¬ 2 ∣ Nat.card H → ∀ A : FDRep (κ) H,
      C.eulerDefect D descends odd (indK0 (κ) H (residualClass A)) = 0) : CurveFormula E T := by
  let := Fintype.ofEquiv P D.boundary
  let ρ := extendLattice (κ) Q.ρ
  let A : FDRep (κ) (Γ) := FDRep.of (C.action (GenericSubquotient.self (ρ := ρ)))
  have fac : A.ρ.comp (res) = ρ := C.action_comp (GenericSubquotient.self (ρ := ρ))
  let L := Q.descendedSystem D.u D.unramified D.continuous
  have e : ρ.Equiv (A.ρ.comp (res)) := by rw [fac]; exact Representation.Equiv.refl _
  let L' := L.changeRepresentation e
  have eq := (C.eulerDefect_eq_zero_iff_induced D descends odd).mpr tests
  apply Q.curveFormula (D.residueFormula_iff.mpr ?_)
  apply (L.eulerPoincare_equiv e L' _).mpr
  apply (C.eulerDefect_eq_zero_iff D descends odd A L').mp
  rw [eq]
  rfl
end DimensionGrowth.Fourier
