/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveArtinInduction
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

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

/-- Over an Artinian ring, vanishing of an additive invariant may be
tested on the actual simple modules over the original field. -/
theorem residualInvariant_zero_of_simples {R M : Type} [Ring R] [IsArtinianRing R] [AddCommGroup M]
    (f : ExactK0 (finiteModulesExactStructure R) →+ M)
    (tests : ∀ A : FGModuleCat.{0} R, IsSimpleModule R A → f (ExactK0.of A) = 0) : f = 0 := by
  let I := {A : FGModuleCat.{0} R // IsSimpleModule R A}
  let V : I → FGModuleCat.{0} R := Subtype.val
  have full : IsExhaustiveSimpleFamily V :=
    (isExhaustiveSimpleFamily_iff V).mpr (fun A h ↦ ⟨⟨A,h⟩,⟨LinearEquiv.refl R _⟩⟩)
  have le : Submodule.span ℤ (Set.range (exactK0OfFamily V)) ≤ f.toIntLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [exactK0OfFamily_apply]
    exact tests a.val a.property
  rw [span_range_exactK0OfFamily_eq_top V full] at le
  exact AddMonoidHom.ext fun a ↦ le (Submodule.mem_top : a ∈ (⊤ : Submodule ℤ _))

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

/-- The integral curve test only requires the induced simple modules
of the odd cyclic subgroups of the one common quotient. -/
theorem DescendedCurveCohomology.curveFormula_of_inducedSimpleModules
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (tests : ∀ H : Subgroup (Γ), IsCyclic H → ¬ 2 ∣ Nat.card H →
      ∀ A : FGModuleCat.{0} (MonoidAlgebra (κ) H), IsSimpleModule (MonoidAlgebra (κ) H) A →
        C.eulerDefect D descends odd (indK0 (κ) H (ExactK0.of A)) = 0) : CurveFormula E T := by
  apply D.curveFormula_of_oddCyclicInduction C descends odd
  intro H cy hc A
  have eq := residualInvariant_zero_of_simples ((C.eulerDefect D descends odd).comp (indK0 (κ) H))
    (tests H cy hc)
  exact DFunLike.congr_fun eq (residualClass A)
end DimensionGrowth.Fourier
