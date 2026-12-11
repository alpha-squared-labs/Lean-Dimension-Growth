/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreLineSign
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreCurveTop
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCoefficient
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree

/-! Every finite precision of the original integral signed tower on a
punctured geometric line has compact H² annihilated by two. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Opposite MonoidalCategory
namespace DimensionGrowth.RegularTernaryCentre
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
  EtaleCompactSections.ParameterProjectiveLine EtaleLinearHom BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Sheaf.monoidalCategory

variable {k E : Type} [Field k] [Fintype k] [Field E] [IsAlgClosed E] [NeZero (2 : E)]
    (D : Polynomial E) (nz : D ≠ 0) [Algebra k (Localization.Away D)]
local notation "A" => Localization.Away D
local notation "U" => Spec (.of (A))
local notation "t" => algebraMap (Polynomial E) (A) Polynomial.X
local notation "Λ" => Integral k
local notation "J" => (parameterCompactification E D).j

/-- On the projective-line compactification of any principal open of the
geometric line where the coordinate is a unit, the original integral
signed cohomology at each precision is two-torsion in degree two. -/
theorem puncturedLine_integralCompactTwo (m : ℕ) (hm : Odd m) (ht : IsUnit (t)) (odd : ringChar k ≠ 2)
    (r : A) (et : Algebra.Etale (A) (KummerSign.Cover ((t)^m))) (n : ℕ) :
    letI := Localization.Away.isDomain nz
    ∀ v : (fourierCompactModuleFunctor (J) (Λ) 2).obj ((signedTower (k:=k) r ((t)^m) et).obj (op n)),
      (2 : ℕ) • v = 0 := by
  classical
  let := Localization.Away.isDomain nz
  have : IsIntegrallyClosed (A) := isIntegrallyClosed_of_isLocalization (A) (Submonoid.powers D)
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : IsNormal (U) := isNormal_spec_of_isIntegrallyClosed _
  let S := Level k n
  let χ := universal k (ZMod (2^n))
  let := finite_level k n
  let := Fintype.ofFinite S
  have hc : IsUnit ((Fintype.card S : ℕ) : E) := by
    let e : S ≃ (Multiplicative k → ZMod (2^n)) := MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite
    rw [Fintype.card_congr e,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact ((NeZero.ne (2:E)).isUnit.pow n).pow _
  let two : IsUnit (2 : A) := by simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k (A))
  obtain ⟨g,move⟩ := puncturedLine_signedCharacter (k:=k) D nz m hm ht odd
  let : Finite {a : E // a ∈ D.roots} := Finite.of_injective
    (fun a : {x : E // x ∈ D.roots} ↦ (⟨a.val, Multiset.mem_toFinset.mpr a.property⟩ : ↥D.roots.toFinset))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun a : ↥D.roots.toFinset ↦ (a.val : E)) h))
  have hf : Finite {x // x ∉ Set.range (J)} := Finite.of_surjective _ (boundaryOfRoot_bijective E D nz).surjective
  let := lineIntegral E
  let := lineProper E
  let := lineSmooth E
  have : Smooth (lineBase E) := SmoothOfRelativeDimension.smooth 1 _
  have fibre := signedCurve_compactTwo_annihilated (modPow k n) ((t)^m) (ht.pow m) two et r χ _
    ⟨g,move r S χ⟩ (lineBase E) (lineDimension E) (J) (Set.finite_coe_iff.mp hf) hc
  let add := levelSheaf r (finiteEtale_fibre k (A) r).1 n
  let sign := KummerSign.signSheaf ((t)^m) et (Λ)
  let e := (fourierCompactModuleFunctor (J) (Λ) 2).mapIso
      (Fourier.residualCoefficientTensorIso (modPow k n) (U) add sign) ≪≫
    fourierCompactModule_restrictScalars (J) (modPow k n) _ 2
  intro v
  apply e.toLinearEquiv.injective
  rw [map_nsmul,map_zero]
  exact fibre _

end DimensionGrowth.RegularTernaryCentre
