/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCharacterLine
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler

/-! The actual coordinate character realizes the given generic representation on
every finite puncturing containing the point at infinity. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Polynomial
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierInfinity KloostermanPolynomialCover
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable (K : Type) [Field K] [IsAlgClosed K] (T : Finset (Point K 2)) (pole : kloostermanInfinity K ∈ T)
local notation "A₀" => Localization.Away (1 : K[X])
local notation "F₀" => RatFunc K
local notation "Ω₀" => AlgebraicClosure (RatFunc K)
local notation "E₀" => GenericPoint K
local notation "inc" => puncturedCharacterInclusion K T pole
local notation "j₀" => (coordinatePuncturedLine K T).ι
local notation "x₀" => curveGeometricGenericPoint K (j₀)
local notation "t₀" => algebraMap K[X] (A₀) X
local notation "v₀" => (parameterCompactification K (1 : K[X])).j

local instance : IsDomain (A₀) := Localization.Away.isDomain one_ne_zero

omit [IsAlgClosed K] in
private def affineGeneric : (A₀) →+* RatFunc K :=
  IsLocalization.Away.lift 1 (g := algebraMap K[X] (RatFunc K)) (by simp)

omit [IsAlgClosed K] in
private theorem affineGeneric_apply (a : K[X]) :
    affineGeneric K (algebraMap K[X] (A₀) a) = algebraMap K[X] (RatFunc K) a :=
  IsLocalization.Away.lift_eq _ _ a

private theorem punctured_affine_generic :
    (x₀).hom ≫ (inc) = Spec.map (CommRingCat.ofHom ((algebraMap (F₀) (Ω₀)).comp (affineGeneric K))) := by
  have rational : puncturedLineGenericPoint K (j₀) ≫ (inc) = Spec.map (CommRingCat.ofHom (affineGeneric K)) := by
    apply (cancel_mono (v₀)).mp
    rw [Category.assoc,inclusion_fac,puncturedLineGenericPoint_comp]
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] (F₀))) ≫ parameterLineChart K =
      Spec.map (CommRingCat.ofHom (affineGeneric K)) ≫ parameterInclusion (1 : K[X]) ≫ parameterLineChart K
    have eq : algebraMap K[X] (RatFunc K) = (affineGeneric K).comp (algebraMap K[X] (A₀)) :=
      RingHom.ext fun a ↦ (affineGeneric_apply K a).symm
    have e : Spec.map (CommRingCat.ofHom (algebraMap K[X] (F₀))) =
        Spec.map (CommRingCat.ofHom (affineGeneric K)) ≫ parameterInclusion (1 : K[X]) :=
      (congrArg (fun m : K[X] →+* RatFunc K ↦ Spec.map (CommRingCat.ofHom m)) eq).trans
        (Spec.map_comp (CommRingCat.ofHom (algebraMap K[X] (A₀))) (CommRingCat.ofHom (affineGeneric K)))
    exact (congrArg (· ≫ parameterLineChart K) e).trans (Category.assoc _ _ _)
  change (Spec.map _ ≫ puncturedLineGenericPoint K (j₀)) ≫ (inc) = _
  rw [Category.assoc,rational,← Spec.map_comp]
  rfl

variable (k : Type) [Field k] [Fintype k] [Algebra k K] {S : Type} [Field S] [Finite S] [CharP S 2]
    (ψ : AddChar k S)
local notation "coeff" => finiteEtale_fibre k (A₀) (t₀)
local notation "L₀" => characterSheaf (t₀) (coeff).1 ψ
local notation "G₀" => (arithmeticPullback (inc) (ModuleCat.{0} S)).obj (L₀)

omit [IsAlgClosed K] [Fintype k] in
private theorem affineGeneric_constants (a : k) : affineGeneric K (algebraMap k (A₀) a) = algebraMap k (F₀) a := by
  rw [IsScalarTower.algebraMap_apply k K[X] (A₀), affineGeneric_apply,← IsScalarTower.algebraMap_apply]

omit [IsAlgClosed K] in
private theorem affineGeneric_parameter : affineGeneric K (t₀) = RatFunc.X :=
  (affineGeneric_apply K X).trans RatFunc.algebraMap_X

variable {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)

/-- The Artin–Schreier line of the coordinate, restricted to the prescribed open, with
its original rank-one generic representation. -/
def puncturedCoordinateCharacterSystem : GenericCurveLocalSystem K (j₀) (characterLine (character ψ root)) :=
  (genericCharacterLine (j₀) ψ root (t₀) (coeff).1 (affineGeneric K) (affineGeneric_constants K k)
    (inc) (punctured_affine_generic K T pole) (affineGeneric_parameter K)).val

theorem puncturedCoordinateCharacterSystem_sheaf :
    (puncturedCoordinateCharacterSystem K T pole k ψ root).F = (G₀) :=
  (genericCharacterLine (j₀) ψ root (t₀) (coeff).1 (affineGeneric K) (affineGeneric_constants K k)
    (inc) (punctured_affine_generic K T pole) (affineGeneric_parameter K)).property

include pole in
/-- The finite-coefficient conductor formula for every small realization of the
coordinate character, using the valuations above its specified geometric punctures. -/
theorem puncturedCoordinateCharacter_eulerPoincare [NeZero (2 : K)]
    (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (L : GenericCurveLocalSystem K (j₀) (characterLine (character ψ root)))
    [Fintype (punctures K (j₀))] (O : punctures K (j₀) → ValuationSubring (E₀))
    (above : ∀ x : T, (O (coordinatePunctureEquiv K T x)).comap (algebraMap (F₀) (E₀)) =
      (FixedSquareEllipticOpen.parameterPlace x.val).valuationSubring) : L.eulerPoincare O := by
  let e := coordinatePunctureEquiv K T
  let rho := characterLine (character ψ root)
  let sys := puncturedCoordinateCharacterSystem K T pole k ψ root
  have rank : (sys.compactEuler : ℝ) = (puncturedCharacterRank K T pole k ψ 0 : ℝ) -
      puncturedCharacterRank K T pole k ψ 1 + puncturedCharacterRank K T pole k ψ 2 := by
    unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
    dsimp only [sys]
    rw [puncturedCoordinateCharacterSystem_sheaf]
    push_cast
    rfl
  let sw (x : punctures K (j₀)) := coefficientSwan (O x) rho
  have sum_one : ∑ x : T, sw (e x) = 1 := by
    let p := ringChar k
    have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
    let : Algebra (ZMod p) k := ZMod.algebra _ _
    simpa only [natDegree_X,Nat.cast_one] using
      polynomialCharacterSwan_sum (p := p) ψ nt (X : K[X]) (by simp) (by simp) root T pole (fun x ↦ O (e x)) above
  have finite (x : T) : sw (e x) ≠ ⊤ :=
    (ENNReal.lt_top_of_sum_ne_top (sum_one ▸ ENNReal.one_ne_top) (Finset.mem_univ x)).ne
  have count : Nat.card (punctures K (j₀)) = T.card := by
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have eq := puncturedCharacter_absoluteEuler K T pole k ψ nt odd root (fun x ↦ O (e x)) above
  change _ = _ - (∑ x : T, sw (e x)).toReal at eq
  rw [ENNReal.toReal_sum (fun x _ ↦ finite x), e.sum_comp (fun y ↦ (sw y).toReal)] at eq
  unfold GenericCurveLocalSystem.eulerPoincare
  rw [L.compactEuler_eq sys,rank,Module.finrank_self,Nat.cast_one,one_mul,count]
  exact eq

end DimensionGrowth.Fourier
