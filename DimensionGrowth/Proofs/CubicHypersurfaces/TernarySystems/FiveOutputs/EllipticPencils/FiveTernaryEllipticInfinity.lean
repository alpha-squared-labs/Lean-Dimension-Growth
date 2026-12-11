/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticPencil
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanPolynomialCover
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! After the cubic base change `t = 1/u³` the square-centre elliptic
pencil has a polynomial Weierstrass model smooth at `u = 0`. Both the
admissible generic coordinate change and the good special fibre are explicit. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical IntermediateField
namespace DimensionGrowth
namespace FixedSquareEllipticInfinity

def quarticI {R : Type} [CommRing R] (a b c h : R) := b^2 - 3*a*c + 12*h

def quarticJ {R : Type} [CommRing R] (a b c h : R) :=
  72*b*h + 9*a*b*c - 27*c^2 - 27*a^2*h - 2*b^3

def shortCurve {R : Type} [CommRing R] (I J third : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, -third*I, -third^3*J⟩

/-- Polynomial coefficients on the cubic cover of the pencil parameter.
`third` is the inverse of 3 in the coefficient field. -/
def model {R : Type} [CommRing R] (m d e third u : R) : WeierstrassCurve R :=
  let a := 4 + (4*m-2*e)*u^3
  let b := -6 + (e^2-2*d-10*m)*u^3
  let c := 2*e + (4*m+2*e*(d+m))*u^3
  let h := (1+(d+m)*u^3)^2
  let I := u^2 * quarticI a b c h
  let J := u^3*(72*b*h + 9*a*b*c - 2*b^3) - 27*u^6*c^2 - 27*a^2*h
  shortCurve I J third

private theorem model_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m d e s u : R) :
    (model m d e s u).map f = model (f m) (f d) (f e) (f s) (f u) := by
  ext <;> simp [WeierstrassCurve.map, model, quarticI, shortCurve, map_ofNat]

theorem quarticInvariants {R : Type} [CommRing R] (m d e t : R) :
    let W := (fixedSquareDoubleCover m d e t).curve
    let a := 4*(m+t)-2*e
    let b := e^2-2*d-10*m-6*t
    let c := 4*m+2*e*(d+m+t)
    let h := (d+m+t)^2
    W.a₂^2 - 3*W.a₄ = quarticI a b c h ∧
      -2*W.a₂^3 + 9*W.a₂*W.a₄ - 27*W.a₆ = quarticJ a b c h := by
  dsimp [fixedSquareDoubleCover, QuarticDoubleCover.curve, quarticI, quarticJ]
  constructor <;> ring

variable {k : Type} [Field k] [NeZero (3:k)]

/-- Admissible change of Weierstrass coordinates on the punctured
parameter line. This identity also holds in the function field. -/
theorem admissibleChange (m d e u : k) (unit : u ≠ 0) :
    ∃ C : VariableChange k, C • (fixedSquareDoubleCover m d e (u^3)⁻¹).curve =
      model m d e (3:k)⁻¹ u := by
  let t := (u^3)⁻¹
  let W := (fixedSquareDoubleCover m d e t).curve
  let a := 4*(m+t)-2*e
  let b := e^2-2*d-10*m-6*t
  let c := 4*m+2*e*(d+m+t)
  let h := (d+m+t)^2
  have ai : 4+(4*m-2*e)*u^3 = u^3*a := by dsimp [a,t]; field_simp; ring
  have bi : -6+(e^2-2*d-10*m)*u^3 = u^3*b := by dsimp [b,t]; field_simp; ring
  have ci : 2*e+(4*m+2*e*(d+m))*u^3 = u^3*c := by dsimp [c,t]; field_simp; ring
  have hi : (1+(d+m)*u^3)^2 = u^6*h := by dsimp [h,t]; field_simp; ring
  obtain ⟨hi₄,hi₆⟩ := quarticInvariants m d e t
  change W.a₂^2-3*W.a₄ = quarticI a b c h at hi₄
  change -2*W.a₂^3+9*W.a₂*W.a₄-27*W.a₆ = quarticJ a b c h at hi₆
  let v := Units.mk0 u unit
  let C : VariableChange k := ⟨(v^2)⁻¹, -W.a₂ / 3, 0, 0⟩
  have zi : W.a₁ = 0 := rfl
  have zj : W.a₃ = 0 := rfl
  have inv : ((C.u⁻¹ : kˣ):k) = u^2 := by simp [C,v]
  have scaleI : u^2*quarticI (u^3*a) (u^3*b) (u^3*c) (u^6*h) = u^8 * quarticI a b c h := by
    unfold quarticI
    ring
  have scaleJ : u^3*(72*(u^3*b)*(u^6*h) + 9*(u^3*a)*(u^3*b)*(u^3*c) - 2*(u^3*b)^3) -
      27*u^6*(u^3*c)^2 - 27*(u^3*a)^2*(u^6*h) = u^12 * quarticJ a b c h := by
    unfold quarticJ
    ring
  refine ⟨C,?_⟩
  change C • W = _
  unfold model
  dsimp only
  rw [ai,bi,ci,hi,scaleI,scaleJ,←hi₄,←hi₆]
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv, zi, zj, shortCurve, C,
    mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] <;> field_simp <;> ring

def integralCurve (m d e : k) : WeierstrassCurve (Polynomial k) :=
  model (Polynomial.C m) (Polynomial.C d) (Polynomial.C e) (Polynomial.C (3:k)⁻¹) X

/-- At zero the model is the constant smooth cubic `Y² = X³ + 16`. -/
theorem specialFibre (m d e : k) :
    (integralCurve m d e).map (evalRingHom 0) = (⟨0,0,0,0,16⟩ : WeierstrassCurve k) := by
  rw [integralCurve, model_map]
  simp only [coe_evalRingHom, eval_C, eval_X]
  ext <;> simp [model, shortCurve, quarticI]
  field_simp
  ring

/-- The integral discriminant is a unit at the origin of the cubic
cover, uniformly in all three original frequencies. -/
theorem discriminant_at_zero [NeZero (2:k)] (m d e : k) :
    (integralCurve m d e).Δ.eval 0 ≠ 0 := by
  have spec := congrArg WeierstrassCurve.Δ (specialFibre m d e)
  rw [map_Δ] at spec
  change (integralCurve m d e).Δ.eval 0 = _ at spec
  rw [spec]
  have nz : (2:k)^12 * 3^3 ≠ 0 := mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ (NeZero.ne _))
  convert neg_ne_zero.mpr nz using 1
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

/-- The integral model has the required generic fibre over `k(u)`. -/
theorem genericFibre (m d e : k) :
    let φ := algebraMap k (RatFunc k)
    ∃ C : VariableChange (RatFunc k), C • (fixedSquareDoubleCover (φ m) (φ d) (φ e) ((RatFunc.X : RatFunc k)^3)⁻¹).curve =
      (integralCurve m d e).map (algebraMap (Polynomial k) (RatFunc k)) := by
  intro φ
  let : NeZero (3:RatFunc k) := ⟨fun h ↦ NeZero.ne (3:k) (φ.injective (by simpa only [map_ofNat, map_zero] using h))⟩
  rw [integralCurve, model_map]
  simpa only [RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_inv₀, map_ofNat, φ, RatFunc.algebraMap_eq_C]
    using admissibleChange (φ m) (φ d) (φ e) RatFunc.X RatFunc.X_ne_zero

/-- The subfield generated by the pencil parameter is exactly the cubic
subfield of the covering line. Thus this explicit base change is separable
of degree three in every residue characteristic used in the application. -/
theorem cubicCover :
    let B := k⟮((RatFunc.X : RatFunc k)^3)⁻¹⟯
    Module.finrank B (RatFunc k) = 3 ∧ Algebra.IsSeparable B (RatFunc k) := by
  intro B
  let P := (X : Polynomial k)^3
  have val : KloostermanPolynomialCover.value P = (RatFunc.X : RatFunc k)^3 := by
    simp [KloostermanPolynomialCover.value, P]
  have eq : B = KloostermanPolynomialCover.base P := by
    unfold KloostermanPolynomialCover.base
    rw [val]
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.inv_mem k⟮(RatFunc.X : RatFunc k)^3⟯ (IntermediateField.mem_adjoin_simple_self k _))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using B.inv_mem (IntermediateField.mem_adjoin_simple_self k ((RatFunc.X : RatFunc k)^3)⁻¹)
  have degree : P.natDegree = 3 := by simp [P]
  have sep : P.derivative ≠ 0 := by
    rw [show P = X^3 from rfl, derivative_X_pow]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (NeZero.ne (3:k))) (pow_ne_zero _ X_ne_zero)
  let assertion (S : IntermediateField k (RatFunc k)) : Prop :=
    Module.finrank S (RatFunc k) = 3 ∧ Algebra.IsSeparable S (RatFunc k)
  change assertion B
  rw [eq]
  exact ⟨(KloostermanPolynomialCover.extension_degree P).trans degree, (KloostermanPolynomialCover.finite_separable P sep).2⟩

end FixedSquareEllipticInfinity
end DimensionGrowth
