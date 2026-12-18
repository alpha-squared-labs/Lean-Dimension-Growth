/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.TangentPoint
public import DimensionGrowth.Sharp.AxisCertificate
public import DimensionGrowth.Sharp.FrameCertificate
public import DimensionGrowth.Sharp.BoundedNormals
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

variable [CharZero k] [IsAlgClosed k]

theorem closedIrred : Irreducible (geometric F) ↔ Irreducible F := by
  let e := IsAlgClosure.equiv k k (Alg k)
  have E : e.toRingEquiv.toRingHom = algebraMap k (Alg k) :=
    RingHom.ext fun a ↦ e.commutes a
  rw [geometric,←E]
  exact MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin n) e.toRingEquiv)

theorem planeWithAxis (hom : F.IsHomogeneous d) (irr : Irreducible F) (hd : 2 ≤ d)
    (on : eval x F = 0) (out : eval y F ≠ 0) (sm : gradientAt F x ≠ 0) :
    ∃ L : Vec k 3 →ₗ[k] Vec k n, Function.Injective L ∧ x ∈ L.range ∧ y ∈ L.range ∧
      Irreducible (linearPullback L F) := by
  let L := FractionRing (Poly k n)
  let j := (algebraMap (Poly k n) L).comp C
  let φ := (algebraMap L (Alg L)).comp j
  obtain ⟨P,ne,de,hit⟩ := SharpPlane.axisTest ⟨hom,closedIrred.mpr irr⟩ hd x y on out sm
  obtain ⟨w,val⟩ := boundedPolynomialValue P ne de
  let z : Vec k n := fun i ↦ ((w i).val:k)
  have nz : eval (φ ∘ z) P ≠ 0 := by simpa only [z,Function.comp_def,map_natCast] using val
  have ok := hit z nz
  refine ⟨ternaryFrameMap ![z,x,y],SharpFrame.injectiveOfIntegral _ _ ok hd,
    ⟨![0,1,0],?_⟩,⟨![0,0,1],?_⟩,?_⟩
  · rw [SharpPlane.frame_value];simp
  · rw [SharpPlane.frame_value];simp
  · rw [←restricted_eq_linearPullback]
    exact closedIrred.mp ok.2

theorem markedPlane (hom : F.IsHomogeneous d) (irr : Irreducible F) (hd : 2 ≤ d)
    (tip : polar F v ≠ 0) :
    ∃ L : Vec k 3 →ₗ[k] Vec k n, Function.Injective L ∧ v ∈ L.range ∧
      Irreducible (linearPullback L F) := by
  obtain ⟨U,s⟩ := existsGeneral irr
  obtain ⟨x,on,nz⟩ := (s.on.and (s.avoid (properPolar hom (by omega) irr tip))).exists
  have sm : gradientAt F x ≠ 0 := fun e ↦ nz ((Jdot ..).trans (by rw [e,zero_dotProduct]))
  have out : ∃ t : k, eval (x+t • v) F ≠ 0 := by
    by_contra! bad
    obtain ⟨p,ev,der⟩ := affineLine_polar_evaluation F x v
    have e : p = 0 := Polynomial.funext fun t ↦ by rw [ev,bad,Polynomial.eval_zero]
    exact nz (by simpa [e] using (der 0).symm)
  obtain ⟨t,ht⟩ := out
  have nt : t ≠ 0 := by rintro rfl; simp [on] at ht
  obtain ⟨L,inj,hx,hv,good⟩ := planeWithAxis hom irr hd on ht sm
  refine ⟨L,inj,?_,good⟩
  simpa [inv_smul_smul₀ nt] using L.range.smul_mem t⁻¹ (L.range.sub_mem hv hx)

end DimensionGrowth.SharpTest

