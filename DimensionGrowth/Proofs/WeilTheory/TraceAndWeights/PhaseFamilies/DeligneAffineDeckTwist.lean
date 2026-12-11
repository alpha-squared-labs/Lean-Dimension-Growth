/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneRationalDeckTwists
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteEtaleSections

/-! The affine model of the translated Frobenius fixed points. Over a chart
with functions r and s, adjoin an additive root and then a square root.
Both equations are defined over the given extension field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
    {R : Type} [CommRing R] [Algebra E R] (r s : R)

local notation "P" => ArtinSchreierTwist.equation k (r-algebraMap E R D.offset)
local notation "T" => AdjoinRoot (P)
local notation "Q" => KummerSign.equation (AdjoinRoot.of (P) (algebraMap E R D.scale⁻¹*s))

abbrev affineDeckTwistRing := AdjoinRoot (Q)

theorem DeckTwistCoordinates.scale_ne : D.scale ≠ 0 := by
  intro eq
  have h := D.scale_eq
  rw [eq,map_zero] at h
  exact pow_ne_zero _ D.nonzero h.symm

/-- Sections of the spectrum functor on an affine scheme
over a field are precisely rational algebra points. -/
def affineRationalSections (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    EtaleSections (Spec.algebraMap K R) ≃ (R →ₐ[K] K) := by
  have eq : Spec.algebraMap K K = 𝟙 _ := Spec.map_id _
  exact (Equiv.subtypeEquivRight fun _ ↦ by rw [eq]).trans Spec.homEquivAlgHom

private theorem pairOver_ext {I F : Type} {leftPred rightPred : I → F → Prop}
    (x y : Σ i : I, Subtype (leftPred i) × Subtype (rightPred i)) (b : x.1 = y.1)
    (l : x.2.1.val = y.2.1.val) (r : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨i,u,v⟩
  rcases y with ⟨j,w,z⟩
  cases b
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext l) (Subtype.ext r)))

/-- Rational points on the affine twist, retaining the point of the base
chart as well as both root coordinates. -/
@[no_expose] def affineDeckTwistPointsEquiv :
    (affineDeckTwistRing j g D r s →ₐ[E] E) ≃
    Σ x : R →ₐ[E] E, {v : E // v^Fintype.card k-v = x r-D.offset} ×
      {w : E // D.scale*w^2 = x s} := by
  let base (h : affineDeckTwistRing j g D r s →ₐ[E] E) := (h.comp (AdjoinRoot.ofAlgHom E (Q))).comp (AdjoinRoot.ofAlgHom E (P))
  let v (h : affineDeckTwistRing j g D r s →ₐ[E] E) := h (AdjoinRoot.of (Q) (AdjoinRoot.root (P)))
  let w (h : affineDeckTwistRing j g D r s →ₐ[E] E) := h (AdjoinRoot.root (Q))
  have av (h) : (v h)^Fintype.card k-v h = base h r-D.offset := by
    have eq := congrArg (h.comp (AdjoinRoot.ofAlgHom E (Q))) (ArtinSchreierTwist.generator_equation k (r-algebraMap E R D.offset))
    have e : (v h)^Fintype.card k-v h = base h (r-algebraMap E R D.offset) := by
      rw [map_sub (h.comp _),map_pow (h.comp _)] at eq
      exact eq
    exact e.trans (by rw [map_sub,(base h).commutes]; rfl)
  have sw (h) : D.scale*(w h)^2 = base h s := by
    have eq := congrArg h (KummerSign.root_square (AdjoinRoot.of (P) (algebraMap E R D.scale⁻¹*s)))
    change h ((AdjoinRoot.root (Q))^2) = base h (algebraMap E R D.scale⁻¹*s) at eq
    have e : (w h)^2 = base h (algebraMap E R D.scale⁻¹*s) := (map_pow h _ 2).symm.trans eq
    rw [e,map_mul (base h),(base h).commutes]
    change D.scale*(D.scale⁻¹*base h s) = _
    rw [← mul_assoc,mul_inv_cancel₀ (D.scale_ne j g),one_mul]
  let points (h) := Sigma.mk (β := fun x : R →ₐ[E] E ↦
      {u : E // u^Fintype.card k-u = x r-D.offset} × {u : E // D.scale*u^2 = x s})
    (base h) (⟨v h,av h⟩,⟨w h,sw h⟩)
  apply Equiv.ofBijective points
  constructor
  · intro h₁ h₂ eq
    have b := congrArg Sigma.fst eq
    have a := congrArg (fun x ↦ x.2.1.val) eq
    have u := congrArg (fun x ↦ x.2.2.val) eq
    exact AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext' b a) u
  · rintro ⟨x,⟨a,ha⟩,⟨u,hu⟩⟩
    have ae : (P).eval₂ x a = 0 := by
      simp only [ArtinSchreierTwist.equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C]
      change a^Fintype.card k - (a+x (r-algebraMap E R D.offset)) = 0
      rw [map_sub,x.commutes]
      change a^Fintype.card k-(a+(x r-D.offset)) = 0
      linear_combination ha
    let l := AdjoinRoot.liftAlgHom (P) x a ae
    have ue : (Q).eval₂ l u = 0 := by
      simp only [KummerSign.equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
      change u^2-l (AdjoinRoot.of (P) (algebraMap E R D.scale⁻¹*s)) = 0
      rw [show l (AdjoinRoot.of (P) _) = x _ from AdjoinRoot.liftAlgHom_of ..,map_mul x,x.commutes]
      change u^2-D.scale⁻¹*x s = 0
      rw [← hu,← mul_assoc,inv_mul_cancel₀ (D.scale_ne j g),one_mul,sub_self]
    let h := AdjoinRoot.liftAlgHom (Q) l u ue
    have b : base h = x := by ext t; simp [base,h,l]
    have aeq : v h = a := by simp [v,h,l]
    have ueq : w h = u := by simp [w,h]
    exact ⟨h,pairOver_ext _ _ b aeq ueq⟩

end DimensionGrowth.Deligne
