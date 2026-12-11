/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPoints
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePrincipalChartTrace

/-! Excision of translated Artin–Schreier and Kummer points. The two
affine point counts use the same polynomial coordinates, offset and scale
as the original open, in every extension. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E F : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Field F]
    [Algebra k E] [Algebra F E] {m n : ℕ}
    (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t₀" => extendVec j.toRingHom z
local notation "rat" => {x : Vec E n // extendVec j.toRingHom x ∈ A.domain (t₀)}

def polynomialChartTwistPoints (I : Ideal (Poly F n)) (P Q : Poly F n) (q : ℕ) (a b : E) :=
  Σ x : {v : Vec E n // (∀ f ∈ I, aeval v f = 0) ∧ aeval v Q ≠ 0},
    {w : E // w^q-w = aeval x.val P-a} × {y : E // b*y^2 = aeval x.val Q}

theorem residueClosureIdeal_le_boundary {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m) (desc : A.definedOver) :
    residueClosureIdeal A t ≤ residueBoundaryIdeal A t := by
  intro f hf x hx
  apply hx.1
  rw [← residueClosureIdeal_map A t desc]
  exact Ideal.mem_map_of_mem _ hf

/-- Geometrically, the translated fixed points of the ambient affine unit
chart split into those of the original open and the whole closed complement. -/
@[no_expose] def boundaryTwistPointsEquiv (I J : Ideal (Poly F n)) (inc : I ≤ J) (P Q : Poly F n)
    (cut : ∀ x : Vec E n, ((∀ f ∈ I, aeval x f = 0) ∧ ¬ ∀ f ∈ J, aeval x f = 0) ↔
      extendVec j.toRingHom x ∈ A.domain (t₀))
    (unit : ∀ x : rat, aeval x.val Q ≠ 0)
    (values : ∀ x : rat, j (aeval x.val P) = A.value (t₀) (extendVec j.toRingHom x.val) ∧
      j (aeval x.val Q) = A.unit (t₀) (extendVec j.toRingHom x.val))
    (g : k × Bool) (D : DeckTwistCoordinates j g) :
    polynomialChartTwistPoints I P Q (Fintype.card k) D.offset D.scale ≃
      phaseTranslatedLifts j A desc z g ⊕ polynomialChartTwistPoints J P Q (Fintype.card k) D.offset D.scale := by
  classical
  let X₀ := {x : Vec E n // (∀ f ∈ I, aeval x f = 0) ∧ aeval x Q ≠ 0}
  let Z₀ := {x : Vec E n // (∀ f ∈ J, aeval x f = 0) ∧ aeval x Q ≠ 0}
  let o (x : X₀) := extendVec j.toRingHom x.val ∈ A.domain (t₀)
  let roots (x : Vec E n) := {w : E // w^Fintype.card k-w = aeval x P-D.offset} × {y : E // D.scale*y^2 = aeval x Q}
  let e : {x : X₀ // o x} ≃ rat := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,((cut x.val).mpr x.property).1, unit x⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have boundary (x : X₀) : ¬ o x ↔ ∀ f ∈ J, aeval x.val f = 0 := by
    have h := cut x.val
    rw [and_iff_right x.property.1] at h
    exact (not_congr h).symm.trans not_not
  let c : {x : X₀ // ¬ o x} ≃ Z₀ := {
    toFun x := ⟨x.val.val, (boundary x.val).mp x.property, x.val.property.2⟩
    invFun x := ⟨⟨x.val,(fun f hf ↦ x.property.1 f (inc hf)),x.property.2⟩,
      (boundary _).mpr x.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let s := Equiv.sumCompl o
  let h := (Equiv.sigmaCongrLeft (β := fun x : X₀ ↦ roots x.val) s).symm.trans
    (Equiv.sumSigmaDistrib (fun a ↦ roots (s a).val))
  let b := translatedLiftsOfPointEquiv j A desc z e (fun x ↦ aeval x.val.val P) (fun x ↦ aeval x.val.val Q)
    (fun x ↦ values (e x)) g D
  exact h.trans (b.sumCongr (Equiv.sigmaCongr c (fun _ ↦ Equiv.refl _)))

end DimensionGrowth.Deligne
