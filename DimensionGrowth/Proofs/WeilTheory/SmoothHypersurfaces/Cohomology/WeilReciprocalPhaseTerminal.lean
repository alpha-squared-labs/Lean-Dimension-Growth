/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseImage

/-! Removing the common monomial on a universal terminal chart. Two
coefficient specializations exclude both coordinate factors in the residual
equation, so the saturation is its principal ideal already over the whole
coefficient space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] {m d : ℕ}
local notation "R₀" => CoeffRing k (m+1) d
local notation "B₀" => Poly (R₀) m
local notation "A₂" => Poly (B₀) 2
local notation "F₀" => universalPhase k (m+1) d
local notation "P₀" => Poly k (m+1)

private def originTest (F : P₀) : A₂ →+* k :=
  eval₂Hom (eval₂Hom (coefficients k (m+1) d F).toRingHom (fun _ ↦ 0)) (fun _ ↦ 0)

private theorem originPath (F : P₀) {e q : ℕ} {v : A₂ →ₐ[B₀] A₂} (path : EuclideanPath (B₀) e q v) :
    (originTest F).comp v.toRingHom = originTest F := by
  let σ : A₂ →+* k := originTest F
  have coords : σ (v (X 0)) = 0 ∧ σ (v (X 1)) = 0 := by
    induction path with
    | terminal => simp [σ,originTest]
    | leftLeaf => simp [σ,originTest,boundaryBlowupFirst]
    | rightLeaf => simp [σ,originTest,boundaryBlowupSecond]
    | leftChild _ _ _ _ ih => simp [boundaryBlowupFirst,ih]
    | rightChild _ _ _ _ ih => simp [boundaryBlowupSecond,ih]
  apply MvPolynomial.ringHom_ext
  · intro c
    change σ (v (C c)) = σ (C c)
    rw [show v (C c) = C c from v.commutes c]
  · intro j
    fin_cases j
    · change σ (v (X 0)) = σ (X 0)
      simpa only [σ,originTest,eval₂Hom_X'] using coords.1
    · change σ (v (X 1)) = σ (X 1)
      simpa only [σ,originTest,eval₂Hom_X'] using coords.2

private theorem numeratorOrigin (a : Fin (m+1)) (F : P₀) (deg : F.totalDegree ≤ d) :
    originTest F (reciprocalPhaseNumerator a (F₀) d) = eval (a.insertNth 1 (fun _ ↦ 0)) (homogeneousComponent d F) := by
  let φ := (coefficients k (m+1) d F).toRingHom
  let x : Vec k m := fun _ ↦ 0
  let y : Vec k (m+2) := Fin.cons (0:k) (a.insertNth 1 x)
  have eq : (originTest F).comp (eval₂Hom (C.comp C) (Fin.cons (X 0) (a.insertNth 1 (fun j : Fin m ↦ C (X j))))) = eval₂Hom φ y := by
    apply MvPolynomial.ringHom_ext
    · simp [φ,originTest]
    · intro j
      cases j using Fin.cases with
      | zero => simp [originTest,y]
      | succ l => obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove a l <;> simp [originTest,y,x]
  rw [show originTest F (reciprocalPhaseNumerator a (F₀) d) = eval₂ φ y (familyNumerator (F₀) d) from DFunLike.congr_fun eq _,
    ← MvPolynomial.eval_map, familyNumerator_map,specialize_universalPhase k (m+1) d F deg]
  exact homogenized_atZero F d _

abbrev reciprocalTerminalEquation {A : Type} [CommRing A] (first : Bool) (W H M : A) (q : ℕ) :=
  if first then (1-W^q)-H*M else M*(1-W^q)-H

/-- Specializing the whole coefficient family to zero, or to the pure
power of the pivot variable, detects that the residual polynomial has no
coordinate factor. These tests need no smoothness of the specialization. -/
theorem universalReciprocalTerminal_noAxis (a : Fin (m+1)) {q : ℕ} (hq : 0 < q)
    {v : A₂ →ₐ[B₀] A₂} (path : EuclideanPath (B₀) d (q+1) v)
    (first : Bool) (i j : ℕ) (axis : Fin 2) :
    ¬ X axis ∣ reciprocalTerminalEquation first (v (X 1)) (v (reciprocalPhaseNumerator a (F₀) d)) (X 0^i*X 1^j) q := by
  let pure : P₀ := (X a)^d
  have hom : pure.IsHomogeneous d := isHomogeneous_X_pow a d
  have H₀ : originTest (0:P₀) (reciprocalPhaseNumerator a (F₀) d) = 0 := by
    rw [numeratorOrigin a 0 (by simp)]
    simp
  have H₁ : originTest pure (reciprocalPhaseNumerator a (F₀) d) = 1 := by
    rw [numeratorOrigin a pure hom.totalDegree_le,homogeneousComponent_eq_self hom]
    simp [pure]
  have vanish (F : P₀) (h : X axis ∣ reciprocalTerminalEquation first (v (X 1)) (v (reciprocalPhaseNumerator a (F₀) d)) (X 0^i*X 1^j) q) :
      (if first then (1:k) - originTest F (reciprocalPhaseNumerator a (F₀) d) * ((0:k)^i*0^j)
       else (0:k)^i*0^j - originTest F (reciprocalPhaseNumerator a (F₀) d)) = 0 := by
    obtain ⟨g,eq⟩ := h
    have tr (P : A₂) : originTest F (v P) = originTest F P := DFunLike.congr_fun (originPath F path) P
    have e := congrArg (originTest F) eq
    have hx (s : Fin 2) : originTest F (X s : A₂) = 0 := eval₂Hom_X' _ _ _
    let σ : A₂ →+* k := originTest F
    have sub (x y : A₂) : σ (x-y) = σ x - σ y := σ.map_sub x y
    have mul (x y : A₂) : σ (x*y) = σ x * σ y := σ.map_mul x y
    have pow (x : A₂) (n : ℕ) : σ (x^n) = (σ x)^n := σ.map_pow x n
    change ∀ s : Fin 2, σ (X s) = 0 at hx
    change ∀ P : A₂, σ (v P) = σ P at tr
    change σ _ = σ _ at e
    cases first <;> simpa only [reciprocalTerminalEquation,Bool.false_eq_true,ite_false,ite_true,
      sub,mul,pow,σ.map_one,tr,hx,zero_pow hq.ne',sub_zero,mul_one,zero_mul] using e
  intro h
  cases first with
  | true => exact one_ne_zero (by simpa only [ite_true,H₀,zero_mul,sub_zero] using vanish 0 h)
  | false =>
    have h₀ := vanish 0 h
    have h₁ := vanish pure h
    simp only [Bool.false_eq_true,ite_false,H₀,sub_zero] at h₀
    simp only [Bool.false_eq_true,ite_false,H₁,h₀,zero_sub,neg_eq_zero] at h₁
    exact one_ne_zero h₁

/-- After cancelling the common boundary monomial in either Euclidean
orientation, the torus closure has the indicated single generator. -/
theorem universalReciprocalTerminal_ideal (a : Fin (m+1)) {q : ℕ} (hq : 0 < q)
    {v : A₂ →ₐ[B₀] A₂} (path : EuclideanPath (B₀) d (q+1) v) :
    ∃ (first : Bool) (p r : ℕ), p.gcd r = d.gcd (q+1) ∧
      torusClosureIdeal (v (reciprocalPhaseEquation a (F₀) d q)) =
        Ideal.span {reciprocalTerminalEquation first (v (X 1)) (v (reciprocalPhaseNumerator a (F₀) d)) (X 0^p*X 1^r) q} := by
  obtain ⟨i,j,p,r,gcd,order⟩ := euclideanPath_terminalPowers path
  let g (b : Bool) := reciprocalTerminalEquation b (v (X 1)) (v (reciprocalPhaseNumerator a (F₀) d)) (X 0^p*X 1^r) q
  have strict (b : Bool) (h : v (reciprocalPhaseEquation a (F₀) d q) = (X 0^i*X 1^j)*g b) :
      torusClosureIdeal (v (reciprocalPhaseEquation a (F₀) d q)) = Ideal.span {g b} := by
    rw [h]
    exact removeBoundaryMonomial (g b) i j (universalReciprocalTerminal_noAxis a hq path b p r 0)
      (universalReciprocalTerminal_noAxis a hq path b p r 1)
  rcases order with ⟨hz,hw⟩ | ⟨hw,hz⟩
  · refine ⟨true,p,r,gcd,strict _ ?_⟩
    simp only [reciprocalPhaseEquation,map_sub,map_mul,hz,hw,map_one,map_pow,g,reciprocalTerminalEquation,ite_true]
    ring
  · refine ⟨false,p,r,gcd,strict _ ?_⟩
    simp only [reciprocalPhaseEquation,map_sub,map_mul,hz,hw,map_one,map_pow,g,reciprocalTerminalEquation,Bool.false_eq_true,ite_false]
    ring

end DimensionGrowth.WeilDeformation
