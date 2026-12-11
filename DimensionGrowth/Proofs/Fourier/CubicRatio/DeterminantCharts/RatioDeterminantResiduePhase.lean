/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantNonconstantRanks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicAmplitude
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicAmplitude
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Descent of the conic chart of the determinant pencil, with its original
quadratic character and its ground-field phase. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RatioLeray
open SixRegular SixRegularPencil
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

variable {k : Type} [Field k] (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2) (U κ : k)
local notation "ι" => algebraMap k (Alg k)
local notation "G" => geometricPencil P
local notation "V" => extendVec ι v
local notation "L" => extendVec ι l
local notation "D" => (pencilPolynomial P).det
local notation "N" => pencilNumerator P v l

def residueConicPhase : Phase k 0 4 :=
  ratioPullback (dilation (determinantPencilFibre (G) (V) (L))) (ι U) (ι κ) true

private theorem geometric_determinant :
    geometric (D) = (pencilPolynomial (G)).det := by
  let φ := MvPolynomial.map (σ:=Fin 2) ι
  have e₀ : (G).M₀ = P.M₀.map ι := by
    simpa [Pencil.matrix,MovingEightPair.geometricMember] using geometricPencil_matrix P ![1,0]
  have e₁ : (G).M₁ = P.M₁.map ι := by
    simpa [Pencil.matrix,MovingEightPair.geometricMember] using geometricPencil_matrix P ![0,1]
  change φ (pencilPolynomial P).det = _
  have mat : φ.mapMatrix (pencilPolynomial P) = pencilPolynomial (G) := by
    ext i j
    simp [RingHom.mapMatrix_apply,pencilPolynomial,e₀,e₁,φ]
  rw [RingHom.map_det, mat]

theorem geometricPencil_regular_of_regular (reg : P.regular) : (G).regular := by
  obtain ⟨t,ht⟩ := reg
  refine ⟨extendVec ι t,?_⟩
  have e := MvPolynomial.map_eval ι t (D)
  change ι (eval t (D)) = eval (extendVec ι t) (geometric (D)) at e
  have evalDet {K : Type} [Field K] (A : Pencil K 6) (y : Vec K 2) :
      eval y (pencilPolynomial A).det = (A.matrix y).det := by rw [RingHom.map_det,Pencil.eval_matrix]
  rw [geometric_determinant,evalDet,evalDet] at e
  exact e ▸ (map_ne_zero ι).mpr ht

private theorem fibre_fraction (t : Vec (Alg k) 2) (hd : eval t (geometric (D)) ≠ 0) :
    pencilPhase (G) (V) (L) t = eval t (geometric (N)) / eval t (geometric (D)) := by
  apply (eq_div_iff hd).mpr
  rw [geometric_determinant,geometric_numerator,RingHom.map_det,Pencil.eval_matrix,mul_comm]
  exact Pencil.det_mul_phase _ _ _ _ (by rwa [geometric_determinant,RingHom.map_det,Pencil.eval_matrix] at hd)

private theorem residue_mask (z : Vec (Alg k) 0) (x : Vec (Alg k) 4) :
    x ∈ (residueConicPhase P v l U κ).domain z ↔
      x 2*(1-x 2) ≠ 0 ∧ ι U * (x 3)^2 = x 2*(1-x 2) ∧ eval (front (m:=2) (n:=2) x) (geometric (D)) ≠ 0 := by
  rw [geometric_determinant]
  rfl

theorem residueConicPhase_definedOver : (residueConicPhase P v l U κ).definedOver := by
  intro σ z x
  let t := front (m:=2) (n:=2) x
  have ev (Q : Poly k 2) : eval (extendVec σ.toRingHom t) (geometric Q) = σ (eval t (geometric Q)) := by
    have fixed : σ.toRingHom.comp ι = ι := RingHom.ext σ.commutes
    have e := MvPolynomial.map_eval σ.toRingHom t (geometric Q)
    rw [geometric,MvPolynomial.map_map,fixed] at e
    exact e.symm
  have cut : extendVec σ.toRingHom x ∈ (residueConicPhase P v l U κ).domain (extendVec σ.toRingHom z) ↔
      x ∈ (residueConicPhase P v l U κ).domain z := by
    rw [residue_mask,residue_mask]
    change (σ (x 2)*(1-σ (x 2)) ≠ 0 ∧ ι U * (σ (x 3))^2 = σ (x 2)*(1-σ (x 2)) ∧
      eval (extendVec σ.toRingHom t) (geometric (D)) ≠ 0) ↔ _
    have den : σ (x 2*(1-x 2)) = σ (x 2)*(1-σ (x 2)) := by simp
    have lhs : σ (ι U*(x 3)^2) = ι U*(σ (x 3))^2 := by simp
    rw [ev,←den,←lhs]
    simp only [map_ne_zero,EmbeddingLike.apply_eq_iff_eq]
    rfl
  refine ⟨cut,fun hx ↦ ?_⟩
  have hd := ((residue_mask P v l U κ z x).mp hx).2.2
  have hd' : eval (extendVec σ.toRingHom t) (geometric (D)) ≠ 0 := (ev (D)) ▸ (map_ne_zero σ).mpr hd
  constructor
  · change σ (x 3)*pencilPhase (G) (V) (L) (extendVec σ.toRingHom t) - ι κ*σ (x 2) =
      σ (x 3*pencilPhase (G) (V) (L) t - ι κ*x 2)
    rw [fibre_fraction P v l _ hd',fibre_fraction P v l _ hd,ev,ev,map_sub,map_mul,map_mul,map_div₀,σ.commutes]
  · change eval (extendVec σ.toRingHom t) (pencilPolynomial (G)).det = σ (eval t (pencilPolynomial (G)).det)
    rw [←geometric_determinant,ev]

/-- The trace formula on the ground field, written directly on the original
four coordinates, with the signed determinant still inside the sum. -/
theorem residueConicPhase_sum [Fintype k] (ψ : AddChar k ℂ) :
    extensionSum (residueConicPhase P v l U κ) (Algebra.ofId k (Alg k)) ψ 0 =
      ∑ x : Vec k 4, if x 2*(1-x 2) ≠ 0 ∧ U*(x 3)^2 = x 2*(1-x 2) ∧ regularAt P (front (m:=2) (n:=2) x)
        then (quadraticChar k (P.matrix (front (m:=2) (n:=2) x)).det : ℂ) *
          ψ (x 3*pencilPhase P v l (front (m:=2) (n:=2) x)-κ*x 2) else 0 := by
  classical
  let j := Algebra.ofId k (Alg k)
  have inv (y : k) : geometricValue j (ι y) = y := Function.leftInverse_invFun j.injective y
  unfold extensionSum
  apply Finset.sum_congr rfl
  intro x _
  let t := front (m:=2) (n:=2) x
  have ev (Q : Poly k 2) : eval (extendVec ι t) (geometric Q) = ι (eval t Q) := (MvPolynomial.map_eval ι t Q).symm
  have det : eval t (D) = (P.matrix t).det := by rw [RingHom.map_det,Pencil.eval_matrix]
  have cut : extendVec j.toRingHom x ∈ (residueConicPhase P v l U κ).domain (extendVec j.toRingHom 0) ↔
      x 2*(1-x 2) ≠ 0 ∧ U*(x 3)^2 = x 2*(1-x 2) ∧ regularAt P t := by
    rw [residue_mask]
    change (ι (x 2)*(1-ι (x 2)) ≠ 0 ∧ ι U*(ι (x 3))^2 = ι (x 2)*(1-ι (x 2)) ∧
      eval (extendVec ι t) (geometric (D)) ≠ 0) ↔ _
    have den : ι (x 2*(1-x 2)) = ι (x 2)*(1-ι (x 2)) := by simp
    have lhs : ι (U*(x 3)^2) = ι U*(ι (x 3))^2 := by simp
    rw [ev,det,←den,←lhs]
    simp only [map_ne_zero,(ι).injective.eq_iff,regularAt]
  rw [if_congr cut rfl rfl]
  split_ifs with mem
  · have hd := mem.2.2
    have hf := fibre_fraction P v l (extendVec ι t) ((ev (D)).trans (congrArg ι det) ▸ (map_ne_zero ι).mpr hd)
    rw [ev,ev,det,←Pencil.det_mul_phase P v l t hd,map_mul,mul_div_cancel_left₀ _ ((map_ne_zero ι).mpr hd)] at hf
    change (quadraticChar k (geometricValue j (eval (extendVec ι t) (pencilPolynomial (G)).det)) : ℂ) *
      extendChar (E:=k) ψ (geometricValue j (ι (x 3)*pencilPhase (G) (V) (L) (extendVec ι t)-ι κ*ι (x 2))) = _
    rw [←geometric_determinant,ev,det,inv,hf,←map_mul,←map_mul,←map_sub,inv]
    simp [extendChar,t]
  · rfl

end DimensionGrowth.RatioLeray
