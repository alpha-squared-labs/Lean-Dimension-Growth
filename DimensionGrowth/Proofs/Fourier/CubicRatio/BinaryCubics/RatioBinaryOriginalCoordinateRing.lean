/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraph

/-! Identify the localized reduced coordinate ring of the binary cubic's
original five-coordinate phase graph with the spatial open in affine
three-space, retaining the exact phase function. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray RegularTernaryCentre
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
variable {k : Type} [Field k]
local notation "K" => Alg k
local notation "D" => (X (2 : Fin 3) * (1-X 2) : Poly (Alg k) 3)
local notation "R" => Localization.Away (D)
local notation "j" => algebraMap (Poly (Alg k) 3) (R)

def liftedBinaryNumerator (P : Poly k 2) (U : k) (w : Vec K 3) : Poly K 3 :=
  C (algebraMap k (Alg k) U)*jointCubic 0 1 P + (C (w 0)*X 0 + C (w 1)*X 1 - C (w 2)*X 2)*(D)

variable (P : Poly k 2) (U : k) (w : Vec (Alg k) 3)
local notation "N" => liftedBinaryNumerator P U w
local notation "s" => (![chartFraction (D) (N),1] : Fin 2 → (R))
local notation "head" z:arg => front (m:=3) (n:=2) z
local notation "δ" z:arg => (z 2*(1-z 2))

private theorem binaryGraph_equations (z : Vec K 5) :
    z ∈ graphSource P U w ↔ (δ z) ≠ 0 ∧ (δ z) * z 3 = eval (head z) (N) ∧ z 4=1 := by
  rw [originalMask]
  simp only [originalEquations,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    map_sub,map_one,map_mul,map_add,eval_X,eval_C,eval_jointCubic,binaryDen,sub_eq_zero,
    liftedBinaryNumerator]
  change (δ z) ≠ 0 ∧ (z 3 - (w 0*z 0 + w 1*z 1) + w 2*z 2) * (δ z) =
    algebraMap k (Alg k) U * eval ![z 0,z 1] (geometric P) ∧ z 4=1 ↔
    (δ z) ≠ 0 ∧ (δ z)*z 3 = algebraMap k (Alg k) U * eval ![z 0,z 1] (geometric P) +
      (w 0*z 0 + w 1*z 1 - w 2*z 2)*(δ z) ∧ z 4=1
  constructor <;> rintro ⟨d,h,a⟩ <;> refine ⟨d,?_,a⟩ <;> linear_combination h

private theorem eval_base (h : (R) →ₐ[K] K) (f : Poly K 3) :
    h ((j) f) = eval (fun i : Fin 3 ↦ h ((j) (X i))) f := by
  let e : Poly K 3 →ₐ[K] K := h.comp (Algebra.algHom K (Poly K 3) (R))
  have eq : e = aeval (fun i : Fin 3 ↦ h ((j) (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    change h ((j) (X i)) = (aeval (fun t : Fin 3 ↦ h ((j) (X t)))) (X i)
    rw [aeval_X]
  change e f = _
  rw [eq,aeval_eq_eval]

/-- The original source is the principal graph of exactly the two trailing
coordinates consisting of its regular fraction and the constant unit. -/
theorem binaryOriginalGraph_eq_chartGraph :
    graphSource P U w = chartGraphPoints (D) (s) := by
  ext z
  rw [binaryGraph_equations]
  constructor
  · rintro ⟨un,e,b⟩
    have u : IsUnit (aeval (head z) (D)) := by
      rw [map_mul,map_sub,map_one,aeval_X]
      exact isUnit_iff_ne_zero.mpr un
    let h := IsLocalization.Away.liftAlgHom (D) (f := aeval (head z)) u (S := R)
    have base (f : Poly K 3) : h ((j) f) = eval (head z) f := by
      change IsLocalization.Away.lift (D) u ((j) f) = _
      rw [IsLocalization.Away.lift_eq]
      exact DFunLike.congr_fun (show (aeval (head z)).toRingHom = eval (head z) from rfl) f
    have hd : eval (head z) (D) = (δ z) := by rw [map_mul,map_sub,map_one,eval_X];rfl
    have phase : h (chartFraction (D) (N)) = z 3 := by
      apply mul_left_cancel₀ un
      calc
        (δ z) * h (chartFraction (D) (N)) = h ((j) (D) * chartFraction (D) (N)) := by rw [map_mul,base,hd]
        _ = eval (head z) (N) := by rw [chartFraction_equation,base]
        _ = (δ z) * z 3 := e.symm
    refine ⟨h,funext (Fin.addCases (m:=3) (n:=2) (fun i ↦ ?_) (fun i ↦ ?_))⟩
    · change h ((chartGraphCoordinates (D) (s)) _) = _
      rw [chartGraphCoordinates,Fin.append_left]
      exact (base (X i)).trans (eval_X ..)
    · change h ((chartGraphCoordinates (D) (s)) _) = _
      rw [chartGraphCoordinates,Fin.append_right]
      fin_cases i
      · exact phase
      · exact (map_one h).trans b.symm
  · rintro ⟨h,rfl⟩
    let z := h ∘ chartGraphCoordinates (D) (s)
    have frontEq : (head z) = (fun i : Fin 3 ↦ h ((j) (X i))) := by
      funext i
      exact congrArg h (Fin.append_left _ _ i)
    have a (f : Poly K 3) : h ((j) f) = eval (head z) f := by rw [frontEq]; exact eval_base h f
    have den : h ((j) (D)) = (δ z) := by rw [a,map_mul,map_sub,map_one,eval_X];rfl
    change (δ z) ≠ 0 ∧ (δ z) * h (chartFraction (D) (N)) = eval (head z) (N) ∧ h 1=1
    refine ⟨den ▸ ((IsLocalization.Away.algebraMap_isUnit (S:=R) (D)).map h).ne_zero,?_,map_one h⟩
    rw [←den,←map_mul,chartFraction_equation,a]

/-- The reduced closure of the original five-coordinate graph, localized
at its original denominator, is the affine three-dimensional principal
open. The equivalence evaluates every original polynomial, including the
coordinate of the additive phase. -/
theorem binaryOriginalGraph_coordinateRing :
    let S := graphSource P U w
    let q := Ideal.Quotient.mk (vanishingIdeal (Alg k) S)
    let g := q (binaryDen 2)
    ∃ e : Localization.Away g ≃ₐ[K] (R), ∀ f : Poly K 5,
      e (algebraMap (fourierComponentRing S) _ (q f)) = aeval (chartGraphCoordinates (D) (s)) f := by
  dsimp only
  have den : rename (Fin.castAdd 2) (D) = binaryDen (2 : Fin 5) := by
    simp only [map_mul,map_sub,map_one,rename_X,binaryDen]
    rfl
  rw [binaryOriginalGraph_eq_chartGraph,←den]
  exact ⟨chartGraphLocalizationEquiv (D) (s),chartGraphLocalizationEquiv_mk (D) (s)⟩

end DimensionGrowth.CubicRatio
