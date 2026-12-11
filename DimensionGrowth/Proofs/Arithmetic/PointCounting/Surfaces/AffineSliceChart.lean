/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceAuxiliary
import Mathlib.Algebra.MvPolynomial.Funext

/-! Pull the auxiliary form back to the original integral coordinates.
The change of chart is an invertible linear map of the projective cones. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The linear map (z,h) ↦ (z-h a,l h) on the projective cone. -/
def dilationChange (l : k) (a : Vec k n) : Vec k (n+1) →ₗ[k] Vec k (n+1) where
  toFun y := Fin.append (fun i ↦ y (i.castAdd 1) - y ((0 : Fin 1).natAdd n)*a i)
    (fun _ : Fin 1 ↦ l*y ((0 : Fin 1).natAdd n))
  map_add' y z := by
    funext i; cases i using Fin.addCases <;> simp only [Pi.add_apply, Fin.append_left, Fin.append_right] <;> ring
  map_smul' b y := by
    funext i; cases i using Fin.addCases <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.append_left, Fin.append_right] <;> ring

theorem dilationChange_apply (l : k) (a z : Vec k n) (h : k) :
    dilationChange l a (Fin.append z (fun _ : Fin 1 ↦ h)) =
      Fin.append (z-h • a) (fun _ : Fin 1 ↦ l*h) := by
  simp [dilationChange,Fin.append_left,Fin.append_right]; rfl

omit [Field k] in
theorem dilationChart_splitLast (y : Vec k (n+1)) :
    ∃ (z : Vec k n) (h : k), y = Fin.append z (fun _ : Fin 1 ↦ h) := by
  refine ⟨fun i ↦ y (i.castAdd 1),y ((0 : Fin 1).natAdd n),?_⟩
  funext i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]
  | right j => rw [Fin.append_right,Subsingleton.elim j 0]

theorem dilationChange_inverse {l : k} (nl : l ≠ 0) (a : Vec k n) (y : Vec k (n+1)) :
    dilationChange l a (dilationChange l⁻¹ (-(l⁻¹ • a)) y) = y := by
  obtain ⟨z,h,rfl⟩ := dilationChart_splitLast y
  rw [dilationChange_apply,dilationChange_apply]
  congr 1
  · ext i; simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]; ring
  · simp [nl]

theorem dilationChange_closure [Infinite k] (f : Poly k n) (l : k) (a : Vec k n) :
    linearPullback (dilationChange l a) (affineCubicClosure f l a) =
      C (l^3) * affineCubicClosure f 1 0 := by
  apply MvPolynomial.funext
  intro y
  obtain ⟨z,h,rfl⟩ := dilationChart_splitLast y
  rw [eval_linearPullback,dilationChange_apply,affineCubicClosure_value,map_mul,eval_C,affineCubicClosure_value,
    smul_sub,smul_smul,sub_add_cancel,one_smul,smul_zero,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(homogeneousComponent_mem i f).eval_smul,mul_pow]
  have exp : l^(3-i)*l^i = l^3 := by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  calc
    _ = (l^(3-i)*l^i)*(h^(3-i)*eval z (homogeneousComponent i f)) := by ring
    _ = _ := by rw [exp]

/-- Pulling a covering form back to the original chart preserves its
degree and the properness of the intersection. -/
theorem affineCut_pullback {K : Type} [Field K] [NumberField K] {n m : ℕ} {f : Poly K n} {B : ℝ}
    {l : K} {a : Vec K n} {P : Poly K (n+1)} (nl : l ≠ 0) (hom : P.IsHomogeneous m)
    (proper : ¬ affineCubicClosure f l a ∣ P) (van : ∀ x ∈ zeroBox f B, eval (dilationVector a x l) P = 0) :
    ∃ H : Poly K (n+1), H.IsHomogeneous m ∧ ¬ affineCubicClosure f 1 0 ∣ H ∧
      ∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0 := by
  let L := dilationChange l a
  let J := dilationChange l⁻¹ (-(l⁻¹ • a))
  have inverse (G : Poly K (n+1)) : linearPullback J (linearPullback L G) = G := by
    apply MvPolynomial.funext
    intro y; rw [eval_linearPullback,eval_linearPullback,dilationChange_inverse nl]
  refine ⟨linearPullback L P,homogeneous_linearPullback L hom,?_,?_⟩
  · intro divides
    have unit : IsUnit (C (l^3) : Poly K (n+1)) := (pow_ne_zero 3 nl).isUnit.map C
    have d : linearPullback L (affineCubicClosure f l a) ∣ linearPullback L P := by
      rw [dilationChange_closure,unit.mul_left_dvd]; exact divides
    exact proper (by simpa only [inverse] using map_dvd (linearPullback J) d)
  · intro x hx
    rw [eval_linearPullback,← Fin.append_right_eq_snoc x (fun _ : Fin 1 ↦ (1:K)),dilationChange_apply,one_smul,mul_one]
    exact van x hx

/-- A proper homogeneous cut of the ordinary closure, in the coordinates
in which all affine points have last coordinate one. -/
theorem coarseAffine_originalCut (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K]
    (ν c η : ℝ) (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) →
      ∃ (m : ℕ) (H : Poly K 4), (m:ℝ) ≤ D*B^(1/2+η:ℝ) ∧ H.IsHomogeneous m ∧
        ¬ affineCubicClosure f 1 0 ∣ H ∧ ∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0 := by
  obtain ⟨D,hD,cut⟩ := coarseAffine_auxiliary aux K ν c η threshold hc hη
  refine ⟨D,hD,?_⟩
  intro f B hB deg smooth high
  obtain ⟨l,a,m,P,nl,bound,hom,proper,van⟩ := cut f B hB deg smooth high
  obtain ⟨H,hm,pr,pts⟩ := affineCut_pullback nl hom proper van
  exact ⟨m,H,bound,hm,pr,pts⟩

end DimensionGrowth
