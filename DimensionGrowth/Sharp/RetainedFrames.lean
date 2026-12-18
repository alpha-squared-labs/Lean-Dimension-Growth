/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Sharp.FrameCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! Height-retaining sections of arbitrary degree, allowing a singular ternary form.
A moving column reads all monomials and a nonzero constant column prevents base points. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
namespace SharpFrame
variable {k : Type} [Field k] {n : ℕ}

private theorem restricted_eval_axis {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (A : Fin 3 → Vec k n) (i : Fin 3) : eval (Pi.single i 1) (restricted F A) = eval (A i) F := by
  rw [restricted_eq_linearPullback,eval_linearPullback]
  apply congrArg (fun v ↦ eval v F)
  funext j; simp [ternaryFrameMap,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

private theorem frameSpecialize [CharZero k] {D δ : ℕ} (F : Poly k n) (nf : F ≠ 0)
    (degree : F.totalDegree ≤ δ) (P : Poly k (3*n)) (np : P ≠ 0) (dP : P.totalDegree ≤ D)
    (T : Finset ℤ) :
    ∃ (z : TernarySeeds n (D+δ)) (bad : Finset ℤ), eval (seedColumns z 2) F ≠ 0 ∧
      bad.card ≤ D*(D+δ+4)^n ∧ ∀ t ∈ T, t ∉ bad →
        eval (ternaryFrameEntries (fun j i ↦ (integralPowerFrame (D+δ+4) z t j i : k))) P ≠ 0 := by
  let idx (i : Fin n) := finProdFinEquiv ((2:Fin 3),i)
  have injective : Function.Injective idx := fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)
  have nz : rename idx F ≠ 0 := (map_ne_zero_iff _ (rename_injective _ injective)).mpr nf
  obtain ⟨z,hit⟩ := boundedPolynomialValue (d:=D+δ+3) (P*rename idx F) (mul_ne_zero np nz)
    (((totalDegree_mul ..).trans (Nat.add_le_add dP ((totalDegree_rename_le ..).trans degree))).trans (by omega))
  let A := seedColumns (R := k) z
  have data : ternaryFrameEntries A = fun i ↦ ((z i).val:k) := funext fun i ↦ by
    change ((z (finProdFinEquiv (finProdFinEquiv.symm i))).val : k) = _
    rw [Equiv.apply_symm_apply]
  rw [map_mul,eval_rename,← data] at hit
  have last : eval (A 2) F ≠ 0 := by
    simpa [idx,ternaryFrameEntries,Function.comp_def] using right_ne_zero_of_mul hit
  let Q := firstColumnSlice P (A 1) (A 2)
  have original : ![A 0,A 1,A 2] = A := funext fun i ↦ by fin_cases i <;> rfl
  have qnz : Q ≠ 0 := by
    intro zero
    have ev := firstColumnSlice_eval P (A 0) (A 1) (A 2)
    change eval (A 0) Q = _ at ev
    rw [zero,map_zero,original] at ev
    exact left_ne_zero_of_mul hit ev.symm
  have dq : Q.totalDegree ≤ D := (firstColumnSlice_degree ..).trans dP
  let b := D+δ+4
  obtain ⟨bad,card,good⟩ := polynomialExceptionalNodes (powerSubstitution b Q)
    (powerSubstitution_ne_zero Q (by dsimp [b]; omega) qnz) T
  refine ⟨z,bad,last,card.trans ((powerSubstitution_degree (by dsimp [b]; omega : 1 ≤ b) Q).trans
    (Nat.mul_le_mul_right _ dq)),?_⟩
  intro t ht outside
  have chosen := good t ht outside
  rw [powerSubstitution_eval,show Q = firstColumnSlice P (A 1) (A 2) from rfl,firstColumnSlice_eval] at chosen
  rw [integralPowerFrame_cast]
  exact chosen


theorem retainedIntegralFrames (K : Type) [Field K] [NumberField K] (s δ : ℕ)
    (hδ : 2 ≤ δ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ (maps : Finset (Fin 3 → Vec ℤ (3+s))) (c : ℝ), 0 < c ∧
      ∀ F : Poly K (3+s), geoForm δ F → ∃ A ∈ maps,
        let G := restricted F (fun j i ↦ (A j i : K))
        geoForm δ G ∧ c*coeffHeight F^(1-ξ) ≤ coeffHeight G := by
  classical
  let n := 3+s
  let D := ((δ+1)*δ+1)*δ
  let e : Fin 3 ⊕ Fin s ≃ Fin n := finSumFinEquiv
  let η := min ξ 1
  have pos : 0 < η := lt_min hξ zero_lt_one
  have exp : 0 ≤ 1-η := sub_nonneg.mpr (min_le_right ..)
  let b := D+δ+4
  let d := δ*b^n
  obtain ⟨T,V,hV,specialize⟩ := polynomialTuple_specialization K 2 d (D*b^n) η pos
  let axes : Fin 2 → Vec K 3 := ![Pi.single 0 1,Pi.single 2 1]
  obtain ⟨W,hW,onAxes⟩ := fixedPolynomialTests_height axes δ
  let C := V*W
  have posC : 0 < C := mul_pos (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hW)
  let maps := (Finset.univ ×ˢ T).image (fun p : TernarySeeds n (D+δ) × ℤ ↦ integralPowerFrame b p.1 p.2)
  refine ⟨maps,C⁻¹,inv_pos.mpr posC,?_⟩
  intro F geo
  let ι := algebraMap K (Alg K)

  obtain ⟨P,np,dP,goodFrames⟩ := frameCertificate e (geometric F) (geo.1.map ι) geo.2 hδ
  obtain ⟨z,bad,atLast,card,openAt⟩ := frameSpecialize (geometric F) geo.2.ne_zero
    (geo.1.map ι).totalDegree_le P np dP T
  let x := seedColumns (R := K) z 2
  have lastK : eval x F ≠ 0 := by
    intro eq
    apply atLast
    change eval (ι ∘ x) (MvPolynomial.map ι F) = 0
    rw [← MvPolynomial.map_eval,eq,map_zero]
  let g : Fin 2 → Polynomial K := ![powerSubstitution b F,Polynomial.C (eval x F)]
  have one : 1 ≤ b := by dsimp only [b]; omega
  have deg (i) : (g i).natDegree ≤ d := by
    fin_cases i
    · exact (powerSubstitution_degree one F).trans (Nat.mul_le_mul_right _ geo.1.totalDegree_le)
    · simp [g]
  have free (t : Alg K) : ∃ i, (g i).eval₂ ι t ≠ 0 := ⟨1,by simpa [g,ι] using lastK⟩
  obtain ⟨t,ht,admissible,high⟩ := specialize g deg free bad card
  let A := integralPowerFrame b z t
  let M (j i) := (A j i:K)
  let G := restricted F M
  have lastColumn : M 2 = x := by funext i; simp [x,M,A,integralPowerFrame,powerFrame,seedColumns]
  have hom : G.IsHomogeneous δ := by
    rw [show G = restricted F M from rfl,restricted_eq_linearPullback]
    exact homogeneous_linearPullback _ geo.1
  have good := goodFrames _ (openAt t ht admissible)
  have base : geometric G = restricted (geometric F) (fun j i ↦ (A j i:Alg K)) := by
    simp only [G,geometric,restricted_map,M,Function.comp_def,map_intCast]
  have integral : geoForm δ G := ⟨hom, by rw [base]; exact good⟩
  let H := Height.mulHeight (polynomialArray g d)
  have coeff : coeffHeight F ≤ H := by
    let index (i : F.support) : Fin 2 × Fin (d+1) := (0,⟨powerIndex b i.val,by
      have bound := (powerIndex_le_of_mem_support one F i.property).trans (Nat.mul_le_mul_right (b^n) geo.1.totalDegree_le)
      exact Nat.lt_succ_of_le bound⟩)
    have recover (i : F.support) : polynomialArray g d (index i) = F.coeff i.val :=
      powerSubstitution_coeff F (geo.1.totalDegree_le.trans_lt (by dsimp only [b]; omega)) i.property
    simpa only [coeffHeight,H,Function.comp_def,recover] using Height.mulHeight_comp_le index (polynomialArray g d)
  have values (j) : (g j).eval (t:K) = eval (axes j) G := by
    fin_cases j
    · change (powerSubstitution b F).eval (t:K) = eval (Pi.single 0 1) (restricted F M)
      rw [powerSubstitution_eval,restricted_eval_axis]
      apply congrArg (fun v ↦ eval v F)
      funext i; simp [M,A,integralPowerFrame,powerFrame]
    · change (Polynomial.C (eval x F)).eval (t:K) = eval (Pi.single 2 1) (restricted F M)
      rw [Polynomial.eval_C,restricted_eval_axis,lastColumn]
  rw [funext values] at high
  refine ⟨A,Finset.mem_image.mpr ⟨⟨z,t⟩,Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩,
    integral,(inv_mul_le_iff₀ posC).mpr ?_⟩
  calc
    (coeffHeight F)^(1-ξ) ≤ (coeffHeight F)^(1-η) :=
      Real.rpow_le_rpow_of_exponent_le (Height.one_le_mulHeight _) (sub_le_sub_left (min_le_left ..) _)
    _ ≤ H^(1-η) := Real.rpow_le_rpow (Height.mulHeight_pos _).le coeff exp
    _ ≤ V*Height.mulHeight (fun j ↦ eval (axes j) G) := high
    _ ≤ V*(W*coeffHeight G) := mul_le_mul_of_nonneg_left (onAxes G hom.totalDegree_le) (zero_le_one.trans hV)
    _ = C*coeffHeight G := (mul_assoc ..).symm

end SharpFrame
end DimensionGrowth
