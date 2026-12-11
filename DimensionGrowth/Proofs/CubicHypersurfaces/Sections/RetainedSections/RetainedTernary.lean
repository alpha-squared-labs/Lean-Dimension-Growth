/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import Mathlib.Algebra.MvPolynomial.Funext

/-! A smooth ternary section with retained coefficient height. The moving
column encodes the cubic monomials in separate powers of t. A second,
constant value of the cubic allows simultaneous number-field specialization. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

private theorem restricted_eval_axis {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (A : Fin 3 → Vec k n) (i : Fin 3) : eval (Pi.single i 1) (restricted F A) = eval (A i) F := by
  rw [restricted_eq_linearPullback,eval_linearPullback]
  apply congrArg (fun v ↦ eval v F)
  funext j; simp [ternaryFrameMap,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem restricted_map {k E : Type} [Field k] [Field E] {n : ℕ} (ι : k →+* E)
    (F : Poly k n) (A : Fin 3 → Vec k n) :
    MvPolynomial.map ι (restricted F A) = restricted (MvPolynomial.map ι F) (fun j ↦ ι ∘ A j) := by
  simp only [restricted_eq_linearPullback,linearPullback_baseChange,ternaryFrameMap,Matrix.toMatrix'_mulVecLin]
  rfl

theorem retainedTernaryRestriction : Claim.retainedTernaryRestriction := by
  classical
  intro K _ _ n ξ hn hξ
  let η := min ξ 1
  have pos : 0 < η := lt_min hξ zero_lt_one
  have exp : 0 ≤ 1-η := sub_nonneg.mpr (min_le_right ..)
  obtain ⟨D,cert⟩ := ternarySection_certificate n (by omega)
  let b := D+4
  let d := 3*b^n
  obtain ⟨T,V,hV,specialize⟩ := polynomialTuple_specialization K 2 d (D*b^n) η pos
  let axes : Fin 2 → Vec K 3 := ![Pi.single 0 1,Pi.single 2 1]
  obtain ⟨W,hW,onAxes⟩ := fixedPolynomialTests_height axes 3
  let C := V*W
  have posC : 0 < C := mul_pos (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hW)
  let maps := (Finset.univ ×ˢ T).image (fun p : TernarySeeds n D × ℤ ↦ integralPowerFrame b p.1 p.2)
  refine ⟨maps,C⁻¹,inv_pos.mpr posC,?_⟩
  intro F geo normal
  let ι := algebraMap K (Alg K)
  obtain ⟨c,hc,equiv⟩ := cubic_singularCodim_exists geo
  have nc : c ≠ 1 := fun eq ↦ normal (eq ▸ equiv)
  obtain ⟨s,dim,codim⟩ := equiv
  have sing : dimAtMost (singularCone (geometric F)) (n-3:ℕ) := Or.inr ⟨s,dim,by omega⟩
  obtain ⟨P,np,dP,goodFrames⟩ := cert (Alg K) (geometric F) (geo.1.map _) geo.2.ne_zero sing
  obtain ⟨z,bad,atLast,card,openAt⟩ := ternaryFrame_specialization (geometric F) geo.2.ne_zero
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
  have hom : G.IsHomogeneous 3 := by
    rw [show G = restricted F M from rfl,restricted_eq_linearPullback]
    exact homogeneous_linearPullback _ geo.1
  have nx : G ≠ 0 := by
    intro zero
    have eq := restricted_eval_axis F M 2
    change eval _ G = eval (M 2) F at eq
    rw [lastColumn,zero,map_zero] at eq
    exact lastK eq.symm
  have good := goodFrames _ (openAt t ht admissible)
  have base : geometric G = restricted (geometric F) (fun j i ↦ (A j i:Alg K)) := by
    simp only [G,geometric,restricted_map,M,Function.comp_def,map_intCast]
  have smooth : smoothTop G := by
    change ∀ u ∈ singularCone (geometric (homogeneousComponent G.totalDegree G)), u ∈ ({0} : Set _)
    rwa [hom.totalDegree nx,homogeneousComponent_eq_self hom,base]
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
    smooth,(inv_mul_le_iff₀ posC).mpr ?_⟩
  calc
    (coeffHeight F)^(1-ξ) ≤ (coeffHeight F)^(1-η) :=
      Real.rpow_le_rpow_of_exponent_le (Height.one_le_mulHeight _) (sub_le_sub_left (min_le_left ..) _)
    _ ≤ H^(1-η) := Real.rpow_le_rpow (Height.mulHeight_pos _).le coeff exp
    _ ≤ V*Height.mulHeight (fun j ↦ eval (axes j) G) := high
    _ ≤ V*(W*coeffHeight G) := mul_le_mul_of_nonneg_left (onAxes G hom.totalDegree_le) (zero_le_one.trans hV)
    _ = C*coeffHeight G := (mul_assoc ..).symm

end DimensionGrowth
