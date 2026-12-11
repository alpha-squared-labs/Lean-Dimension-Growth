/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.RelativeBinarySectionFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.RelativeBinaryDiscriminantLocal
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import Mathlib.Algebra.MvPolynomial.Funext

/-! Relative discriminant height for a squarefree binary cubic on any
original subspace over a number field. -/

public noncomputable section
open Module MvPolynomial Matrix Height
namespace DimensionGrowth

/-- The relative maximum Plücker heights satisfy the sixth-power
discriminant bound on subspaces of arbitrary codimension. -/
theorem relativeSquarefreeBinary_sectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (U W : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → U≤W → binarySquarefreeOn F U W →
      planeHeight U ≤ C*coeffHeight F^(2/3:ℝ)*planeHeight W := by
  classical
  obtain ⟨b,hb,tests⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let c := max 2 (n:ℝ)
  have two : 2≤c := le_max_left ..
  have co : 1≤c := (by norm_num : (1:ℝ)≤2).trans two
  let C := (c^17)^finrank ℚ K*(b^finrank ℚ K)^4
  have unit : 1≤C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ co)) (one_le_pow₀ (one_le_pow₀ hb))
  refine ⟨C,unit,?_⟩
  intro F U W hom sub binary
  have hn : 2≤n := by
    obtain ⟨y,_,sur,_⟩ := binary
    have h := LinearMap.finrank_le_finrank_of_surjective sur
    simpa only [finrank_fin_fun] using h.trans (Submodule.finrank_le W)
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨A,D,L,G,gh,sf,ng,na,nw,hu,hw,null,dual,restrict⟩ := relativeBinary_sectionFrame sub binary
  let Wframe := fromRows A D
  let T (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have nt : T≠0 := by
    intro z
    have van : cubicHessianMap F=0 := (Pi.basisFun K (Fin n)).ext fun i ↦ by
      ext j l
      rw [Pi.basisFun_apply,cubicHessianMap_apply hom]
      exact congrFun z (i,j,l)
    have zero : F=0 := by
      apply MvPolynomial.funext
      intro x
      have val := cubicHessian_euler hom x
      rw [←cubicHessianMap_apply hom,van] at val
      simpa using val.symm
    have same := restrict 0
    rw [zero,map_zero] at same
    exact ng same.symm
  have nd := binaryFrameDiscriminant_ne_zero gh sf
  let x := (binaryFrameDiscriminant G) • (rowMinor A)^6
  let z (i : ((Fin (finrank K U) ⊕ Fin 2) → Fin n) × (Fin n × Fin n × Fin n)) :=
    (rowMinor Wframe i.1)^6*(T i.2)^4
  obtain ⟨u,nu⟩ := Function.ne_iff.mp nw
  obtain ⟨t,nt₀⟩ := Function.ne_iff.mp nt
  let _ : Nonempty ((Fin (finrank K U) ⊕ Fin 2) → Fin n) := ⟨u⟩
  have nw6 : (rowMinor Wframe)^6≠0 := fun eq ↦ pow_ne_zero 6 nu (congrFun eq u)
  have nt4 : T^4≠0 := fun eq ↦ pow_ne_zero 4 nt₀ (congrFun eq t)
  have nz : z≠0 := fun eq ↦ mul_ne_zero (pow_ne_zero 6 nu) (pow_ne_zero 4 nt₀) (congrFun eq (u,t))
  have localBound (v : AbsoluteValue K ℝ) {s : ℝ} (one : 1≤s) (cost : IsNonarchimedean v ∨ ((n:ℝ)≤s ∧ 2≤s))
      (d : Fin (finrank K U) → Fin n) : v (x d)≤s^17*(⨆ i,v (z i)) := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (rowMinor Wframe i))
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (T j))
    have loc := relativeBinary_discriminantLocal F hom G A D L null dual restrict v one cost d
    change v (x d)≤s^17*(⨆ i,v (rowMinor Wframe i))^6*(⨆ j,v (T j))^4 at loc
    rw [←hi,←hj,mul_assoc] at loc
    apply loc.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans one) _)
    exact (show v (rowMinor Wframe i)^6*v (T j)^4=v (z (i,j)) by simp [z]).le.trans
      (Finite.le_ciSup (fun i ↦ v (z i)) (i,j))
  have bound := height_of_placeBounds x nz (one_le_pow₀ co) (fun v d ↦ localBound v co (Or.inr ⟨le_max_right ..,two⟩) d)
    (fun v h d ↦ by simpa only [one_pow,one_mul] using localBound v le_rfl (Or.inl h) d)
  have hz : mulHeight z=mulHeight (rowMinor Wframe)^6*mulHeight T^4 := by
    simpa only [z,Pi.pow_apply,mulHeight_pow] using mulHeight_fun_mul_eq nw6 nt4
  rw [show x=_ from rfl,mulHeight_smul_eq_mulHeight _ nd,mulHeight_pow,←hu,hz,←hw,
    NumberField.totalWeight_eq_finrank] at bound
  have test : mulHeight T≤b^finrank ℚ K*coeffHeight F := by
    simpa only [T,map_coordinateAxis] using tests K F hom.totalDegree_le
  have result : planeHeight U^6≤C*coeffHeight F^4*planeHeight W^6 := by
    calc _ ≤ (c^17)^finrank ℚ K*(planeHeight W^6*(b^finrank ℚ K*coeffHeight F)^4) := by
           refine bound.trans ?_; gcongr
         _ = _ := by dsimp only [C]; ring
  have hp : 0≤coeffHeight F := (mulHeight_pos _).le
  have wp : 0≤planeHeight W := (mulHeight_pos _).le
  apply le_of_pow_le_pow_left₀ (by decide : 6≠0) (mul_nonneg (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg hp _)) wp)
  calc _ ≤ C*coeffHeight F^4*planeHeight W^6 := result
       _ ≤ C^6*coeffHeight F^4*planeHeight W^6 := by gcongr; exact le_self_pow₀ unit (by decide)
       _ = _ := by
         rw [mul_pow (C*coeffHeight F^(2/3:ℝ)) (planeHeight W),mul_pow C (coeffHeight F^(2/3:ℝ)),←Real.rpow_mul_natCast hp]
         norm_num

end DimensionGrowth
