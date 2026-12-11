/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineReductionCertificate
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Good specialization for the marked point, the differential rank at
that point, and the value of the residual cubic in the same frame. -/
public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The witness for the base equations, Jacobian minors and nonzero
residual value specializes to one point in the reduced presentation. -/
theorem sixOutput_cubicAxis_systemTests :
    NormalSystemTests 4 6 (fun _ _ ↦ sixOutputCubicAxisSystem) := by
  intro R _ Q G
  obtain ⟨B,base⟩ := singleLine_finiteOutputTests 6 R Q
  let J : Matrix (Fin 6) (Fin 4) (Poly R 4) := Matrix.of fun i j ↦ pderiv j (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests J 1
  let S := insert G (V ∪ Finset.univ.image Q)
  obtain ⟨A,points⟩ := polynomialFrame_specialization S
  refine ⟨B ∪ A,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨line,gen,small,p,_,on,one,nonzero⟩
  obtain ⟨line',gen',small'⟩ := base k l φ ψ
    (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new ⟨line,gen,small⟩
  obtain ⟨q,tests⟩ := points k l φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha)) p
  have value {E : Type} [Field E] (ρ : R →+* E) (v : Vec E 4) (a : Poly R 4) :
      eval₂ ρ v a = eval v (map ρ a) := (eval_map ..).symm
  have nz : eval q N.residual ≠ 0 := by
    have h := not_congr (tests G (Finset.mem_insert_self ..))
    rw [value,oldG,value,newG] at h
    exact h.mp nonzero
  have nq : q ≠ 0 := by
    rintro rfl
    apply nz
    rw [eval_zero]
    exact N.cubic.coeff_eq_zero (d:=0) (by simp)
  have eqJ {E : Type} [Field E] (ρ : R →+* E) (v : Vec E 4) (O : NormalForms E 4 6)
      (eq : ∀ i, map ρ (Q i) = O.outputs i) : J.map (eval₂Hom ρ v) = jacobian O.outputs v := by
    ext i j
    change eval₂ ρ v (pderiv j (Q i)) = eval v (pderiv j (O.outputs i))
    rw [value,←pderiv_map,eq]
  have rk := rank k l (eval₂Hom φ p) (eval₂Hom ψ q)
    (fun a ha ↦ tests a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)))
  rw [eqJ φ p M old,eqJ ψ q N new] at rk
  refine ⟨line',gen',small',q,nq,?_,rk.mp one,nz⟩
  funext i
  have h := tests (Q i) (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem Q (Finset.mem_univ i))))
  rw [value,old,value,new] at h
  exact h.mp (congrFun on i)

/-- A bounded-norm element of the original number field preserves the
marked system, the effective dimension and geometric integrality. -/
theorem sixOutput_cubicAxis_certificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 6 sixOutputCubicAxisSystem →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z ≠ 0 →
          geoForm 3 (map ρ F) ∧ effective (map ρ F) = effective g ∧
            geomNormal (map ρ F) 4 6 sixOutputCubicAxisSystem := by
  obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 4 6 _ sixOutput_cubicAxis_systemTests
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,marked⟩
  obtain ⟨z,nz,size,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,size,?_⟩
  intro l _ ρ good
  obtain ⟨integral,eff,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,eff,N,present,transfer marked⟩

end DimensionGrowth
