/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputAxisSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Specialization of the marked Jacobian kernel and its residual polar.
Projection in the normal variable leaves a finite list of coefficient
tests on one common marked point. -/
public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem quadraticAxis_polarTests {R : Type} [CommRing R]
    (Q : Fin 6 → Poly R 4) (G : Poly R 4) :
    ∃ H : Finset (Poly R 4), ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l) (p : Vec k 4) (q : Vec l 4),
      (∀ a ∈ H, eval₂ φ p a = 0 ↔ eval₂ ψ q a = 0) →
      ∀ (M : NormalForms k 4 6) (N : NormalForms l 4 6),
        (∀ i, map φ (Q i) = M.outputs i) → (∀ i, map ψ (Q i) = N.outputs i) →
        map φ G = M.residual → map ψ G = N.residual →
        (∀ x, jacobian M.outputs p *ᵥ x = 0 → x ⬝ᵥ gradientAt M.residual p = 0 → M.mapValue x = 0) →
        ∀ y, jacobian N.outputs q *ᵥ y = 0 → y ⬝ᵥ gradientAt N.residual q = 0 → N.mapValue y = 0 := by
  let J (i : Fin 6) : Poly (Poly R 4) 4 := ∑ j, C (pderiv j (Q i)) * X j
  let D : Poly (Poly R 4) 4 := ∑ j, X j * C (pderiv j G)
  let O (i : Fin 6) : Poly (Poly R 4) 4 := map C (Q i)
  let S := insert D (Finset.univ.image J ∪ Finset.univ.image O)
  obtain ⟨H,points⟩ := polynomialFrame_specialization S
  refine ⟨H,?_⟩
  intro k l _ _ _ _ φ ψ p q same M N old new oldG newG polar y ker deriv
  obtain ⟨x,testAt⟩ := points l k (eval₂Hom ψ q) (eval₂Hom φ p) (fun a ha ↦ (same a ha).symm) y
  have coeff {E : Type} [Field E] (ρ : R →+* E) (v : Vec E 4) (P : Poly R 4) (j : Fin 4) :
      eval₂Hom ρ v (pderiv j P) = eval v (pderiv j (map ρ P)) := by rw [pderiv_map,eval_map]; rfl
  have jac {E : Type} [Field E] (ρ : R →+* E) (v w : Vec E 4) (i : Fin 6) :
      eval₂ (eval₂Hom ρ v) w (J i) = (jacobian (fun j ↦ map ρ (Q j)) v *ᵥ w) i := by
    change eval₂Hom _ w (∑ j, C (pderiv j (Q i)) * X j) = _
    simp only [map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',coeff]
    rfl
  have grad {E : Type} [Field E] (ρ : R →+* E) (v w : Vec E 4) :
      eval₂ (eval₂Hom ρ v) w D = w ⬝ᵥ gradientAt (map ρ G) v := by
    change eval₂Hom _ w (∑ j, X j * C (pderiv j G)) = _
    simp only [map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',coeff]
    rfl
  have output {E : Type} [Field E] (ρ : R →+* E) (v w : Vec E 4) (i : Fin 6) :
      eval₂ (eval₂Hom ρ v) w (O i) = eval w (map ρ (Q i)) := by
    change eval₂ (eval₂Hom ρ v) w (map C (Q i)) = _
    rw [eval₂_map,eval₂Hom_comp_C,eval_map]
  have jx : jacobian M.outputs p *ᵥ x = 0 := by
    funext i
    have test := testAt (J i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem J (Finset.mem_univ i))))
    simp only [jac,old,new] at test
    exact test.mp (congrFun ker i)
  have dx := testAt D (Finset.mem_insert_self ..)
  rw [grad,newG,grad,oldG] at dx
  have vanish := polar x jx (dx.mp deriv)
  funext i
  have test := testAt (O i) (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem O (Finset.mem_univ i))))
  simp only [output,old,new] at test
  exact test.mpr (congrFun vanish i)

/-- The base equations, Jacobian minors and universal polar condition
specialize at one marked point. -/
theorem sixOutput_quadraticAxis_systemTests :
    NormalSystemTests 4 6 (fun _ _ ↦ sixOutputQuadraticAxisSystem) := by
  intro R _ Q G
  obtain ⟨B,base⟩ := singleLine_finiteOutputTests 6 R Q
  let J : Matrix (Fin 6) (Fin 4) (Poly R 4) := Matrix.of fun i j ↦ pderiv j (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests J 1
  obtain ⟨H,keep⟩ := quadraticAxis_polarTests Q G
  let S := (H ∪ V) ∪ (Finset.univ.image Q ∪ Finset.univ.image (X : Fin 4 → Poly R 4))
  obtain ⟨A,points⟩ := polynomialFrame_specialization S
  refine ⟨B ∪ A,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨line,gen,small,p,np,on,one,polar⟩
  obtain ⟨line',gen',small'⟩ := base k l φ ψ
    (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new ⟨line,gen,small⟩
  obtain ⟨q,tests⟩ := points k l φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha)) p
  have value {E : Type} [Field E] (ρ : R →+* E) (v : Vec E 4) (a : Poly R 4) :
      eval₂ ρ v a = eval v (map ρ a) := (eval_map ..).symm
  have eqJ {E : Type} [Field E] (ρ : R →+* E) (v : Vec E 4) (O : NormalForms E 4 6)
      (eq : ∀ i, map ρ (Q i) = O.outputs i) : J.map (eval₂Hom ρ v) = jacobian O.outputs v := by
    ext i j
    change eval₂ ρ v (pderiv j (Q i)) = eval v (pderiv j (O.outputs i))
    rw [value,←pderiv_map,eq]
  have rk := rank k l (eval₂Hom φ p) (eval₂Hom ψ q)
    (fun a ha ↦ tests a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  rw [eqJ φ p M old,eqJ ψ q N new] at rk
  refine ⟨line',gen',small',q,?_,?_,rk.mp one,
    keep k l φ ψ p q (fun a ha ↦ tests a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      M N old new oldG newG polar⟩
  · intro zero
    apply np
    funext i
    have h := tests (X i) (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem X (Finset.mem_univ i))))
    simp only [eval₂_X] at h
    exact h.mpr (congrFun zero i)
  · funext i
    have h := tests (Q i) (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem Q (Finset.mem_univ i))))
    rw [value,old,value,new] at h
    exact h.mp (congrFun on i)

end DimensionGrowth
