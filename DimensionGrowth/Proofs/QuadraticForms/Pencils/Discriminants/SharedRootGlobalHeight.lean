/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorFlag
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootMinorHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultantGlobal

/-! Global height of the common-root tensor. The pair of original rows
for the hyperplane and the common binary factor cuts out T. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem sharedRootBinary_fieldHeight (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (E S T H : Submodule k (Vec k n)), F.IsHomogeneous 3 → sharedRootTensorFlag F E S T H →
      planeHeight E*planeHeight T^2 ≤ c^finrank ℚ k*coeffHeight F^2*planeHeight H^3 := by
  classical
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let c := (120:ℝ)^9*b^2
  have hA : 1 ≤ (120:ℝ)^9 := one_le_pow₀ (by norm_num)
  refine ⟨c,one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hb),?_⟩
  intro k _ _ F E S T H hom output
  obtain ⟨es,sh,th,dim,L,u,onto,out,kn,kt,ku,values⟩ := output
  obtain ⟨a,B,U,na,ha,ka,eB,eU,surW,kerW,surP,kerP⟩ := binaryOutput_nestedFrame es sh dim L u onto out kn ku
  let W := prependFlagRow a B
  let P := fromRows W U
  let D := Matrix.of ![a,B 1]
  have ontoD : Function.Surjective D.mulVec := by
    intro t
    obtain ⟨x,hx⟩ := surW ![t 0,0,t 1]
    exact ⟨x,funext fun i ↦ by fin_cases i; exact congrFun hx 0; exact congrFun hx 2⟩
  have kerD : LinearMap.ker D.mulVecLin=T := by
    ext x
    change D *ᵥ x=0 ↔ x∈T
    constructor
    · intro zero
      let x' : H := ⟨x,(ka x).mp (congrFun zero 0)⟩
      exact (kt x').mp ((congrFun (eB x').symm 1).trans (congrFun zero 1))
    · intro mem
      let x' : H := ⟨x,th mem⟩
      exact funext fun i ↦ by
        fin_cases i
        · exact (ka x).mpr x'.property
        · exact (congrFun (eB x') 1).trans ((kt x').mpr mem)
  have independent {r : Type} [Fintype r] (M : Matrix r (Fin n) k) (sur : Function.Surjective M.mulVec) :
      LinearIndependent k M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨d,nd⟩ := some_minor_ne_zero P (independent P surP)
  obtain ⟨j,nj⟩ := some_minor_ne_zero D (independent D ontoD)
  obtain ⟨w,hw⟩ := some_minor_ne_zero W (independent W surW)
  have nw : rowMinor W≠0 := fun eq ↦ hw (congrFun eq w)
  have restricted (v : Vec k n) (zero : W *ᵥ v=0) (x y : Vec k n) (hx : a ⬝ᵥ x=0) (hy : a ⬝ᵥ y=0) :
      x ⬝ᵥ hessian F v *ᵥ y=(B *ᵥ x) ⬝ᵥ binarySymmetricEntries (sharedRootMatrix *ᵥ (U *ᵥ v)) *ᵥ (B *ᵥ y) := by
    let s : S := ⟨v,kerW ▸ (show v ∈ LinearMap.ker W.mulVecLin from zero)⟩
    let x' : H := ⟨x,(ka x).mp hx⟩
    let y' : H := ⟨y,(ka y).mp hy⟩
    rw [eB x',eB y',eU s]
    exact values s x' y'
  let A (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have bound := sharedRootBinary_localHeight hom a na B U surW nw restricted
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let _ : Nonempty (Fin n) := ⟨i⟩
  have nonzero : A≠0 := by
    intro zero
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have loc := bound v (c:=120) (by norm_num) (Or.inr le_rfl) j d
    change v (rowMinor P d)*v (rowMinor D j)^2 ≤ (120:ℝ)^9*(⨆ i, v (a i))^3*(⨆ i, v (A i))^2 at loc
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 2≠0),mul_zero] at loc
    exact (mul_pos (v.pos nd) (pow_pos (v.pos nj) _)).not_ge loc
  obtain ⟨l,nl⟩ := Function.ne_iff.mp nonzero
  let z (t : Fin n × (Fin n × Fin n × Fin n)) := (a^3) t.1*(A^2) t.2
  let x (t : ((Fin 3 ⊕ Fin 2) → Fin n) × (Fin 2 → Fin n)) := rowMinor P t.1*(rowMinor D^2) t.2
  have nz : z≠0 := fun eq ↦ mul_ne_zero (pow_ne_zero 3 ni) (pow_ne_zero 2 nl) (congrFun eq (i,l))
  have loc (v : AbsoluteValue k ℝ) {m : ℝ} (hm : 1 ≤ m) (cost : IsNonarchimedean v ∨ 120 ≤ m)
      (t : ((Fin 3 ⊕ Fin 2) → Fin n) × (Fin 2 → Fin n)) : v (x t) ≤ m^9*(⨆ j, v (z j)) := by
    obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (a i))
    obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (A i))
    have est := bound v hm cost t.2 t.1
    change v (rowMinor P t.1)*v (rowMinor D t.2)^2 ≤ m^9*(⨆ i, v (a i))^3*(⨆ i, v (A i))^2 at est
    rw [← hs,← hr,mul_assoc] at est
    change v (rowMinor P t.1*(rowMinor D t.2)^2) ≤ _
    rw [map_mul,map_pow]
    exact est.trans (mul_le_mul_of_nonneg_left
      ((show v (a s)^3*v (A r)^2=v (z (s,r)) by simp [z]).le.trans (Finite.le_ciSup (fun j ↦ v (z j)) (s,r)))
      (pow_nonneg (zero_le_one.trans hm) _))
  have glob := height_of_placeBounds x nz hA (fun v t ↦ loc v (by norm_num) (Or.inr le_rfl) t)
    (fun v h t ↦ by simpa only [one_pow,one_mul] using loc v le_rfl (Or.inl h) t)
  have np : rowMinor P≠0 := fun eq ↦ nd (congrFun eq d)
  have nd2 : rowMinor D^2≠0 := fun eq ↦ pow_ne_zero 2 nj (congrFun eq j)
  have na3 : a^3≠0 := fun eq ↦ pow_ne_zero 3 ni (congrFun eq i)
  have nA2 : A^2≠0 := fun eq ↦ pow_ne_zero 2 nl (congrFun eq l)
  rw [show x=_ from rfl,Height.mulHeight_fun_mul_eq np nd2,Height.mulHeight_pow,
    show z=_ from rfl,Height.mulHeight_fun_mul_eq na3 nA2,Height.mulHeight_pow,Height.mulHeight_pow,
    NumberField.totalWeight_eq_finrank] at glob
  have tensor : Height.mulHeight A ≤ b^finrank ℚ k*coeffHeight F := by
    simpa only [A,map_coordinateAxis] using upper k F hom.totalDegree_le
  have pe : planeHeight E=Height.mulHeight (rowMinor P) :=
    (congrArg planeHeight kerP).symm.trans (sumRows_kernelHeight P surP)
  have pt : planeHeight T=Height.mulHeight (rowMinor D) :=
    (congrArg planeHeight kerD).symm.trans (commonKernel_planeHeight D (independent D ontoD))
  rw [pe,pt]
  refine glob.trans ?_
  have hn : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  calc
    _ ≤ ((120:ℝ)^9)^finrank ℚ k*(planeHeight H^3*(b^finrank ℚ k*coeffHeight F)^2) := by gcongr
    _ = _ := by dsimp only [c]; simp only [mul_pow]; rw [pow_right_comm b]; ring

end DimensionGrowth
