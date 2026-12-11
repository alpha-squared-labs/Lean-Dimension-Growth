/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputLocalHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! The full binary-output determinant over every number field. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

theorem fullBinaryOutput_originalFrame {k : Type} [Field k] [NumberField k] {n : ℕ}
    {F : Poly k n} {E S H : Submodule k (Vec k n)} (flag : fullBinaryOutput F E S H) :
    ∃ (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin 3) (Fin n) k),
      a≠0 ∧ Height.mulHeight a ≤ planeHeight H ∧
      let W := prependFlagRow a B
      Function.Surjective W.mulVec ∧ LinearMap.ker W.mulVecLin=S ∧
      Function.Surjective (fromRows W U).mulVec ∧ LinearMap.ker (fromRows W U).mulVecLin=E ∧
      ∀ v, W *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
        x ⬝ᵥ hessian F v *ᵥ y = (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ v) *ᵥ (B *ᵥ y) := by
  classical
  obtain ⟨es,sh,dim,L,u,surL,surU,kerL,kerU,values⟩ := flag
  obtain ⟨a,B,na,size,aKer,extL,surW,wKer⟩ := binaryHyperplane_quotientFrame H S sh dim L surL kerL
  obtain ⟨V,extend⟩ := u.exists_extend
  let U := V.toMatrix'
  have uv (s : S) : U *ᵥ s.val=u s := (V.toMatrix'_mulVec s.val).trans (DFunLike.congr_fun extend s)
  let W := prependFlagRow a B
  refine ⟨a,B,U,na,size,surW,Submodule.ext wKer,?_,?_,?_⟩
  · intro t
    obtain ⟨z,hz⟩ := surW (t ∘ Sum.inl)
    obtain ⟨x,hx⟩ := surU ((t ∘ Sum.inr)-U *ᵥ z)
    refine ⟨z+x.val,?_⟩
    rw [fromRows_mulVec,mulVec_add,(wKer _).mpr x.property,add_zero,hz,mulVec_add,uv,hx,add_sub_cancel]
    exact funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl)
  · ext x
    change (fromRows W U) *ᵥ x=0 ↔ x ∈ E
    rw [fromRows_mulVec]
    constructor
    · intro zero
      have xs : x ∈ S := (wKer x).mp (funext fun i ↦ congrFun zero (.inl i))
      exact (kerU ⟨x,xs⟩).mp ((uv ⟨x,xs⟩).symm.trans (funext fun i ↦ congrFun zero (.inr i)))
    · intro xe
      exact funext fun j ↦ Sum.casesOn j (fun i ↦ congrFun ((wKer x).mpr (es xe)) i)
        (fun i ↦ congrFun ((uv ⟨x,es xe⟩).trans ((kerU _).mpr xe)) i)
  · intro v hv x y hx hy
    let s : S := ⟨v,(wKer v).mp hv⟩
    let x' : H := ⟨x,(aKer x).mp hx⟩
    let y' : H := ⟨y,(aKer y).mp hy⟩
    rw [extL x',extL y',uv s]
    exact values s x' y'

private theorem fullBinaryOutput_tensor_ne {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {E S H : Submodule k (Vec k n)}
    (flag : fullBinaryOutput F E S H) :
    (fun t : Fin n × Fin n × Fin n ↦ hessian F (Pi.single t.1 1) t.2.1 t.2.2) ≠ 0 := by
  intro zero
  have van : cubicHessianMap F=0 := (Pi.basisFun k (Fin n)).ext fun i ↦ by
    ext j l
    rw [Pi.basisFun_apply,cubicHessianMap_apply hom]
    exact congrFun zero (i,j,l)
  obtain ⟨_,_,_,L,u,surL,surU,_,_,values⟩ := flag
  obtain ⟨x,hx⟩ := surL ![1,0]
  obtain ⟨s,hs⟩ := surU ![1,0,0]
  have eq := values s x x
  rw [← cubicHessianMap_apply hom,van,hx,hs] at eq
  simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at eq

/-- All three output rows and both binary arguments are measured in
the original projective coordinates. The same c works over all number
fields, with only the absolute degree in its exponent. -/
theorem fullBinaryOutput_fieldHeight (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (E S H : Submodule k (Vec k n)), F.IsHomogeneous 3 → fullBinaryOutput F E S H →
      planeHeight E*planeHeight S^2 ≤ c^finrank ℚ k*coeffHeight F^3*planeHeight H^3 := by
  classical
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let c := (720:ℝ)^10*b^3
  have Cpos : 1 ≤ (720:ℝ)^10 := one_le_pow₀ (by norm_num)
  refine ⟨c,one_le_mul_of_one_le_of_one_le Cpos (one_le_pow₀ hb),?_⟩
  intro k _ _ F E S H hom flag
  obtain ⟨a,B,U,na,size,surW,kerW,surP,kerP,values⟩ := fullBinaryOutput_originalFrame flag
  let W := prependFlagRow a B
  let P := fromRows W U
  have indW : LinearIndependent k W.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,W.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surW])
  have indP : LinearIndependent k P.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,P.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surP])
  obtain ⟨j,nj⟩ := some_minor_ne_zero W indW
  obtain ⟨d,nd⟩ := some_minor_ne_zero P indP
  have nw : rowMinor W≠0 := fun h ↦ nj (congrFun h j)
  let T (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have nt := fullBinaryOutput_tensor_ne hom flag
  change T≠0 at nt
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  obtain ⟨l,nl⟩ := Function.ne_iff.mp nt
  let _ : Nonempty (Fin n) := ⟨i⟩
  let z (t : Fin n × (Fin n × Fin n × Fin n)) := (a^3) t.1*(T^3) t.2
  let x (t : ((Fin 3 ⊕ Fin 3) → Fin n) × (Fin 3 → Fin n)) := rowMinor P t.1*(rowMinor W^2) t.2
  have nz : z≠0 := fun h ↦ mul_ne_zero (pow_ne_zero 3 ni) (pow_ne_zero 3 nl) (congrFun h (i,l))
  have bounds (v : AbsoluteValue k ℝ) {m : ℝ} (unit : 1 ≤ m) (cost : IsNonarchimedean v ∨ 720 ≤ m)
      (t : ((Fin 3 ⊕ Fin 3) → Fin n) × (Fin 3 → Fin n)) : v (x t) ≤ m^10*(⨆ j, v (z j)) := by
    obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (a i))
    obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (T i))
    have loc := fullBinaryOutput_localHeight hom a na B U surW nw values v unit cost t.2 t.1
    change v (rowMinor P t.1)*v (rowMinor W t.2)^2 ≤ m^10*(⨆ i, v (a i))^3*(⨆ i, v (T i))^3 at loc
    rw [← hs,← hr,mul_assoc] at loc
    change v (rowMinor P t.1*(rowMinor W t.2)^2) ≤ _
    rw [map_mul,map_pow]
    exact loc.trans (mul_le_mul_of_nonneg_left
      ((show v (a s)^3*v (T r)^3=v (z (s,r)) by simp [z]).le.trans (Finite.le_ciSup (fun j ↦ v (z j)) (s,r)))
      (pow_nonneg (zero_le_one.trans unit) _))
  have glob := height_of_placeBounds x nz Cpos (fun v t ↦ bounds v (by norm_num) (Or.inr le_rfl) t)
    (fun v h t ↦ by simpa only [one_pow,one_mul] using bounds v le_rfl (Or.inl h) t)
  have nx : rowMinor P≠0 := fun h ↦ nd (congrFun h d)
  have nw2 : rowMinor W^2≠0 := fun h ↦ pow_ne_zero 2 nj (congrFun h j)
  have na3 : a^3≠0 := fun h ↦ pow_ne_zero 3 ni (congrFun h i)
  have nt3 : T^3≠0 := fun h ↦ pow_ne_zero 3 nl (congrFun h l)
  rw [show x=_ from rfl,Height.mulHeight_fun_mul_eq nx nw2,Height.mulHeight_pow,
    show z=_ from rfl,Height.mulHeight_fun_mul_eq na3 nt3,Height.mulHeight_pow,Height.mulHeight_pow,
    NumberField.totalWeight_eq_finrank] at glob
  have tensor : Height.mulHeight T ≤ b^finrank ℚ k*coeffHeight F := by
    simpa only [T,map_coordinateAxis] using upper k F hom.totalDegree_le
  have pe : planeHeight E=Height.mulHeight (rowMinor P) :=
    (congrArg planeHeight kerP).symm.trans (sumRows_kernelHeight P surP)
  have ps : planeHeight S=Height.mulHeight (rowMinor W) :=
    (congrArg planeHeight kerW).symm.trans (commonKernel_planeHeight W indW)
  rw [pe,ps]
  refine glob.trans ?_
  have hH : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  calc
    _ ≤ ((720:ℝ)^10)^finrank ℚ k*(planeHeight H^3*(b^finrank ℚ k*coeffHeight F)^3) := by gcongr
    _ = _ := by dsimp only [c]; simp only [mul_pow]; rw [pow_right_comm b]; ring

end DimensionGrowth
