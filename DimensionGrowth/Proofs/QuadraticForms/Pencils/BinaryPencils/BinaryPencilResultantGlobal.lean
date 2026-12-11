/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultantHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel

/-! Globalization of the resultant bound over an arbitrary number
field. The resultant scalar disappears by the product formula. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

/-- Original rows for a binary normal quotient and any number of
independent tangential outputs. Extension of the quotient maps does
not change either of their successive common kernels. -/
theorem binaryOutput_nestedFrame {k : Type} [Field k] [NumberField k] {n r : ℕ}
    {E S H : Submodule k (Vec k n)} (es : E ≤ S) (sh : S ≤ H) (dim : finrank k H+1=n)
    (L : H →ₗ[k] Vec k 2) (u : S →ₗ[k] Vec k r) (onto : Function.Surjective L) (out : Function.Surjective u)
    (kl : ∀ x : H, L x=0 ↔ x.val ∈ S) (ku : ∀ x : S, u x=0 ↔ x.val ∈ E) :
    ∃ (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin r) (Fin n) k),
      a≠0 ∧ Height.mulHeight a ≤ planeHeight H ∧ (∀ x, a ⬝ᵥ x=0 ↔ x∈H) ∧
      (∀ x : H, B *ᵥ x.val=L x) ∧ (∀ x : S, U *ᵥ x.val=u x) ∧
      let W := prependFlagRow a B
      Function.Surjective W.mulVec ∧ LinearMap.ker W.mulVecLin=S ∧
      Function.Surjective (fromRows W U).mulVec ∧ LinearMap.ker (fromRows W U).mulVecLin=E := by
  obtain ⟨a,B,na,hA,hKer,eB,sW,kW⟩ := binaryHyperplane_quotientFrame H S sh dim L onto kl
  obtain ⟨U,_,eU,_⟩ := quotientMap_frameData u out
  let W := prependFlagRow a B
  refine ⟨a,B,U,na,hA,hKer,eB,eU,sW,Submodule.ext kW,?_,?_⟩
  · intro t
    obtain ⟨z,hz⟩ := sW (t ∘ Sum.inl)
    obtain ⟨x,hx⟩ := out ((t ∘ Sum.inr)-U *ᵥ z)
    refine ⟨z+x.val,?_⟩
    rw [fromRows_mulVec,mulVec_add,(kW _).mpr x.property,add_zero,hz,mulVec_add,eU,hx,add_sub_cancel]
    exact funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl)
  · ext x
    change (fromRows W U) *ᵥ x=0 ↔ x ∈ E
    rw [fromRows_mulVec]
    constructor
    · intro z
      have xs := (kW x).mp (funext fun i ↦ congrFun z (.inl i))
      exact (ku ⟨x,xs⟩).mp ((eU ⟨x,xs⟩).symm.trans (funext fun i ↦ congrFun z (.inr i)))
    · intro hx
      exact funext fun j ↦ Sum.casesOn j (fun i ↦ congrFun ((kW x).mpr (es hx)) i)
        (fun i ↦ congrFun ((eU ⟨x,es hx⟩).trans ((ku _).mpr hx)) i)

/-- Uniform field-degree bound for the nonzero binary resultant
in the original coordinates, after taking square roots. -/
theorem coprimeBinaryOutput_fieldHeight (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (E S H : Submodule k (Vec k n)), F.IsHomogeneous 3 → coprimeBinaryOutput F E S H →
      planeHeight E*planeHeight S ≤ c^finrank ℚ k*coeffHeight F^2*planeHeight H^2 := by
  classical
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let c := (120:ℝ)^8*b^2
  have unit : 1 ≤ (120:ℝ)^16 := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hb)
  refine ⟨c,hc,?_⟩
  intro k _ _ F E S H hom output
  obtain ⟨es,sh,dim,L,u,Q,sur,out,nq,kl,ku,vals⟩ := output
  obtain ⟨a,B,U,na,hA,ka,eB,eU,surW,kerW,surP,kerP⟩ := binaryOutput_nestedFrame es sh dim L u sur out kl ku
  let W := prependFlagRow a B
  let P := fromRows W U
  have indW : LinearIndependent k W.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,W.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surW])
  have indP : LinearIndependent k P.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,P.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surP])
  obtain ⟨j,nj⟩ := some_minor_ne_zero W indW
  obtain ⟨d,nd⟩ := some_minor_ne_zero P indP
  have nw : rowMinor W≠0 := fun eq ↦ nj (congrFun eq j)
  let T (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have restriction (w : Vec k n) (zero : W *ᵥ w=0) (x y : Vec k n) (hx : a ⬝ᵥ x=0) (hy : a ⬝ᵥ y=0) :
      x ⬝ᵥ hessian F w *ᵥ y=(B *ᵥ x) ⬝ᵥ binarySymmetricEntries (Q *ᵥ (U *ᵥ w)) *ᵥ (B *ᵥ y) := by
    let z : S := ⟨w,kerW ▸ (show w ∈ LinearMap.ker W.mulVecLin from zero)⟩
    let x' : H := ⟨x,(ka _).mp hx⟩
    let y' : H := ⟨y,(ka _).mp hy⟩
    rw [eB x',eB y',eU z]
    exact vals z x' y'
  have localBound := binaryPencilResultant_localHeight hom a na B U Q surW nw restriction
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let _ : Nonempty (Fin n) := ⟨i⟩
  have nt : T≠0 := by
    intro zero
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have loc := localBound v (c:=120) (by norm_num) (Or.inr le_rfl) j d
    change v (binaryPencilResultant Q)*v (rowMinor P d)^2*v (rowMinor W j)^2 ≤
      (120:ℝ)^16*(⨆ i, v (a i))^4*(⨆ i, v (T i))^4 at loc
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 4≠0),mul_zero] at loc
    exact (mul_pos (mul_pos (v.pos nq) (pow_pos (v.pos nd) _)) (pow_pos (v.pos nj) _)).not_ge loc
  obtain ⟨l,nl⟩ := Function.ne_iff.mp nt
  let z (t : Fin n × (Fin n × Fin n × Fin n)) := (a^4) t.1*(T^4) t.2
  let x := binaryPencilResultant Q • (fun t : ((Fin 3 ⊕ Fin 2) → Fin n) × (Fin 3 → Fin n) ↦
    (rowMinor P^2) t.1*(rowMinor W^2) t.2)
  have nz : z≠0 := fun h ↦ mul_ne_zero (pow_ne_zero 4 ni) (pow_ne_zero 4 nl) (congrFun h (i,l))
  have bounds (v : AbsoluteValue k ℝ) {m : ℝ} (hm : 1 ≤ m) (cost : IsNonarchimedean v ∨ 120 ≤ m)
      (t : ((Fin 3 ⊕ Fin 2) → Fin n) × (Fin 3 → Fin n)) : v (x t) ≤ m^16*(⨆ j, v (z j)) := by
    obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (a i))
    obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (T i))
    have loc := localBound v hm cost t.2 t.1
    change v (binaryPencilResultant Q)*v (rowMinor P t.1)^2*v (rowMinor W t.2)^2 ≤
      m^16*(⨆ i, v (a i))^4*(⨆ i, v (T i))^4 at loc
    rw [← hs,← hr,mul_assoc (m^16)] at loc
    change v (binaryPencilResultant Q*((rowMinor P t.1)^2*(rowMinor W t.2)^2)) ≤ _
    rw [map_mul,map_mul,map_pow,map_pow,← mul_assoc]
    exact loc.trans (mul_le_mul_of_nonneg_left
      ((show v (a s)^4*v (T r)^4=v (z (s,r)) by simp [z]).le.trans (Finite.le_ciSup (fun j ↦ v (z j)) (s,r)))
      (pow_nonneg (zero_le_one.trans hm) _))
  have glob := height_of_placeBounds x nz unit (fun v t ↦ bounds v (by norm_num) (Or.inr le_rfl) t)
    (fun v h t ↦ by simpa only [one_pow,one_mul] using bounds v le_rfl (Or.inl h) t)
  have np : rowMinor P^2≠0 := fun h ↦ pow_ne_zero 2 nd (congrFun h d)
  have nw2 : rowMinor W^2≠0 := fun h ↦ pow_ne_zero 2 nj (congrFun h j)
  have na4 : a^4≠0 := fun h ↦ pow_ne_zero 4 ni (congrFun h i)
  have nt4 : T^4≠0 := fun h ↦ pow_ne_zero 4 nl (congrFun h l)
  rw [show x=_ from rfl,Height.mulHeight_smul_eq_mulHeight _ nq,Height.mulHeight_fun_mul_eq np nw2,
    Height.mulHeight_pow,Height.mulHeight_pow,show z=_ from rfl,Height.mulHeight_fun_mul_eq na4 nt4,
    Height.mulHeight_pow,Height.mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  have tensor : Height.mulHeight T ≤ b^finrank ℚ k*coeffHeight F := by
    simpa only [T,map_coordinateAxis] using upper k F hom.totalDegree_le
  have pe : planeHeight E=Height.mulHeight (rowMinor P) :=
    (congrArg planeHeight kerP).symm.trans (sumRows_kernelHeight P surP)
  have ps : planeHeight S=Height.mulHeight (rowMinor W) :=
    (congrArg planeHeight kerW).symm.trans (commonKernel_planeHeight W indW)
  have hp : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (mul_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (sq_nonneg _)) (sq_nonneg _))
  rw [mul_pow,pe,ps]
  refine glob.trans ?_
  calc
    _ ≤ ((120:ℝ)^16)^finrank ℚ k*(planeHeight H^4*(b^finrank ℚ k*coeffHeight F)^4) := by gcongr
    _ = _ := by
      dsimp only [c]
      simp only [mul_pow,← pow_mul]
      rw [show 16*finrank ℚ k=8*finrank ℚ k*2 by omega,show finrank ℚ k*4=2*finrank ℚ k*2 by omega]
      ring

end DimensionGrowth
