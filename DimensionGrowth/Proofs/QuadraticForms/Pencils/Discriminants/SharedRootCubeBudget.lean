/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootGeometricHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Eliminating both intermediate heights in the nonzero-cube
common-root case of the eight-variable estimate. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem sharedRootCube_heightBudget {c f a s w h e B : ℝ} {R : ℕ}
    (hc : 1 ≤ c) (hf : 0 < f) (ha : 0 < a) (hs : 0 < s) (hw : 0 < w) (hh : 1 ≤ h)
    (he : 0 < e) (hb : 1 ≤ B) (low : f ≤ B^(19/25:ℝ)) (rank : R=3 ∨ R=4) (large : B^2 ≤ a)
    (trans : a*h^((R:ℝ)/2) ≤ c*f^((R:ℝ)/2)*s) (main : e*w^2 ≤ c*f^2*h^3)
    (cube : s^3 ≤ c*f*w^3) : e ≤ c^4*B^(16/15:ℝ) := by
  have cp := zero_lt_one.trans_le hc
  have hp := zero_lt_one.trans_le hh
  have bp := zero_lt_one.trans_le hb
  have fcap := Real.log_le_log hf low
  have floor := Real.log_le_log (pow_pos bp 2) large
  rw [Real.log_rpow bp] at fcap
  rw [Real.log_pow] at floor
  have first := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hp _)) trans
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,
    Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos hf _)).ne' hs.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos hf _).ne',Real.log_rpow hf] at first
  have second := Real.log_le_log (mul_pos he (pow_pos hw 2)) main
  rw [Real.log_mul he.ne' (pow_pos hw _).ne',Real.log_pow,Real.log_mul (mul_pos cp (pow_pos hf _)).ne' (pow_pos hp _).ne',
    Real.log_mul cp.ne' (pow_pos hf _).ne',Real.log_pow,Real.log_pow] at second
  have third := Real.log_le_log (pow_pos hs 3) cube
  rw [Real.log_pow,Real.log_mul (mul_pos cp hf).ne' (pow_pos hw 3).ne',Real.log_mul cp.ne' hf.ne',Real.log_pow] at third
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_pow,Real.log_rpow bp]
  rcases rank with rfl | rfl <;> norm_num at first second third floor ⊢ <;>
    linarith [Real.log_nonneg hc,Real.log_nonneg hh,Real.log_nonneg hb]

/-- At ranks three and four, either the original rational radical is
small or the section vertex has dimension n−5 and height ≪ B^(16/15). -/
theorem sharedRootCube_heightAlternative (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (A S T : Submodule (Alg K) (Vec (Alg K) n))
      (H : Submodule K (Vec K n)) (R : ℕ), geoForm 3 F → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3=n → (R=3 ∨ R=4) →
      sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) →
      (∃ x∈T, MvPolynomial.eval x (geometric F)≠0) →
      (∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ B^2 ∧ finrank K U+8-n ∈ [1,2]) ∨
      (finrank K (sectionVertexSpace F H)+5=n ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^(16/15:ℝ) ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^((finrank K (sectionVertexSpace F H):ℝ)/3)) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,hq,binary⟩ := sharedRootBinary_overClosure K n
  obtain ⟨r,_,restricted⟩ := sharedRootCube_originalHeight K n
  let c := max p (max q r)
  have hp : p ≤ c := le_max_left ..
  have hq' : q ≤ c := (le_max_left ..).trans (le_max_right ..)
  have hr : r ≤ c := (le_max_right ..).trans (le_max_right ..)
  have hc := hq.trans hq'
  refine ⟨c^4,one_le_pow₀ hc,?_⟩
  intro F B A S T H R geo hb low normal ds ranks flag nz
  let V := sectionVertexSpace F H
  let E := sectionVertexSpace (geometric F) (baseSpace H)
  have ve : baseSpace V=E := sectionVertex_baseChange F geo.1 H
  obtain ⟨ss,aa,tt,cube⟩ := restricted F A E S T H R geo.1 normal flag nz
  let U := planeFieldPoints K A
  let Z := planeFieldPoints K S
  let W := planeFieldPoints K T
  change baseSpace U=A at aa
  change baseSpace Z=S at ss
  change baseSpace W=T at tt
  by_cases small : planeHeight U ≤ B^2
  · have du : finrank K U+R=finrank (Alg K) S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := normal
      rwa [←aa,baseSpace_finrank] at dim
    exact Or.inl ⟨U,aa.symm,small,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega⟩
  have dim : finrank K V+5=n := by
    have rank : finrank (Alg K) E+2=finrank (Alg K) S := sharedRootTensor_kernelRank flag
    rw [←ve,baseSpace_finrank] at rank
    omega
  have tr := transverse F A S (baseSpace H) R geo.1 geo.irreducible.ne_zero normal
  have e := binary F E S T (baseSpace H) geo.1 flag
  rw [←aa,←ss,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at tr
  rw [←ve,←tt,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at e
  rw [←ss,←tt,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at cube
  have positive (P : Submodule K (Vec K n)) : 0 < planeHeight P := Height.mulHeight_pos _
  have cf : 0 < coeffHeight F := Height.mulHeight_pos _
  have est := sharedRootCube_heightBudget hc cf (positive U) (positive Z) (positive W)
    (show 1 ≤ planeHeight H from Height.one_le_mulHeight _) (positive V) hb low ranks (le_of_not_ge small)
    (tr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg cf.le _)) (positive Z).le))
    (e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' (sq_nonneg _)) (pow_nonneg (positive H).le 3)))
    (cube.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr cf.le) (pow_nonneg (positive W).le 3)))
  have five : (5:ℝ) ≤ finrank K V := by exact_mod_cast (show 5 ≤ finrank K V by omega)
  exact Or.inr ⟨dim,est,est.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (pow_nonneg (zero_le_one.trans hc) 4))⟩

/-- Once small rational radicals and small original section vertices
have been removed, the cubic must vanish on this very intermediate
plane. The cutoff is fixed before the height and the flag. -/
theorem sharedRootCube_vanishesAfterCutoff (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ D ≥ (1:ℝ), ∀ (a B : ℝ) (F : Poly K n) (A S T : Submodule (Alg K) (Vec (Alg K) n))
      (H : Submodule K (Vec K n)) (R : ℕ), D ≤ a → geoForm 3 F → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3=n → (R=3 ∨ R=4) →
      sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) →
      (¬∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ a*B^2 ∧ finrank K U+8-n ∈ [1,2]) →
      ¬(3 ≤ finrank K (sectionVertexSpace F H) ∧
        planeHeight (sectionVertexSpace F H) ≤ a*B^((finrank K (sectionVertexSpace F H):ℝ)/3)) →
      ∀ x∈T, MvPolynomial.eval x (geometric F)=0 := by
  obtain ⟨D,hD,alt⟩ := sharedRootCube_heightAlternative K n hn
  refine ⟨D,hD,?_⟩
  intro a B F A S T H R da geo hb low flag dim rank tensor noRad noVertex x hx
  by_contra nz
  rcases alt F B A S T H R geo hb low flag dim rank tensor ⟨x,hx,nz⟩ with ⟨U,eq,small,d⟩ | ⟨size,_,small⟩
  · exact noRad ⟨U,eq,small.trans (le_mul_of_one_le_left (sq_nonneg _) (hD.trans da)),d⟩
  · exact noVertex ⟨by omega,small.trans (mul_le_mul_of_nonneg_right da (Real.rpow_nonneg (zero_le_one.trans hb) _))⟩

/-- Over the original field, all the nonzero-cube common-root flags
of transverse rank three or four satisfy the projective bound. -/
theorem sharedRootCube_projective (polarBound : Claim.eightVariablePolarTest)
    (sectionBound : Claim.invariantVertexSmallHeight) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ∃ (H : Submodule K (Vec K n))
      (A S T : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ (R=3 ∨ R=4) ∧
        sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) ∧
          ∃ x∈T, MvPolynomial.eval x (geometric F)≠0) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hD,height⟩ := sharedRootCube_heightAlternative K n hn
  obtain ⟨m,hm,short⟩ := smallInvariantSection_projective sectionBound K n D hD
  obtain ⟨p,hp,polar⟩ := polarBound K n 1 hn le_rfl
  let M := max p m
  refine ⟨M,hp.trans (le_max_left ..),?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := (polar.union short) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,H,A,S,T,R,flag,dim,rank,out,nz⟩
  have hb : 1 ≤ B := by linarith
  have shorter {s : ℝ} (le : s ≤ M) : shortFree F (s*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans hb))⟩
  apply count F geo B big
  rcases height F B A S T H R geo hb low flag dim rank out nz with small | ⟨vd,_,bound⟩
  · exact Or.inl ⟨eff,quad,cod,low,shorter (le_max_left ..),A,S,baseSpace H,R,flag,dim,by omega,Or.inr
      (by simpa only [one_mul] using small)⟩
  · have normal : ¬singularCodim F 1 := by
      rintro ⟨i,hi,di⟩
      obtain ⟨j,hj,dj⟩ := cod
      have same : i=j := by exact_mod_cast hi.symm.trans hj
      omega
    exact Or.inr ⟨normal,low,shorter (le_max_right ..),H,sectionVertexSpace F H,
      sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1),by omega,bound⟩

end DimensionGrowth
