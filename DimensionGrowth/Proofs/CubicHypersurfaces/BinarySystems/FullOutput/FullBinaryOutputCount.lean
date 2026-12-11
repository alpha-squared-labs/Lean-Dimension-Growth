/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveBinaryOutputs
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The projective estimate for three independent binary outputs
in the eight-effective-variable quadric-span case. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Combining the two original determinant inequalities eliminates the
span height. At ranks three and four the nonnegative remaining power of
the hyperplane height can be discarded. -/
theorem fullBinaryOutput_heightBudget {c t a s h e B : ℝ} {R : ℕ}
    (hc : 1 ≤ c) (ht : 0 < t) (ha : 0 < a) (hs : 0 < s) (hh : 1 ≤ h) (he : 0 < e)
    (hb : 1 ≤ B) (low : t ≤ B^(19/25:ℝ)) (rank : R=3 ∨ R=4) (large : B^2 ≤ a)
    (trans : a*h^((R:ℝ)/2) ≤ c*t^((R:ℝ)/2)*s) (full : e*s^2 ≤ c*t^3*h^3) :
    e ≤ c^3*B^(33/25:ℝ) := by
  have cp := zero_lt_one.trans_le hc
  have bp := zero_lt_one.trans_le hb
  have hp := zero_lt_one.trans_le hh
  have tl := Real.log_le_log ht low
  rw [Real.log_rpow bp] at tl
  have al := Real.log_le_log (pow_pos bp 2) large
  rw [Real.log_pow] at al
  have u := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hp _)) trans
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,
    Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos ht _)).ne' hs.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos ht _).ne',Real.log_rpow ht] at u
  have v := Real.log_le_log (mul_pos he (pow_pos hs _)) full
  rw [Real.log_mul he.ne' (pow_pos hs _).ne',Real.log_pow,
    Real.log_mul (mul_pos cp (pow_pos ht _)).ne' (pow_pos hp _).ne',
    Real.log_mul cp.ne' (pow_pos ht _).ne',Real.log_pow,Real.log_pow] at v
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_pow,Real.log_rpow bp]
  rcases rank with rfl | rfl <;> norm_num at u v al ⊢ <;> linarith [Real.log_nonneg hh,Real.log_nonneg hb]

/-- Over an arbitrary fixed number field the full-output flag gives a
polar test, a small rational radical, or a small original section vertex.
In the last case the vertex has dimension n-6, at least four. -/
theorem fullBinaryOutput_heightAlternative (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), geoForm 3 F → 1 ≤ B →
      coeffHeight F ≤ B^(19/25:ℝ) → normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg K) S+3=n → 3 ≤ R → fullBinaryOutput (geometric F) E S (baseSpace H) →
      (polarTest (geometric F) A S (baseSpace H) ∨
        ∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ B^2 ∧ finrank K U+8-n ∈ [1,2]) ∨
      (finrank K (sectionVertexSpace F H)+6=n ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^((finrank K (sectionVertexSpace F H):ℝ)/3)) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,hq,binary⟩ := fullBinaryOutput_overClosure K n
  let c := max p q
  have hc : 1 ≤ c := hq.trans (le_max_right ..)
  refine ⟨c^3,one_le_pow₀ hc,?_⟩
  intro F B H A E S R geo hb low flag size lo output
  let V := sectionVertexSpace F H
  obtain ⟨ev,dim⟩ := fullBinaryOutput_sectionVertex (geo.1.map _) flag output
  have ve : baseSpace V=E := (sectionVertex_baseChange F geo.1 H).trans ev
  have vd : finrank K V+3=finrank (Alg K) S := by rwa [← ve,baseSpace_finrank] at dim
  have width : finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) := by have := flag.2.2.1; omega
  by_cases high : 5 ≤ R
  · left; left
    apply normalFlag_polarTest_of_twoBinaryOutputs (geo.1.map _) flag high width
    rw [ev,inf_eq_right.mpr output.1]
    omega
  have rank : R=3 ∨ R=4 := by omega
  let U := planeFieldPoints K A
  let Z := planeFieldPoints K S
  obtain ⟨ss,aa⟩ := intrinsicNormalFlag_descends geo.1 flag (fullBinaryOutput_intrinsicSpan (geo.1.map _) flag output)
  change baseSpace Z=S at ss
  change baseSpace U=A at aa
  by_cases small : planeHeight U ≤ B^2
  · have du : finrank K U+R=finrank (Alg K) S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag
      rwa [← aa,baseSpace_finrank] at d
    exact Or.inl (Or.inr ⟨U,aa.symm,small,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega⟩)
  have t := transverse F A S (baseSpace H) R geo.1 geo.irreducible.ne_zero flag
  have f := binary F E S (baseSpace H) geo.1 output
  rw [← aa,← ss,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at t
  rw [← ve,← ss,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at f
  have hT : 0 < coeffHeight F := Height.mulHeight_pos _
  have positive (W : Submodule K (Vec K n)) : 0 < planeHeight W := Height.mulHeight_pos _
  have est := fullBinaryOutput_heightBudget hc hT (positive U) (positive Z)
    (show 1 ≤ planeHeight H from Height.one_le_mulHeight _) (positive V) hb low rank (le_of_not_ge small)
    (t.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left p q) (Real.rpow_nonneg hT.le _)) (positive Z).le))
    (f.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right p q) (pow_nonneg hT.le _)) (pow_nonneg (positive H).le _)))
  have four : (4:ℝ) ≤ finrank K V := by exact_mod_cast (show 4 ≤ finrank K V by omega)
  exact Or.inr ⟨(show finrank K V+6=n by omega),est.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
    (pow_nonneg (zero_le_one.trans hc) _))⟩

/-- The three-independent-output branch, counted on the original cubic
over K for every transverse rank at least three. -/
theorem fullBinaryOutput_projective (polarBound : Claim.eightVariablePolarTest)
    (sectionBound : Claim.invariantVertexSmallHeight) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (H : Submodule K (Vec K n)) (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ 3 ≤ R ∧
        fullBinaryOutput (geometric F) E S (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hD,height⟩ := fullBinaryOutput_heightAlternative K n hn
  obtain ⟨m,hm,sectionCount⟩ := smallInvariantSection_projective sectionBound K n D hD
  obtain ⟨p,hp,polar⟩ := polarBound K n 1 hn le_rfl
  let M := max p m
  refine ⟨M,hp.trans (le_max_left ..),?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := (polar.union sectionCount) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,H,A,E,S,R,flag,size,rank,output⟩
  have hb : 1 ≤ B := by linarith
  have shorter {a : ℝ} (le : a ≤ M) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans hb))⟩
  apply count F geo B big
  rcases height F B H A E S R geo hb low flag size rank output with test | ⟨dim,ht⟩
  · exact Or.inl ⟨eff,quad,cod,low,shorter (le_max_left ..),A,S,baseSpace H,R,flag,size,rank,
      by simpa only [one_mul] using test⟩
  · have normal : ¬singularCodim F 1 := by
      rintro ⟨i,hi,di⟩
      obtain ⟨j,hj,dj⟩ := cod
      have same : i=j := by exact_mod_cast hi.symm.trans hj
      omega
    exact Or.inr ⟨normal,low,shorter (le_max_right ..),H,sectionVertexSpace F H,
      sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1),by omega,ht⟩

end DimensionGrowth
