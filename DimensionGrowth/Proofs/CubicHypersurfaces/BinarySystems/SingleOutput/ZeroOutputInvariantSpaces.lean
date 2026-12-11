/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.ZeroOutputSectionHeight

/-! A zero binary output makes the whole span S the rational section vertex.
Its transverse radical A is therefore a second rational invariant subspace.
The two original heights suffice for all transverse ranks in n ≥ 10.
-/

public noncomputable section
open Module
namespace DimensionGrowth

/-- If the radical height exceeds one box width at ranks three and four,
the transverse determinant and the binary discriminant bound the span. -/
theorem zeroOutput_invariantHeightBudget {c f a s h B : ℝ} {R : ℕ}
    (hc : 1 ≤ c) (hf : 0 < f) (ha : 1 ≤ a) (hs : 0 < s) (hh : 0 < h) (hb : 1 ≤ B)
    (low : f ≤ B^(19/25:ℝ)) (rank : 3 ≤ R) (large : R ≤ 4 → B ≤ a)
    (transverse : a*h^((R:ℝ)/2) ≤ c*f^((R:ℝ)/2)*s)
    (disc : s ≤ c*f^(2/3:ℝ)*h) : s ≤ c^5*B^(7/3:ℝ) := by
  have cp := zero_lt_one.trans_le hc
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  have cap := Real.log_le_log hf low
  rw [Real.log_rpow bp] at cap
  have tr := Real.log_le_log (mul_pos ap (Real.rpow_pos_of_pos hh _)) transverse
  rw [Real.log_mul ap.ne' (Real.rpow_pos_of_pos hh _).ne',Real.log_rpow hh,
    Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos hf _)).ne' hs.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos hf _).ne',Real.log_rpow hf] at tr
  have ds := Real.log_le_log hs disc
  rw [Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos hf _)).ne' hh.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos hf _).ne',Real.log_rpow hf] at ds
  apply (Real.log_le_log_iff hs (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_pow,Real.log_rpow bp]
  have cc := Real.log_nonneg hc
  have bb := Real.log_nonneg hb
  by_cases gap : Real.log f ≤ Real.log h
  · by_cases small : R ≤ 4
    · have r : (3:ℝ) ≤ R := by exact_mod_cast rank
      have floor := Real.log_le_log bp (large small)
      nlinarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr gap),floor,tr,ds,cap,cc,bb]
    · have r : (5:ℝ) ≤ R := by exact_mod_cast (show 5 ≤ R by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr gap),Real.log_nonneg ha,tr,ds,cap,cc,bb]
  · linarith

/-- On a zero-output flag, either the rational radical or the rational
span has the height required by the two-short-direction count. -/
theorem zeroOutput_smallInvariantSpace (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      geoForm 3 F → singularCodim F 3 → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3=n → 3 ≤ R →
      S ≤ sectionVertexSpace (geometric F) (baseSpace H) →
      ∃ U : Submodule K (Vec K n), (baseSpace U=A ∨ baseSpace U=S) ∧ invariantSection F H U ∧
        3 ≤ finrank K U ∧ planeHeight U ≤ D*B^((finrank K U:ℝ)/3) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,_,discriminant⟩ := geometricSquarefree_overClosure K n
  let c := max 1 (max p q)
  have hc : 1 ≤ c := le_max_left ..
  have one : 1 ≤ c^5 := one_le_pow₀ hc
  refine ⟨c^5,one,?_⟩
  intro F B H A S R geo cod hb low flag size rank zero
  let E := sectionVertexSpace F H
  let U := planeFieldPoints K A
  have width : finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) := by have := flag.2.2.1; omega
  have es : baseSpace E=S := (sectionVertex_baseChange F geo.1 H).trans (zeroOutput_sectionVertex geo.1 cod flag width zero)
  have ds : baseSpace (planeFieldPoints K S)=S := by
    rw [←es,show planeFieldPoints K (baseSpace E)=E from planeFieldPoints_extension E]
  have au : baseSpace U=A := normalFlag_radical_descends geo.1 flag ds
  have dim : finrank K U+R=finrank K E := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag
    rwa [←es,←au,baseSpace_finrank,baseSpace_finrank] at d
  have sizeE : finrank K E+3=n := by rwa [←es,baseSpace_finrank] at size
  have inv := sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1)
  have inc : U ≤ E := by
    rw [←show planeFieldPoints K (baseSpace E)=E from planeFieldPoints_extension E,es]
    exact fun _ h ↦ flag.1 h
  by_cases small : R ≤ 4 ∧ planeHeight U ≤ B
  · have u : 3 ≤ finrank K U := by omega
    have three : (3:ℝ) ≤ finrank K U := by exact_mod_cast u
    refine ⟨U,Or.inl au,⟨inv.1,inc.trans inv.2.1,fun x hx v hv ↦ inv.2.2 x hx v (inc hv)⟩,u,small.2.trans ?_⟩
    calc
      B = B^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ B^((finrank K U:ℝ)/3) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hb) _) one
  have tr := transverse F A S (baseSpace H) R geo.1 geo.irreducible.ne_zero flag
  have disc := discriminant F S (baseSpace H) geo.1 flag.2.1 flag.2.2.1 (zeroOutput_binarySquarefree geo.1 cod flag width zero)
  rw [←es,←au,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at tr
  rw [←es,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at disc
  have pc : p ≤ c := (le_max_left p q).trans (le_max_right ..)
  have qc : q ≤ c := (le_max_right p q).trans (le_max_right ..)
  have bound := zeroOutput_invariantHeightBudget hc (Height.mulHeight_pos _)
    (show 1 ≤ planeHeight U from Height.one_le_mulHeight _) (Height.mulHeight_pos _) (Height.mulHeight_pos _) hb low rank
    (fun r ↦ le_of_not_ge fun le ↦ small ⟨r,le⟩)
    (tr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pc (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
      (Height.mulHeight_pos _).le))
    (disc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qc (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
      (Height.mulHeight_pos _).le))
  have seven : (7:ℝ) ≤ finrank K E := by exact_mod_cast (show 7 ≤ finrank K E by omega)
  exact ⟨E,Or.inr es,inv,by omega,bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (pow_nonneg (zero_le_one.trans hc) _))⟩

/-- The original projective count for zero binary outputs, at every effective
rank and every vertex dimension allowed by the flag. -/
theorem zeroOutput_invariantProjective (sectionBound : Claim.invariantVertexSmallHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ 3 ≤ R ∧
      S ≤ sectionVertexSpace (geometric F) (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hd,space⟩ := zeroOutput_smallInvariantSpace K n hn
  obtain ⟨M,hm,count⟩ := smallInvariantSection_projective sectionBound K n D hd
  refine ⟨M,hm,?_⟩
  intro η pos
  obtain ⟨C,hC,estimate⟩ := count η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨cod,low,free,H,A,S,R,flag,size,rank,zero⟩
  obtain ⟨U,_,inv,dim,ht⟩ := space F B H A S R geo cod (by linarith) low flag size rank zero
  have normal : ¬singularCodim F 1 := by
    rintro ⟨u,hu,du⟩
    obtain ⟨v,hv,dv⟩ := cod
    have same : u=v := by exact_mod_cast hu.symm.trans hv
    omega
  exact estimate F geo B big ⟨normal,low,free,H,U,inv,dim,ht⟩

end DimensionGrowth
