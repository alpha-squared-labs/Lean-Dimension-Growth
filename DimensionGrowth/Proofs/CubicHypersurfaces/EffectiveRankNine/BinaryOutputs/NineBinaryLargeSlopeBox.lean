/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHeightLayers
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Summing the height ranges for the complete binary system above the
small-source threshold. The four middle coordinates retain their actual
cardinality throughout. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- All large source slopes of the quotient contribute at most a constant
depending on the field and the two prescribed width factors times B^10.
The coefficients of the three quadrics may vary with the cubic. -/
theorem nineBinary_largeSlopeBox (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (D A : ℝ) (unit : 1≤D) (pa : 0<A) :
    ∃ C>(0:ℝ),∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) →
      nineBinaryHeavyPartials G σ → effective G=9 → ∀ (B : ℝ) (V : Set (Vec K 4)),1≤B →
      CardBound V (A*D^4*B^(138/25:ℝ)) →
      CardBound {z : Vec K 2 × Vec K 4 × Vec K 3 |
        z.1∈integralBox K 2 (D*B^(51/50:ℝ)) ∧ z.2.1∈V ∧ z.2.2∈integralBox K 3 (D*B^(44/25:ℝ)) ∧
        eval (nineBinaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight z.1} (C*B^10) := by
  classical
  obtain ⟨a,ha,slices⟩ := nineBinary_directionLayer pub K
  obtain ⟨e,he,tall⟩ := nineBinary_aboveNormalWidth K
  let η := (1/100:ℝ)
  let L := 1/(η*Real.log 2)+1
  have pe : 0<η := by norm_num [η]
  have pL : 0<L := by dsimp only [L]; positivity
  have pd := zero_lt_one.trans_le unit
  let c := (L*D^η)^2*(a*(2*A*D^7))+e*(A*D^7)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  intro G w σ hom weights high system rank B V big width
  obtain ⟨Q,ind,quad,output,_⟩ := nineBinaryHeavyPartials_output hom rank system
  have bp := zero_lt_one.trans_le big
  let U := D*B^(51/50:ℝ)
  let W := D*B^(44/25:ℝ)
  let M := A*D^4*B^(138/25:ℝ)
  let H := D*B^2
  have side (q : ℝ) (h : 0≤q) : 1≤D*B^q := one_le_mul_of_one_le_of_one_le unit (Real.one_le_rpow big h)
  have hu : 1≤U := side _ (by norm_num)
  have hw : 1≤W := side _ (by norm_num)
  have pm : 0≤M := by dsimp only [M]; positivity
  have cap (q : ℝ) (h : q≤2) : D*B^q≤H := by
    simpa only [H,Real.rpow_two] using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big h) pd.le
  have uH : U≤H := cap _ (by norm_num)
  have wH : W≤H := cap _ (by norm_num)
  have hH := hu.trans uH
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ)<2)
  let R (i : Fin (m+1)) := (2:ℝ)^i.val
  let short (i : Fin (m+1) × Fin (m+1)) := {z : Vec K 2 × Vec K 4 × Vec K 3 |
    z.1∈integralBox K 2 U ∧ z.2.1∈V ∧ z.2.2∈integralBox K 3 W ∧
    eval (nineBinaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight z.1 ∧
    R i.1≤Height.mulHeight z.1 ∧ Height.mulHeight z.1≤2*R i.1 ∧
    R i.2≤Height.mulHeight (fun j ↦ eval z.1 (Q j)) ∧ Height.mulHeight (fun j ↦ eval z.1 (Q j))≤2*R i.2}
  have inner (t : Vec K 2) (ht : t∈integralBox K 2 U) : Height.mulHeight t≤U :=
    height_of_integralWidth t hu (fun i ↦ ⟨ht.1 i,ht.2 i⟩)
  have nonzero (t : Vec K 2) (lg : 2*B^(1/8:ℝ)<Height.mulHeight t) : t≠0 := by
    rintro rfl
    rw [Height.mulHeight_zero] at lg
    have := Real.one_le_rpow big (by norm_num : 0≤(1/8:ℝ))
    linarith
  have small (i : Fin (m+1) × Fin (m+1)) : CardBound (short i) (a*(2*A*D^7)*B^(159/16:ℝ)) := by
    by_cases ex : (short i).Nonempty
    · obtain ⟨z,hz⟩ := ex
      have fits := hz.2.2.2.2.2.1.trans (inner z.1 hz.1)
      have threshold : B^(1/8:ℝ)≤R i.1 := by linarith only [hz.2.2.2.2.1,hz.2.2.2.2.2.2.1]
      have h₁ : 1≤R i.1 := one_le_pow₀ (by norm_num)
      have h₂ : 1≤R i.2 := one_le_pow₀ (by norm_num)
      have h := slices G w σ Q hom weights high output quad ind U W (R i.1) (R i.2) M V h₁ fits hw h₂ pm width
      have powers := nineBinary_directionLayer_powers big unit h₁ fits h₂ hw pm pa.le (le_refl U) (le_refl W) (le_refl M) threshold
      apply (h.weaken ?_).subset
      · rintro z ⟨zt,zv,zh,on,lg,sl,sh,jl,jh⟩
        exact ⟨zt,zv,zh,on,nonzero _ lg,sl,sh,jl,jh⟩
      · calc _ = a*(min ((R i.1)^2) ((R i.2)^(1+1/100:ℝ))*(U/R i.1)*M*(W+W^2/R i.2)) := by ring
             _ ≤ a*(2*A*D^7*B^(159/16:ℝ)) := mul_le_mul_of_nonneg_left powers ha.le
             _ = _ := by ring
    · rw [Set.not_nonempty_iff_eq_empty.mp ex]
      exact ⟨Set.finite_empty,by simp; positivity⟩
  let shortAll := ⋃ i,short i
  have allSmall := cardBound_of_finite_cover shortAll short (fun _ hz ↦ Set.mem_iUnion.mp hz) small
  have levels : (m:ℝ)+1≤(L*D^η)*B^(2*η) := by
    have h := dyadicLevels_bound hH pe lo
    rw [show H=D*B^2 from rfl,Real.mul_rpow pd.le (sq_nonneg B),← Real.rpow_two,← Real.rpow_mul bp.le] at h
    simpa only [L,mul_assoc] using h
  have shortTotal : CardBound shortAll ((L*D^η)^2*(a*(2*A*D^7))*B^10) := by
    apply allSmall.weaken
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have bins := mul_le_mul levels levels (by positivity) (by positivity)
    calc
      _ ≤ ((L*D^η)*B^(2*η)*((L*D^η)*B^(2*η)))*(a*(2*A*D^7)*B^(159/16:ℝ)) := mul_le_mul_of_nonneg_right bins (by positivity)
      _ = ((L*D^η)^2*(a*(2*A*D^7)))*B^(2*η+(2*η+159/16)) := by rw [Real.rpow_add bp,Real.rpow_add bp]; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast B 10]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by norm_num [η])) (by positivity)
  have bin (x : ℝ) (one : 1≤x) (bounded : x≤H) : ∃ i, R i≤x ∧ x≤2*R i := by
    obtain ⟨j,l,h⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ)<2)
    have jm : j<m+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans (l.trans bounded))
    exact ⟨⟨j,jm⟩,l,by simpa [R,pow_succ'] using h.le⟩
  have last := tall G w σ Q hom weights high output quad ind U W M V hu hw pm width
  have volume : U^2*M*W≤A*D^7*B^10 := calc
    _ = A*D^7*B^(233/25:ℝ) := by
      dsimp only [U,M,W]
      rw [mul_pow,← Real.rpow_mul_natCast bp.le,show (233/25:ℝ)=(51/50)*(2:ℕ)+(138/25+44/25) by norm_num,
        Real.rpow_add bp _ (138/25+44/25:ℝ),Real.rpow_add bp (138/25:ℝ) (44/25:ℝ)]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast B 10]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by norm_num)) (by positivity)
  have lastBound := last.weaken (show e*U^2*M*W≤e*(A*D^7)*B^10 by
    calc _ = e*(U^2*M*W) := by ring
         _ ≤ e*(A*D^7*B^10) := mul_le_mul_of_nonneg_left volume he.le
         _ = _ := by ring)
  have total := shortTotal.union lastBound
  rw [← add_mul] at total
  apply total.subset
  rintro z ⟨tz,vz,hz,on,lg⟩
  by_cases large : W≤Height.mulHeight (fun i ↦ eval z.1 (Q i))
  · exact Or.inr ⟨tz,vz,hz,on,nonzero _ lg,large⟩
  · obtain ⟨i,il,iu⟩ := bin _ (Height.one_le_mulHeight z.1) ((inner z.1 tz).trans uH)
    obtain ⟨j,jl,ju⟩ := bin _ (Height.one_le_mulHeight _) ((le_of_not_ge large).trans wH)
    exact Or.inl (Set.mem_iUnion.mpr ⟨(i,j),tz,vz,hz,on,lg,il,iu,jl,ju⟩)

end DimensionGrowth
