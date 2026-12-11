/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryLargeNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Summation over the source and target heights. Normals above the
largest coordinate width have already been counted together. Both indices
in the remaining finite union are bounded independently of the coefficients. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Outside one proper ternary quadratic the nine-coordinate quotient
contributes at most C(K,D) B^{10}, including all output heights. -/
theorem nineTernary_regularBox (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] (D : ℝ) (unit : 1≤D) :
    ∃ C>(0:ℝ), ∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i))) →
      nineTernaryHeavyPartials G σ → ∃ P : Poly K 3,P≠0 ∧ P.IsHomogeneous 2 ∧ ∀ B≥(1:ℝ),
      CardBound {z : Vec K 3 × Vec K 2 × Vec K 4 |
        z.1∈integralBox K 3 (D*B^(26/25:ℝ)) ∧ z.2.1∈integralBox K 2 (D*B^(69/50:ℝ)) ∧
        z.2.2∈integralBox K 4 (D*B^(44/25:ℝ)) ∧ eval (nineTernaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧
        eval z.1 P≠0} (C*B^10) := by
  classical
  obtain ⟨a,pa,slices⟩ := nineTernary_uniformDirectionSlice pub quad K
  obtain ⟨b,pb,tall⟩ := nineTernary_largeNormals K
  let η := (1/50:ℝ)
  let L := 1/(η*Real.log 2)+1
  have pe : 0<η := by norm_num [η]
  have pL : 0<L := by dsimp only [L]; positivity
  have pd := zero_lt_one.trans_le unit
  let c := (L*D^η)^2*(a*D^7)+2*b*D^7
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  intro G w σ hom weights high system
  obtain ⟨Q,P,output,np,hp,mem,slice⟩ := slices G w σ hom weights high system
  have base (t : Vec K 3) (z : (fun i ↦ eval t (Q i))=0) : eval t P=0 :=
    (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact congrFun z i) : Submodule.span K (Set.range Q)≤(aeval (R:=K) t).toLinearMap.ker) mem
  refine ⟨P,np,hp,?_⟩
  intro B big
  have bp := zero_lt_one.trans_le big
  let U := D*B^(26/25:ℝ)
  let V := D*B^(69/50:ℝ)
  let W := D*B^(44/25:ℝ)
  let H := D*B^2
  have side (q : ℝ) (h : 0≤q) : 1≤D*B^q := one_le_mul_of_one_le_of_one_le unit (Real.one_le_rpow big h)
  have hu : 1≤U := side _ (by norm_num)
  have hv : 1≤V := side _ (by norm_num)
  have hw : 1≤W := side _ (by norm_num)
  have cap (q : ℝ) (h : q≤2) : D*B^q≤H := by
    simpa only [H,Real.rpow_two] using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big h) pd.le
  have uH : U≤H := cap _ (by norm_num)
  have wH : W≤H := cap _ (by norm_num)
  have hH := hu.trans uH
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ)<2)
  let R (i : Fin (m+1)) := (2:ℝ)^i.val
  let short (i : Fin (m+1) × Fin (m+1)) := {z : Vec K 3 × Vec K 2 × Vec K 4 |
    z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧ z.2.2∈integralBox K 4 W ∧
    eval (nineTernaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ eval z.1 P≠0 ∧
    R i.1≤Height.mulHeight z.1 ∧ Height.mulHeight z.1≤2*R i.1 ∧
    R i.2≤Height.mulHeight (fun j ↦ eval z.1 (Q j)) ∧ Height.mulHeight (fun j ↦ eval z.1 (Q j))≤2*R i.2}
  have inner (t : Vec K 3) (ht : t∈integralBox K 3 U) : Height.mulHeight t≤U :=
    height_of_integralWidth t hu (fun i ↦ ⟨ht.1 i,ht.2 i⟩)
  have small (i : Fin (m+1) × Fin (m+1)) : CardBound (short i) (a*D^7*B^(1239/125:ℝ)) := by
    by_cases fits : R i.1≤U
    · exact slice B D (R i.1) (R i.2) big unit (one_le_pow₀ (by norm_num)) fits (one_le_pow₀ (by norm_num))
    · have empty : short i=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ fits (hz.2.2.2.2.2.1.trans (inner z.1 hz.1)))
      rw [empty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
  let shortAll := ⋃ i,short i
  have allSmall := cardBound_of_finite_cover shortAll short (fun _ hz ↦ Set.mem_iUnion.mp hz) small
  have levels : (m:ℝ)+1 ≤ (L*D^η)*B^(2*η) := by
    have h := dyadicLevels_bound hH pe lo
    rw [show H=D*B^2 from rfl,Real.mul_rpow pd.le (sq_nonneg B),← Real.rpow_two,← Real.rpow_mul bp.le] at h
    simpa only [L,mul_assoc] using h
  have shortTotal : CardBound shortAll ((L*D^η)^2*(a*D^7)*B^10) := by
    apply allSmall.weaken
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have bins := mul_le_mul levels levels (by positivity) (by positivity)
    calc
      _ ≤ ((L*D^η)*B^(2*η)*((L*D^η)*B^(2*η)))*(a*D^7*B^(1239/125:ℝ)) := mul_le_mul_of_nonneg_right bins (by positivity)
      _ = ((L*D^η)^2*(a*D^7))*B^(2*η+(2*η+1239/125)) := by rw [Real.rpow_add bp,Real.rpow_add bp]; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast B 10]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by norm_num [η])) (by positivity)
  have bin (x : ℝ) (one : 1≤x) (bounded : x≤H) : ∃ i, R i≤x ∧ x≤2*R i := by
    obtain ⟨j,l,h⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ)<2)
    have jm : j<m+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans (l.trans bounded))
    exact ⟨⟨j,jm⟩,l,by simpa [R,pow_succ'] using h.le⟩
  have last := tall G w σ Q hom weights high output U V W hu hv hw
  have budget := nineTernary_directionSlice_powers (B:=B) (D:=D) (U:=U) (V:=V) (W:=W)
    big unit hu hv hw le_rfl le_rfl le_rfl
  have exp : B^(1239/125:ℝ)≤B^10 := by
    rw [← Real.rpow_natCast B 10]
    exact Real.rpow_le_rpow_of_exponent_le big (by norm_num)
  have volume : U^3*V^2*W^2≤2*D^7*B^10 := (le_add_of_nonneg_right (by positivity)).trans
    (budget.trans (mul_le_mul_of_nonneg_left exp (by positivity)))
  have lastBound := last.weaken (show b*U^3*V^2*W^2≤(2*b*D^7)*B^10 by
    calc _ = b*(U^3*V^2*W^2) := by ring
         _ ≤ b*(2*D^7*B^10) := mul_le_mul_of_nonneg_left volume pb.le
         _ = _ := by ring)
  have total := shortTotal.union lastBound
  rw [← add_mul] at total
  apply total.subset
  rintro z ⟨tz,vz,hz,on,off⟩
  by_cases large : W≤Height.mulHeight (fun i ↦ eval z.1 (Q i))
  · exact Or.inr ⟨tz,vz,hz,on,fun zero ↦ off (base _ zero),large⟩
  · obtain ⟨i,il,iu⟩ := bin _ (Height.one_le_mulHeight z.1) ((inner z.1 tz).trans uH)
    obtain ⟨j,jl,ju⟩ := bin _ (Height.one_le_mulHeight _) ((le_of_not_ge large).trans wH)
    exact Or.inl (Set.mem_iUnion.mpr ⟨(i,j),tz,vz,hz,on,off,il,iu,jl,ju⟩)

end DimensionGrowth
