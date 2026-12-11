/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima

/-! Height of an initial minimum section and the sum of its singular
points. For k initial normals in m+1 variables the cutoff is B^(k/m);
normal sections of vector rank l = m+1-k cost B^(l-3) apiece. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem minimumPrefix_height (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    ∃ A ≥ (1:ℝ), ∀ (p : Point K (m+1)) (z : Fin m → Vec K (m+1)), LinearIndependent K z →
      (∀ i, z i ∈ integralBox K _ (pointNormalWidth p i)) → ∀ B ≥ (1:ℝ), p.mulHeight ≤ B →
      planeHeight (coordinateAnnihilator (normalPrefix z k)) ≤ A*B^((k:ℝ)/m) := by
  obtain ⟨c,hc,compare⟩ := lattice K (m+1)
  obtain ⟨g,hg,kernel⟩ := commonKernel_height_le_widths K (m+1)
  let q := (k:ℝ)/m
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨g*2^k*c^q,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ (by norm_num))) (Real.one_le_rpow hc hq),?_⟩
  intro p z ind box B hB height
  let V := coordinateAnnihilator (K ∙ p.rep)
  have dim : finrank K V = m := by
    have h := coordinateAnnihilator_rank (K ∙ p.rep)
    rw [finrank_span_singleton p.rep_ne_zero] at h
    change 1 + finrank K V = m+1 at h; omega
  let U := ∏ i : Fin k, relMinimum V (i.val+1)
  let T := ∏ i : Fin (finrank K V), relMinimum V (i.val+1)
  have hU : 0 ≤ U := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le V (by omega) (by omega))
  have bound : T ≤ c*B := by
    have h := (compare V).2.1
    change T ≤ c*planeHeight (coordinateAnnihilator (K ∙ p.rep)) at h
    rw [coordinateAnnihilator_height,planeHeight_pointSpan] at h
    exact h.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))
  have hp := minimaPrefix_pow_le V (k := k) (t := m-k) (dim.trans (by omega))
  rw [show k+(m-k) = m by omega] at hp
  have pow : U^m ≤ (c*B)^k := hp.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
    zero_le_one.trans (relMinimum_one_le V (by omega) (by omega))) bound k)
  have cb := mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hB)
  have low : U ≤ (c*B)^q := by
    rw [show q = (k:ℝ)*(m:ℝ)⁻¹ from div_eq_mul_inv ..,Real.rpow_mul cb,Real.rpow_natCast]
    apply (Real.le_rpow_inv_iff_of_pos hU (pow_nonneg cb _) pos).mpr
    rwa [Real.rpow_natCast]
  let e := Fin.castLE hk
  have cover := kernel k (z ∘ e) (fun i ↦ pointNormalWidth p (e i)) (ind.comp e (Fin.castLE_injective hk))
    (fun i ↦ box (e i))
  have eq : coordinateAnnihilator (normalPrefix z k) = LinearMap.ker (Matrix.of (z ∘ e)).mulVecLin := by
    rw [normalPrefix_eq_span z hk]; exact coordinateAnnihilator_frame _
  have widths : (∏ i, pointNormalWidth p (e i)) = 2^k*U := by simp [pointNormalWidth,e,U,V,Finset.prod_mul_distrib]
  rw [eq]
  rw [widths] at cover
  calc
    _ ≤ g*(2^k*U) := cover
    _ ≤ g*2^k*(c*B)^q := by rw [← mul_assoc]; gcongr
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hc) (zero_le_one.trans hB)]; ac_rfl

def initialSingularPoints {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (l : ℕ) (B R : ℝ) : Set (Point K n) :=
  {p ∈ atHeight (hypersurface F) B | ∃ V : Submodule K (Vec K n),
    finrank K V = l ∧ planeHeight V ≤ R ∧ normalInitialSection F V l ∧
      p.rep ∈ V ∧ ¬markedIntegralSection F V p.rep l}

theorem initialSingularPoints_at_cutoff (K : Type) [Field K] [NumberField K] (m k l : ℕ)
    (hm : 0 < m) (hk : k ≤ m) (hl : 3 ≤ l) (dims : k+l = m+1) {A η : ℝ}
    (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B : ℝ), 1 ≤ B →
      CardBound (initialSingularPoints F l B (A*B^((k:ℝ)/m))) (C*B^((m:ℝ)-1+η)) := by
  obtain ⟨a,ha,spaces⟩ := ambientSubspaces_height_count K (m+1) l (by omega) η hη
  obtain ⟨c,hc,points⟩ := normalSection_singularPointCount K (m+1) l
  let u := (m:ℝ)+1+η
  let q := (k:ℝ)/m
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have q1 : q ≤ 1 := (div_le_one pm).mpr (by exact_mod_cast hk)
  refine ⟨a*A^u*c,by positivity,?_⟩
  intro F B hB
  have pb := zero_lt_one.trans_le hB
  let R := A*B^q
  have unit : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hB q0)
  let S := {V : Submodule K (Vec K (m+1)) | finrank K V = l ∧ planeHeight V ≤ R ∧ normalInitialSection F V l}
  have allSpaces : CardBound S (a*R^u) := by
    have est := (spaces R unit).subset (show S ⊆ _ from fun _ h ↦ ⟨h.1,h.2.1⟩)
    simpa only [Nat.cast_add,Nat.cast_one] using est
  let fibre (V : S) := atHeight {p : Point K (m+1) | p ∈ hypersurface F ∧ p.rep ∈ V.val ∧
    ¬markedIntegralSection F V.val p.rep l} B
  have estimate := cardBound_of_set_cover allSpaces (initialSingularPoints F l B R) fibre (by
    rintro p ⟨⟨hf,bh⟩,V,rank,cap,good,hp,miss⟩
    exact ⟨⟨V,rank,cap,good⟩,⟨hf,hp,miss⟩,bh⟩)
    (mul_nonneg hc.le (pow_nonneg pb.le (l-3))) (fun V ↦ points F V.val V.property.2.2 B hB)
  apply estimate.weaken
  have qmul : q*(m:ℝ) = k := div_mul_cancel₀ _ pm.ne'
  have realDim : (k:ℝ)+l = (m:ℝ)+1 := by exact_mod_cast dims
  have cost : q*u + ((l-3:ℕ):ℝ) ≤ (m:ℝ)-1+η := by
    rw [Nat.cast_sub hl,Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_right q1 (by linarith : 0 ≤ 1+η)
    dsimp only [u]; nlinarith
  have eq : a*R^u*(c*B^(l-3)) = a*A^u*c*B^(q*u+((l-3:ℕ):ℝ)) := by
    rw [show R = _ from rfl,Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _),
      ← Real.rpow_mul pb.le,Real.rpow_add pb,Real.rpow_natCast]; ring
  rw [eq]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB cost) (by positivity)

end DimensionGrowth
