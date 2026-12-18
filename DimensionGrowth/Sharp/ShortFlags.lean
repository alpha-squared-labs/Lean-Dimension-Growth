/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
public import DimensionGrowth.Sharp.ShortIntegral
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
import Mathlib.Tactic

/-! Recover the endpoint cost of singular marked points with the exact
Grassmann bound. Adapted from InitialSectionCounts and AbnormalInitialSections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SharpSections

theorem initialSingular (K : Type) [Field K] [NumberField K] (m k l : ℕ)
    (hm : 0 < m) (hk : k ≤ m) (hl : 3 ≤ l) (dims : k+l = m+1) {A : ℝ}
    (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B : ℝ), 1 ≤ B →
      CardBound (initialSingularPoints F l B (A*B^((k:ℝ)/m))) (C*B^((m:ℝ)-1+0)) := by
  let η : ℝ := 0
  obtain ⟨a,ha,spaces⟩ := Result.sharpFrameCount K (m+1) l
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
    rw [show u = ((m+1:ℕ):ℝ) by simp [u,η], Real.rpow_natCast]
    exact est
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
    have h := mul_le_mul_of_nonneg_right q1 (by norm_num [η] : 0 ≤ 1+η)
    dsimp only [u]; nlinarith
  have eq : a*R^u*(c*B^(l-3)) = a*A^u*c*B^(q*u+((l-3:ℕ):ℝ)) := by
    rw [show R = _ from rfl,Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _),
      ← Real.rpow_mul pb.le,Real.rpow_add pb,Real.rpow_natCast]; ring
  rw [eq]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB cost) (by positivity)

private theorem initialParents_pointBound (K : Type) [Field K] [NumberField K] (m k l : ℕ)
    (hm : 0 < m) (hk : k ≤ m) (hl : 3 ≤ l) (dims : k+l = m+1) {A : ℝ} (hA : 1 ≤ A)
    (abnormal : abnormalInitialEstimate K m k l 0) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      6 ≤ effective F → 2 ≤ B →
      CardBound {p ∈ atHeight (hypersurface F) B | ∃ V : Submodule K (Vec K (m+1)),
        finrank K V = l ∧ planeHeight V ≤ A*B^((k:ℝ)/m) ∧ p.rep ∈ V ∧ ¬markedIntegralSection F V p.rep l}
        (C*B^((m:ℝ)-1+0)) := by
  obtain ⟨c,hc,bad⟩ := abnormal A hA
  obtain ⟨d,hd,singular⟩ := initialSingular K m k l hm hk hl dims hA
  refine ⟨c+d,by positivity,?_⟩
  intro F B geo normal rank hB
  rw [add_mul]
  apply ((bad F B geo normal rank hB).union (singular F B (by linarith))).subset
  rintro p ⟨hp,V,rk,cap,xV,miss⟩
  by_cases good : normalInitialSection F V l
  · exact Or.inr ⟨hp,V,rk,cap,good,xV,miss⟩
  · exact Or.inl ⟨hp,V,rk,cap,xV,good⟩

/-- Only points on abnormal initial sections remain. The constants for
the two parent ranks may differ; their minimum frame is shared. -/
theorem flags (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (s : ℕ)
    (first : abnormalInitialEstimate K (s+6) (s+1) 6 0)
    (second : abnormalInitialEstimate K (s+6) s 7 0) : regularMinimumExceptionCount K s 0 := by
  obtain ⟨a,ha,firstHeight⟩ := minimumPrefix_height lattice K (s+6) (s+1) (by omega) (by omega)
  obtain ⟨b,hb,secondHeight⟩ := minimumPrefix_height lattice K (s+6) s (by omega) (by omega)
  obtain ⟨c,hc,firstPoints⟩ := initialParents_pointBound K (s+6) (s+1) 6
    (by omega) (by omega) (by decide) (by omega) ha first
  obtain ⟨d,hd,secondPoints⟩ := initialParents_pointBound K (s+6) s 7
    (by omega) (by omega) (by decide) (by omega) hb second
  obtain ⟨_,_,frame⟩ := pointAnnihilator_orderedFrame lattice K (s+6)
  refine ⟨c+d,by positivity,?_⟩
  intro F B geo normal rank hB
  rw [show ((s+6:ℕ):ℝ)+1-2+0 = ((s+6:ℕ):ℝ)-1+0 by ring,add_mul]
  apply ((firstPoints F B geo normal rank hB).union (secondPoints F B geo normal rank hB)).subset
  rintro p ⟨hp,miss⟩
  obtain ⟨z,ind,span,_,bounds,_⟩ := frame p
  have box (i) := (bounds i).2
  let V (k) := coordinateAnnihilator (normalPrefix z k)
  have dim {k} (hk : k ≤ s+6) : finrank K (V k) = (s+6)+1-k := by
    have eq := coordinateAnnihilator_rank (normalPrefix z k)
    rw [normalPrefix_rank z ind hk] at eq
    change k + finrank K (V k) = (s+6)+1 at eq; omega
  have through {k} (hk : k ≤ s+6) : p.rep ∈ V k := by
    have le : normalPrefix z k ≤ coordinateAnnihilator (K ∙ p.rep) :=
      (normalPrefix_mono z hk).trans_eq ((normalPrefix_full z).trans span)
    exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ (dotProduct_comm ..).trans
      ((mem_coordinateAnnihilator _ _).mp (le hy) p.rep (Submodule.mem_span_singleton_self _))
  by_cases marked : markedIntegralSection F (V (s+1)) p.rep 6
  · right
    exact ⟨hp,V s,(dim (by omega)).trans (by omega),secondHeight p z ind box B (by linarith) hp.2,
      through (by omega),fun other ↦ miss ⟨z,ind,span,box,marked,other⟩⟩
  · left
    exact ⟨hp,V (s+1),(dim (by omega)).trans (by omega),firstHeight p z ind box B (by linarith) hp.2,
      through (by omega),marked⟩

end DimensionGrowth.SharpSections
