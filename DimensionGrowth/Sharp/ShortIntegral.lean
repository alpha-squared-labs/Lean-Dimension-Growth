/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionBadPoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.BadSectionCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

public import DimensionGrowth.Sharp.ShortRegular
public import DimensionGrowth.Sharp.ShortBad
import Mathlib.Tactic

/-! Proper integral short sections without a loss. The chart input is
the one from ShortIntegralSections. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpSections

theorem SharpSections.integral (K : Type) [Field K] [NumberField K]
    (m s b : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) (dim : 4+s=m+1) {A : ℝ}
    (hA : 1 ≤ A) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → 1 ≤ R → R ≤ A*B^((m+1-4:ℝ)/m) →
      sectionChartCover (s := s) b {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)} →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^(m+1-2:ℝ)) := by
  obtain ⟨c,hc,good⟩ := Result.cubicShortRegular K m dims hA
  obtain ⟨l,hl,lines⟩ := shortLines K m (by omega)
  obtain ⟨a,ha,line⟩ := SharpNormal.capAbove K (m+1) 1 (1/2) (1/2) (by norm_num) (by norm_num)
  obtain ⟨v,hv,bad⟩ := badSections K m s b dim (by omega) hA ha
  refine ⟨c+2*l+v*A^((m:ℝ)+1/40),by positivity,?_⟩
  intro F B R hf hB hR cut charts
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  let q := (m+1-4:ℝ)/m
  let D := B^(1/2:ℝ)
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 4/5 := (div_le_iff₀ pm).mpr (by linarith [show (m:ℝ) ≤ 8 by exact_mod_cast (show m ≤ 8 by omega)])
  have exp : q*m+2 = m+1-2 := by dsimp only [q]; field_simp; ring
  have power := shortSection_cutoff_power unit (zero_le_one.trans hR) hA cut
    (show q ≤ 1 by linarith) pm.le (by norm_num : (0:ℝ) ≤ 1/40)
    (show q*m+(2-1/40) ≤ m+1-2-1/40 by linarith)
  rw [sub_add_cancel] at power
  have hd : 1 ≤ D := Real.one_le_rpow unit (by norm_num)
  have cost : l*(D^m*(D+B^2)) ≤ 2*l*B^(m+1-2:ℝ) := by
    have le : D ≤ B^2 := (Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (1/2:ℝ) ≤ 2)).trans_eq (Real.rpow_two _)
    have pow : D^m*B^2 ≤ B^(m+1-2:ℝ) := by
      rw [←Real.rpow_mul_natCast pb.le,←Real.rpow_two,←Real.rpow_add pb]
      exact Real.rpow_le_rpow_of_exponent_le unit (by linarith [show (6:ℝ) ≤ m by exact_mod_cast (show 6 ≤ m by omega)])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le le_rfl)
      (pow_nonneg (zero_le_one.trans hd) m)) hl.le).trans (by linarith [mul_le_mul_of_nonneg_left pow hl.le])
  let L := atHeight {p | ∃ U : Submodule K (Vec K (m+1)), finrank K U = 2 ∧
    planeHeight U ≤ D ∧ p ∈ linearPoints U} B
  let T := atHeight (hypersurface F) B \ L
  have cl := line F B unit T (fun _ h ↦ h.1)
    (fun U d _ h x hx onU ↦ hx.2 ⟨⟨U,d,h,onU⟩,hx.1.2⟩)
  have family := bad F B R hf hB hR (cut.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le unit hq) (zero_le_one.trans hA))) T (fun _ h ↦ h.1) cl
    {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)}
    (fun _ h ↦ h.1) charts
  have total := ((good F B R hf hB hR cut).union (lines B D hB hd)).union family
  apply (total.subset ?_).weaken
  · rw [add_mul,add_mul (c:ℝ)]
    exact add_le_add (add_le_add le_rfl cost) ((mul_le_mul_of_nonneg_left power hv.le).trans_eq (mul_assoc ..).symm)
  · rintro x ⟨⟨hx,height⟩,U,onU,h,dimU,z,span,geo⟩
    by_cases low : x ∈ L
    · exact Or.inl (Or.inr low)
    by_cases badU : badSurfaceSection (geometric F) (baseSpace U)
    · exact Or.inr ⟨⟨⟨hx,height⟩,low⟩,U,⟨⟨dimU,h,z,span,geo⟩,badU⟩,onU⟩
    · exact Or.inl (Or.inl ⟨⟨hx,U,dimU,h,badU,onU⟩,height⟩)

def Claim.cubicShortIntegral : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (_dims : n = 7 ∨ n = 8 ∨ n = 9) {A : ℝ} (_hA : 1 ≤ A),
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B R : ℝ), geoForm 3 F → ¬singularCodim F 1 → 5 ≤ effective F →
      2 ≤ B → 1 ≤ R → R ≤ A*B^(((n:ℝ)-4)/(n-1)) →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^((n:ℝ)-2))

theorem Result.cubicShortIntegral : Claim.cubicShortIntegral := by
  intro K _ _ n dims A hA
  obtain ⟨s,rfl⟩ : ∃ s, n = (s+5)+1 := ⟨n-6,by omega⟩
  obtain ⟨b,cover⟩ := badSurfaceChartCover_general s
  obtain ⟨C,hC,count⟩ := SharpSections.integral K (s+5) (s+2) b
    dims (by omega) hA
  refine ⟨C,hC,?_⟩
  intro F B R hf normal rank hB hR cap
  have geomRank : 5 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F) ▸ rank
  obtain ⟨c,pos,hc⟩ := cubic_singularCodim_exists hf
  have ne : c ≠ 1 := fun eq ↦ normal (eq ▸ hc)
  obtain ⟨v,dim,equation⟩ := hc
  have sing : dimAtMost (singularCone (geometric F)) ((s+3:ℕ):ℤ) := Or.inr ⟨v,dim,by omega⟩
  have charts : sectionChartCover (s := s+2) b
      {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)} := by
    intro e
    obtain ⟨Z,comp,dimZ,inc⟩ := cover (Alg K) (geometric F) e (hf.1.map _) hf.2 geomRank sing
    exact ⟨Z,comp,dimZ,fun U h W chart ↦ inc W (chart ▸ h.2)⟩
  push_cast at cap ⊢
  simp only [add_sub_cancel_right] at cap
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    count F B R hf hB hR (by simpa only [Nat.cast_add,Nat.cast_ofNat] using cap) charts

end DimensionGrowth
