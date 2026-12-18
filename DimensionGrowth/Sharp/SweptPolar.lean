/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LineInComponent
public import DimensionGrowth.Sharp.ProperSurface
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.WeakCubicPointCount
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-! The second point can be counted on the union of polar components
swept by lines outside small linear divisors. This also works for a
singular first point, provided it is not a vertex. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpQuartic

theorem polarSectionEstimate (K : Type) [Field K] [NumberField K] (N k : ℕ)
    (hk : 2 ≤ k) (δ : ℕ) (hd : 2 ≤ δ) (_ : δ ≤ 12) :
    varietyEstimate K N δ (· = k) (9/50) := by
  by_cases three : δ = 3
  · subst δ
    obtain ⟨C,hc,all⟩ := weakProjectiveCubic_count K (k+2) (by omega) (1/75) (by norm_num)
    rw [show ((↑(k+2:ℕ):ℝ)-2+1/6+1/75) = k+9/50 by push_cast; ring] at all
    obtain ⟨a,ha,estimate⟩ := projectiveBound_of_projection_nonneg finiteProjection conjugateIntersection
      K N k 3 (by decide) (9/50) (by norm_num) ⟨C,hc,all⟩
    exact ⟨a,ha,fun I d hi deg eq ↦ by subst d; exact estimate I hi deg⟩
  obtain ⟨M,hm,all⟩ := noncubicDimensionGrowth K N δ hd three (9/50) (by norm_num)
  exact ⟨M,hm,fun I d pr deg _ ↦ all I d pr deg⟩

def along {K : Type} [Field K] [NumberField K] {r : ℕ}
    (F : Poly K (r+3)) (B : ℝ) (v : Vec K (r+3)) :=
  {q : Point K (r+3) | ∃ W, cleanLine F B W ∧ v ∈ W ∧ q ∈ linearPoints W}

theorem alongBound (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 2 ≤ r) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+3), geoForm 4 F →
      ∀ v : Vec K (r+3), v ∉ vertex F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (along F B v) B) (C*B^((r:ℝ)+9/50)) := by
  let ε := (9/50:ℝ)
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨c,hc,nonlinear⟩ := geometricComponents_height_count K (r+2) 12 r (by omega) ε hε
    (polarSectionEstimate K (r+2) r hr)
  obtain ⟨a,ha,planes⟩ := flatSweep K r
  refine ⟨12*(a+c),by positivity,?_⟩
  intro F geo v nonvertex B hB
  let k := Alg K
  let ι := algebraMap K k
  let G := polar F v
  let I := Ideal.span {geometric F}
  have ng : G ≠ 0 := nonvertex
  have hg : G.IsHomogeneous 3 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous 3 from geo.1.pderiv).C_mul _
  have nz : geometric G ≠ 0 := fun h ↦ ng ((MvPolynomial.map_injective ι ι.injective) (h.trans (map_zero _).symm))
  have hf : (geometric F).IsHomogeneous 4 := geo.1.map ι
  have hom : (geometric G).IsHomogeneous 3 := hg.map ι
  have proper : geometric G ∉ I := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nz
    rw [hf.totalDegree geo.2.ne_zero,hom.totalDegree nz] at le
    omega
  obtain ⟨l,total,props,covers⟩ := properSection_components (d:=r+1) I
    (projectiveIdeal_of_irreducibleForm hf geo.2 (by decide))
    (hypersurface_dimDegree hf geo.2.ne_zero (by decide)) hom proper (by decide)
  have budget : (l.map (fun t ↦ t.2.2)).sum ≤ 12 := total
  have len : l.length ≤ 12 := by
    have bound := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro d hd; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
      exact (props t ht).2.2.2.1)
    exact (by simpa using bound : l.length ≤ (l.map (fun t ↦ t.2.2)).sum).trans budget
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let pts (i : Fin l.length) := atHeight (swept F G B (l.get i).1) B
  have each (i : Fin l.length) : CardBound (pts i) ((a+c)*B^((r:ℝ)+ε)) := by
    have mem := l.get_mem i
    obtain ⟨minimal,prime,dim,pos,degree⟩ := props _ mem
    have small : (l.get i).2.2 ≤ 12 :=
      (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem (f := fun t ↦ t.2.2) mem)).trans budget
    by_cases nonlin : 2 ≤ (l.get i).2.2
    · have count := nonlinear _ _ _ prime degree pos small (by omega) (fun _ ↦ nonlin) B hB
      exact (count.subset (fun q (h : q ∈ pts i) ↦ ⟨h.1.1,h.2⟩)).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity))
    have one : (l.get i).2.2 = 1 := by omega
    obtain ⟨W,dimW,eq⟩ := degreeOne_projective_subspace _ prime (one ▸ degree)
    have van (x : Vec k (r+3)) (hx : x ∈ W) : eval x (geometric F) = 0 := by
      have m := (mem_zeroLocus_principalSection I (geometric G) x).mp
        (zeroLocus_anti_mono (K:=k) minimal.le (eq.ge hx))
      have hx := m.1 (geometric F) (Ideal.subset_span (Set.mem_singleton _))
      rwa [aeval_eq_eval] at hx
    refine (planes F G _ W (dimW.trans dim) eq van B bo).weaken ?_
    rw [←Real.rpow_natCast B r]
    exact mul_le_mul (le_add_of_nonneg_right hc.le)
      (Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right hε.le)) (by positivity) (by positivity)
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨W,clean,first,second⟩,height⟩
    have pg : ∀ x ∈ W, eval x G = 0 := polar_vanishes_on_subspace clean.1.2 first
    let U := baseSpace W
    have rk : finrank k U = 2 := (baseSpace_finrank W).trans clean.1.1
    have full (x) (hx : x ∈ U) (nx : x ≠ 0) : ∃ i : Fin l.length, x ∈ zeroLocus k (l.get i).1 := by
      have f : x ∈ zeroLocus k I := by
        rw [show I = Ideal.span {geometric F} from rfl,zeroLocus_span]
        change ∀ g ∈ ({geometric F} : Set (Poly k (r+3))), aeval x g = 0
        rintro _ rfl
        rw [aeval_eq_eval]
        exact baseSpace_vanishesOn W F clean.1.2 x hx
      have g := baseSpace_vanishesOn W G pg x hx
      obtain ⟨t,mem,hit⟩ := (covers x nx).mp ((mem_zeroLocus_principalSection I _ x).mpr ⟨f,g⟩)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨i,hit⟩
    obtain ⟨i,inside⟩ := lineInPiece U rk (fun i : Fin l.length ↦ (l.get i).1) full
    exact ⟨i,⟨inside (Submodule.subset_span ⟨q.rep,second,rfl⟩),W,clean,pg,inside⟩,height⟩
  · rw [mul_assoc,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)

end DimensionGrowth.SharpQuartic
