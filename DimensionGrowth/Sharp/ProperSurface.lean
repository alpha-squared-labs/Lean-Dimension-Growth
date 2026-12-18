/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import Mathlib.Tactic

/-! A proper geometric section in an arbitrary linear space. We exclude only
points on rational divisors of height at most B. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpQuartic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def offFlats (r : ℕ) (F : Poly K n) (B : ℝ) : Set (Point K n) :=
  {p | ∀ W : Submodule K (Vec K n), finrank K W = r+1 → (∀ x ∈ W, eval x F = 0) →
    planeHeight W ≤ B → p ∉ linearPoints W}

omit [NumberField K] in
theorem properHyperplane {m δ : ℕ} (F : Poly K (m+1)) (geo : geoForm δ F) (hd : 2 ≤ δ)
    (U : Submodule K (Vec K (m+1))) (rank : finrank K U = m) :
    ∃ x ∈ baseSpace U, eval x (geometric F) ≠ 0 := by
  by_contra! van
  obtain ⟨_,one,pr,dvd,_⟩ := hyperplaneFactor _ ((baseSpace_finrank _).trans rank) _ van
  have le := totalDegree_le_of_dvd_of_isDomain
    (pr.irreducible.associated_of_dvd geo.2 dvd).symm.dvd pr.ne_zero
  rw [geometric,(geo.1.map (algebraMap K (Alg K))).totalDegree geo.2.ne_zero,one] at le
  omega

theorem flatPiece (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, ∀ W : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) W = r+1 → (∀ x ∈ W, eval x (geometric F) = 0) → ∀ B ≥ (1:ℝ),
      CardBound (atHeight (linearPoints (rationalPart W) ∩ offFlats r F B) B) (C*B^r) := by
  obtain ⟨a, ha, small⟩ := geometricLinearSpace_height_count K
  obtain ⟨b, hb, planes⟩ := linearSpacePoint_height_count K n r
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  refine ⟨max (a^r) (2*b),by positivity,?_⟩
  intro F W rank van B hB
  let V := rationalPart W
  have pos := zero_lt_one.trans_le hB
  rcases geometricSpace_rationalPart (t:=r) W rank with low | ⟨dim,_⟩
  · refine ((small n (Alg K) (baseSpace V) B hB).subset
      (fun q (h : q ∈ atHeight (linearPoints V ∩ offFlats r F B) B) ↦ ⟨Submodule.subset_span ⟨q.rep,h.1.1,rfl⟩,h.2⟩)).weaken ?_
    rw [baseSpace_finrank]
    exact (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ha hB) low).trans
      ((mul_pow a B r).trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have on (x : Vec K n) (hx : x ∈ V) : eval x F = 0 := by
    let ι := algebraMap K (Alg K)
    apply ι.injective
    rw [MvPolynomial.map_eval,map_zero]
    exact van _ hx
  by_cases large : B ≤ planeHeight V
  · refine ((planes V dim B hB).subset (fun q (h : q ∈ atHeight (linearPoints V ∩ offFlats r F B) B) ↦ ⟨h.1.1,h.2⟩)).weaken ?_
    have div : B^(r+1) / planeHeight V ≤ B^r :=
      (div_le_iff₀ (Height.mulHeight_pos _)).mpr ((pow_succ B r).trans_le
        (mul_le_mul_of_nonneg_left large (by positivity)))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl div) bp.le).trans
      ((show b*(B^r+B^r) = 2*b*B^r by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  · have empty : atHeight (linearPoints V ∩ offFlats r F B) B = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ h.1.2 V dim on (le_of_not_ge large) h.1.1
    rw [empty]
    exact ⟨Set.finite_empty, by simp; positivity⟩

theorem properSection (K : Type) [Field K] [NumberField K] (N r : ℕ) (hn : r ≤ N+1) (δ : ℕ) (hd : 0 < δ) (top : δ ≤ 4)
    (ε : ℝ) (hε : 0 < ε)
    (est : ∀ δ, 2 ≤ δ → δ ≤ 4 → varietyEstimate K N δ (· = r) ε) :
    ∃ C > (0:ℝ), ∀ F : Poly K (N+1), F.IsHomogeneous δ →
      ∀ U : Submodule K (Vec K (N+1)), finrank K U = r+2 →
      (∃ x ∈ baseSpace U, eval x (geometric F) ≠ 0) → ∀ B ≥ (2:ℝ),
      CardBound (atHeight ((hypersurface F ∩ linearPoints U) ∩ offFlats r F B) B)
        (C*B^((r:ℝ)+ε)) := by
  classical
  obtain ⟨c,hc,nonlinear⟩ := geometricComponents_height_count K N 4 r hn ε hε est
  obtain ⟨a,ha,planes⟩ := flatPiece K (N+1) r
  refine ⟨4*(a+c),by positivity,?_⟩
  intro F hom U rank proper B hB
  let k := Alg K
  let ι := algebraMap K k
  let V := baseSpace U
  let I := vanishingIdeal k (V : Set (Vec k (N+1)))
  have cut : geometric F ∉ I := by
    obtain ⟨x, hx, ne⟩ := proper
    exact fun mem ↦ ne (mem x hx)
  have rk : finrank k V = (r+1)+1 := (baseSpace_finrank U).trans rank
  obtain ⟨l,total,props,covers⟩ := properSection_components (d:=r+1) I
    (subspaceIdeal_dimension V rk).1 (subspaceIdeal_degreeOne V rk) (hom.map ι) cut hd
  have budget : (l.map (fun t ↦ t.2.2)).sum ≤ 4 := (by simpa using total : (l.map (fun t ↦ t.2.2)).sum ≤ δ).trans top
  have len : l.length ≤ 4 := by
    have bound := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro d hd; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
      exact (props t ht).2.2.2.1)
    exact (by simpa using bound : l.length ≤ (l.map (fun t ↦ t.2.2)).sum).trans budget
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let pts (i : Fin l.length) := atHeight (geometricIdealPoints K (l.get i).1 ∩ offFlats r F B) B
  have each (i : Fin l.length) : CardBound (pts i) ((a+c)*B^((r:ℝ)+ε)) := by
    have mem := l.get_mem i
    obtain ⟨minimal,prime,dim,pos,degree⟩ := props _ mem
    have small : (l.get i).2.2 ≤ 4 :=
      (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem (f := fun t ↦ t.2.2) mem)).trans budget
    by_cases nonlin : 2 ≤ (l.get i).2.2
    · have count := nonlinear _ _ _ prime degree pos small (by omega) (fun _ ↦ nonlin) B hB
      exact (count.subset (fun q (h : q ∈ pts i) ↦ ⟨h.1.1,h.2⟩)).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity))
    have one : (l.get i).2.2 = 1 := by omega
    obtain ⟨W,dimW,eq⟩ := degreeOne_projective_subspace _ prime (one ▸ degree)
    have van (x : Vec k (N+1)) (hx : x ∈ W) : eval x (geometric F) = 0 :=
      ((mem_zeroLocus_principalSection I (geometric F) x).mp
        (zeroLocus_anti_mono (K:=k) minimal.le (eq.ge hx))).2
    refine ((planes F W (dimW.trans dim) van B bo).subset (fun q (h : q ∈ pts i) ↦ ⟨⟨eq.le h.1.1,h.1.2⟩,h.2⟩)).weaken ?_
    rw [←Real.rpow_natCast B r]
    exact mul_le_mul (le_add_of_nonneg_right hc.le)
      (Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right hε.le)) (by positivity) (by positivity)
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨⟨van,inU⟩,skip⟩,height⟩
    let x := extendVec ι q.rep
    have nz : x ≠ 0 := fun eq ↦ q.rep_ne_zero (funext fun j ↦ ι.injective ((congrFun eq j).trans ι.map_zero.symm))
    have inI : x ∈ zeroLocus k I := (subspace_zeroLocus V).ge (Submodule.subset_span ⟨q.rep,inU,rfl⟩)
    have ev : eval x (geometric F) = 0 := by
      change eval (ι ∘ q.rep) (MvPolynomial.map ι F) = 0
      rw [←MvPolynomial.map_eval,show eval q.rep F = 0 from van,map_zero]
    obtain ⟨t,ht,mem⟩ := (covers x nz).mp ((mem_zeroLocus_principalSection I _ x).mpr ⟨inI,ev⟩)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i,⟨mem,skip⟩,height⟩
  · rw [mul_assoc,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)

abbrev offPlanes (F : Poly K n) (B : ℝ) := offFlats 2 F B

theorem properSurface (K : Type) [Field K] [NumberField K] (N : ℕ) (hn : 2 ≤ N+1) :
    ∃ C > (0:ℝ), ∀ F : Poly K (N+1), F.IsHomogeneous 4 →
      ∀ U : Submodule K (Vec K (N+1)), finrank K U = 4 →
      (∃ x ∈ baseSpace U, eval x (geometric F) ≠ 0) → ∀ B ≥ (2:ℝ),
      CardBound (atHeight ((hypersurface F ∩ linearPoints U) ∩ offPlanes F B) B)
        (C*B^(2+1/4:ℝ)) := by
  simpa only [offPlanes,Nat.cast_ofNat] using properSection K N 2 hn 4 (by decide) le_rfl (1/4) (by norm_num)
    (fun δ hd _ ↦ fixedDegreeIntegralSurface_count K N δ hd _ (by norm_num))

end DimensionGrowth.SharpQuartic
