/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LowMultiplicityPlanePoints
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Binyamini–Cluckers–Kato, Proposition 11, for every number field.
The high-multiplicity equation and the equations for all low classes
give a union of O_K((1+log B)^12) plane curves of degree δ−1. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem planeInterpolation_cutCount (K : Type) [Field K] [NumberField K]
    {Q : ℝ} (qOne : 1≤Q) (cuts : (primeDyad_finite K Q).toFinset → Finset (Poly K 3))
    (bound : ∀ P, (cuts P).card≤P.val.absNorm^2+P.val.absNorm+1) :
    ((Finset.univ.biUnion cuts).card:ℝ) ≤ 24*(finrank ℤ (𝓞 K):ℝ)*Q^3 := by
  let S := (primeDyad_finite K Q).toFinset
  have per (P : S) : ((cuts P).card:ℝ) ≤ 12*Q^2 := by
    have ub := ((primeDyad_finite K Q).mem_toFinset.mp P.property).2.2.2
    have hq : 0≤Q := zero_le_one.trans qOne
    have norm := Nat.cast_nonneg P.val.absNorm (α:=ℝ)
    have u2 := pow_le_pow_left₀ norm ub 2
    have q2 := le_self_pow₀ qOne (by decide : 2≠0)
    exact (show ((cuts P).card:ℝ)≤(P.val.absNorm:ℝ)^2+P.val.absNorm+1 by exact_mod_cast bound P).trans
      (by nlinarith only [u2,ub,q2,qOne])
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun P _ ↦ per P)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at total
  have count := planeInterpolation_primeCount K (zero_le_one.trans qOne)
  rw [Set.ncard_eq_toFinset_card _ (primeDyad_finite K Q)] at count
  have card : ((Finset.univ.biUnion cuts).card:ℝ)≤∑ P : S, ((cuts P).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=Finset.univ) (t:=cuts))
  apply (card.trans total).trans
  exact (mul_le_mul_of_nonneg_right count (by positivity : 0≤12*Q^2)).trans_eq (by ring)

/-- A uniform plane-curve cover. Relative heights may be any
B beyond a field constant and all degrees δ>3(1+log B) are allowed.
Every member of the covering family has exactly degree δ−1. -/
theorem variableDegreePlane_cover (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), ∃ B₀≥(2:ℝ), ∀ B≥B₀, let L := 1+Real.log B
      ∀ {δ : ℕ} (F : Poly K 3), F.IsHomogeneous δ → F≠0 → 3*L<δ →
        ∃ T : Finset (Poly K 3), (T.card:ℝ)≤C*L^12 ∧
          (∀ G∈T, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧
          ∀ p∈atHeight (hypersurface F) B, ∃ G∈T, p∈hypersurface G := by
  obtain ⟨A,aOne,M,mTwo,frames⟩ := planeHighMultiplicity_global K
  let r : ℝ := finrank ℤ (𝓞 K)
  let C := 1+24*r*M^3
  let cutoffLog := 8*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)
  let H := max 16 (Real.exp cutoffLog)
  let B₀ := 2+Real.exp H
  have mp : 0<M := by linarith
  have rp : 0≤r := Nat.cast_nonneg _
  refine ⟨C,le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) rp) (pow_nonneg mp.le _)),
    B₀,le_add_of_nonneg_right (Real.exp_pos _).le,?_⟩
  intro B large L δ F hom nz highDegree
  have bTwo : 2≤B := (show 2≤B₀ from le_add_of_nonneg_right (Real.exp_pos _).le).trans large
  have bpos : 0<B := by linarith
  have logB : H≤Real.log B := (Real.le_log_iff_exp_le bpos).mpr
    ((le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2)).trans large)
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have lp := zero_lt_one.trans_le lOne
  have hd : 16≤δ := by
    have h : (16:ℝ)≤H := le_max_left ..
    change 3*(1+Real.log B)<(δ:ℝ) at highDegree
    exact_mod_cast (show (16:ℝ)≤δ by linarith only [h,logB,highDegree])
  obtain ⟨model,all⟩ := frames F hom nz
  let Q := M*L^4
  let t := ⌊3*L⌋₊
  let m := ⌈(δ:ℝ)/L⌉₊
  have dpos : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have positive : 0<m := Nat.ceil_pos.mpr (div_pos dpos lp)
  have threshold : (δ:ℝ)≤m*L := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have lowRange (μ) (less : μ<m) : (μ:ℝ)*L ≤ δ := (le_div_iff₀ lp).mp (Nat.lt_ceil.mp less).le
  obtain ⟨content,window,high⟩ := all B bTwo
  obtain ⟨G0,nG,hG,highCover,_⟩ := high m positive threshold
  have tSmall : t<δ := by exact_mod_cast ((Nat.floor_le (show 0≤3*L by positivity)).trans_lt highDegree)
  let G := G0*X 0^(δ-1-t)
  have nonzero : G≠0 := mul_ne_zero nG (pow_ne_zero _ (X_ne_zero _))
  have form : G.IsHomogeneous (δ-1) := by
    convert hG.mul ((isHomogeneous_X K (0:Fin 3)).pow (δ-1-t)) using 1
    change δ-1=t+1*(δ-1-t)
    omega
  let S := (primeDyad_finite K Q).toFinset
  have inc (P : S) := (primeDyad_finite K Q).mem_toFinset.mp P.property
  have low (P : S) := lowMultiplicity_primeEquations model hom aOne bTwo hd P.val
    ((inc P).2.1.isMaximal (inc P).1) (inc P).1 (content.trans_le (inc P).2.2.1)
    (by
      apply (Real.lt_log_iff_exp_lt ((lp.trans window).trans_le (inc P).2.2.1)).mpr
      have h : Real.exp cutoffLog≤H := le_max_right ..
      exact (h.trans logB).trans_lt ((by change Real.log B < 1+Real.log B; linarith : Real.log B<L).trans_le
        (window.le.trans (inc P).2.2.1))) m lowRange
  choose cuts num good covers using low
  let union := Finset.univ.biUnion cuts
  have bound := planeInterpolation_cutCount K (lOne.trans window.le) cuts num
  refine ⟨insert G union,?_,?_,?_⟩
  · have ins : ((insert G union).card:ℝ) ≤ 1+union.card := by
      exact_mod_cast (Finset.card_insert_le G union).trans_eq (Nat.add_comm ..)
    apply ins.trans
    have power := one_le_pow₀ (n:=12) lOne
    change 1+((Finset.univ.biUnion cuts).card:ℝ)≤(1+24*r*M^3)*L^12
    change ((Finset.univ.biUnion cuts).card:ℝ)≤24*r*(M*L^4)^3 at bound
    nlinarith only [bound,power]
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | inside
    · exact ⟨nonzero,form⟩
    · obtain ⟨P,_,hg⟩ := Finset.mem_biUnion.mp inside
      exact good P g hg
  · intro p hp
    by_cases allHigh : p∈model.highPoints B Q m
    · refine ⟨G,Finset.mem_insert_self ..,?_⟩
      have van : eval p.rep G0=0 := highCover allHigh
      change eval p.rep (G0*X 0^(δ-1-t))=0
      rw [map_mul,van,zero_mul]
    · obtain ⟨I,mem,notHigh⟩ : ∃ (I : Ideal (𝓞 K)) (mem : I∈primeDyad K Q),
          ¬residueOrderAtLeast I (mem.2.1.isMaximal mem.1) model.equation (model.x p) m := by
        by_contra! allI
        exact allHigh ⟨hp,allI⟩
      let P : S := ⟨I,(primeDyad_finite K Q).mem_toFinset.mpr mem⟩
      obtain ⟨g,hg,on⟩ := covers P p ⟨hp,notHigh⟩
      exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P,Finset.mem_univ _,hg⟩),on⟩

private theorem planeCover_intersectionBound {K : Type} [Field K] [NumberField K] {δ : ℕ} {F : Poly K 3}
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (dpos : 0<δ) {B : ℝ} (T : Finset (Poly K 3))
    (forms : ∀ G∈T, G≠0 ∧ G.IsHomogeneous (δ-1))
    (covers : ∀ p∈atHeight (hypersurface F) B, ∃ G∈T, p∈hypersurface G) :
    (atHeight (hypersurface F) B).ncard ≤ T.card*δ*(δ-1) := by
  let finite := atHeight_finite (hypersurface F) B
  let S := finite.toFinset
  let layer (G : Poly K 3) := S.filter (·∈hypersurface G)
  have budget (G) (hG : G∈T) : (layer G).card≤δ*(δ-1) := by
    obtain ⟨ng,hg⟩ := forms G hG
    have proper : ¬F∣G := fun dvd ↦ (show ¬δ≤δ-1 by omega) ((hom.totalDegree irr.ne_zero).symm.trans_le
      ((totalDegree_le_of_dvd_of_isDomain dvd ng).trans hg.totalDegree_le))
    exact projectivePlaneIntersection_card hom irr hg proper (layer G)
      (fun p hp ↦ (finite.mem_toFinset.mp (Finset.mem_filter.mp hp).1).1) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have subset : S ⊆ T.biUnion layer := by
    intro p hp
    obtain ⟨g,hg,on⟩ := covers p (finite.mem_toFinset.mp hp)
    exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_filter.mpr ⟨hp,on⟩⟩
  rw [Set.ncard_eq_toFinset_card _ finite]
  apply (Finset.card_le_card subset).trans (Finset.card_biUnion_le.trans _)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc] using Finset.sum_le_sum budget

/-- Uniform bound in the large-degree range, at every height B≥2.
The complement of the large-height argument is absorbed using all
original projective points of a single field-dependent bounded height. -/
theorem variableDegreePlane_highDegreeCount (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3) (B : ℝ), F.IsHomogeneous δ → Irreducible F → 2≤B →
      3*(1+Real.log B)<δ → CardBound (atHeight (hypersurface F) B) (C*δ^2*(Real.log (3*B))^12) := by
  obtain ⟨C,one,B₀,two,cover⟩ := variableDegreePlane_cover K
  let W := atHeight (Set.univ : Set (Point K 3)) B₀
  let D : ℝ := max C W.ncard
  have CD : C≤D := le_max_left ..
  refine ⟨D,one.trans CD,?_⟩
  intro δ F B hom irr bTwo high
  have bp : 0<B := by linarith
  let L := 1+Real.log B
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have dpos : 0<δ := by exact_mod_cast (show (0:ℝ)<δ by change 3*L<(δ:ℝ) at high; linarith)
  have compare : L ≤ Real.log (3*B) := by
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) bp.ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  refine ⟨atHeight_finite _ _,?_⟩
  by_cases large : B₀≤B
  · obtain ⟨T,num,forms,covers⟩ := cover B large F hom irr.ne_zero high
    have card := planeCover_intersectionBound hom irr dpos T forms covers
    have bound : ((atHeight (hypersurface F) B).ncard:ℝ)≤(T.card:ℝ)*δ*δ := by
      exact_mod_cast card.trans (Nat.mul_le_mul_left _ (Nat.sub_le δ 1))
    have cc := num.trans (mul_le_mul CD (pow_le_pow_left₀ (zero_le_one.trans lOne) compare 12)
      (pow_nonneg (zero_le_one.trans lOne) _) (zero_le_one.trans (one.trans CD)))
    exact bound.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))).trans_eq (by ring))
  · have fin := atHeight_finite (Set.univ : Set (Point K 3)) B₀
    have sub : atHeight (hypersurface F) B ⊆ W := fun p hp ↦ ⟨Set.mem_univ _,hp.2.trans (le_of_not_ge large)⟩
    have dOne : (1:ℝ)≤(δ:ℝ)^2 := one_le_pow₀ (by exact_mod_cast dpos) 
    have hD := zero_le_one.trans (one.trans CD)
    exact (Nat.cast_le (α:=ℝ).mpr (Set.ncard_le_ncard sub fin)).trans ((le_max_right C _).trans
      ((le_mul_of_one_le_right hD dOne).trans (le_mul_of_one_le_right (mul_nonneg hD (sq_nonneg _))
        (one_le_pow₀ (lOne.trans compare)))))

end DimensionGrowth
