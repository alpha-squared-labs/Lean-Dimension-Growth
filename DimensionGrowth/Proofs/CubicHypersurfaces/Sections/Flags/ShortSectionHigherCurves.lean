/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionAuxiliaryDegrees
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
import Mathlib.Data.Set.Card.Arithmetic

/-! Original points on proper short cubic sections away from curves of
degrees one and two. All curves in a proper auxiliary cut are taken to
be integral over the ground number field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def properSectionsAtMost {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (R : ℝ) :=
  {U : Submodule K (Vec K n) | finrank K U = 4 ∧ planeHeight U ≤ R ∧
    ∃ z : Fin 4 → Vec K n, Submodule.span K (Set.range z) = U ∧ geoForm 3 (restricted F z)}

/-- A point lies on a K-integral projective curve of degree one or two
contained in this section. The point and its subspace are in the original
embedding, and the curve may be specified in any K-basis of the subspace. -/
def onSectionLineOrConic {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (U : Submodule K (Vec K n)) (x : Point K n) : Prop :=
  ∃ (b : Basis (Fin 4) K U) (I : Ideal (Poly K 4)) (δ : ℕ), (δ = 1 ∨ δ = 2) ∧
    IsProjectiveIdeal I ∧ DimDegree I 1 δ ∧ linearPullback (frameEmbedding b) F ∈ I ∧
    ∃ hx : x ∈ linearPoints U, framePoint b ⟨x,hx⟩ ∈ idealPoints I

/-- If the total degree of the K-integral components of a cut is ≤ 3u,
the components of degree at least three cost O(T^η (u² + T^(4/3))).
The constant is independent of the number and degrees of the components. -/
theorem cubicCut_higherDegreePoints_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (T : ℝ), 2 ≤ T → ∀ (u r : ℕ)
      (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ), (∑ i, δ i) ≤ u*3 →
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      CardBound (atHeight {p : Point K 4 | ∃ i, 3 ≤ δ i ∧ p ∈ idealPoints (I i)} T)
        (C*T^η*((u:ℝ)^2+T^(4/3:ℝ))) := by
  classical
  obtain ⟨a, ha, curves⟩ := curveBounds K 3 (by decide)
  obtain ⟨L,hL,logs⟩ := logPower_height_bound 12 hη
  refine ⟨18*(a*L), by positivity, ?_⟩
  intro T hT u r I δ budget prime deg
  have pt : 0 < T := by linarith
  let X := T^(2/3:ℝ)
  let H := (u:ℝ)*3
  let A := a*L*T^η
  have pA : 0 ≤ A := by dsimp only [A]; positivity
  have pH : 0 ≤ H := by positivity
  have pX : 0 ≤ X := by positivity
  have degreeSum : (∑ i, (δ i:ℝ)) ≤ H := by dsimp only [H]; exact_mod_cast budget
  let Z (i : Fin r) := atHeight {p ∈ idealPoints (I i) | 3 ≤ δ i} T
  have each (i : Fin r) : CardBound (Z i) ((A*(H+3*X))*(δ i)) := by
    by_cases large : 3 ≤ δ i
    · let j : ℝ := δ i
      have hj : (3:ℝ) ≤ j := by dsimp only [j]; exact_mod_cast large
      have pj : 0 ≤ j := by linarith
      have bound := curves _ _ T (prime i) (deg i) hT (by omega)
      have sub : Z i ⊆ atHeight (idealPoints (I i)) T := fun _ h ↦ ⟨h.1.1,h.2⟩
      have side : j ≤ H := (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg (δ t)) (Finset.mem_univ i)).trans degreeSum
      have factor : j*T^(2/j) ≤ H+3*X := (curve_degreeFactor pt (by norm_num) hj 2).trans (by linarith)
      apply (bound.subset sub).weaken
      calc
        _ = (a*j)*(j*T^(2/j))*(Real.log (3*T))^12 := by ring
        _ ≤ (a*j)*(H+3*X)*(L*T^η) := mul_le_mul (mul_le_mul_of_nonneg_left factor (by positivity))
          (logs T hT) (by positivity) (by positivity)
        _ = _ := by dsimp only [A,j]; ring
    · have empty : Z i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun p hp ↦ large hp.1.2)
      rw [empty]; exact ⟨Set.finite_empty, by simp; positivity⟩
  let Y := atHeight {p : Point K 4 | ∃ i, 3 ≤ δ i ∧ p ∈ idealPoints (I i)} T
  have sub : Y ⊆ ⋃ i, Z i := by rintro p ⟨⟨i,hd,hp⟩,ht⟩; exact Set.mem_iUnion.mpr ⟨i,⟨hp,hd⟩,ht⟩
  have finite := Set.finite_iUnion fun i ↦ (each i).1
  refine ⟨finite.subset sub, ?_⟩
  calc
    (Y.ncard:ℝ) ≤ ∑ i, ((Z i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype Z)
    _ ≤ ∑ i, (A*(H+3*X))*(δ i) := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ ≤ (A*(H+3*X))*H := by rw [← Finset.mul_sum]; gcongr
    _ ≤ A*(18*((u:ℝ)^2+X^2)) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ pA
      dsimp only [H]; nlinarith [sq_nonneg ((u:ℝ)-X), sq_nonneg (u:ℝ), sq_nonneg X]
    _ = _ := by
      dsimp only [A,X]
      rw [← Real.rpow_mul_natCast pt.le, show (2/3:ℝ)*(2:ℕ) = 4/3 by norm_num]
      ring

theorem cubicCut_higherDegreePoints (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (T : ℝ), 2 ≤ T → ∀ (u r : ℕ)
      (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ), (∑ i, δ i) ≤ u*3 →
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      CardBound (atHeight {p : Point K 4 | ∃ i, 3 ≤ δ i ∧ p ∈ idealPoints (I i)} T)
        (C*T^η*((u:ℝ)^2+T^(4/3:ℝ))) :=
  cubicCut_higherDegreePoints_of_curves (projectiveCurvePointBounds_of_published pub) K hη

/-- The proper-section contribution away from lines and conics at the
three flag cutoffs. A point may be counted using any proper short section
on which it is off all K-integral curves of degree at most two. -/
theorem shortSection_pointsOffLinesAndConics (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9)
    {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 3 → F ≠ 0 → 2 ≤ B → coeffHeight F ≤ B^A → 1 ≤ R → R ≤ A*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight {x ∈ hypersurface F | ∃ U ∈ properSectionsAtMost F R,
        x ∈ linearPoints U ∧ ¬onSectionLineOrConic F U x} B) (C*B^((m+1-2:ℝ)+ε)) := by
  classical
  let θ := ε/2
  let n := (m:ℝ)+1
  let d := n-2
  let q := (n-4)/m
  have hθ : 0 < θ := half_pos hε
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 1 := (div_le_iff₀ pm).mpr (by dsimp only [n]; linarith)
  have exponent : q*n+4/3 ≤ d := by
    have cases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num [n,d,q]
  obtain ⟨v,a,s,hv,_,hs,build⟩ := shortSections_squaredAuxiliaryDegrees aux K m dims hA hθ
  obtain ⟨c,hc,curves⟩ := cubicCut_higherDegreePoints pub K hθ
  obtain ⟨g,hg,spaces⟩ := ambientSubspaces_height_count K (m+1) 4 (by decide) θ hθ
  let l := g*A^(n+θ)*s^(4/3:ℝ)
  have hl : 0 < l := by dsimp only [l]; positivity
  refine ⟨c*s^θ*(v+l), by positivity, ?_⟩
  intro F B R hom nf hB coeff hR cap
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  let T := s*B
  have hT : 2 ≤ T := hB.trans (le_mul_of_one_le_left pb.le hs)
  have indices := spaces R hR
  have finite : (properSectionsAtMost F R).Finite := indices.1.subset (fun U h ↦ ⟨h.1,h.2.1⟩)
  let S := finite.toFinset
  have members (U) (mem : U ∈ S) := finite.mem_toFinset.mp mem
  obtain ⟨seed,start⟩ := sectionMinimumFrames_exist K (m+1)
  obtain ⟨b,u,G,data,squares⟩ := build F B R hom nf hB coeff hR cap seed start S members
  let pts (U : S) := atHeight {x ∈ hypersurface F | x ∈ linearPoints U.val ∧ ¬onSectionLineOrConic F U.val x} B
  have per (U : S) : CardBound (pts U) (c*T^θ*((u U:ℝ)^2+T^(4/3:ℝ))) := by
    let P := linearPullback (frameEmbedding (b U)) F
    have member := members U.val U.property
    have geo := properSection_geoForm_in_basis F member.1 member.2.2 (b U)
    obtain ⟨_,_,homG,proper,covered⟩ := data U
    obtain ⟨r,I,δ,budget,prime,pos,deg,contains,hit⟩ := cubicSection_curveFamily geo homG proper
    let Y := atHeight {p : Point K 4 | ∃ i, 3 ≤ δ i ∧ p ∈ idealPoints (I i)} T
    have count : CardBound Y _ := curves T hT (u U) r I δ budget prime deg
    let lift (x : pts U) : linearPoints U.val := ⟨x.val,x.property.1.2.1⟩
    let f (x : pts U) := framePoint (b U) (lift x)
    have image (x : pts U) : f x ∈ Y := by
      have hx := x.property
      have onP : f x ∈ hypersurface P := framePoint_mem_section (b U) _ hom hx.1.1
      have cut := covered x.val ⟨hx.1.1,hx.2⟩ hx.1.2.1
      obtain ⟨i,hi⟩ := hit (f x).rep (f x).rep_ne_zero onP cut.1
      have large : 3 ≤ δ i := by
        by_contra! low
        exact hx.1.2.2 ⟨b U,I i,δ i,by have := pos i; omega,prime i,deg i,contains i,hx.1.2.1,hi⟩
      exact ⟨⟨i,large,hi⟩,cut.2.trans (mul_le_mul_of_nonneg_left
        (div_le_self pb.le (relMinimum_one_le U.val (by decide) (by have := member.1; omega)))
        (zero_le_one.trans hs))⟩
    let f' (x : pts U) : Y := ⟨f x,image x⟩
    have inj : Function.Injective f' := by
      intro x y eq
      have same : framePoint (b U) (lift x) = framePoint (b U) (lift y) := congrArg Subtype.val eq
      exact Subtype.ext (congrArg (fun z : linearPoints U.val ↦ z.val) (framePoint_injective (b U) same))
    have : Finite Y := count.1.to_subtype
    have le := Nat.card_le_card_of_injective f' inj
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
    exact ⟨atHeight_finite _ _, (Nat.cast_le.mpr le).trans count.2⟩
  let Z := atHeight {x ∈ hypersurface F | ∃ U ∈ properSectionsAtMost F R,
    x ∈ linearPoints U ∧ ¬onSectionLineOrConic F U x} B
  have sub : Z ⊆ ⋃ U, pts U := by
    rintro x ⟨⟨hx,U,mem,onU,off⟩,height⟩
    exact Set.mem_iUnion.mpr ⟨⟨U,finite.mem_toFinset.mpr mem⟩,⟨hx,onU,off⟩,height⟩
  have unionFinite := Set.finite_iUnion fun U ↦ (per U).1
  have subs : properSectionsAtMost F R ⊆ {U : Submodule K (Vec K (m+1)) | finrank K U = 4 ∧ planeHeight U ≤ R} :=
    fun U mem ↦ ⟨mem.1,mem.2.1⟩
  have card : (S.card:ℝ) ≤ g*R^(n+θ) := (Nat.cast_le.mpr (by
    simpa only [S,Set.ncard_eq_toFinset_card _ finite] using Set.ncard_le_ncard subs indices.1)).trans
    (by simpa only [n,Nat.cast_add,Nat.cast_one] using indices.2)
  have constants : (S.card:ℝ)*T^(4/3:ℝ) ≤ l*B^(d+θ) := calc
    _ ≤ (g*(A*B^q)^(n+θ))*T^(4/3:ℝ) := by gcongr; exact card.trans (by gcongr)
    _ = l*B^(q*(n+θ)+4/3) := by
      dsimp only [T,l]
      rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _), ← Real.rpow_mul pb.le,
        Real.mul_rpow (zero_le_one.trans hs) pb.le, Real.rpow_add pb (q*(n+θ))]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
      (by nlinarith [mul_le_mul_of_nonneg_right hq hθ.le])) hl.le
  refine ⟨unionFinite.subset sub,?_⟩
  calc
    (Z.ncard:ℝ) ≤ ∑ U : S, ((pts U).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub unionFinite).trans (Set.ncard_iUnion_le_of_fintype pts)
    _ ≤ ∑ U : S, c*T^θ*((u U:ℝ)^2+T^(4/3:ℝ)) := Finset.sum_le_sum fun U _ ↦ (per U).2
    _ ≤ c*T^θ*((v+l)*B^(d+θ)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add squares constants) (by dsimp only [T]; positivity)
    _ = (c*s^θ*(v+l))*B^((m+1-2:ℝ)+ε) := by
      dsimp only [T]
      rw [Real.mul_rpow (zero_le_one.trans hs) pb.le,
        show (m+1-2:ℝ)+ε = θ+(d+θ) by dsimp only [θ,d,n]; ring, Real.rpow_add pb θ (d+θ)]
      ring

end DimensionGrowth
