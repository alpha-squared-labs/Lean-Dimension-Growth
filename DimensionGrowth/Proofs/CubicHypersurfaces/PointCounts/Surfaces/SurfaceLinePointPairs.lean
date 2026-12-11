/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinePlaneHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Tactic

/-! A pair of distinct rational section points determines a line on
a surface. The statement counts every line, including the generators
of cones, without an estimate for the number through a point. -/

public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

/-- If a set of projective points contains two distinct points on
every member of a family of lines, its ordered square counts the lines. -/
theorem lineFamily_pointPairs {k : Type} [Field k] {n : ℕ} {S : Set (Point k n)}
    {lines : Set (Submodule k (Vec k n))} {A : ℝ} (points : CardBound S A)
    (pairs : ∀ U∈lines, finrank k U=2 ∧ ∃ p∈S, ∃ q∈S,
      p≠q ∧ p∈linearPoints U ∧ q∈linearPoints U) : CardBound lines (A^2) := by
  choose p ps q qs distinct onP onQ using fun U : lines ↦ (pairs U.val U.property).2
  let pair (U : lines) : S × S := (⟨p U,ps U⟩,⟨q U,qs U⟩)
  have span (U : lines) : Submodule.span k (Set.range ![(p U).rep,(q U).rep])=U.val := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact onP U
      · exact onQ U
    · rw [finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr (distinct U)),
        Fintype.card_fin,(pairs U.val U.property).1]
  have inj : Function.Injective pair := by
    intro U V h
    have pEq : p U=p V := congrArg (fun x : S × S ↦ x.1.val) h
    have qEq : q U=q V := congrArg (fun x : S × S ↦ x.2.val) h
    exact Subtype.ext (by rw [←span U,←span V,pEq,qEq])
  let _ : Finite S := points.1.to_subtype
  let _ : Finite lines := Finite.of_injective pair inj
  have bound := Nat.card_le_card_of_injective pair inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,←pow_two] at bound
  exact ⟨Set.toFinite lines,(by exact_mod_cast bound : (lines.ncard:ℝ)≤(S.ncard:ℝ)^2).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) points.2 2)⟩

/-- A finite catalogue of planes is fixed before the surface. It
suffices to select some with no common projective point and with plane
section count O(Tᵃ). All surface lines of height at most R then
number O(R²ᵃ), uniformly in the original equation and the selection. -/
theorem surfaceLines_heightCount_of_testPlanes (K : Type) [Field K] [NumberField K]
    (planes : Finset (Submodule K (Vec K 4))) (rank : ∀ P∈planes,finrank K P=3)
    (C a : ℝ) (pos : 0<C) : ∃ H>(0:ℝ), ∀ (F : Poly K 4)
      (good : Finset (Submodule K (Vec K 4))), good.Nonempty → good⊆planes →
      (∀ p : Point K 4, ∃ P∈good,p∉linearPoints P) →
      (∀ P∈good,∀ U∈surfaceLines F,¬U≤P) →
      (∀ P∈good,∀ T≥(2:ℝ),CardBound (atHeight (hypersurface F∩linearPoints P) T) (C*T^a)) →
      ∀ R≥(2:ℝ),CardBound {U∈surfaceLines F | planeHeight U≤R} (H*R^(2*a)) := by
  choose c one height using fun P : planes ↦ fixedPlane_lineIntersection_height P.val (rank _ P.property)
  let D := 1+∑ P : planes,c P
  have nonneg (P : planes) : 0≤c P := zero_le_one.trans (one P)
  have dOne : 1≤D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ nonneg i)
  have dp := zero_lt_one.trans_le dOne
  have small (P : planes) : c P≤D := (Finset.single_le_sum (f:=c) (fun i _ ↦ nonneg i) (Finset.mem_univ P)).trans
    (le_add_of_nonneg_left zero_le_one)
  let M := (1+planes.card)*C*D^a
  have mp : 0<M := by dsimp only [M]; positivity
  refine ⟨M^2,sq_pos_of_pos mp,?_⟩
  intro F good chosen subset common proper counts R big
  have rp : 0<R := by linarith
  have size : R≤D*R := le_mul_of_one_le_left rp.le dOne
  let T (P : good) := atHeight (hypersurface F∩linearPoints P.val) (D*R)
  let S := ⋃ P : good,T P
  have pts := cardBound_of_finite_cover S T (fun _ h ↦ Set.mem_iUnion.mp h)
    (fun P ↦ counts P.val P.property (D*R) (big.trans size))
  have card : (Fintype.card good:ℝ)≤1+planes.card := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (Finset.card_le_card subset)).trans (le_add_of_nonneg_left zero_le_one)
  have bound : CardBound S (M*R^a) := pts.weaken (by
    rw [Real.mul_rpow dp.le rp.le]
    exact (mul_le_mul_of_nonneg_right card (by positivity : 0≤C*(D^a*R^a))).trans_eq (by dsimp only [M]; ring))
  have lines := lineFamily_pointPairs (lines:={U∈surfaceLines F | planeHeight U≤R}) bound (by
    rintro U ⟨line,short⟩
    have meet (P) (hP : P∈good) : ∃ p∈S,p∈linearPoints U ∧ p∈linearPoints P := by
      let i : planes := ⟨P,subset hP⟩
      obtain ⟨p,pu,pp,ht⟩ := height i U line.1 (proper P hP U line)
      exact ⟨p,Set.mem_iUnion.mpr ⟨⟨P,hP⟩,⟨⟨line.2 _ pu,pp⟩,ht.trans
        (mul_le_mul (small i) short (Height.mulHeight_pos _).le dp.le)⟩⟩,pu,pp⟩
    obtain ⟨P,hP⟩ := chosen
    obtain ⟨p,ps,pu,_⟩ := meet P hP
    obtain ⟨Q,hQ,off⟩ := common p
    obtain ⟨q,qs,qu,qQ⟩ := meet Q hQ
    exact ⟨line.1,p,ps,q,qs,fun eq ↦ off (eq ▸ qQ),pu,qu⟩)
  apply lines.weaken
  rw [mul_pow,show 2*a=a*2 by ring,Real.rpow_mul rp.le,Real.rpow_two]

end DimensionGrowth
