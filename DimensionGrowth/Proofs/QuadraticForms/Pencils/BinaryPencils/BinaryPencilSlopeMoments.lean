/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSlopeGraph
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces

/-! Reciprocal-height sums for the two coefficients of a binary pencil
and for their simultaneous height with the original hyperplane normal. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

def pencilValue {k : Type} [Field k] {n : ℕ} (Q : Fin n → Poly k 2) (s : Point k 2) : Vec k n :=
  fun i ↦ eval s.rep (Q i)

theorem pencilGraph_outputCount (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ (Q : Fin 2 → Poly K 2), (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      (∀ p,pencilValue Q p≠0) → ∀ J≥(1:ℝ),
      CardBound {s : Point K 2 | Height.mulHeight (pencilValue Q s)≤2*J} (C*J^2) := by
  obtain ⟨C,pos,count⟩ := binarySlope_sourcePointCount K
  refine ⟨2*C,by positivity,?_⟩
  intro Q quad ind nz J one
  let S := {s : Point K 2 | Height.mulHeight (pencilValue Q s)≤2*J}
  let Y := atHeight (Set.univ : Set (Point K 2)) (2*J)
  let P (p : Point K 2) : Poly K 2 := p.rep 1 • Q 0 - p.rep 0 • Q 1
  have np (p : Point K 2) : P p≠0 := by
    intro van
    let a : Fin 2 → K := ![p.rep 1,-p.rep 0]
    have rel : ∑ i,a i • Q i=0 := by simpa [a,Fin.sum_univ_two,sub_eq_add_neg,P] using van
    have all := Fintype.linearIndependent_iff.mp ind a rel
    apply p.rep_ne_zero
    funext i
    fin_cases i
    · simpa [a] using all 1
    · exact all 0
  have fibre (p : Y) : CardBound (hypersurface (P p.val)) 2 := by
    have hom : (P p.val).IsHomogeneous 2 := by
      change p.val.rep 1 • Q 0-p.val.rep 0 • Q 1∈homogeneousSubmodule (Fin 2) K 2
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (quad 0)) (Submodule.smul_mem _ _ (quad 1))
    obtain ⟨fin,num⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) hom (np p.val) (by decide))
    rw [idealPoints_span_form] at fin num
    exact ⟨fin,by exact_mod_cast num⟩
  have cover := cardBound_of_set_cover (count J one) S (fun p : Y ↦ hypersurface (P p.val))
    (by
      intro s hs
      let y := pencilValue Q s
      let p := Projectivization.mk K y (nz s)
      refine ⟨⟨p,Set.mem_univ _,(Projectivization.mulHeight_mk _).le.trans hs⟩,?_⟩
      obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep K y (nz s)
      change eval s.rep (p.rep 1 • Q 0-p.rep 0 • Q 1)=0
      rw [←show (a:K) • y=p.rep from eq]
      simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_sub,map_mul,eval_C]
      change _*y 1*y 0-_*y 0*y 1=0
      ring) (by norm_num : (0:ℝ)≤2) fibre
  exact cover.weaken (le_of_eq (by ring))

private theorem squareHeight_reciprocals {α : Type*} (C : ℝ) (cp : 0<C) (h : α → ℝ)
    (unit : ∀ p,1≤h p) (count : ∀ R≥(1:ℝ),CardBound {p | h p≤2*R} (C*R^2)) (B : ℝ) (bo : 1≤B)
    (T : Finset α) (small : ∀ p∈T,h p≤B) : ∑ p∈T,(h p)⁻¹≤(2*C)*B := by
  classical
  choose level lo hi using fun p ↦ exists_nat_pow_near (unit p) (by norm_num : (1:ℝ)<2)
  obtain ⟨m,low,high⟩ := exists_nat_pow_near bo (by norm_num : (1:ℝ)<2)
  let bin (i : ℕ) := T.filter (fun p ↦ level p=i)
  have includes (p) (hp : p∈T) : level p∈Finset.range (m+1) := Finset.mem_range.mpr (by
    by_contra! cut
    exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) cut).trans ((lo p).trans (small p hp))))
  have per (i : ℕ) : ∑ p∈bin i,(h p)⁻¹≤C*2^i := by
    let R := (2:ℝ)^i
    have rone : 1≤R := one_le_pow₀ (by norm_num)
    have rp := zero_lt_one.trans_le rone
    have b := count R rone
    have subset : (bin i : Set α)⊆{p | h p≤2*R} := by
      intro p hp
      change h p≤2*R
      simpa only [R,(Finset.mem_filter.mp hp).2,pow_succ'] using (hi p).le
    have size : ((bin i).card : ℝ)≤C*R^2 :=
      (Nat.cast_le.mpr (by simpa using Set.ncard_le_ncard subset b.1 : (bin i).card≤_)).trans b.2
    calc
      _ ≤ ∑ _p∈bin i,R⁻¹ := Finset.sum_le_sum fun p hp ↦
        inv_anti₀ rp (by simpa only [R,(Finset.mem_filter.mp hp).2] using lo p)
      _ = ((bin i).card:ℝ)*R⁻¹ := by simp
      _ ≤ (C*R^2)*R⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = C*R := by field_simp
  calc _ = ∑ i∈Finset.range (m+1),∑ p∈bin i,(h p)⁻¹ := (Finset.sum_fiberwise_of_maps_to includes _).symm
       _ ≤ ∑ i∈Finset.range (m+1),C*2^i := Finset.sum_le_sum fun i _ ↦ per i
       _ ≤ _ := by rw [←Finset.mul_sum,←Fin.sum_univ_eq_sum_range];nlinarith only
                       [mul_le_mul_of_nonneg_left (dyadicWidths_sum_le m) cp.le,mul_le_mul_of_nonneg_left low cp.le]

theorem pencilGraph_moments (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C>(0:ℝ),∃ D>(0:ℝ),∀ (N : Fin n → Poly K 2) (Q : Fin 2 → Poly K 2),
      completePencilGraph N Q → (∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ (B : ℝ),1≤B → ∀ T : Finset (Point K 2), (∀ p∈T,Height.mulHeight (pencilValue Q p)≤B) →
      (∑ p∈T,(Height.mulHeight (pencilValue Q p))⁻¹)≤C*B ∧
      (∑ p∈T,(Height.mulHeight (pencilValue N p)*Height.mulHeight (pencilValue Q p))⁻¹)≤D := by
  obtain ⟨c,cp,levels⟩ := pencilGraph_outputCount K
  obtain ⟨a,ap,graph⟩ := pencilGraph_heightCount K n
  obtain ⟨d,dp,inverse⟩ := sublinearHeight_reciprocal_sum (α:=Point K 2) a ap
  refine ⟨2*c,by positivity,d,dp,?_⟩
  intro N Q full quad ind B bo T short
  refine ⟨squareHeight_reciprocals c cp _ (fun _ ↦ Height.one_le_mulHeight _) (levels Q quad ind
    (fun p ↦ (pencilGraph_nonzero N Q full p.rep_ne_zero).2)) B bo T short,?_⟩
  let h (p : Point K 2) := Height.mulHeight (pencilValue N p)*Height.mulHeight (pencilValue Q p)
  apply inverse h (fun p ↦ one_le_mul_of_one_le_of_one_le (Height.one_le_mulHeight _) (Height.one_le_mulHeight _))
    Set.univ _ T (Set.subset_univ _)
  intro R two
  have one : 1≤R := by linarith
  have g := (graph N Q full R one).weaken (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (2/3:ℝ)≤3/4)) ap.le)
  exact g.subset fun p hp ↦ hp.2.trans (by linarith)

end DimensionGrowth.BinaryOutputCoordinates
