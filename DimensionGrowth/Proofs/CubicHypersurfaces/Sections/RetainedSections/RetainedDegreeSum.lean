/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedQuarticComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Sum the actual auxiliary components in each residue class of the strong coefficient-height cutoff.
Only geometrically integral conics and cubics at ordinary residues require
an additional component estimate. Repeated original lines are kept apart
so their cost can be charged once for the entire prime. -/

@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {K k : Type} [Field K] [NumberField K] [Field k]

def offRepeatedLifts (f : Poly (𝓞 K) 3) (B : ℝ) : Set (Vec (𝓞 K) 3) :=
  {x | (fun j ↦ (x j:K)) ∉ repeatedAffineLinePoints
    (affineCubicClosure (MvPolynomial.map (algebraMap (𝓞 K) K) f) 1 0) B}

/-- The component cost in the original retained class, for the indicated family of ideals and degrees. -/
def ordinaryComponentBoundOn (family : Ideal (Poly K 4) → ℕ → Prop) (red : 𝓞 K →+* k) (f : Poly (𝓞 K) 3) (B Y : ℝ)
    (r : Vec k 3) (N : ℝ) : Prop :=
  ∀ (I : Ideal (Poly K 4)) (e : ℕ), family I e → IsProjectiveIdeal I → primeGeometric I →
    DimDegree I 1 e → affineCubicClosure (MvPolynomial.map (algebraMap (𝓞 K) K) f) 1 0 ∈ I →
    CardBound (retainedComponentPoints red f B Y r I) N

abbrev ordinaryComponentBound (degrees : ℕ → Prop) :=
  ordinaryComponentBoundOn (K := K) (k := k) (fun _ ↦ degrees)

abbrev ordinaryLowCurveBound := ordinaryComponentBound (K := K) (k := k) (fun e ↦ e = 2 ∨ e = 3)

private theorem sumClassDegrees {red : 𝓞 K →+* k} {f : Poly (𝓞 K) 3} {r : Vec k 3} {B Y D V H : ℝ}
    {m b : ℕ} (I : Fin b → Ideal (Poly K 4)) (δ : Fin b → ℕ) (pos : ∀ i, 0 < δ i)
    (budget : (∑ i, (δ i:ℝ)) ≤ D) (cover : ∀ x ∈ retainedClassPoints red f B Y r,
      ∃ i, Fin.snoc (fun j ↦ (x j:K)) 1 ∈ zeroLocus K (I i))
    (hV : 0 ≤ V) (low : ∀ i, δ i < m →
      CardBound (retainedComponentPoints red f B Y r (I i) ∩ offRepeatedLifts f B) V)
    (high : CardBound {x | ∃ i, m ≤ δ i ∧ x ∈ retainedComponentPoints red f B Y r (I i)} H) :
    CardBound (retainedClassPoints red f B Y r ∩ offRepeatedLifts f B) (D*V+H) := by
  let S (i : Fin b) := {x ∈ retainedComponentPoints red f B Y r (I i) ∩ offRepeatedLifts f B | δ i < m}
  have costs (i : Fin b) : CardBound (S i) V := by
    by_cases lt : δ i < m
    · exact (low i lt).subset fun _ hx ↦ hx.1
    · have empty : S i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ lt hx.2
      exact empty ▸ ⟨Set.finite_empty,by simpa using hV⟩
  have size : (b:ℝ) ≤ D := calc
    _ = ∑ _ : Fin b, (1:ℝ) := by simp
    _ ≤ ∑ i, (δ i:ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
    _ ≤ D := budget
  have small := cardBound_of_finite_cover (⋃ i, S i) S (fun _ hx ↦ Set.mem_iUnion.mp hx) costs
  rw [Fintype.card_fin] at small
  apply ((small.weaken (mul_le_mul_of_nonneg_right size hV)).union high).subset
  rintro x ⟨hx,off⟩
  obtain ⟨i,hit⟩ := cover x hx
  by_cases threshold : m ≤ δ i
  · exact Or.inr ⟨i,threshold,hx,hit⟩
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i,⟨⟨hx,hit⟩,off⟩,Nat.lt_of_not_ge threshold⟩)

/-- The coarse estimate applies even on the geometric lines of the
special fibre. At an ordinary residue N bounds each of the remaining
degree-two and degree-three components in the original box. -/
theorem CurveCountingInput.retainedClass_degreeSum (curvesIn : CurveCountingInput) (other : Claim.otherPrimesGain)
    (localGain : Claim.localSmithGain) (K : Type) [Field K] [NumberField K] {A c η ζ : ℝ}
    (hA : 1 ≤ A) (hc : 0 < c) (hη : 0 < η) (hz : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ (D L C Q : ℝ) (κ : ℕ), 0 < D ∧ 2 ≤ L ∧ 0 < C ∧ 1 ≤ Q ∧ ∀ᶠ B : ℝ in atTop,
    ∀ f : Poly (𝓞 K) 3, let g := MvPolynomial.map (algebraMap (𝓞 K) K) f
    f.totalDegree = 3 → smoothTop g → largeCoefficients g (B^A) →
    c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
    ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red → (Fintype.card k).Prime →
    5 < ringChar k → (MvPolynomial.map red f).totalDegree = 3 → Irreducible (geometric (MvPolynomial.map red f)) →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ r : Vec k 3,
    let Y := B^(3/22-ζ)
    let T := L*B^(5/11+ζ)
    let U := D*B^(1/11+η)
    let high (m : ℕ) := C*(U^2+m*U*T^(1/(m:ℝ)))*(Real.log (3*T))^κ
    let S := retainedClassPoints red f B Y r ∩ offRepeatedLifts f B
    (retainedClassPoints red f B Y r).Nonempty →
      CardBound S (U*3 + high 2) ∧
      (ordinaryCubicResidue (MvPolynomial.map red f) r → ∀ N : ℝ, 0 ≤ N → ordinaryLowCurveBound red f B Y r N →
        CardBound S (U*(9+Q*B^(31/352+ζ/4+η)+N) + high 5)) := by
  obtain ⟨D,hD,families⟩ := retainedSurface_curveFamily other localGain K hA hc hη
  obtain ⟨L,C,κ,hL,hC,large⟩ := curvesIn.retainedClass_higherDegrees K hz
  obtain ⟨Q,hQ,quartics⟩ := retainedOriginalQuartic_count other K hη hz loss
  refine ⟨D,L,C,Q,κ,hD,hL,hC,hQ,?_⟩
  filter_upwards [families,large,quartics,eventually_ge_atTop (1:ℝ)] with B family higher quartic one
  intro f g deg sm sizes weight k _ _ red sur hp ch dh ir P lo hi r Y T U high S ne
  obtain ⟨b,I,δ,budget,pr,pos,dim,inside,cover⟩ := family f deg sm sizes weight k red sur ch dh ir lo hi r Y ne
  have tail (m : ℕ) (hm : 2 ≤ m) := higher k red sur hp lo hi f r ne m b hm I δ pr dim U budget
  have lines (i : Fin b) (di : δ i = 1) :
      CardBound (retainedComponentPoints red f B Y r (I i) ∩ offRepeatedLifts f B) 3 := by
    let F := affineCubicClosure g 1 0
    have count := affineLinearComponent_singletons F (affineCubicClosure_homogeneous g 1 0) B (I i)
      (pr i) (di ▸ dim i) (inside i)
    apply integralLifts_count _ count
    rintro x ⟨⟨hx,hit⟩,off⟩
    exact ⟨⟨fun j ↦ (x j).property,fun j ↦ (hx.1.1.2 j).2⟩,off,hit⟩
  constructor
  · exact sumClassDegrees I δ pos budget cover (by norm_num) (fun i small ↦ lines i (by have := pos i; omega))
      (tail 2 (by decide))
  · intro ordinary N hN low
    let M := Q*B^(31/352+ζ/4+η)
    have nonneg : 0 ≤ M := mul_nonneg (zero_le_one.trans hQ) (Real.rpow_nonneg (zero_le_one.trans one) _)
    apply sumClassDegrees I δ pos budget cover (by change 0 ≤ 9+M+N; linarith) _ (tail 5 (by decide))
    intro i small
    rcases (show δ i = 1 ∨ (δ i = 2 ∨ δ i = 3) ∨ δ i = 4 by have := pos i; omega) with line | mid | four
    · exact (lines i line).weaken (by change 3 ≤ 9+M+N; linarith)
    · by_cases geo : primeGeometric (I i)
      · exact ((low (I i) (δ i) mid (pr i) geo (dim i) (inside i)).subset Set.inter_subset_left).weaken
          (by change N ≤ 9+M+N; linarith)
      · have count : CardBound (retainedComponentPoints red f B Y r (I i)) ((δ i:ℝ)^2) :=
          integralLifts_count (fun _ hx ↦ hx.2) (nongeometricCurve_chartCount _ (pr i) (dim i) geo)
        apply (count.subset Set.inter_subset_left).weaken
        change (δ i:ℝ)^2 ≤ 9+M+N
        rcases mid with eq | eq <;> rw [eq] <;> norm_num <;> linarith
    · have dimFour : DimDegree (I i) 1 4 := by simpa only [four] using dim i
      have count := quartic k red sur hp lo hi f r deg ordinary ne (I i) (pr i) dimFour (inside i)
      exact (count.subset Set.inter_subset_left).weaken (by change M ≤ 9+M+N; linarith)

abbrev retainedClass_degreeSum (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).retainedClass_degreeSum

end DimensionGrowth
