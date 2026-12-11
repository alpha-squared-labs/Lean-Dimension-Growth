/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalChartSelector
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! A uniform complexity bound for the actual Zariski closure of a
constructible set of affine geometric points, using spectral closure tests. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.RatioLeray
open BettiPhaseGraph CurveMarkedIdeal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem patternChart_iff {K : Type} [Field K] {n : ℕ} (t z : Finset (Poly K n)) (sub : z ⊆ t) (x : Vec K n) :
    let C : Chart K n := ⟨z.toList,(t \ z).toList⟩
    x ∈ C.carrier ↔ zeroPattern t x = z := by
  classical
  change ( (∀ f ∈ z.toList, eval x f = 0) ∧ (∀ f ∈ (t \ z).toList, eval x f ≠ 0)) ↔ _
  simp only [Finset.mem_toList,Finset.mem_sdiff]
  constructor
  · rintro ⟨on,off⟩
    ext f
    simp only [zeroPattern,Finset.mem_filter]
    exact ⟨fun h ↦ by_contra (fun no ↦ off f ⟨h.1,no⟩ h.2),fun h ↦ ⟨sub h,on f h⟩⟩
  · intro h
    have eq (f : Poly K n) : (f ∈ t ∧ eval x f = 0) ↔ f ∈ z := by rw [←h]; simp [zeroPattern]
    exact ⟨fun f hf ↦ ((eq f).mpr hf).2,fun f hf e ↦ hf.2 ((eq f).mp ⟨hf.1,e⟩)⟩

/-- The bound depends only on the input complexity and ambient dimension.
The output is the geometric-point zero locus of the whole vanishing ideal. -/
theorem coordinateClosure_uniformComplexity (n b : ℕ) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (S : Set (Vec K n)), complexity S b →
      complexity (zeroLocus K (vanishingIdeal K S)) C := by
  classical
  obtain ⟨c,cl⟩ := polynomialTests_closure_uniform n (b*b+b)
  let B := n+2^c+2*c
  refine ⟨B,fun K _ _ S cx ↦ ?_⟩
  obtain ⟨t0,zs,count,deg,sub,_,rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t0 zs
  let pt (x : Vec K n) := parameterPoint (aeval x)
  have pts (x : Vec K n) : pt x ∈ W ↔ x ∈ S := by rw [rule x]; rfl
  have closed := closure_of_coordinates W (polynomialPatternLocus_constructible t0 zs sub) S pts
  obtain ⟨t,num,degree,same⟩ := cl K W (polynomialPatternLocus_tests t0 zs
    (count.trans (Nat.le_add_right ..)) (fun f hf ↦ (deg f hf).trans (Nat.le_add_left ..)))
  let T := zeroLocus K (vanishingIdeal K S)
  have test (x y : Vec K n) (eq : zeroPattern t x = zeroPattern t y) : x ∈ T ↔ y ∈ T := by
    have c := same (pt x) (pt y) (fun f hf ↦ by
      change eval x f = 0 ↔ eval y f = 0
      simpa only [zeroPattern,Finset.mem_filter,hf,true_and] using (Finset.ext_iff.mp eq f))
    rw [closed] at c
    exact c
  let Z := t.powerset.filter fun z ↦ ∃ x ∈ T, zeroPattern t x = z
  let chart (z : Finset (Poly K n)) : Chart K n := ⟨z.toList,(t \ z).toList⟩
  have nc : n ≤ B := (Nat.le_add_right n (2^c)).trans (Nat.le_add_right ..)
  have cc : 2*c ≤ B := Nat.le_add_left ..
  have power : 2^c ≤ B := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  refine ⟨nc,Z.toList.map chart,?_,?_,?_⟩
  · simp only [List.length_map,Finset.length_toList]
    have cap := Finset.card_le_card (Finset.filter_subset (s:=t.powerset) (p:=fun z ↦ ∃ x ∈ T, zeroPattern t x=z))
    rw [Finset.card_powerset] at cap
    exact cap.trans ((Nat.pow_le_pow_right (by decide) num).trans power)
  · intro C hc
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hc
    have zt := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).1
    have cz := (Finset.card_le_card zt).trans num
    have ct := (Finset.card_le_card (Finset.sdiff_subset : t \ z ⊆ t)).trans num
    refine ⟨by change z.toList.length+(t \ z).toList.length ≤ B; simp only [Finset.length_toList]; omega,?_⟩
    intro F inList
    have ft : F ∈ t := by
      rcases List.mem_append.mp inList with a | a
      · exact zt (Finset.mem_toList.mp a)
      · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp a)).1
    exact (degree F ft).trans (by omega)
  · ext x
    constructor
    · intro hx
      let z := zeroPattern t x
      have zt : z ⊆ t := Finset.filter_subset ..
      have mem : z ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr zt,x,hx,rfl⟩
      exact ⟨chart z,List.mem_map.mpr ⟨z,Finset.mem_toList.mpr mem,rfl⟩,(patternChart_iff t z zt x).mpr rfl⟩
    · rintro ⟨C,hc,on⟩
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hc
      obtain ⟨zt,y,hy,eq⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp mem)
      exact (test y x (eq.trans ((patternChart_iff t z (Finset.mem_powerset.mp zt) x).mp on).symm)).mp hy

end DimensionGrowth.RatioLeray
