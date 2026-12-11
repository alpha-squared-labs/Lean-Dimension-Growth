/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCutTests
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCutSupport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutStalks

/-! A bounded selector on each open chart of the reduced closure defined by
a specific tree, independently of the choice of bounding equations. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Topology
open scoped Classical ZeroObject
namespace DimensionGrowth.Deligne
open BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Vec K n)) {X : Scheme.{0}}
local notation "P" => Poly K n
local notation "I" => vanishingIdeal K S
local notation "Z" => Spec (.of (fourierComponentRing S))
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)
variable (π : X ⟶ Spec (.of (fourierComponentRing S))) (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology (M)

def chartSupportCut (S : Set (Vec K n)) (π : X ⟶ Spec (.of (fourierComponentRing S))) : OpenClosedCut X := (canonicalSupportCut K S (n+1)).pull (supportChartMap S π)

def chartSelector (S : Set (Vec K n)) (π : X ⟶ Spec (.of (fourierComponentRing S))) (R : Type) [CommRing R] : Sheaf X.smallEtaleTopology (ModuleCat.{0} R) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R) := (chartSupportCut (X := X) (K := K) (n := n) S π).selector R

instance : (chartSelector (X := X) (K := K) (n := n) S π R).Additive := inferInstanceAs ((chartSupportCut (X := X) (K := K) (n := n) S π).selector R).Additive

omit [IsAlgClosed K] in
theorem chartSelector_finite : FourierFiniteCut (chartSelector (X := X) (K := K) (n := n) S π R) := (chartSupportCut (X := X) (K := K) (n := n) S π).selector_finite R

/-- A common size bound for all fields, supports and open charts in this
ambient dimension. -/
def canonicalChartTestBound (n b : ℕ) : ℕ := (canonicalSupportCut_tests n (n+1) (b*b+b)).choose

theorem chartSelector_tests {b : ℕ} (cx : complexity S b) :
    ∃ t : Finset P, t.card ≤ canonicalChartTestBound n b ∧
      (∀ f ∈ t, f.totalDegree ≤ canonicalChartTestBound n b) ∧
      ∀ {Y : Scheme.{0}} (g : Y ⟶ X),
        (∀ f ∈ t, (∀ y, Ideal.Quotient.mk (I) f ∈ (π (g y)).asIdeal) ∨
          (∀ y, Ideal.Quotient.mk (I) f ∉ (π (g y)).asIdeal)) →
        ((∀ F, Nonempty ((arithmeticPullback g (M)).obj ((chartSelector (X := X) (K := K) (n := n) S π R).obj F) ≅
          (arithmeticPullback g (M)).obj F)) ∨
        (∀ F, IsZero ((arithmeticPullback g (M)).obj ((chartSelector (X := X) (K := K) (n := n) S π R).obj F)))) := by
  obtain ⟨t,zs,count,degree,sub,_,rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t zs
  have points (x : Vec K n) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by rw [rule x]; rfl
  have c := (canonicalSupportCut_tests n (n+1) (b*b+b)).choose_spec K S W
    (polynomialPatternLocus_constructible t zs sub) points
    (polynomialPatternLocus_tests t zs (count.trans (Nat.le_add_right ..)) (fun f hf ↦ (degree f hf).trans (Nat.le_add_left ..)))
  obtain ⟨T,num,deg,tests⟩ := c
  refine ⟨T,num,deg,?_⟩
  intro Y g constant
  apply Or.imp And.right And.right
  apply (chartSupportCut (X := X) (K := K) (n := n) S π).selector_on R g
  intro O hO
  rw [chartSupportCut,OpenClosedCut.opens_pull] at hO
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hO
  by_cases seen : ∃ y, supportChartMap S π (g y) ∈ V
  · obtain ⟨y,hy⟩ := seen
    refine .inl fun z ↦ (tests V hV _ _ ?_).mp hy
    intro f hf
    rcases constant f hf with all | none
    · exact ⟨fun _ ↦ all z,fun _ ↦ all y⟩
    · exact ⟨fun a ↦ (none y a).elim,fun a ↦ (none z a).elim⟩
  · exact .inr fun y h ↦ seen ⟨y,h⟩

theorem chartSupportCut_support {b : ℕ} (cx : complexity S b) :
    (chartSupportCut (X := X) (K := K) (n := n) S π).support = π ⁻¹' fourierSchemeDomain S cx := by
  obtain ⟨t,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t zs
  have points (x : Vec K n) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by rw [rule x]; rfl
  rw [chartSupportCut,OpenClosedCut.support_pull,canonicalSupportCut_eq S ⟨b,cx⟩ W
    (polynomialPatternLocus_constructible t zs sub) points,primePattern_domain S t cx zs sub rule]
  rfl

theorem chartSelector_stalks {b : ℕ} (cx : complexity S b) (F : Sh) :
    FourierConstructibleStalks (π ⁻¹' fourierSchemeDomain S cx) F ((chartSelector (X := X) (K := K) (n := n) S π R).obj F) :=
  (chartSupportCut_support S π cx) ▸ (chartSupportCut (X := X) (K := K) (n := n) S π).selector_stalks R F

/-- Restriction to any scheme mapping into the marked open retains the
whole coefficient sheaf on that scheme. -/
theorem chartSelector_interior [IsOpenImmersion π] {b : ℕ} (cx : complexity S b)
    {Y : Scheme.{0}} (g : Y ⟶ X) (inside : ∀ y, g y ∈ interior (π ⁻¹' fourierSchemeDomain S cx)) (F : Sh) :
    Nonempty ((arithmeticPullback g (M)).obj ((chartSelector (X := X) (K := K) (n := n) S π R).obj F) ≅ (arithmeticPullback g (M)).obj F) := by
  let f := supportChartMap S π
  let Z₀ := f ⁻¹ᵁ supportExterior K S
  let B₀ := f ⁻¹ᵁ supportExterior K ((cl S) \ S)
  let tail := ((canonicalSupportCut K (supportRemainder S) n).pull f).selector R
  let branch := constructibleOpenFunctor B₀ (𝟭 Sh) tail
  have exterior (y : Y) : g y ∉ Z₀ := supportChartMap_inClosure S π (g y)
  have interior_ (y : Y) : g y ∈ B₀ := by
    have h := inside y
    rw [supportChartMap_firstInterior S cx π] at h
    exact h
  exact ⟨constructibleOpenChoice_pullbackOutside Z₀ ((0 : Sh ⥤ Sh).obj F) (branch.obj F) g exterior ≪≫
    constructibleOpenChoice_pullbackInside B₀ F (tail.obj F) g interior_⟩

end DimensionGrowth.Deligne
