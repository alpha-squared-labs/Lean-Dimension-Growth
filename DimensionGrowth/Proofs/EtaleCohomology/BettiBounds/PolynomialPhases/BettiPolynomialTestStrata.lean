/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTestStrata
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiRefinedGraphPatterns

/-! Polynomial tests on the joint graph give the actual source opens
in compact excision. Every resulting subscheme has a constant prime
pattern, including the points over field extensions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Finset
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ConstructiblePhaseModel
open ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) {X : Scheme.{0}}
    (j : X ⟶ Spec (.of (fourierComponentRing S))) (t : Finset (Poly K n))

/-- Pullback of the principal open of one polynomial in the ordered test family. -/
@[expose] def polynomialTestOpens (i : Fin t.card) : X.Opens := by
  classical
  exact j ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (vanishingIdeal K S) (t.equivFin.symm i).val)

def polynomialVanishingProfile (v : Fin t.card → Bool) : Finset (Poly K n) := by
  classical
  exact (t.attach.filter (fun f ↦ v (t.equivFin f) = false)).image Subtype.val

/-- The prime pattern is constant on the whole locally closed subscheme,
with a specified value even for an empty stratum. -/
theorem polynomialStratum_pattern (v : Fin t.card → Bool) :
    polynomialVanishingProfile t v ⊆ t ∧ ∀ x : testStratum (polynomialTestOpens S j t) v,
      primePattern S t (j (testStratumImmersion (polynomialTestOpens S j t) v x)) = polynomialVanishingProfile t v := by
  classical
  let W := polynomialTestOpens S j t
  let s := testStratumImmersion W v
  constructor
  · intro f hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    exact a.property
  · intro x
    ext f
    by_cases hf : f ∈ t
    · let a : t := ⟨f,hf⟩
      let i := t.equivFin a
      have e : (t.equivFin.symm i).val = f := congrArg Subtype.val (t.equivFin.symm_apply_apply a)
      have pred := (testStratum_range W v (s x)).mp (Set.mem_range_self x) i
      change (Ideal.Quotient.mk (vanishingIdeal K S) (t.equivFin.symm i).val ∉ (j (s x)).asIdeal) ↔ v i = true at pred
      rw [e] at pred
      have profile : f ∈ polynomialVanishingProfile t v ↔ v i = false := by
        constructor
        · intro h
          obtain ⟨a',h',eq⟩ := mem_image.mp h
          have same : a' = a := Subtype.ext eq
          have prop : v (t.equivFin a') = false := (mem_filter.mp h').2
          rwa [same] at prop
        · intro h
          exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach ..,h⟩,rfl⟩
      rw [profile]
      change f ∈ t.filter _ ↔ _
      rw [mem_filter, and_iff_right hf]
      cases bit : v i <;> simp_all <;> exact pred
    · have off : f ∉ polynomialVanishingProfile t v := by
        rintro h
        obtain ⟨a,_,rfl⟩ := mem_image.mp h
        exact hf a.property
      simp [primePattern,hf,off]

variable {k : Type} [Field k] {b c : ℕ} (T : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph T (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing T
local notation "π" => Spec.map (CommRingCat.ofHom (projectionPull T P Q).toRingHom)
local notation "Λ" => Integral k
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} (Λ))

/-- At most b²+c tests on the graph suffice for actual locally closed
source subschemes deciding the entire dyadic tower. -/
theorem boundedGraphStratumTowers [IsNoetherian X] (cx : complexity (G) b) (f : X ⟶ Spec (.of (A)))
    (j : X ⟶ Spec (.of (fourierComponentRing (G)))) (overPoint : ∀ x : X, f x = (π) (j x))
    (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ))
    (t : Finset (Poly (Alg k) n)) (size : t.card ≤ c) (degree : ∀ p ∈ t, p.totalDegree ≤ c)
    (decides : decidesPhaseTower f D L t) :
    ∃ (a : Finset (Poly (Alg k) (n+2))) (zs : Finset (Finset (Poly (Alg k) (n+2)))),
      a.card ≤ b*b+c ∧ zs.card ≤ 2^(b*b+c) ∧
      (∀ x, x ∈ (G) ↔ zeroPattern a x ∈ zs) ∧
      fourierSchemeDomain (G) cx = {p | primePattern (G) a p ∈ zs} ∧
      (∀ z ∈ zs, (patternEquations a z).card ≤ b*b+c+1 ∧
        ∀ h ∈ patternEquations a z, h.totalDegree ≤ max (max b c) (1+(b*b+c)*max b c)) ∧
      ∀ v : Fin a.card → Bool, let s := testStratumImmersion (polynomialTestOpens (G) j a) v
        Nonempty (((D ⋙ L) ⋙ pb s) ≅ D ⋙ pb s) ∨ IsZero ((D ⋙ L) ⋙ pb s) := by
  classical
  let lift := rename (R := Alg k) (Fin.castAdd 2 : Fin n → Fin (n+2))
  obtain ⟨a,zs,sub,num,low,within,count,rule⟩ := boundedRefinedPatterns cx (t.image lift)
    (card_image_le.trans size) (fun h hh ↦ by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
      exact (totalDegree_rename_le ..).trans (degree p hp))
  refine ⟨a,zs,num,count,rule,primePattern_domain (G) a cx zs within rule,?_,?_⟩
  · intro z hz
    have subz := mem_powerset.mp (within hz)
    exact ⟨(patternEquations_card a z subz).trans (Nat.add_le_add_right num 1),fun h hh ↦
      (patternEquations_degree a z low subz h hh).trans
        (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1))⟩
  · intro v
    let W := polynomialTestOpens (G) j a
    let s := testStratumImmersion W v
    let z := polynomialVanishingProfile a v
    have const := (polynomialStratum_pattern (G) j a v).2
    apply decides s
    intro h hh
    have inA : lift h ∈ a := sub (mem_image_of_mem lift hh)
    have pred (y : testStratum W v) : Ideal.Quotient.mk (vanishingIdeal (Alg k) T) h ∈ (f (s y)).asIdeal ↔ lift h ∈ z := by
      rw [overPoint (s y)]
      change _ ↔ lift h ∈ polynomialVanishingProfile a v
      rw [← const y]
      change _ ↔ lift h ∈ a.filter _
      rw [mem_filter,and_iff_right inA]
      rfl
    by_cases on : lift h ∈ z
    · exact .inl fun y ↦ (pred y).mpr on
    · exact .inr fun y ↦ mt (pred y).mp on

end DimensionGrowth.BettiPhaseGraph
