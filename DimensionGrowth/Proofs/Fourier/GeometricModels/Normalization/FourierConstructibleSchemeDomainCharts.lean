/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomain
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierChartImmersionFamily

/-! Containment of every marked chart, including its nonclosed primes, in
the scheme-theoretic constructible realization of the original fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n e N b : ℕ} {S : Set (Vec (Alg k) n)}
    (dim : affineDim S = e) (C : {C | topComponent S C e}) {P : Poly (Alg k) n}
    {y : Fin e → Poly (Alg k) n} {g : Poly (Alg k) e} {t : Fin e}
local notation "κ" => Alg k
local notation "I₀" => vanishingIdeal (κ) S
local notation "J₀" => vanishingIdeal (κ) C.val
local notation "q₀" => Ideal.Quotient.mkₐ (κ) (J₀)
local notation "d₀" => aeval (R := κ) ((q₀) ∘ y) g
local notation "B₀" => Localization.Away (d₀)
local notation "v₀" => fourierChartInClosure dim C y g

theorem FourierPhaseProjectionChartData.range_subset_schemeDomain (cx : complexity S b)
    (chart : FourierPhaseProjectionChartData S C.val P e N C.property.2.1 y t g) :
    Set.range (v₀) ⊆ fourierSchemeDomain S cx := by
  obtain ⟨_,a,_,_,opn,image⟩ := chart.ambientPrincipal dim C.property
  have cons : IsConstructible (Set.range (v₀)) := image ▸ PrimeSpectrum.isConstructible_basicOpen
  apply fourierSchemeDomain_subset_of_closedPoints S cons (fourierSchemeDomain_constructible S cx)
  rintro x ⟨z,hz⟩
  apply (affinePoint_mem_fourierSchemeDomain S cx x).mpr
  have on : x.val ∈ C.val := by
    rw [← C.property.1]
    intro f hf
    change Ideal.Quotient.mk (I₀) f ∈ (affinePoint S x).asIdeal
    rw [← hz]
    change algebraMap _ (B₀) (Ideal.Quotient.mk (J₀) f) ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]
    exact z.asIdeal.zero_mem
  have live : eval x.val (aeval y g) ≠ 0 := by
    intro dead
    have member : Ideal.Quotient.mk (I₀) (aeval y g) ∈ ((v₀) z).asIdeal := by
      rw [hz]
      exact dead
    change algebraMap _ (B₀) ((q₀) (aeval y g)) ∈ z.asIdeal at member
    have eq : (q₀).comp (aeval y) = aeval ((q₀) ∘ y) := by ext i; simp
    have cut : (q₀) (aeval y g) = (d₀) := DFunLike.congr_fun eq g
    rw [cut] at member
    exact z.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (d₀)) member
  obtain ⟨_,_,_,_,_,_,_,_,_,_,inside,_,_⟩ := chart
  exact (inside x.val on live).1

/-- The actual fibre at the original parameter, as a constructible subset
of its reduced closure, with the existing size certificate. -/
def Twists.constructibleSchemeDomain {p n m b : ℕ} (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) :=
  fourierSchemeDomain (T.domain z) (T.baseFibre_complexity size z)

omit [Fintype k] in
theorem Twists.constructibleSchemeDomain_isConstructible {p n m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) : IsConstructible (T.constructibleSchemeDomain size z) :=
  fourierSchemeDomain_constructible _ _

omit [Fintype k] in
theorem Twists.affinePoint_mem_constructibleSchemeDomain {p n m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) (x : zeroLocus (Alg k) (vanishingIdeal (Alg k) (T.domain z))) :
    affinePoint (T.domain z) x ∈ T.constructibleSchemeDomain size z ↔ x.val ∈ T.domain z :=
  affinePoint_mem_fourierSchemeDomain _ _ x

omit [Fintype k] in
theorem Twists.constructibleSchemeDomain_closedPoints {p n m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) :
    let S := T.domain z
    let A := fourierComponentRing S
    {x : PrimeSpectrum A | IsClosed ({x} : Set (PrimeSpectrum A)) ∧ x ∈ T.constructibleSchemeDomain size z} =
      affinePoint S '' {x : zeroLocus (Alg k) (vanishingIdeal (Alg k) S) | x.val ∈ S} :=
  fourierSchemeDomain_closedPoints _ _

end DimensionGrowth
