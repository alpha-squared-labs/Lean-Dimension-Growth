/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenClosedCut
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalBoundaryLayers
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStrata
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialGaloisDescent

/-! The successive relative interiors determine a specified étale cut.
The identical tree descends to every field stabilizing the support. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K E : Type} [Field E] [Field K] [Algebra E K] {n : ℕ}
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)
local notation "aff" L:arg => Spec (.of (Poly L n))
local notation "map₀" => MvPolynomial.map (σ := Fin n) (algebraMap E K)
local notation "Γ" => K ≃ₐ[E] K

/-- Open complement, over the indicated field, of all equations of a
geometric set whose coefficients belong to that field. -/
def supportExterior (E : Type) [Field E] [Algebra E K] (S : Set (Vec K n)) : (aff E).Opens :=
  ⟨_, (PrimeSpectrum.isClosed_zeroLocus ((vanishingIdeal K S).comap
    (MvPolynomial.map (algebraMap E K)) : Set (Poly E n))).isOpen_compl⟩

/-- Keep the relative interior of the closure and recurse on its boundary. -/
def canonicalSupportCut (E : Type) [Field E] [Algebra E K] (S : Set (Vec K n)) : ℕ → OpenClosedCut (aff E)
  | 0 => .discard
  | d+1 => .branch (supportExterior E S) .discard
      (.branch (supportExterior E ((cl S) \ S)) .retain
        (canonicalSupportCut E (supportRemainder S) d))

/-- The ideal of every stable geometric set is obtained by scalar
extension from its contraction, before taking its zero locus. -/
theorem stableVanishingIdeal_map [IsGalois E K] (S : Set (Vec K n))
    (stable : ∀ (σ : Γ) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) :
    ((vanishingIdeal K S).comap (map₀)).map (map₀) = vanishingIdeal K S := by
  let J := vanishingIdeal K S
  have conj (σ : Γ) (p : Poly K n) (hp : p ∈ J) : MvPolynomial.map σ.toRingHom p ∈ J :=
    conjugate_represents S (fun _ ↦ 0) (fun σ x ↦ (stable σ x).mpr) (by simp) hp σ
  have inv (σ : Γ) : J.map (MvPolynomial.map σ.toRingHom) = J := by
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ ↦ conj σ _))
    intro p hp
    let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
    have h := Ideal.mem_map_of_mem e.toRingHom (conj σ.symm p hp)
    exact e.apply_symm_apply p ▸ h
  exact galoisStableIdeal_descends E K J inv

private theorem supportExterior_baseChange [IsGalois E K] (S : Set (Vec K n))
    (stable : ∀ (σ : Γ) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) :
    (Spec.map (CommRingCat.ofHom (map₀))) ⁻¹ᵁ supportExterior E S = supportExterior K S := by
  let J := vanishingIdeal K S
  have full := stableVanishingIdeal_map S stable
  ext p
  change (¬ J.comap (map₀) ≤ p.asIdeal.comap (map₀)) ↔
    ¬ J.comap (MvPolynomial.map (algebraMap K K)) ≤ p.asIdeal
  rw [← Ideal.map_le_iff_le_comap,full]
  rw [Algebra.algebraMap_self,show MvPolynomial.map (σ := Fin n) (RingHom.id K) = RingHom.id _ from RingHom.ext MvPolynomial.map_id,Ideal.comap_id]

/-- Equality of the prescribed trees before any choice of coefficients.
In particular every node, including its closed branch, commutes with
extension from a field of definition. -/
theorem canonicalSupportCut_baseChange [IsGalois E K] (S : Set (Vec K n))
    (stable : ∀ (σ : Γ) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) (d : ℕ) :
    (canonicalSupportCut E S d).pull (Spec.map (CommRingCat.ofHom (map₀))) =
      canonicalSupportCut K S d := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih =>
    have cs := closure_stable stable
    have bs (σ : Γ) (x : Vec K n) : extendVec σ.toRingHom x ∈ ((cl S) \ S) ↔ x ∈ ((cl S) \ S) :=
      (cs σ x).and (not_congr (stable σ x))
    have br := closure_stable bs
    simp only [canonicalSupportCut,OpenClosedCut.pull,supportExterior_baseChange S stable,
      supportExterior_baseChange _ bs,ih (supportRemainder S) (fun σ x ↦ (stable σ x).and (br σ x))]

end DimensionGrowth.Deligne
