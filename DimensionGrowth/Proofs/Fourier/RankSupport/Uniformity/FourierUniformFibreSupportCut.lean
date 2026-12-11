/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSupportCut

/-! A bound before the characteristic for a principal parameter cut on
which the entire canonical tree specializes correctly. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] [IsNoetherianRing A] {n : ℕ}
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))
local notation "aff" A:arg => Spec (.of (Poly A n))

/-- For every point, including the generic point of a component after a
parameter substitution, there is an integral closed parameter space and
a bounded inequation containing it. On that same locus all specializations
of the relative tree agree with the canonical geometric tree. -/
theorem canonicalSupportCut_uniformFibreOpen (W : Set (aff A)) (cons : IsConstructible W)
    (d : ℕ) (weight : A → ℕ) : ∃ N : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k),
      ∃ (I : Ideal A) (_ : I.IsPrime) (g : A), I ≤ RingHom.ker φ ∧ φ g ≠ 0 ∧ weight g ≤ N ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : (A ⧸ I) →+* K),
          τ (Ideal.Quotient.mk I g) ≠ 0 → ∀ S : Set (Vec K n),
          (∀ x, (sp (Ideal.Quotient.mk I)) ((sp τ) (CurveMarkedIdeal.parameterPoint (aeval x))) ∈ W ↔ x ∈ S) →
            (schemeSupportCut ((sp (Ideal.Quotient.mk I)) ⁻¹' W) d).pull (sp τ) = canonicalSupportCut K S d := by
  apply uniformBound_of_generic
  · rintro k _ φ c e le ⟨I,prime,g,zero,ng,w,h⟩
    exact ⟨I,prime,g,zero,ng,w.trans le,h⟩
  · intro I prime
    let : I.IsPrime := prime
    let q := Ideal.Quotient.mk I
    let V := (sp q) ⁻¹' W
    obtain ⟨a,nz,good⟩ := canonicalSupportCut_genericFibre V ((sp q).isConstructible_preimage cons) d
    obtain ⟨g, eq⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨g, fun h ↦ nz (eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h), weight g, ?_⟩
    intro k _ φ zero nonzero
    refine ⟨I,prime,g,zero,nonzero,le_rfl,?_⟩
    intro K _ _ τ hit S pts
    exact good K τ (eq ▸ hit) S pts

end DimensionGrowth.Fourier
