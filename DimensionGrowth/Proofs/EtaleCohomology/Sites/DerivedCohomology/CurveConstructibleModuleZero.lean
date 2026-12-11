/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The vanishing of an element in a fibre of a finite module is a
constructible condition. The affine space of linear forms on a module is
the spectrum of its symmetric algebra, including over non-flat families. -/

@[expose] public noncomputable section
open Topology PrimeSpectrum
namespace DimensionGrowth.CurveMarkedIdeal

variable (B M : Type*) [CommRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M]
  [Module.Finite B M]

/-- The complement of the image of the linear forms which do not annihilate
the element. This construction works even if the module is not locally free. -/
def moduleZeroLocus (z : M) : Set (PrimeSpectrum B) :=
  (PrimeSpectrum.comap (algebraMap B (SymmetricAlgebra B M)) ''
    (PrimeSpectrum.basicOpen (SymmetricAlgebra.ι B M z) : Set (PrimeSpectrum _)))ᶜ

theorem isConstructible_moduleZeroLocus (z : M) : IsConstructible (moduleZeroLocus B M z) := by
  apply IsConstructible.compl
  exact PrimeSpectrum.isConstructible_comap_image
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
    PrimeSpectrum.isConstructible_basicOpen

omit [IsNoetherianRing B] [Module.Finite B M] in
/-- At any maximal ideal the locus exactly detects vanishing in the ordinary
module fibre over the residue field. -/
theorem mem_moduleZeroLocus_iff (z : M) (p : PrimeSpectrum B) [p.asIdeal.IsMaximal] :
    p ∈ moduleZeroLocus B M z ↔ z ∈ p.asIdeal • (⊤ : Submodule B M) := by
  classical
  let I := p.asIdeal
  let W := I • (⊤ : Submodule B M)
  let K := B ⧸ I
  let i := SymmetricAlgebra.ι B M
  constructor
  · intro h
    by_contra notmem
    have nz : W.mkQ z ≠ 0 := fun hz ↦ notmem ((Submodule.Quotient.mk_eq_zero W).mp hz)
    let : Field K := Ideal.Quotient.field I
    let : Module K (M ⧸ W) := inferInstanceAs (Module (B ⧸ I) (M ⧸ (I • ⊤ : Submodule B M)))
    let : IsScalarTower B K (M ⧸ W) := inferInstanceAs (IsScalarTower B (B ⧸ I) (M ⧸ (I • ⊤ : Submodule B M)))
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K nz
    let g := SymmetricAlgebra.lift (((l.restrictScalars B).comp W.mkQ) : M →ₗ[B] K)
    let q : PrimeSpectrum (SymmetricAlgebra B M) := ⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime g.toRingHom⟩
    apply h
    refine ⟨q,?_,?_⟩
    · change g (i z) ≠ 0
      simpa [g,i] using hl
    · apply PrimeSpectrum.ext
      ext r
      change g (algebraMap B _ r) = 0 ↔ r ∈ I
      rw [g.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem
  · rintro hz ⟨q,hq,eq⟩
    apply (PrimeSpectrum.mem_basicOpen _ q).mp hq
    let U := (q.asIdeal.restrictScalars B).comap i
    have le : p.asIdeal • (⊤ : Submodule B M) ≤ U := by
      apply Submodule.smul_le.mpr
      intro r hr w _
      change i (r • w) ∈ q.asIdeal
      rw [i.map_smul,Algebra.smul_def]
      apply q.asIdeal.mul_mem_right
      change r ∈ (PrimeSpectrum.comap (algebraMap B _) q).asIdeal
      rwa [eq]
    exact le hz

end DimensionGrowth.CurveMarkedIdeal
