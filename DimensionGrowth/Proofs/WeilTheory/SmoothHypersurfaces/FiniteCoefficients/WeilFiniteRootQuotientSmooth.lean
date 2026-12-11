/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootSmoothLocus

/-! The two affine quotients describing the universal finite-root
hypersurface and its spatial face are smooth over the good parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m b : ℕ) (a : Fin (m+1))
local notation "R₀" => CoeffRing k (m+1) (b+1)
local notation "A₀" => Poly (R₀) (m+2)
local notation "F₀" => universalPhase k (m+1) (b+1)
local notation "N₀" => Fintype.card k
local notation "G₀" => finiteRootEquation a (F₀) (b+1) ((N₀)-1)
local notation "s₀" => Fin.succ (0 : Fin (m+1))
local notation "z₀" => (X (s₀) : A₀)
local notation "I₀" => (Ideal.span {(G₀)} : Ideal (A₀))
local notation "J₀" => (Ideal.span {(G₀),(z₀)} : Ideal (A₀))
local notation "B₀" => parameterOpen k m b

theorem finiteRootUniversalRootPartial : pderiv 0 (G₀) = -(z₀)^(b+1) := by
  have der (i : Fin (m+2)) : pderiv 0 (finiteRootPivot (R:=R₀) a i) = 0 := by
    cases i using Fin.cases with
    | zero => simp [finiteRootPivot,pderiv_X]
    | succ j => obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove a j <;> simp [finiteRootPivot,pderiv_X]
  have noRoot : pderiv 0 (aeval (R:=R₀) (finiteRootPivot (R:=R₀) a) (familyNumerator (F₀) (b+1))) = 0 := by
    simp [pderiv_aeval,der]
  have size : (N₀)-1+1 = N₀ := Nat.sub_add_cancel Fintype.card_pos
  have char : ((N₀):A₀) = 0 := by
    rw [←map_natCast (C : R₀ →+* A₀), Stacks.ArtinSchreier.card_cast_eq_zero (A:=R₀) k,map_zero]
  simp [finiteRootEquation,noRoot,Derivation.leibniz_pow,pderiv_X,size,char]

private theorem finiteRootUniversalMinor (p : PrimeSpectrum (A₀))
    (good : Spec.algebraMap (R₀) (A₀) p ∈ B₀) (on : (G₀) ∈ p.asIdeal) :
    ∃ j : Fin (m+2), (s₀) ≠ j ∧ pderiv j (G₀) ∉ p.asIdeal := by
  by_cases hz : (z₀) ∈ p.asIdeal
  · obtain ⟨j,hj⟩ := finiteRootJacobianPrimeCover k m b a ((N₀)-1) p good hz on
    exact ⟨j.succ.succ,fun h ↦ j.succ_ne_zero (Fin.succ_inj.mp h.symm),hj⟩
  · refine ⟨0,Fin.succ_ne_zero _,?_⟩
    rw [finiteRootUniversalRootPartial, Ideal.neg_mem_iff, p.isPrime.pow_mem_iff_mem _ (by omega)]
    exact hz

/-- Relative smoothness of the full hypersurface on the good parameters. -/
theorem finiteRootQuotientSmooth :
    let h := Spec.algebraMap (R₀) ((A₀) ⧸ (I₀))
    Smooth ((h ⁻¹ᵁ (B₀)).ι ≫ h) := by
  intro h
  apply finiteRootSmoothOpenOfPatches
  intro x hx
  let p := PrimeSpectrum.comap (Ideal.Quotient.mk (I₀)) x
  have on : (G₀) ∈ p.asIdeal := by
    change Ideal.Quotient.mk (I₀) (G₀) ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact x.asIdeal.zero_mem
  obtain ⟨j,ne,hj⟩ := finiteRootUniversalMinor k m b a p hx on
  exact ⟨_,hj,finiteRootSmoothEquationPatch (G₀) j ne⟩

/-- Relative smoothness of the closed scheme cut out by both the
hypersurface and the spatial infinity equation over the good parameters. -/
theorem finiteRootBoundaryQuotientSmooth :
    let h := Spec.algebraMap (R₀) ((A₀) ⧸ (J₀))
    Smooth ((h ⁻¹ᵁ (B₀)).ι ≫ h) := by
  intro h
  apply finiteRootSmoothOpenOfPatches
  intro x hx
  let p := PrimeSpectrum.comap (Ideal.Quotient.mk (J₀)) x
  have mem (w : A₀) (hw : w ∈ (J₀)) : w ∈ p.asIdeal := by
    change (Ideal.Quotient.mk (J₀)) w ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw]
    exact x.asIdeal.zero_mem
  obtain ⟨j,ne,hj⟩ := finiteRootUniversalMinor k m b a p hx (mem _ (Ideal.subset_span (Set.mem_insert ..)))
  exact ⟨_,hj,finiteRootSmoothMarkedPatch (G₀) j ne⟩

end DimensionGrowth.WeilDeformation
