/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothParameterOpen
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectedGraphOpens

/-! Smooth principal refinements inside the open where the original
signed compact cohomology is locally constant at every precision. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The uniform degree includes both the smoothness and the lissity
cut, and is independent of the characteristic and the parameter dimension. -/
theorem uniformSmoothSelectedPrincipalRefinement (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ (C : Set (Vec (Alg k) p)) (a : ℕ),
        complexity C c → algebraicSet C → (vanishingIdeal (Alg k) C).IsPrime → affineDim C = a →
        ∀ h : Poly (Alg k) p, h ∉ vanishingIdeal (Alg k) C → h.totalDegree ≤ c →
          let I := vanishingIdeal (Alg k) C
          ∃ g : Poly (Alg k) p, h ∣ g ∧ g ∉ I ∧ g.totalDegree ≤ N ∧
            SmoothOfRelativeDimension a (Spec.algebraMap (Alg k) (Localization.Away (Ideal.Quotient.mk I g))) ∧
            ∀ v : Poly (Alg k) p, g ∣ v → v ∉ I → ∀ i, ConstructibleSignedCompactLissity ι ψ A i (points I v) := by
  classical
  obtain ⟨M,select⟩ := uniformSelectedGraphRefinements ι b c
  choose D smooth using uniformSmoothPrincipalParameterRefinement c
  let bound (j : Fin (c+1) × Fin (c+1)) := D j.1.val j.2.val
  refine ⟨c+M+Finset.univ.sup bound,?_⟩
  intro k _ _ p n A ψ odd size nt C a cs closed prime dim h nz degree
  let I := vanishingIdeal (Alg k) C
  have top : topComponent C C a := ⟨closed,prime,dim,fun z hz t ht ↦ ht z hz⟩
  obtain ⟨f,nf,deg,selected⟩ := select k p n A ψ odd size nt C C a cs dim top
  let char := ringChar k
  have : CharP k char := ringChar.charP k
  have : Fact char.Prime := ⟨CharP.char_is_prime k char⟩
  have : CharP (Alg k) char := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective char
  obtain ⟨g,div,ng,bg,sg⟩ := smooth p a (Alg k) char C cs prime dim (h*f) (prime.mul_notMem nz nf)
  have ap : a ≤ p := by
    exact_mod_cast dim.symm.le.trans ((affineDim_mono (Set.subset_univ C)).trans_eq (affineDim_univ p))
  have pc := cs.1
  let j : Fin (c+1) × Fin (c+1) := (⟨p,by omega⟩,⟨a,by omega⟩)
  have db : D p a ≤ Finset.univ.sup bound := Finset.le_sup (f:=bound) (Finset.mem_univ j)
  exact ⟨g,(dvd_mul_right ..).trans div,ng,bg.trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add degree deg)) db),sg,
    fun v dv nv ↦ selected v ((dvd_mul_left ..).trans (div.trans dv)) nv⟩

end DimensionGrowth
