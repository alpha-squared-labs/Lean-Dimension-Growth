/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOddRay
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalProjectiveRays
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The zero radical level is a three-dimensional linear subspace of
the normal space. Its rational projective directions number at most
q²+q+1, and odd tangent rank saves a half-power on each direction. -/
public noncomputable section
open Matrix MvPolynomial Finset Module
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

private theorem hyperplane_directions {k : Type} [Field k] [Fintype k] (ℓ : Dual k (Vec k 4)) (nz : ℓ≠0)
    (G : Finset (Point k 4)) (on : ∀ p∈G,ℓ p.rep=0) : G.card≤3*(Fintype.card k)^2 := by
  let f := Projectivization.map ℓ.ker.subtype ℓ.ker.subtype_injective
  have sub : (G : Set _)⊆Set.range f := by
    intro p hp
    let v : ℓ.ker := ⟨p.rep,on p hp⟩
    have nonzero : v≠0 := fun eq ↦ p.rep_ne_zero (congrArg Subtype.val eq)
    exact ⟨Projectivization.mk k v nonzero,(Projectivization.map_mk ..).trans p.mk_rep⟩
  have dim := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_of_ne_zero_of_finrank_eq_one (finrank_self k) nz),
    finrank_top,finrank_self,finrank_fin_fun] at dim
  have inj : Function.Injective f := Projectivization.map_injective _ _
  have cap := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj,Set.ncard_coe_finset,Projectivization.card_of_finrank k ℓ.ker (show finrank k ℓ.ker=3 by omega)] at cap
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.card_eq_fintype_card] at cap
  have q := Fintype.card_pos (α:=k)
  calc
    _ ≤ _ := cap
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (Fintype.card k) (show 1≤Fintype.card k by omega)]

theorem odd_zero_level (N : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (n : ℕ) (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
      (M : Mat k N),M.IsSymm → Odd M.rank → ∀ (C : Poly k 4),C.IsHomogeneous 3 →
      ∀ (ℓ : Dual k (Vec k 4)),ℓ≠0 → (∀ x t,ℓ t=0 → eval (L.symm (x,t)) F=t 0*quad M x+eval t C) →
      ∀ (σ : k),σ≠0 → ∀ (u w : k) (v : Vec k N) (l : Vec k 4) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 4,if (t 0≠0 ∧ ℓ t=0) ∧ (t 0+u≠0 ∧ t 0+w≠0) then
        ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot v x+dot l t) else 0‖
        ≤A*residueSize k^((N:ℝ)-M.rank/2+5/2) := by
  obtain ⟨A,p,pa,ray⟩ := odd_ray N
  refine ⟨3*A,p,by positivity,?_⟩
  intro k _ _ char n F L M sym odd C hom ℓ nz model σ ns u w v l ψ nt
  let _ := Fintype.ofFinite (Point k 4)
  let G := univ.filter fun γ : Point k 4 ↦ γ.rep 0≠0 ∧ ℓ γ.rep=0
  let z (t : Vec k 4) := if (t 0≠0 ∧ ℓ t=0) ∧ (t 0+u≠0 ∧ t 0+w≠0) then
    ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot v x+dot l t) else 0
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have at0 : z 0=0 := by simp [z]
  have live (t : Vec k 4) (nz' : t≠0) (hit : z t≠0) : Projectivization.mk k t nz'∈G := by
    have ht : (t 0≠0 ∧ ℓ t=0) ∧ (t 0+u≠0 ∧ t 0+w≠0) := by by_contra no;exact hit (ite_eq_right no)
    obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nz'
    change (s:k) • t=(Projectivization.mk k t nz').rep at rep
    exact mem_filter.mpr ⟨mem_univ _,rep ▸ ⟨mul_ne_zero s.ne_zero ht.1.1,by rw [map_smul,ht.1.2,smul_zero]⟩⟩
  have byRay (γ : Point k 4) (hg : γ∈G) :
      ‖∑ s : k,if s=0 then 0 else z (s • γ.rep)‖≤A*q^(α+1/2) := by
    obtain ⟨nh,van⟩ := (mem_filter.mp hg).2
    have bound := ray k char n F L M sym odd C hom γ.rep nh (fun x s ↦ model x _ (by rw [map_smul,van,smul_zero]))
      σ ns u w v l ψ nt
    apply le_trans (le_of_eq ?_) bound
    apply congrArg norm
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases zero : s=0 <;> simp [z,zero,nh,van,smul_eq_mul]
  have upper := hyperplane_directions ℓ nz G fun γ hg ↦ (mem_filter.mp hg).2.2
  have size : (G.card:ℝ)≤3*q^2 := by change (G.card:ℝ)≤3*(Fintype.card k:ℝ)^2;exact_mod_cast upper
  apply (finiteProjective_raySum_bound z G at0 live _ byRay).trans
  apply (mul_le_mul_of_nonneg_right size (mul_nonneg pa.le (Real.rpow_nonneg qp.le _))).trans_eq
  change 3*q^2*(A*q^(α+1/2))=3*A*q^(α+5/2)
  rw [show α+5/2=2+(α+1/2) by ring,Real.rpow_add qp (2:ℝ) (α+1/2),Real.rpow_ofNat]
  ring

end DimensionGrowth.QuadricFourNormal
