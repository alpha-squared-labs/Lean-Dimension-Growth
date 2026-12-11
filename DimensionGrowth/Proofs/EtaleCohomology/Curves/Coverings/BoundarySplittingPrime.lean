/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedRootDepth
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimePrimitiveCoordinates
public import TauCeti.NumberTheory.Height.Polynomial.Factor
public import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Extension

/-! Discriminants in a concrete number-field splitting extension. A
projection with unit denominator lifts each root to the localization
at a prime above P. Faithful flatness and the full root enumeration in
that ring follow from these data, also at ramified primes. -/

public noncomputable section
open NumberField Polynomial IsLocalRing Matrix
namespace DimensionGrowth

/-- Every root in the splitting field must lift to a transverse
half-depth point in a common affine chart. The polynomial itself can
have arbitrary denominators and need not be monic. -/
theorem boundaryFactor_atSplittingPrime (K : Type) [Field K] [NumberField K] {m : ℕ}
    (lo : 2 ≤ m) (hi : m ≤ 4) :
    ∃ D ≥ (1:ℝ), ∀ (f : K[X]), Irreducible f → f.natDegree = m →
      ∀ (P : Ideal (Integers K)) [P.IsPrime], P ≠ ⊥ →
      ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (Q : Ideal (Integers E)) [Q.IsPrime]
        [Q.LiesOver P], Q ≠ ⊥ → (f.map (algebraMap K E)).Splits →
      let S := Localization.AtPrime Q
      let ψ := Localization.mapToFractionRing E Q.primeCompl S Q.primeCompl_le_nonZeroDivisors
      let J := (P.map (algebraMap (Integers K) (Integers E))).map (algebraMap (Integers E) S)
      ∀ (A : Matrix (Fin 2) (Fin 3) S), (∀ x : E, (f.map (algebraMap K E)).IsRoot x →
        ∃ z : Vec S 3, z 0^2 ∈ J ∧ z 1^2 ∈ J ∧ IsUnit ((A *ᵥ z) 1) ∧
          x*ψ ((A *ᵥ z) 1) = ψ ((A *ᵥ z) 0)) →
        (P.absNorm:ℝ)^((m:ℝ)/4) ≤ D*f.mulHeight := by
  obtain ⟨c,hc,estimate⟩ := projectedBoundaryFactor_height K lo hi
  refine ⟨max 1 c⁻¹,le_max_left ..,?_⟩
  intro f irr deg P _ nP E _ _ _ Q _ _ nQ split S ψ J A points
  let R := Localization.AtPrime P
  let : Algebra R S := Localization.AtPrime.algebraOfLiesOver P Q
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ nQ S
  let φ := algebraMap (Integers K) K
  let κ := algebraMap K E
  let ρ := algebraMap (Integers K) R
  let σ := algebraMap R S
  have base : σ.comp ρ = (algebraMap (Integers E) S).comp (algebraMap (Integers K) (Integers E)) := by
    rw [← IsScalarTower.algebraMap_eq,← IsScalarTower.algebraMap_eq]
  have ideal : (maximalIdeal R).map σ = J := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R,Ideal.map_map,base]
    exact (Ideal.map_map ..).symm
  have inj : Function.Injective ψ := by
    apply (IsLocalization.lift_injective_iff _).mpr
    intro a b
    rw [(IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors).eq_iff,
      (IsFractionRing.injective (Integers E) E).eq_iff]
  obtain ⟨h,a,na,model,primitive⟩ := primePrimitivePolynomial f irr.ne_zero P nP
  have irreducible : Irreducible (h.map φ) := model ▸ (irreducible_isUnit_mul (na.isUnit.map C)).mpr irr
  have hdK : (h.map φ).natDegree = m := by rw [model,natDegree_C_mul na,deg]
  have hd : h.natDegree = m := (natDegree_map_eq_of_injective RingOfIntegers.coe_injective h).symm.trans hdK
  let F := h.map ρ
  let G := F.map σ
  have toField : G.map ψ.toRingHom = C (κ a)*f.map κ := by
    have commute : ψ.toRingHom.comp (σ.comp ρ) = κ.comp φ := by
      rw [base]
      ext x
      exact (ψ.commutes (algebraMap (Integers K) (Integers E) x)).trans (by
        simp only [RingHom.comp_apply,κ,φ,← IsScalarTower.algebraMap_apply])
    change ((h.map ρ).map σ).map ψ.toRingHom = _
    rw [Polynomial.map_map,Polynomial.map_map]
    change h.map (ψ.toRingHom.comp (σ.comp ρ)) = _
    rw [commute,← Polynomial.map_map,show h.map φ = C a*f from model,Polynomial.map_mul,map_C]
  have root (x : E) (hx : (G.map ψ.toRingHom).IsRoot x) : (f.map κ).IsRoot x := by
    rw [toField,IsRoot.def,eval_mul,eval_C] at hx
    exact (mul_eq_zero.mp hx).resolve_left ((map_ne_zero κ).mpr na)
  have rootsLift (x : E) (hx : (G.map ψ.toRingHom).IsRoot x) : x ∈ ψ.toRingHom.range := by
    obtain ⟨z,_,_,unit,eq⟩ := points x (root x hx)
    obtain ⟨v,hv⟩ := unit.exists_right_inv
    refine ⟨(A *ᵥ z) 0*v,?_⟩
    change ψ ((A *ᵥ z) 0*v) = x
    rw [map_mul,← eq,mul_assoc,← map_mul,hv,map_one,mul_one]
  have splitG : G.Splits := Splits.of_splits_map_of_injective (i := ψ.toRingHom) inj
    (toField ▸ split.C_mul (κ a)) (fun x mem ↦ rootsLift x (isRoot_of_mem_roots mem))
  have dF : F.natDegree = m := (natDegree_map_eq_of_injective (IsLocalization.injective R
    P.primeCompl_le_nonZeroDivisors) h).trans hd
  have dG : G.natDegree = Fintype.card (Fin F.natDegree) := by
    rw [Fintype.card_fin,dF,← natDegree_map_eq_of_injective inj G,toField,natDegree_C_mul
      ((map_ne_zero κ).mpr na),natDegree_map,deg]
  obtain ⟨r,roots⟩ := (exists_isRootEnumeration_iff_splits (f := F) dG).mpr splitG
  have projected (i : Fin F.natDegree) :
      ∃ z : Vec S 3, z 0^2 ∈ J ∧ z 1^2 ∈ J ∧ IsUnit ((A *ᵥ z) 1) ∧
        r i*(A *ᵥ z) 1 = (A *ᵥ z) 0 := by
    have hroot : G.IsRoot (r i) := by
      rw [IsRoot.def,show G = F.map σ from rfl,eval_map_algebraMap]
      exact roots.aeval_eq_zero i
    obtain ⟨z,h0,h1,unit,eq⟩ := points (ψ (r i)) (root _ (hroot.map ψ.toRingHom))
    exact ⟨z,h0,h1,unit,inj (by rw [map_mul]; exact eq)⟩
  choose z hz using projected
  have est := estimate h P nP hd irreducible primitive S r z A roots (by
    intro i
    exact ⟨ideal.symm ▸ (hz i).1,ideal.symm ▸ (hz i).2.1,(hz i).2.2⟩)
  have H : Height.mulHeight (fun i : Fin (m+1) ↦ (h.coeff i:K)) = f.mulHeight := by
    rw [← mulHeight_C_mul f na,← model,(h.map φ).mulHeight_eq_coeff_of_natDegree_lt (hdK.trans_lt (Nat.lt_succ_self _))]
    simp only [coeff_map,φ]
  rw [H] at est
  calc
    _ ≤ c⁻¹ * f.mulHeight := (le_inv_mul_iff₀ hc).mpr est
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) f.mulHeight_pos.le

end DimensionGrowth
