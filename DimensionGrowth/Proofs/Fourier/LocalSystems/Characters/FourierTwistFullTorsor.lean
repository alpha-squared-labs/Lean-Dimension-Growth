/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistCharacterOnComponent
public import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Full additive monodromy away from the constant-level locus of `Claim.fourierSupport`.
All prime trace quotients together detect the entire group of translations.
Consequently the actual degree-q cover is integral on every integral affine
chart embedding in the component function field, including singular charts. -/

@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth
open ArtinSchreierTwist
variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

theorem topTwist_translation_surjective {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] [Normal F Ω] (r : F)
    (irr : ∀ h : k, h ≠ 0 → Irreducible (X^p-X-C (algebraMap k F h*r) : F[X]))
    {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω r) :
    Function.Surjective (translation (k := k) root) := by
  classical
  let t := translation (k := k) root
  intro a
  by_contra miss
  let Q := Multiplicative k ⧸ t.range
  let π := QuotientGroup.mk' t.range
  have ne : π a ≠ 1 := fun eq ↦ miss ((QuotientGroup.eq_one_iff _).mp eq)
  obtain ⟨φ,moved⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ ne
  let ψ : AddChar k ℂ := AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp (φ.comp π))
  have nt : ψ ≠ 1 := by
    intro one
    exact moved (Units.ext (DFunLike.congr_fun one a.toAdd))
  apply topTwistCharacter_generic_ne_one (p := p) r irr ψ nt root
  apply MonoidHom.ext
  intro g
  have killed : π (t g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  change _⁻¹ = (1 : ℂˣ)
  apply inv_eq_one.mpr
  apply Units.ext
  change (φ (π (t g)) : ℂ) = 1
  rw [killed,map_one,Units.val_one]

private theorem equation_monic_degree {A : Type} [CommRing A] [Nontrivial A] (r : A) :
    (equation k r).Monic ∧ (equation k r).natDegree = Fintype.card k := by
  have low : (X + C r : A[X]).degree < (X ^ Fintype.card k : A[X]).degree := by
    rw [degree_X_add_C,degree_X_pow]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card k)
  exact ⟨(monic_X_pow _).sub_of_left low,natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt low).trans (degree_X_pow _))⟩

/-- The q distinct translates of one root are all conjugate over the
function field, so the full additive polynomial is its minimal polynomial. -/
theorem topTwist_equation_irreducible (r : F)
    (irr : ∀ h : k, h ≠ 0 → Irreducible (X^p-X-C (algebraMap k F h*r) : F[X])) :
    Irreducible (equation k r) := by
  classical
  let Ω := AlgebraicClosure F
  obtain ⟨z,root⟩ := exists_root k Ω (algebraMap F Ω r)
  obtain ⟨mon,deg⟩ := equation_monic_degree (k := k) r
  have zer : aeval z (equation k r) = 0 := by
    simp only [equation,map_sub,map_pow,aeval_X,map_add,aeval_C]
    linear_combination root
  have integral : IsIntegral F z := ⟨_,mon,zer⟩
  let P := minpoly F z
  have maps (a : k) : z + algebraMap k Ω a ∈ P.rootSet Ω := by
    obtain ⟨g,hg⟩ := topTwist_translation_surjective r irr root (Multiplicative.ofAdd a)
    have e := translation_spec (k := k) root g
    rw [hg] at e
    have v : z + algebraMap k Ω a = g z := by
      change algebraMap k Ω a = g z-z at e
      linear_combination e
    rw [v,mem_rootSet_of_ne (minpoly.ne_zero integral)]
    exact (aeval_algHom_apply g.toAlgHom z P).trans (by rw [minpoly.aeval,map_zero])
  have bound := Set.ncard_le_ncard_of_injOn (fun a : k ↦ z + algebraMap k Ω a)
    (s := Set.univ) (t := P.rootSet Ω) (fun a _ ↦ maps a)
    (fun a _ b _ eq ↦ (algebraMap k Ω).injective (add_left_cancel eq)) (P.rootSet_finite Ω)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at bound
  have equal := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic integral) mon (minpoly.dvd F z zer)
    (deg ▸ bound.trans (P.ncard_rootSet_le Ω))
  rw [equal]
  exact minpoly.irreducible integral

theorem topTwist_chartCover_isDomain {A : Type} [CommRing A] [IsDomain A]
    (i : A →+* F) (inj : Function.Injective i) (r : A)
    (irr : ∀ h : k, h ≠ 0 → Irreducible (X^p-X-C (algebraMap k F h*i r) : F[X])) :
    IsDomain (Cover k r) := by
  let P := equation k r
  have mapped : P.map i = equation k (i r) := by simp [P,equation]
  have prime : Prime (P.map i) := mapped ▸ (topTwist_equation_irreducible (i r) irr).prime
  have mon := (equation_monic_degree (k := k) r).1
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨mon.ne_zero,fun u ↦ prime.not_isUnit (u.map (Polynomial.mapRingHom i)),?_⟩
  intro a b hab
  have h := (Polynomial.map_dvd_map i inj mon).mpr hab
  rw [Polynomial.map_mul] at h
  exact (prime.dvd_or_dvd h).imp (Polynomial.map_dvd_map i inj mon).mp (Polynomial.map_dvd_map i inj mon).mp

end DimensionGrowth
