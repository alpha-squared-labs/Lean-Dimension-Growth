/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialGaloisDescent
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionGenericFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The successive relative interiors of a constructible geometric set descend
along a Galois extension. Their closed differences partition all geometric points. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
variable {E K : Type} [Field E] [Field K] [Algebra E K] {n : ℕ}
local notation "𝒞" S:arg => zeroLocus K (vanishingIdeal K S)
local notation "Γ" => K ≃ₐ[E] K
local notation "act" σ:arg x:arg => extendVec (n := n) (AlgEquiv.toRingEquiv σ).toRingHom x

/-- Geometric points of a difference of two closed sets defined over `E`. -/
@[expose] def closedDifference (C : Ideal (Poly E n) × Ideal (Poly E n)) : Set (Vec K n) :=
  {x | (∀ f ∈ C.1, eval₂Hom (algebraMap E K) x f = 0) ∧
    ¬ ∀ f ∈ C.2, eval₂Hom (algebraMap E K) x f = 0}

private theorem closure_stable {S : Set (Vec K n)}
    (stable : ∀ (σ : Γ) x, act σ x ∈ S ↔ x ∈ S) (σ : Γ) (x : Vec K n) :
    act σ x ∈ 𝒞 S ↔ x ∈ 𝒞 S := by
  have forward (τ : Γ) (y : Vec K n) (hy : y ∈ 𝒞 S) : act τ y ∈ 𝒞 S := by
    intro f hf
    let g := MvPolynomial.map τ.symm.toRingHom f
    have eval_conj (z : Vec K n) : τ (eval z g) = eval (act τ z) f := by
      have h := MvPolynomial.map_eval τ.toRingHom z g
      dsimp only [g] at h
      rw [map_map,show τ.toRingHom.comp τ.symm.toRingHom = RingHom.id K from
        RingHom.ext fun a ↦ τ.apply_symm_apply a,MvPolynomial.map_id] at h
      exact h
    have hg : g ∈ vanishingIdeal K S := fun z hz ↦ τ.injective ((eval_conj z).trans
      ((hf _ ((stable τ z).mpr hz)).trans (map_zero τ).symm))
    exact (eval_conj y).symm.trans ((congrArg τ (hy g hg)).trans (map_zero τ))
  exact ⟨fun h ↦ (show act σ.symm (act σ x) = x from funext fun i ↦ σ.symm_apply_apply _ ) ▸
    forward σ.symm _ h,forward σ x⟩

private theorem closure_closed (S : Set (Vec K n)) : 𝒞 (𝒞 S) = 𝒞 S :=
  (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)).antisymm (zeroLocus_vanishingIdeal_le _)

/-- The complement of a nonempty constructible set in its closure has strictly
smaller closure. Otherwise both sets meet the same nonempty open of a minimal
component on which every chart test is constant. -/
theorem constructible_boundary_ideal_lt {S : Set (Vec K n)} (live : S.Nonempty)
    (size : ∃ b, complexity S b) : vanishingIdeal K S < vanishingIdeal K (𝒞 S \ S) := by
  let B := 𝒞 S \ S
  refine lt_of_le_of_ne (fun f hf x hx ↦ hx.1 f hf) ?_
  intro eq
  obtain ⟨a,ha⟩ := live
  obtain ⟨P,minP,_⟩ := Ideal.exists_minimalPrimes_le
    (vanishingIdeal_anti_mono (k := K) (Set.singleton_subset_iff.mpr ha))
  obtain ⟨D,nz,test⟩ := constructible_constantOnPrimeOpen P minP.isPrime size
  have meets (T : Set (Vec K n)) (hT : P ∈ (vanishingIdeal K T).minimalPrimes) :
      ∃ x, x ∈ T ∧ x ∈ zeroLocus K P ∧ eval x D ≠ 0 := by
    by_contra! h
    exact nz ((minimalComponent_intersection_ideal T P hT) ▸
      (show D ∈ vanishingIdeal K (T ∩ zeroLocus K P) from fun x hx ↦ h x hx.1 hx.2))
  obtain ⟨x,hx,onx,nx⟩ := meets S minP
  obtain ⟨y,hy,ony,ny⟩ := meets B (eq ▸ minP)
  exact hy.2 ((test x onx nx y ony ny).mp hx)

/-- A Galois-stable constructible set admits a disjoint finite stratification
by differences of closed sets over the base field. Membership is simultaneous
at every geometric point, including points rational only after extension. -/
theorem stable_constructible_closedDifferences [IsGalois E K] (S : Set (Vec K n))
    (size : ∃ b, complexity S b) (stable : ∀ (σ : Γ) x, act σ x ∈ S ↔ x ∈ S) :
    ∃ L : List (Ideal (Poly E n) × Ideal (Poly E n)),
      L.Pairwise (fun C D ↦ Disjoint (closedDifference (K := K) C) (closedDifference D)) ∧
      ∀ x, x ∈ S ↔ ∃ C ∈ L, x ∈ closedDifference C := by
  classical
  generalize hI : vanishingIdeal K S = I
  induction I using WellFoundedGT.induction generalizing S with
  | ind I ih =>
    by_cases live : S.Nonempty
    · let Z := 𝒞 S
      let B := Z \ S
      let W := 𝒞 B
      let T := S ∩ W
      have sZ (σ : Γ) x : act σ x ∈ Z ↔ x ∈ Z := closure_stable stable σ x
      have sB (σ : Γ) x : act σ x ∈ B ↔ x ∈ B := (sZ σ x).and (not_congr (stable σ x))
      have sW (σ : Γ) x : act σ x ∈ W ↔ x ∈ W := closure_stable sB σ x
      obtain ⟨A,hA⟩ := stable_closed_equations (E := E) Z (fun σ x ↦ (sZ σ x).mpr) (closure_closed S)
      obtain ⟨D,hD⟩ := stable_closed_equations (E := E) W (fun σ x ↦ (sW σ x).mpr) (closure_closed B)
      have cut (x : Vec K n) : x ∈ closedDifference (A,D) ↔ x ∈ Z ∧ x ∉ W :=
        (hA x).symm.and (not_congr (hD x).symm)
      obtain ⟨b,hb⟩ := size
      obtain ⟨d,hd⟩ := zeroLocus_complexity (vanishingIdeal K B)
      have lt : I < vanishingIdeal K T := hI ▸
        (constructible_boundary_ideal_lt live ⟨b,hb⟩).trans_le (fun f hf x hx ↦ hx.2 f hf)
      obtain ⟨L,disj,cover⟩ := ih _ lt T ⟨_,hb.inter hd⟩
        (fun σ x ↦ (stable σ x).and (sW σ x)) rfl
      refine ⟨(A,D)::L,List.pairwise_cons.mpr ⟨?_,disj⟩,?_⟩
      · intro C hC
        exact Set.disjoint_left.mpr fun x hx hy ↦ (cut x |>.mp hx).2
          (((cover x).mpr ⟨C,hC,hy⟩).2)
      · intro x
        constructor
        · intro hx
          by_cases hw : x ∈ W
          · obtain ⟨C,hC,on⟩ := (cover x).mp ⟨hx,hw⟩
            exact ⟨C,.tail _ hC,on⟩
          · exact ⟨_,.head _,(cut x).mpr ⟨zeroLocus_vanishingIdeal_le S hx,hw⟩⟩
        · rintro ⟨C,hC,hx⟩
          rcases List.mem_cons.mp hC with rfl | hC
          · obtain ⟨hz,hw⟩ := (cut x).mp hx
            by_contra off
            exact hw (zeroLocus_vanishingIdeal_le B ⟨hz,off⟩)
          · exact ((cover x).mpr ⟨C,hC,hx⟩).1
    · exact ⟨[],.nil,by simp [Set.not_nonempty_iff_eq_empty.mp live]⟩

end DimensionGrowth.Deligne
