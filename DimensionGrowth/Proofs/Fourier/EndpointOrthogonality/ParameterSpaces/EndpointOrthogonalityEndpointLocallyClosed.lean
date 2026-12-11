/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedIncidenceCharts
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedCompactModule

/-! Locally closed endpoint masks give locally closed scalar domains in `Claim.nonsplitOrthogonality`.
The single-endpoint domain retains its scalar equality. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
variable {K : Type} [Field K] {m n : ℕ}

private theorem algebraicZeros {ι : Type*} (p : ι → Poly K n) :
    algebraicSet {x | ∀ i, eval x (p i) = 0} :=
  Set.Subset.antisymm (fun _ hx i ↦ hx (p i) (fun _ hy ↦ hy i)) (zeroLocus_vanishingIdeal_le _)

private theorem algebraicOne (p : Poly K n) : algebraicSet {x | eval x p = 0} := by
  simpa only [forall_const] using algebraicZeros (fun _ : Unit ↦ p)

private theorem algebraicPullback {S : Set (Vec K n)} (closed : algebraicSet S)
    (φ : Vec K m → Vec K n) (pull : ∀ p : Poly K n, ∃ q : Poly K m, ∀ x, eval x q = eval (φ x) p) :
    algebraicSet (φ ⁻¹' S) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le _)
  change φ x ∈ S
  rw [← closed]
  intro p hp
  obtain ⟨q,eq⟩ := pull p
  exact (eq x).symm.trans (hx q (fun y hy ↦ (eq y).trans (hp (φ y) hy)))

private theorem algebraicInter {S T : Set (Vec K n)} (s : algebraicSet S) (t : algebraicSet T) :
    algebraicSet (S ∩ T) := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨?_,?_⟩) (zeroLocus_vanishingIdeal_le _)
  · rw [← s]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono Set.inter_subset_left) hx
  · rw [← t]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono Set.inter_subset_right) hx

private theorem algebraicUnion {S T : Set (Vec K n)} (s : algebraicSet S) (t : algebraicSet T) :
    algebraicSet (S ∪ T) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le _)
  by_contra off
  have witness {D : Set (Vec K n)} (c : algebraicSet D) (outside : x ∉ D) :
      ∃ p ∈ vanishingIdeal K D, eval x p ≠ 0 := by
    by_contra! van
    apply outside
    rw [← c]
    exact van
  obtain ⟨p,hp,vp⟩ := witness s (fun z ↦ off (Or.inl z))
  obtain ⟨q,hq,vq⟩ := witness t (fun z ↦ off (Or.inr z))
  have mem : p*q ∈ vanishingIdeal K (S ∪ T) := by
    intro y hy
    rcases hy with hs | ht
    · rw [map_mul,hp y hs,zero_mul]
    · rw [map_mul,hq y ht,mul_zero]
  exact (mul_ne_zero vp vq) ((map_mul (eval x) p q).symm.trans (hx _ mem))

/-- A difference of two algebraic sets in the original affine coordinates. -/
def LocallyClosedMask (S : Set (Vec K n)) : Prop :=
  ∃ X Y, algebraicSet X ∧ algebraicSet Y ∧ S = X \ Y

theorem locallyClosedMask_of_open {S : Set (Vec K n)} (mask : algebraicSet Sᶜ) : LocallyClosedMask S :=
  ⟨Set.univ,Sᶜ,Set.Subset.antisymm (Set.subset_univ _) (zeroLocus_vanishingIdeal_le _),mask,by simp⟩

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
local notation "Ω" => Alg k

/-- The ground displacement and the scalar exclusions preserve local closedness. -/
theorem originalScalarDomain_locallyClosed (mask : LocallyClosedMask E.openSet) :
    LocallyClosedMask (E.originalScalarDomain h pair) := by
  obtain ⟨A,D,closedA,closedD,cut⟩ := mask
  let b : Poly Ω (2+n) := X ((0 : Fin 2).castAdd n)
  let r : Poly Ω (2+n) := X ((1 : Fin 2).castAdd n)
  let H := extendVec (algebraMap k Ω) h
  let π : Vec Ω (2+n) → Vec Ω n := back (m := 2)
  let τ : Vec Ω (2+n) → Vec Ω n := fun x ↦ π x + H
  have first {U : Set (Vec Ω n)} (cl : algebraicSet U) : algebraicSet (π ⁻¹' U) :=
    algebraicPullback cl _ fun p ↦ ⟨rename (Fin.natAdd 2) p,fun x ↦ by rw [eval_rename]; rfl⟩
  have second {U : Set (Vec Ω n)} (cl : algebraicSet U) : algebraicSet (τ ⁻¹' U) :=
    algebraicPullback cl _ fun p ↦ ⟨rename (Fin.natAdd 2) (affineTranslate H p),
      fun x ↦ by rw [eval_rename,affineTranslate_eval]; rfl⟩
  cases pair
  · refine ⟨_,_,algebraicInter (algebraicOne r) (first closedA),
      algebraicUnion (algebraicOne b) (first closedD),?_⟩
    ext x
    simp [originalScalarDomain,scalars,cut,b,r,front,π]
    tauto
  · refine ⟨_,_,algebraicInter (first closedA) (second closedA),
      algebraicUnion (algebraicOne (b*r*(b+r))) (algebraicUnion (first closedD) (second closedD)),?_⟩
    ext x
    simp [originalScalarDomain,scalars,cut,b,r,front,π,τ,H]
    tauto

theorem originalScalarDomain_algebraicDifference (mask : algebraicSet E.openSetᶜ) :
    ∃ X Y, algebraicSet X ∧ algebraicSet Y ∧ E.originalScalarDomain h pair = X \ Y :=
  E.originalScalarDomain_locallyClosed h pair (locallyClosedMask_of_open mask)

/-- Pulling the original domain back by the zero section and imposing all
free-coefficient equations preserves local closedness in the original coordinates. -/
theorem reducedScalarDomain_algebraicDifference (mask : algebraicSet E.openSetᶜ) :
    ∃ X Y, algebraicSet X ∧ algebraicSet Y ∧ (E.reduced h l pair).domain 0 = X \ Y := by
  obtain ⟨X,Y,hX,hY,orig⟩ := E.originalScalarDomain_algebraicDifference h pair mask
  let g := E.scalarZeroSection
  have pre (A : Set (Vec Ω (2+n))) (cl : algebraicSet A) : algebraicSet (g ⁻¹' A) :=
    algebraicPullback cl g (fun p ↦ ⟨linearPullback g p,fun x ↦ eval_linearPullback g x p⟩)
  refine ⟨_,_,algebraicInter (pre X hX) (algebraicZeros (E.freeCoefficientPolynomial h l)),pre Y hY,?_⟩
  ext z
  rw [E.reduced_domain_coefficient]
  change (g z ∈ E.originalScalarDomain h pair ∧ E.freeCoefficient h l z = 0) ↔ _
  rw [orig]
  simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,E.freeCoefficientPolynomial_eval,
    funext_iff,Pi.zero_apply]
  tauto

end DimensionGrowth.Endpoint
