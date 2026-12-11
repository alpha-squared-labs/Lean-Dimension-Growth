/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerFrequencyCover
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! Numerical transfer through the double cover for `Claim.topDegreeTwists`. The two
untwisted sums have the original frequencies and equal fibre dimensions.
The trace identity is evaluated entirely in the residue field. -/

public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)

/-- In odd characteristic the trace on the cover is the sum of the
original quadratic twist and its untwisted companion. -/
theorem kummerCover_trace (odd : ringChar k≠2) (ψ : AddChar k ℂ) (z : Vec k p) (w : Vec k m) :
    let ι := Algebra.ofId k (Alg k)
    extensionSum T.kummerCover.family ι ψ (Fin.append z w) =
      extensionSum T.family ι ψ (Fin.append z w) + extensionSum T.withoutKummer.family ι ψ (Fin.append z w) := by
  intro ι
  let g (x : Vec k n) := eval (Fin.append z x) T.unit
  let phase (x : Vec k n) := ψ (eval (Fin.append z x) T.phase + dot w (fun i ↦ eval (Fin.append z x) (T.outputs i)))
  let S (x : Vec k n) := geomGrid (T.domain (extendVec ι.toRingHom z)) x
  have mask (x : Vec k n) (u : k) :
      geomGrid (T.kummerCover.domain (extendVec ι.toRingHom z)) (Fin.snoc x u) ↔ S x ∧ u^2=g x := by
    let y := extendVec ι.toRingHom (Fin.snoc (α:=fun _ : Fin (n+1) ↦ k) x u)
    have head : Fin.init y=extendVec ι.toRingHom x := by
      funext i
      change ι ((Fin.snoc (α:=fun _ : Fin (n+1) ↦ k) x u) i.castSucc)=ι (x i)
      simp
    have last : y (Fin.last n)=ι u := congrArg ι (Fin.snoc_last ..)
    have coords : Fin.append (extendVec ι.toRingHom z) (extendVec ι.toRingHom x) =
        extendVec ι.toRingHom (Fin.append z x) := by
      funext i
      cases i using Fin.addCases <;> simp [extendVec]
    change (Fin.init y ∈ T.domain (extendVec ι.toRingHom z) ∧
      y (Fin.last n)^2=eval (Fin.append (extendVec ι.toRingHom z) (Fin.init y)) (geometric T.unit)) ↔ _
    rw [head,last,coords]
    have value := (MvPolynomial.map_eval ι.toRingHom (Fin.append z x) T.unit).symm
    change eval (extendVec ι.toRingHom (Fin.append z x)) (geometric T.unit)=ι (g x) at value
    rw [value,←map_pow]
    exact and_congr_right fun _ ↦ ι.injective.eq_iff
  have read (P : Poly k (p+n)) (x : Vec k n) (u : k) :
      eval (Fin.append z (Fin.snoc (α:=fun _ : Fin (n+1) ↦ k) x u)) (rename Fin.castSucc P)=
        eval (Fin.append z x) P := by
    rw [Fin.append_snoc,eval_rename]
    exact congrArg (fun v ↦ eval v P) (Fin.init_snoc (α:=fun _ : Fin ((p+n)+1) ↦ k) u (Fin.append z x))
  have count (v : k) : ((Finset.univ.filter (fun u : k ↦ u^2=v)).card : ℂ)=quadraticChar k v+1 := by
    have h : ((Finset.univ.filter (fun u : k ↦ u^2=v)).card : ℤ)=quadraticChar k v+1 := by
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd v
    exact_mod_cast h
  rw [polynomialTwists_trace T.kummerCover rfl,polynomialTwists_trace T.withoutKummer rfl,
    polynomialTwists_weightedTrace T]
  unfold phaseSum
  rw [←(Fin.snocEquiv (fun _ : Fin (n+1) ↦ k)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ u : k, if geomGrid (T.kummerCover.domain (extendVec ι.toRingHom z)) (Fin.snoc x u) then
    ψ (eval (Fin.append z (Fin.snoc x u)) (rename Fin.castSucc T.phase) +
      dot w (fun i ↦ eval (Fin.append z (Fin.snoc x u)) (rename Fin.castSucc (T.outputs i)))) else 0) =
      (if S x then (quadraticChar k (g x) : ℂ)*phase x else 0) + (if S x then phase x else 0)
  simp_rw [mask,read]
  by_cases hx : S x
  · simp only [hx,true_and,ite_true,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count]
    change (_+1)*phase x=_*phase x+phase x
    ring
  · simp [hx]

end Twists

/-- The untwisted top-degree estimate extends to a bounded regular quadratic unit. The constant
and the complexity of the union are uniform in the field, the base point, the unit and the
frequency. -/
theorem quadraticTopDegreeTwists_of_untwisted (top : Claim.topDegreeTwists) (b : ℕ) :
    ∃ (d p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres →
    ∀ e : ℕ, 0<e → ∃ E : Vec (Alg k) p → Set (Vec (Alg k) m), complexity (joint E) d ∧
      (∀ z, affineDim (T.domain z)=e → codimAtLeast (E z) e) ∧
      ∀ (z : Vec k p) (w : Vec k m), let ι := Algebra.ofId k (Alg k)
        let z' := extendVec ι.toRingHom z
        affineDim (T.domain z')=e →
        let s := extensionSum T.family ι ψ (Fin.append z w)
        ‖s‖≤C*residueSize k^e ∧ (extendVec ι.toRingHom w∉E z' → ‖s‖≤C*residueSize k^((e:ℝ)-1/2)) := by
  obtain ⟨B,goodSize⟩ := Twists.kummerCover_sizes b
  obtain ⟨d,p₀,C,pos,bound⟩ := top B
  refine ⟨d+d,max 2 p₀,C+C,add_pos pos pos,?_⟩
  intro k _ _ large p n m T ψ nontriv size finite e dimPos
  obtain ⟨baseSize,coverSize⟩ := goodSize k p n m T size
  have good := (le_max_right 2 p₀).trans_lt large
  obtain ⟨A,ca,da,base⟩ := bound k good p n m T.withoutKummer ψ nontriv rfl baseSize finite e dimPos
  obtain ⟨D,cd,dd,cover⟩ := bound k good p (n+1) m T.kummerCover ψ nontriv rfl coverSize
    (T.kummerCover_finiteFibres finite) e dimPos
  let E (z) := A z ∪ D z
  have cx : joint E=joint A∪joint D := rfl
  refine ⟨E,cx ▸ complexity_union_add ca cd,fun z dim ↦
    codimAtLeast_union (da z dim) (dd z ((T.kummerCover_dimension size z).trans dim)),?_⟩
  intro z w ι z' dim s
  have first := base z w dim
  have second := cover z w ((T.kummerCover_dimension size z').trans dim)
  have eq := T.kummerCover_trace (ne_of_gt ((le_max_left 2 p₀).trans_lt large)) ψ z w
  have tri := norm_sub_le (extensionSum T.kummerCover.family ι ψ (Fin.append z w))
      (extensionSum T.withoutKummer.family ι ψ (Fin.append z w))
  rw [sub_eq_iff_eq_add.mpr eq] at tri
  constructor
  · exact tri.trans ((add_le_add second.1 first.1).trans_eq (add_mul ..).symm)
  · intro outside
    exact tri.trans ((add_le_add (second.2 (fun h ↦ outside (Or.inr h)))
      (first.2 (fun h ↦ outside (Or.inl h)))).trans_eq (add_mul ..).symm)

end DimensionGrowth
