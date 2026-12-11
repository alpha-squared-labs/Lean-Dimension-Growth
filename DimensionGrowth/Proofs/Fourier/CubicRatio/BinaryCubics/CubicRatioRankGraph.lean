/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankTruncation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The poles of the original ratio phase persist after every linear
frequency twist. Its shared rank is computed on the simultaneous graph
of its two coordinates, at the same geometric frequency and degree. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph
variable {k : Type} [Field k] {m : ℕ}
local notation "K" => Alg k

/-- The original ratio phase descends with its actual sign on kappa. -/
theorem phase_definedOver (P : Poly k m) (U : k) : (ratioPhase P U).definedOver := by
  intro σ z x
  have fr (t : Vec K (m+1)) : front (n:=1) (extendVec σ.toRingHom t) = σ.toRingHom ∘ front t := rfl
  have ev : eval (σ.toRingHom ∘ front x) (geometric P) = σ (eval (front x) (geometric P)) := by
    change _ = σ.toRingHom (eval (front x) (geometric P))
    rw [map_eval]
    simp only [geometric,MvPolynomial.map_map]
    rw [show σ.toRingHom.comp (algebraMap k K)=algebraMap k K from RingHom.ext σ.commutes]
  constructor
  · change σ (x (Fin.last m)) ≠ 0 ∧ σ (x (Fin.last m)) ≠ 1 ↔ _
    simp only [ne_eq,map_eq_zero,map_eq_one_iff σ σ.injective,ratioPhase,Set.mem_ofPred_eq]
  · intro _
    refine ⟨?_,by simp [ratioPhase]⟩
    simp only [ratioPhase,fr,ev,dot,extendVec,Function.comp_apply,map_sub,map_add,
      map_mul,map_div₀,map_one,map_sum,σ.commutes]
    rfl

/-- The rational term really has a pole in the ambient affine space,
for every geometric frequency, even at zero kappa. -/
theorem noPolynomialRepresentative (P : Poly k m) (nonzero : P≠0) (U : k) (hu : U≠0)
    (z : Vec K (m+1)) :
    ¬∃ A B, represents A ((ratioPhase P U).domain z) ((ratioPhase P U).value z) ∧
      represents B ((ratioPhase P U).domain z) ((ratioPhase P U).unit z) := by
  classical
  rintro ⟨A,_,rep,_⟩
  let r : Poly K (m+1) := X (Fin.last m)
  let D := r*(1-r)
  let L : Poly K (m+1) := (∑ i : Fin m, C (front z i)*X i.castSucc) - C (z (Fin.last m))*r
  let N := C (algebraMap k K U)*rename (Fin.castAdd 1) (geometric P) + L*D
  have dre : D≠0 := by
    apply mul_ne_zero (X_ne_zero _)
    intro h
    have d := congrArg totalDegree (sub_eq_zero.mp h)
    simp [r] at d
  have lid (x : Vec K (m+1)) : eval x L = dot (front z) (front x)-z (Fin.last m)*x (Fin.last m) := by
    simp [L,r,dot,front]
    rfl
  have ident : D*(A*D-N)=0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_sub,map_zero]
    by_cases good : eval x D=0
    · rw [good,zero_mul]
    · apply mul_eq_zero_of_right
      apply sub_eq_zero.mpr
      have den : eval x D = x (Fin.last m)*(1-x (Fin.last m)) := by simp [D,r]
      have inside : x∈(ratioPhase P U).domain z := by
        change _≠0 ∧ _≠1
        rw [den] at good
        exact ⟨left_ne_zero_of_mul good,Ne.symm (sub_ne_zero.mp (right_ne_zero_of_mul good))⟩
      rw [map_mul,rep x inside]
      simp only [N,map_add,map_mul,eval_C,eval_rename,lid,ratioPhase]
      rw [←den,add_sub_assoc,add_mul,div_mul_cancel₀ _ good]
      rfl
  have id' : A*D = N := sub_eq_zero.mp ((mul_eq_zero.mp ident).resolve_left dre)
  have base : geometric P=0 := by
    apply MvPolynomial.funext
    intro x
    have zero := congrArg (eval (Fin.snoc x 0)) id'
    have fr : (Fin.snoc x (0:K)) ∘ Fin.castAdd 1 = x := by
      funext i; change (Fin.snoc x 0 : Vec K (m+1)) i.castSucc = x i; simp
    simp only [D,r,N,map_mul,map_sub,map_one,eval_X,Fin.snoc_last,zero_mul,mul_zero,map_add,add_zero,
      eval_C,eval_rename,fr] at zero
    simpa only [map_zero] using (mul_eq_zero.mp zero.symm).resolve_left ((map_ne_zero _).mpr hu)
  exact nonzero ((MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective) (base.trans (map_zero _).symm))

/-- The graph comparison is degreewise for the actual original rank.
It introduces graph coordinates for the moving rational value and unit. -/
theorem rank_eq_coordinateGraph [Fintype k] (odd : ringChar k ≠ 2) (P : Poly k m) (deg : P.totalDegree ≤ 3)
    (nz : P≠0) (U : k) (hu : U≠0) (ψ : AddChar k ℂ) (z : Vec K (m+1)) (i : ℕ) :
    referenceEtale.rank (ratioPhase P U) ψ z i =
      referenceEtale.rank (Deligne.phaseCoordinateGraph (ratioPhase P U)) ψ z i := by
  apply Deligne.phaseCoordinateGraph_rank _ referenceEtaleGraphSeed geometricCoefficientEmbedding _
    (phase_bounded P deg U) odd _ (noPolynomialRepresentative P nz U hu z)
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  use Fin.snoc 0 r
  simpa [ratioPhase] using hr

end DimensionGrowth.CubicRatio
