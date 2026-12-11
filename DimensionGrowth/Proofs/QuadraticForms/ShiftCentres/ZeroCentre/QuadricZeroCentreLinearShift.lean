/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSplitRow
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The exceptional displacement condition at a zero centre. Modulo
the binary output space every ternary output is p_y times a linear
form. Essentiality along the tangential radical makes the resulting
linear map onto the full quotient of tangential frequencies. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}

/-- At the hyperplane p_y=0 the first term is exactly the binary
restriction. The remainder is p_y times one linear function of p. -/
theorem quadricZeroCentre_ternaryOutput_split (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) :
    ∃ L : Vec k 3 →ₗ[k] Vec k N, ∀ p : Vec k 3, quadricZeroCentreOutputs B p =
      (fun i ↦ eval (Fin.tail p) (quadricZeroCentreRestriction B i))+p 0 • L p := by
  classical
  let e : Vec k 3 := Pi.single 0 1
  let P (i : Fin N) := Classical.choice (quadraticPolar_exists (hom i))
  let L := LinearMap.pi fun i ↦ (P i).form e - eval e (B i) • LinearMap.proj (R := k) 0
  refine ⟨L,fun p ↦ funext fun i ↦ ?_⟩
  let s := flagTailLift (Fin.tail p)
  have split : p=s+p 0 • e := by
    funext j
    cases j using Fin.cases with
    | zero => simp [s,e,flagTailLift]
    | succ j => simp [s,e,flagTailLift,Fin.tail]
  have sq : 2*eval p (B i) = 2*eval s (B i)+2*p 0*(P i).form e s+(p 0)^2*(2*eval e (B i)) := by
    rw [←(P i).diagonal p]
    conv_lhs => rw [split]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      (P i).symm.eq s e,(P i).diagonal]
    ring
  have cross : (P i).form e p=(P i).form e s+p 0*(2*eval e (B i)) := by
    conv_lhs => rw [split]
    rw [map_add,map_smul,smul_eq_mul,(P i).diagonal]
  change eval p (B i) = eval (Fin.tail p) (linearPullback flagTailLift (B i))+
    p 0*((P i).form e p-eval e (B i)*p 0)
  rw [eval_linearPullback]
  change eval p (B i)=eval s (B i)+_
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination sq-2*p 0*cross

/-- The only tangential vector in the quadratic radical annihilating
every ternary output is zero. In the block frame this states that the
active ternary quadrics are independent. -/
@[expose] def quadricZeroCentreTangentEssential (M : Mat k N) (B : Fin N → Poly k 3) : Prop :=
  ∀ c : Vec k N, M.mulVec c=0 → (∀ p, dot c (quadricZeroCentreOutputs B p)=0) → c=0

omit [NeZero (2:k)] in
theorem quadricZeroCentre_output_span (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (essential : quadricZeroCentreTangentEssential M B) (W : Submodule k (Vec k N))
    (inside : ∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W)
    (L : Vec k 3 →ₗ[k] Vec k N) (split : ∀ p, quadricZeroCentreOutputs B p =
      (fun i ↦ eval (Fin.tail p) (quadricZeroCentreRestriction B i))+p 0 • L p) :
    (W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L=⊤ := by
  by_contra small
  obtain ⟨f,nf,kill⟩ := ((W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr small)
  obtain ⟨c,hc⟩ := (dotProductEquiv k (Fin N)).surjective f
  have vanish (x : Vec k N) (member : x ∈ (W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L) :
      c ⬝ᵥ x = 0 := by
    change (dotProductEquiv k (Fin N) c) x=0
    rw [hc]; exact kill member
  have radical : M.mulVec c=0 := by
    funext i
    have inM : M *ᵥ Pi.single i 1 ∈ LinearMap.range M.mulVecLin := ⟨_,rfl⟩
    have incM : LinearMap.range M.mulVecLin ≤ (W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L :=
      le_trans le_sup_right le_sup_left
    have eq := vanish _ (incM inM)
    rw [sym.dotProduct_mulVec_comm] at eq
    simpa using eq
  have nothing := essential c radical (fun p ↦ by
    change c ⬝ᵥ quadricZeroCentreOutputs B p=0
    have incW : W ≤ (W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L := le_trans le_sup_left le_sup_left
    have incL : LinearMap.range L ≤ (W ⊔ LinearMap.range M.mulVecLin) ⊔ LinearMap.range L := le_sup_right
    rw [split,dotProduct_add,dotProduct_smul,smul_eq_mul,vanish _ (incW (inside (Fin.tail p))),
      vanish _ (incL (show L p ∈ LinearMap.range L from ⟨p,rfl⟩)),mul_zero,zero_add])
  exact nf (by rw [←hc,nothing,map_zero])

/-- On p_y nonzero the displacement equation D in W is equivalent in
the original (d,p) coordinates to the kernel of a surjection onto
k^N/W. This accounts for exactly N-dim(W) independent conditions. -/
theorem quadricZeroCentre_displacement_quotient (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B)
    (W : Submodule k (Vec k N)) (inside : ∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W) :
    ∃ A : Vec k (N+3) →ₗ[k] ((Vec k N) ⧸ W), Function.Surjective A ∧
      ∀ d p, p 0 ≠ 0 → (A (Fin.append d p)=0 ↔ quadricZeroCentreShift M B d p ∈ W) := by
  classical
  obtain ⟨L,split⟩ := quadricZeroCentre_ternaryOutput_split B hom
  let left : Vec k (N+3) →ₗ[k] Vec k N := LinearMap.pi (fun i ↦ LinearMap.proj (i.castAdd 3))
  let right : Vec k (N+3) →ₗ[k] Vec k 3 := LinearMap.pi (fun i ↦ LinearMap.proj (i.natAdd N))
  let J := (2:k) • M.mulVecLin.comp left + L.comp right
  have pair (d : Vec k N) (p : Vec k 3) : J (Fin.append d p)= (2:k) • M.mulVec d+L p := by
    change (2:k) • M.mulVec (fun i ↦ Fin.append d p (i.castAdd 3))+L (fun i ↦ Fin.append d p (i.natAdd N))=_
    simp
  have full : LinearMap.range J ⊔ W=⊤ := by
    apply top_unique
    rw [←quadricZeroCentre_output_span M sym B essential W inside L split]
    refine sup_le (sup_le le_sup_right ?_) ?_
    · rintro _ ⟨d,rfl⟩
      apply (le_sup_left : LinearMap.range J ≤ LinearMap.range J ⊔ W)
      refine ⟨Fin.append ((2:k)⁻¹ • d) (0 : Vec k 3),?_⟩
      rw [pair,map_zero,add_zero,Matrix.mulVec_smul,smul_inv_smul₀ (NeZero.ne (2:k))]
      rfl
    · rintro _ ⟨p,rfl⟩
      exact (le_sup_left : LinearMap.range J ≤ LinearMap.range J ⊔ W)
        (show L p ∈ LinearMap.range J from ⟨Fin.append (0 : Vec k N) p,by rw [pair]; simp⟩)
  refine ⟨W.mkQ.comp J,LinearMap.range_eq_top.mp ?_,?_⟩
  · rw [LinearMap.range_comp,Submodule.map_mkQ_eq_top]
    rwa [sup_comm]
  · intro d p off
    change Submodule.Quotient.mk (p:=W) (J (Fin.append d p)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero,pair]
    let w : Vec k N := fun i ↦ eval (Fin.tail p) (quadricZeroCentreRestriction B i)
    have hw : w ∈ W := inside _
    have eq : quadricZeroCentreShift M B d p=w+p 0 • ((2:k) • M.mulVec d+L p) := by
      rw [quadricZeroCentreShift,split,smul_add,smul_smul, mul_comm (p 0) 2]
      change _+ (w+_) = w+(_+_)
      abel
    rw [eq,Submodule.add_mem_iff_right _ hw]
    exact ⟨W.smul_mem _,fun h ↦ by simpa only [inv_smul_smul₀ off] using W.smul_mem (p 0)⁻¹ h⟩

end DimensionGrowth
