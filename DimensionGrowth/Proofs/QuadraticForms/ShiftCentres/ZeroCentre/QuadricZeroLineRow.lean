/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLinePhase
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineSums
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineBinary
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreOrthogonality

/-! The zero-output common-line term of the original correlation, with
its two scalar normalizations and its residual endpoint mask. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

def quadricZeroLineDirection (N : ℕ) (g : Vec k 2) : Vec k (N+3) :=
  Fin.append (0 : Vec k N) (flagTailLift g)

open scoped Classical in
/-- With the original displacement h, tangential and normal frequency w,
the only possibly full row has zero cubic coefficient and both affine
twists zero. This formula keeps the actual retained points on the line. -/
theorem quadricZeroLine_fixedU_explicit (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (g : Vec k 2) (ng : g ≠ 0) (root : ∀ i, eval g (quadricZeroCentreRestriction B i)=0)
    (d : Vec k N) (p : Vec k 3) :
    let q := quadricZeroLineDirection N g
    let h := Fin.append d p
    ∀ (v : Vec k N) (l : Vec k 3) (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ U : k, U ≠ 0 →
      v+U • quadricZeroCentreShift M B d p=0 → ∀ keep : k → Vec k 2 → Prop,
      let w := Fin.append v l
      quadricZeroCentreFixedUSum M B C d v p l ψ U keep =
        ((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*
          ∑ ρ ∈ quadricZeroCentreRatios k, ∑ x ∈ Finset.univ.filter (fun x : k ↦ keep ρ (x • g)),
            ψ (((U*eval q F)/(ρ*(1-ρ)))*x^3+(dot w q+U*eval h (quadricZeroLineMixedPolynomial F q))*x-
              (dot w h+2*U*eval h F)*ρ+U*eval h F) := by
  classical
  intro q h
  have formula := quadricZeroLine_original_pairPhase_explicit F cubic q h
  intro v l ψ nontriv U nU compat keep w
  let Q := quadricZeroCentreRestriction B
  have quad (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (hom i)
  have line (z : Vec k 2) : (∀ i, eval z (Q i)=0) ↔ ∃ x : k, x • g=z :=
    quadricZeroLine_commonRoots Q quad rank g ng root z
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ nontriv]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
  let σ := U/(ρ*(1-ρ))
  have nσ : σ≠0 := div_ne_zero nU (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))
  let T := quadricZeroCentreBinarySlice Q v (quadricZeroCentreShift M B d p) U ρ
    (Function.Embedding.refl _) (keep ρ)
  have member (z : Vec k 2) : z ∈ T ↔ keep ρ z ∧ ∀ i, eval z (Q i)=0 := by
    change z∈Finset.univ.filter (fun z : Vec k 2 ↦ keep ρ z ∧ v+U • quadricZeroCentreShift M B d p+
      σ • (fun i ↦ eval z (Q i))=0) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,compat,zero_add,smul_eq_zero,nσ,false_or]
    exact and_congr_right fun _ ↦ ⟨fun eq i ↦ congrFun eq i,fun eq ↦ funext eq⟩
  symm
  refine Finset.sum_bij (fun x _ ↦ x • g) (fun x hx ↦ (member _).mpr
    ⟨(Finset.mem_filter.mp hx).2,(line _).mpr ⟨x,rfl⟩⟩) ?_ ?_ ?_
  · intro x _ y _ eq
    exact (smul_left_injective k ng) eq
  · intro z hz
    obtain ⟨mask,hit⟩ := (member z).mp hz
    obtain ⟨x,rfl⟩ := (line z).mp hit
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mask⟩,rfl⟩
  · intro x _
    apply congrArg ψ
    have phase := quadricZeroLine_phase_at_centre F M sym B hom C model d v p l g U ρ x n0 n1 compat
      (funext ((line _).mpr ⟨x,rfl⟩))
    exact ((phase.trans (formula w U ρ x n0 n1))).symm

open scoped Classical in
/-- With the original displacement h, tangential and normal frequency w,
the only possibly full row has zero cubic coefficient and both affine
twists zero. This formula keeps the actual retained points on the line. -/
theorem quadricZeroLine_fixedU_exact (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (g : Vec k 2) (ng : g ≠ 0) (root : ∀ i, eval g (quadricZeroCentreRestriction B i)=0)
    (d : Vec k N) (p : Vec k 3) :
    let q := quadricZeroLineDirection N g
    let h := Fin.append d p
    ∃ D : k, ∀ (v : Vec k N) (l : Vec k 3) (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ U : k, U ≠ 0 →
      v+U • quadricZeroCentreShift M B d p=0 → ∀ keep : k → Vec k 2 → Prop,
      let w := Fin.append v l
      quadricZeroCentreFixedUSum M B C d v p l ψ U keep =
        ((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*
          ∑ ρ ∈ quadricZeroCentreRatios k, ∑ x ∈ Finset.univ.filter (fun x : k ↦ keep ρ (x • g)),
            ψ (((U*eval q F)/(ρ*(1-ρ)))*x^3+(dot w q+U*D)*x-
              (dot w h+2*U*eval h F)*ρ+U*eval h F) := by
  intro q h
  exact ⟨eval h (quadricZeroLineMixedPolynomial F q),
    quadricZeroLine_fixedU_explicit F cubic M sym B hom C model rank g ng root d p⟩

omit [NeZero (2:k)] in
theorem quadricZeroLine_yMask (p : Vec k 3) (hp : p 0 ≠ 0) (ρ : k) (hρ : ρ ∈ quadricZeroCentreRatios k)
    (z : Vec k 2) : quadricZeroCentreEndpointMask {t : Vec k 3 | t 0 ≠ 0} p ρ z := by
  classical
  obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
  change 0-ρ*p 0 ≠ 0 ∧ 0-ρ*p 0+p 0 ≠ 0
  rw [zero_sub,show -(ρ*p 0)+p 0=(1-ρ)*p 0 by ring]
  exact ⟨neg_ne_zero.mpr (mul_ne_zero n0 hp),mul_ne_zero (sub_ne_zero.mpr n1.symm) hp⟩

end DimensionGrowth
