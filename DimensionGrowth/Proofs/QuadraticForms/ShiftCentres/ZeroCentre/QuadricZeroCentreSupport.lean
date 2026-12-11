/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreOrthogonality
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The joint displacement and frequency support of the fixed-U
zero-centre rows. Over the geometric field homogeneity removes sigma
as a parameter, leaving three free parameters beyond the displacement. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m N : ℕ}

def quadricZeroCentreJointSupport (D : Fin N → Poly k m) (Q : Fin N → Poly k 2) :
    Set (Vec k (m+N)) :=
  {w | ∃ x : Vec k m, ∃ u : k, ∃ z : Vec k 2,
    w=Fin.append x (-(u • (fun i ↦ eval x (D i))+(fun i ↦ eval z (Q i))))}

/-- Every compatible scalar, including a scalar in a nonsplit geometric
fibre, is absorbed by a square root in the geometric field. -/
theorem quadricZeroCentre_compatible_in_support [IsAlgClosed k]
    (D : Fin N → Poly k m) (Q : Fin N → Poly k 2) (quad : ∀ i, (Q i).IsHomogeneous 2)
    (x : Vec k m) (v : Vec k N) (u σ : k) (z : Vec k 2)
    (eq : v+u • (fun i ↦ eval x (D i))+σ • (fun i ↦ eval z (Q i))=0) :
    Fin.append x v ∈ quadricZeroCentreJointSupport D Q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq σ (by decide : 0 < 2)
  have scale : (fun i ↦ eval (a • z) (Q i))=σ • (fun i ↦ eval z (Q i)) :=
    funext fun i ↦ by rw [(quad i).eval_smul,ha]; rfl
  refine ⟨x,u,a • z,congrArg (Fin.append x) ?_⟩
  rw [scale]
  rw [add_assoc] at eq
  exact add_eq_zero_iff_eq_neg.mp eq

/-- On an actual finite grid, every binary slice in the ratio sum is
empty off the joint support. This statement permits any injective
geometric coordinates, ratio-dependent masks and weights. -/
theorem quadricZeroCentre_residual_off_support [IsAlgClosed k] {L α : Type} [Field L] [Fintype L]
    [Fintype α] (ι : L →+* k) (D : Fin N → Poly k m) (Q : Fin N → Poly k 2)
    (quad : ∀ i, (Q i).IsHomogeneous 2) (x : Vec k m) (v : Vec k N) (U : L)
    (grid : L → α ↪ Vec k 2) (keep : L → α → Prop) (weight : L → α → ℂ)
    (outside : Fin.append x v ∉ quadricZeroCentreJointSupport D Q) :
    quadricZeroCentreResidual ι Q v (fun i ↦ eval x (D i)) U grid keep weight=0 := by
  classical
  apply Finset.sum_eq_zero
  intro ρ _
  apply Finset.sum_eq_zero
  intro z hz
  exact (outside (quadricZeroCentre_compatible_in_support D Q quad x v (ι U)
    (ι U/(ι ρ*(1-ι ρ))) (grid ρ z) (Finset.mem_filter.mp hz).2.2)).elim

/-- When the displacement map has degree at most d, the support has
bounded complexity uniformly in the coefficients. In the full joint
space it costs N-3 conditions even when U is allowed to vary. -/
theorem quadricZeroCentre_jointSupport_bounds (m N d : ℕ) (large : 3 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (D : Fin N → Poly k m) (Q : Fin N → Poly k 2),
      (∀ i, (D i).totalDegree ≤ d) → (∀ i, (Q i).IsHomogeneous 2) →
      complexity (quadricZeroCentreJointSupport D Q) b ∧
        codimAtLeast (quadricZeroCentreJointSupport D Q) (N-3) := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity m 3 (m+N) (m+1) (d+2)
  refine ⟨b,?_⟩
  intro k _ _ D Q deg quad
  let h (i : Fin m) : Poly k (m+3) := X (i.castAdd 3)
  let zvar (i : Fin 2) : Fin (m+3) := i.succ.natAdd m
  let v (i : Fin N) : Poly k (m+3) :=
    -(X ((0:Fin 3).natAdd m)*rename (Fin.castAdd 3) (D i)+rename zvar (Q i))
  let F := Fin.append h v
  have value (x : Vec k m) (p : Vec k 3) : (fun i ↦ eval (Fin.append x p) (F i)) =
      Fin.append x (-(p 0 • (fun i ↦ eval x (D i))+(fun i ↦ eval (Fin.tail p) (Q i)))) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [F,h,Fin.append_left,eval_X]
    | right j =>
      simp only [F,Fin.append_right,v,map_neg,map_add,map_mul,eval_X,eval_rename]
      rw [show Fin.append x p ∘ Fin.castAdd 3=x from funext fun j ↦ Fin.append_left ..,
        show Fin.append x p ∘ zvar=Fin.tail p from funext fun j ↦ Fin.append_right ..]
      rfl
  have eq : quadricZeroCentreJointSupport D Q=parametrizedImage (Set.univ : Set (Vec k m)) F := by
    ext w
    constructor
    · rintro ⟨x,u,z,rfl⟩
      refine ⟨x,Set.mem_univ _,Fin.cons u z,?_⟩
      rw [value,Fin.cons_zero,Fin.tail_cons]
    · rintro ⟨x,_,p,rfl⟩
      exact ⟨x,p 0,Fin.tail p,value x p⟩
  rw [eq]
  have complexityAll : complexity (Set.univ : Set (Vec k m)) (m+1) := by
    let H : Chart k m := ⟨[],[]⟩
    exact ⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩
  refine ⟨images k Set.univ F complexityAll ?_,Or.inr ⟨by omega,?_⟩⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simp [F,h]
    | right j =>
      rw [show F (j.natAdd m)=v j from Fin.append_right ..]
      dsimp only [v]
      rw [totalDegree_neg]
      apply (totalDegree_add ..).trans (max_le _ _)
      · exact (totalDegree_mul ..).trans (by
          have small := (totalDegree_rename_le (Fin.castAdd 3) (D j)).trans (deg j)
          rw [totalDegree_X]; omega)
      · exact (totalDegree_rename_le ..).trans ((quad j).totalDegree_le.trans (by omega))
  · have bound := parametrizedImage_dimension (Set.univ : Set (Vec k m)) F
    rw [affineDim_univ] at bound
    simpa only [show m+N-(N-3)=m+3 by omega,Nat.cast_add,Nat.cast_ofNat] using bound

end DimensionGrowth
