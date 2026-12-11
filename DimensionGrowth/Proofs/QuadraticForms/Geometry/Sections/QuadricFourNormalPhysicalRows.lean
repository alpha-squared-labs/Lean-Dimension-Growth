/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalLinearRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroDisplacement
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows

/-! Transfer the physical high-support table to the actual marked ground
functional of the four-normal cubic. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

private theorem standard_head {k : Type} [Field k] {N : ℕ}
    (L : Vec k (N+4) ≃ₗ[k] Vec k N × Vec k 4) :
    ∃ J : Vec k (N+4) ≃ₗ[k] Vec k (N+4),∀ x,J x ((0:Fin 3).natAdd (N+1))=(L x).2 0 := by
  let i := (0:Fin 4).natAdd N
  let j := (0:Fin 3).natAdd (N+1)
  let flip := LinearEquiv.funCongrLeft k k (Equiv.swap i j)
  refine ⟨(L.trans (splitEndpointCoordinates k N 4).symm).trans flip,fun x ↦ ?_⟩
  change Fin.append (L x).1 (L x).2 ((Equiv.swap i j) j)=_
  rw [Equiv.swap_apply_right,Fin.append_right]

theorem physical_rows (projection : Claim.projectScalarStrata) (N j : ℕ) (pos : 0<j) (top : j≤2*(N+4))
    (β : ℝ) (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((N+4:ℕ):ℝ)-16)
    (exc : 6*β-(j-(N+4):ℕ)≤5*((N+4:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let n := N+4
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k → ringChar k≠2 →
      ∀ (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N)
        (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4),
      F.IsHomogeneous 3 → M.IsSymm → Function.Surjective (M.mulVecLin.range.mkQ.comp B) → 4+(M.rank:ℝ)/2≤β →
      (∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        scalarPiece ψ F {x | (L x).2 0≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*(L x).2 0+r*(L (x+h)).2 0≠0)
          (front z) (back z)) A b := by
  intro n
  obtain ⟨K,b,p,nn,table⟩ := quadricPhysical_regularRows_of_bound projection (N+1) j pos top β 2 (by norm_num) ord exc jump
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback n n b
  refine ⟨K,d,p,nn,?_⟩
  intro k _ _ char odd F L M B C hom sym onto rank model ψ nt
  obtain ⟨J,head⟩ := standard_head L
  let i := (0:Fin 3).natAdd (N+1)
  let G := linearPullback J.symm.toLinearMap F
  let L' := J.symm.trans L
  let O := {x : Vec k 4 | x 0≠0}
  have frame (x : Vec k n) : (L' x).2 0=x i := (J.apply_symm_apply x ▸ head (J.symm x)).symm
  have mod' (x t) : eval (L'.symm (x,t)) G=t 0*quad M x+t 0*dot x (B t)+eval t C := by
    rw [show G=_ from rfl,eval_linearPullback]
    change eval (J.symm (J (L.symm (x,t)))) F=_
    rw [J.symm_apply_apply,model]
  have bound (h w : Vec k n) (s : Vec k 2) : ‖quadricPhysicalPair (N:=N+1) G ψ h w s‖≤2*residueSize k^β := by
    by_cases ok : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right ok,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [quadricPhysicalPair,ite_eq_left ok]
    have raw := original_pair G L' M sym B onto C mod' O ψ nt odd h w (s 0) (s 1) (right_ne_zero_of_mul ok)
    have mask : {x | appendMask {y | (L' y).2∈O} h x ∧ coeff (L' h).2 (L' x).2 (s 0) (s 1)≠0} =
        {x | (back (m:=N+1) x:Vec k 3) 0≠0 ∧ (back (m:=N+1) (x+h):Vec k 3) 0≠0 ∧
          quadricCentreCoefficient (back x) (back h) (s 0) (s 1)≠0} := by
      ext x
      change ((L' x).2 0≠0 ∧ (L' (x+h)).2 0≠0) ∧ s 0*(L' x).2 0+s 1*((L' x).2 0+(L' h).2 0)≠0 ↔ _
      rw [frame,frame,frame]
      exact and_assoc
    rw [mask] at raw
    exact raw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)) rank) (by norm_num))
  let S := {x : Vec k n | x i≠0}
  let keep (h x : Vec k n) (b r : k) := b*r*(b+r)≠0 ∧ b*x i+r*(x+h) i≠0
  have old := table k char G (homogeneous_linearPullback _ hom) ψ nt bound
  have ground := lift k J.toLinearMap J.surjective ψ nt G S ∅ keep K nn
    (by simpa only [Set.mem_empty_iff_false,ite_false] using old)
  simp only [Set.mem_empty_iff_false,ite_false] at ground
  have eq : F=linearPullback J.toLinearMap G := frame_inverse_pullback J F
  have mask : {x | (L x).2 0≠0}=J.toLinearMap ⁻¹' S := by ext x;change (L x).2 0≠0 ↔ J x i≠0;rw [head]
  have masks : (fun h x (b r : k) ↦ b*r*(b+r)≠0 ∧ b*(L x).2 0+r*(L (x+h)).2 0≠0)=
      (fun h x ↦ keep (J.toLinearMap h) (J.toLinearMap x)) := by
    funext h x b r;change _=(_ ∧ b*J x i+r*((J x+J h) i)≠0)
    rw [←map_add,head,head]
  rwa [eq,mask,masks]

end DimensionGrowth.QuadricFourNormal
