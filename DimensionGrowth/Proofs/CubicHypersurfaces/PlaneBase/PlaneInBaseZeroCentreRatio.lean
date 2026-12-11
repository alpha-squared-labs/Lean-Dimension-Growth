/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentrePair
import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment

/-! Exact evaluation of the part with a fixed nonzero scalar U, summed
over all ratios on the original two-endpoint mask. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {m n : ℕ}

private theorem groundRatioSum (C : Poly k m) (U : k) (ψ : AddChar k ℂ) (l : Vec k m) (κ : k) :
    (∑ r ∈ quadricZeroCentreRatios k,∑ z : Vec k m,ψ ((U/(r*(1-r)))*eval z C+dot l z-κ*r))=
      extensionSum (ratioPhase C U) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ) := by
  rw [cubicRatioTrace,singleFT,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [ratioCoefficientSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [extendChar,AddChar.coe_mk,Algebra.trace_self_apply,
    show algebraMap k k=RingHom.id k from rfl, MvPolynomial.map_id, RingHom.id_apply, ←ψ.map_add_eq_mul]
  congr 1
  ring

/-- The original scalar piece, normalized by q⁻², equals the `Claim.cubicRatio` sum
at its actual shifted spatial and ratio frequencies. If either endpoint
mask or a free-frequency equation fails, the contribution vanishes. -/
theorem planeBase_zeroCentreRatio {X : Type} [AddCommGroup X] [Module k X] [Fintype X]
    [NeZero (2:k)] [NeZero (3:k)] (T : (X × (k × Vec k m)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k m)
    (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k n) (U : k) (unit : U≠0) :
    let v := w+U • gradientAt F h
    let κ := 2*U*eval h F+dot w h
    scalarPiece ψ F {x | Y x≠0}
      (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*r/(b+r)=U ∧ Y (x+(r/(b+r)) • h)=0) h w =
      (if Y h≠0 ∧ planeBaseZeroFree T v=0 then (Fintype.card k:ℂ)⁻¹^2*(Fintype.card X:ℂ) else 0)*
        ψ (U*eval h F)*extensionSum (ratioPhase C U) (Algebra.ofId k (Alg k)) ψ
          (Fin.snoc (planeBaseZeroSpatial T v) κ) := by
  classical
  intro v κ
  let S (b r : k) := phaseSum ψ
    {x | appendMask {x | Y x≠0} h x ∧ Y (x+(r/(b+r)) • h)=0}
    (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)
  have select (b r : k) :
      phaseSum ψ {x | appendMask {x | Y x≠0} h x ∧ b*r*(b+r)≠0 ∧ b*r/(b+r)=U ∧ Y (x+(r/(b+r)) • h)=0}
        (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=if b*r*(b+r)≠0 ∧ b*r/(b+r)=U then S b r else 0 := by
    by_cases ok : b*r*(b+r)≠0 ∧ b*r/(b+r)=U
    · simp [ok.1,ok.2,S]
    · simp only [ite_eq_right ok,phaseSum,Set.mem_ofPred_eq]
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_right (fun h ↦ ok ⟨h.2.1,h.2.2.1⟩)
  let active := if Y h≠0 ∧ planeBaseZeroFree T v=0 then (Fintype.card X:ℂ) else 0
  have phase (ρ : k) (hr : ρ∈quadricZeroCentreRatios k) :
      S (U/ρ) (U/(1-ρ))=active*ψ (U*eval h F)*
        ∑ z : Vec k m,ψ ((U/(ρ*(1-ρ)))*eval z C+dot (planeBaseZeroSpatial T v) z-κ*ρ) := by
    obtain ⟨nr,no⟩ := (Finset.mem_filter.mp hr).2
    have nc := sub_ne_zero.mpr no.symm
    let σ := U/(ρ*(1-ρ))
    have times : σ*ρ*(1-ρ)=U := by dsimp [σ];field_simp
    have left : (1-ρ)*σ=U/ρ := by dsimp [σ];field_simp
    have right : ρ*σ=U/(1-ρ) := by dsimp [σ];field_simp
    obtain ⟨_,_,rat⟩ := quadricZeroCentre_scalar_inverse U ρ unit nr no
    unfold S
    rw [rat,←left,←right,planeBase_zeroCentreFixedPair T Y marked F hom C boundary ψ nt h w σ ρ nr no,times]
    by_cases on : Y h≠0 ∧ planeBaseZeroFree T (w+U • gradientAt F h)=0
    · simp [active,v,on.1,on.2]
      rw [mul_assoc (Fintype.card X:ℂ) (ψ (U*eval h F)) _]
      apply congrArg ((Fintype.card X:ℂ)*·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [←ψ.map_add_eq_mul]
      congr 1
      dsimp only [σ,κ,v]
      ring
    · simp [on,active,v]
  unfold scalarPiece
  change _*(∑ b : k,∑ r : k,phaseSum ψ _ _)=_
  simp_rw [select]
  rw [quadricZeroCentre_scalarChangeOn (·=U) S]
  have singleton : Finset.univ.filter (fun a : k ↦ a≠0 ∧ a=U)={U} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨And.right,fun e ↦ ⟨e ▸ unit,e⟩⟩
  rw [singleton,Finset.sum_singleton]
  rw [Finset.sum_congr rfl phase,←Finset.mul_sum,groundRatioSum]
  by_cases live : Y h≠0 ∧ planeBaseZeroFree T v=0 <;> simp [active,live,mul_assoc]

end DimensionGrowth
