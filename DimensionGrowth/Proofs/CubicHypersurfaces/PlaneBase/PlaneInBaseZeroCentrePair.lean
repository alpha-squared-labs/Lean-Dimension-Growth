/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! The fixed nonopposite scalar pair at zero marked centre. Translation
retains both original endpoint masks and orthogonality imposes the original
free-coordinate frequency. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {m n : ℕ}

def planeBaseZeroFree (T : (X × (k × Vec k m)) ≃ₗ[k] Vec k n) (v : Vec k n) : Dual k X :=
  ((dotProductEquiv k (Fin n) v).comp T.toLinearMap).comp (LinearMap.inl k X (k × Vec k m))

def planeBaseZeroSpatial (T : (X × (k × Vec k m)) ≃ₗ[k] Vec k n) (v : Vec k n) : Vec k m :=
  (dotProductEquiv k (Fin m)).symm (((dotProductEquiv k (Fin n) v).comp T.toLinearMap).comp
    ((LinearMap.inr k X (k × Vec k m)).comp (LinearMap.inr k k (Vec k m))))

theorem planeBase_zeroBoundaryFrequency (T : (X × (k × Vec k m)) ≃ₗ[k] Vec k n)
    (v : Vec k n) (a : X) (z : Vec k m) :
    dot v (T (a,0,z))=planeBaseZeroFree T v a+dot (planeBaseZeroSpatial T v) z := by
  have split : (a,(0:k),z)=(a,0)+(0,((0:k),z)) := by simp
  rw [split,map_add]
  change _ ⬝ᵥ (_+_)=_+_
  rw [dotProduct_add]
  congr 1
  let L := ((dotProductEquiv k (Fin n) v).comp T.toLinearMap).comp
    ((LinearMap.inr k X (k × Vec k m)).comp (LinearMap.inr k k (Vec k m)))
  exact (DFunLike.congr_fun ((dotProductEquiv k (Fin m)).apply_symm_apply L) z).symm

variable [Fintype k] [Fintype X] [NeZero (2:k)] [NeZero (3:k)]

/-- For every punctured ratio, the zero-centre pair vanishes if the
shift misses the two original opens or its shifted free frequency survives. -/
theorem planeBase_zeroCentreFixedPair (T : (X × (k × Vec k m)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k m)
    (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k n) (σ ρ : k) (nr : ρ≠0) (one : ρ≠1) :
    let U := σ*ρ*(1-ρ)
    let v := w+U • gradientAt F h
    let κ := 2*U*eval h F+dot w h
    phaseSum ψ {x | appendMask {y | Y y≠0} h x ∧ Y (x+ρ • h)=0}
      (fun x ↦ ((1-ρ)*σ)*eval x F+(ρ*σ)*eval (x+h) F+dot w x) =
      (if Y h≠0 ∧ planeBaseZeroFree T v=0 then (Fintype.card X:ℂ) else 0)*
        ∑ z : Vec k m,ψ (σ*eval z C+dot (planeBaseZeroSpatial T v) z+U*eval h F-κ*ρ) := by
  classical
  intro U v κ
  have plus (x : Vec k n) : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul];abel
  have masks (x : Vec k n) :
      (appendMask {y | Y y≠0} h (x-ρ • h) ∧ Y (x-ρ • h+ρ • h)=0) ↔ Y x=0 ∧ Y h≠0 := by
    change ((Y (x-ρ • h)≠0 ∧ Y (x-ρ • h+h)≠0) ∧ _) ↔ _
    rw [plus,sub_add_cancel,map_sub,map_add,map_smul,map_smul]
    change ((Y x-ρ*Y h≠0 ∧ Y x+(1-ρ)*Y h≠0) ∧ Y x=0) ↔ _
    by_cases zero : Y x=0 <;> simp [zero,nr,sub_ne_zero.mpr one.symm]
  let term (a : X) (z : Vec k m) := ψ (σ*eval z C+dot (planeBaseZeroSpatial T v) z+U*eval h F-κ*ρ)*
    ψ (planeBaseZeroFree T v a)
  unfold phaseSum
  rw [←(Equiv.subRight (ρ • h)).sum_comp,←T.toEquiv.sum_comp,Fintype.sum_prod_type]
  have slice (a : X) : (∑ t : k × Vec k m, if (T (a,t)-ρ • h) ∈
      {x | appendMask {y | Y y≠0} h x ∧ Y (x+ρ • h)=0} then
      ψ (((1-ρ)*σ)*eval (T (a,t)-ρ • h) F+(ρ*σ)*eval (T (a,t)-ρ • h+h) F+dot w (T (a,t)-ρ • h)) else 0) =
      ∑ z : Vec k m, if Y h≠0 then term a z else 0 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have point (y : k) : (if (T (a,y,z)-ρ • h)∈{x | appendMask {y | Y y≠0} h x ∧ Y (x+ρ • h)=0}
        then ψ (((1-ρ)*σ)*eval (T (a,y,z)-ρ • h) F+(ρ*σ)*eval (T (a,y,z)-ρ • h+h) F+
          dot w (T (a,y,z)-ρ • h)) else 0) = if y=0 ∧ Y h≠0 then term a z else 0 := by
      simp only [Set.mem_ofPred_eq,masks,marked]
      split_ifs with ok <;> try rfl
      obtain ⟨rfl,_⟩ := ok
      rw [plus,cubicRegularPair_centre hom,boundary,show w+(σ*ρ*(1-ρ)) • gradientAt F h=v from rfl,
        planeBase_zeroBoundaryFrequency]
      unfold term
      rw [←ψ.map_add_eq_mul]
      apply congrArg ψ
      dsimp only [κ,U]
      ring
    simp_rw [point]
    by_cases live : Y h≠0 <;> simp [live]
  calc
    _ = ∑ a : X,∑ z : Vec k m,if Y h≠0 then term a z else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [←slice]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Equiv.subRight_apply,LinearEquiv.coe_toEquiv,Set.mem_ofPred_eq]
    _ = _ := by
      by_cases live : Y h≠0
      · simp [live,term]
        rw [Finset.sum_comm]
        simp_rw [←Finset.mul_sum,sum_char_linear ψ nt]
        by_cases free : planeBaseZeroFree T v=0 <;> simp [free,Finset.mul_sum,mul_comm]
      · simp [live]

end DimensionGrowth
