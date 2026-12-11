/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! The additional rank-four condition uses the actual normal frequency.
On each tangent frequency fibre it cuts out one affine line. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

def freeRayFrequencySpace (W : Submodule k (Vec k m)) (q : Vec k 2) (b : Vec k m)
    (cut : Bool) : Submodule k (Vec k (m+2)) :=
  let H := LinearMap.funLeft k k (Fin.castAdd 2 (n:=m))
  let N : Vec k (m+2) →ₗ[k] Vec k 2 := LinearMap.funLeft k k (Fin.natAdd m)
  let L := (dotProductEquiv k (Fin 2) q).comp N - (2:k)⁻¹ • (dotProductEquiv k (Fin m) b).comp H
  if cut then W.comap H ⊓ L.ker else W.comap H

theorem mem_freeRayFrequencySpace (W : Submodule k (Vec k m)) (q : Vec k 2) (b : Vec k m)
    (cut : Bool) (w : Vec k (m+2)) : w∈freeRayFrequencySpace W q b cut ↔
    front (n:=2) w∈W ∧ (cut=true → dot (back (m:=m) w) q-dot b (front (n:=2) w)/2=0) := by
  cases cut
  · simp only [freeRayFrequencySpace,Bool.false_eq_true,ite_false,false_implies,and_true]; rfl
  · simp only [freeRayFrequencySpace,ite_true,true_implies,Submodule.mem_inf,LinearMap.mem_ker]
    apply and_congr_right; intro _
    change q ⬝ᵥ (back (m:=m) w)-(2:k)⁻¹*(b ⬝ᵥ front (n:=2) w)=0 ↔ _
    rw [dotProduct_comm q]
    simp only [dot,dotProduct,div_eq_mul_inv,mul_comm (2:k)⁻¹]

theorem freeRayFrequency_dimension [IsAlgClosed k] (W : Submodule k (Vec k m)) (q : Vec k 2)
    (nq : q≠0) (b : Vec k m) (cut : Bool) :
    dimAtMost (freeRayFrequencySpace W q b cut : Set (Vec k (m+2))) ((finrank k W+(if cut then 1 else 2):ℕ):ℤ) := by
  let V := freeRayFrequencySpace W q b cut
  have cx := quadricZeroCentre_linearSpace_complexity V
  have dim : dimAtMost (W : Set (Vec k m)) (finrank k W) := Or.inr ⟨_,subspace_affineDim W,le_rfl⟩
  apply incidence_dimension_over_head (m:=m) (n:=2) (a:=finrank k W) (d:=if cut then 1 else 2)
    (V : Set _) cx W dim (fun z hz ↦ ((mem_freeRayFrequencySpace W q b cut z).mp hz).1)
  intro v
  cases cut
  · apply dimAtMost_subset (Set.subset_univ _)
    exact dimAtMost_of_affineDim_le _ (affineDim_univ 2).le
  · let f : Poly k 2 := linForm q - MvPolynomial.C (dot b v/2)
    have nz : f≠0 := by
      intro zero
      apply nq
      funext i
      have d := congrArg (pderiv i) zero
      simpa [f,pderiv_linForm] using d
    apply dimAtMost_subset (T:={l | eval l f=0}) _ (hypersurface_dimAtMost nz)
    intro l hl
    have eq := ((mem_freeRayFrequencySpace W q b true (Fin.append v l)).mp hl).2 rfl
    have head : front (n:=2) (Fin.append v l)=v := funext (Fin.append_left v l)
    have tail : back (m:=m) (Fin.append v l)=l := funext (Fin.append_right v l)
    rw [head,tail] at eq
    change eval l f=0
    simpa [f,linForm,dot,mul_comm] using eq

end DimensionGrowth.Pencil
