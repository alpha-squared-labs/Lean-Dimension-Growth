/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalTangentShear

/-! In tangent corank one, a ground shear leaves a single scalar mixed
output in a fixed complement to the image of the symmetric matrix. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [NeZero (2:k)] {n N : ℕ}

theorem corank_one_shear {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N) (sym : M.IsSymm) (rank : M.rank+1=N)
    (B : Vec k 4 →ₗ[k] Vec k N) (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B))
    (C : Poly k 4) (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    ∃ (J : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (D : Poly k 4) (u : Vec k N)
      (g : Dual k (Vec k N)) (ℓ : Dual k (Vec k 4)),D.IsHomogeneous 3 ∧
      g.ker=M.mulVecLin.range ∧ g u=1 ∧ Function.Surjective ℓ ∧ (∀ x,(J x).2=(L x).2) ∧
      ∀ x t,eval (J.symm (x,t)) F=t 0*quad M x+t 0*dot x (ℓ t • u)+eval t D := by
  let A := M.mulVecLin
  let W := A.range
  have dim := W.finrank_quotient_add_finrank
  rw [show finrank k W=M.rank from Matrix.finrank_range_mulVecLin M,finrank_fin_fun] at dim
  have dim1 : finrank k (Vec k N ⧸ W)=1 := by
    change finrank k ((Fin N → k) ⧸ W)=1
    omega
  let e : (Vec k N ⧸ W) ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (dim1.trans (finrank_self k).symm)
  let g := e.toLinearMap.comp W.mkQ
  let ℓ := g.comp B
  obtain ⟨u,hu⟩ := W.mkQ_surjective (e.symm 1)
  have gu : g u=1 := by change e (W.mkQ u)=1;rw [hu,e.apply_symm_apply]
  have ker : g.ker=W := by
    ext x
    change e (W.mkQ x)=0 ↔ x∈W
    rw [map_eq_zero_iff _ e.injective]
    exact Submodule.Quotient.mk_eq_zero _
  let B' := ℓ.smulRight u
  have inside (t) : (B-B') t∈W := by
    rw [←ker]
    change g (B t-ℓ t • u)=0
    rw [map_sub,map_smul,gu,smul_eq_mul,mul_one]
    exact sub_self _
  let V := (B-B').codRestrict W inside
  obtain ⟨A',right⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let T := (2:k)⁻¹ • A'.comp V
  have mt (t : Vec k 4) : M*ᵥT t=(2:k)⁻¹ • (B t-B' t) := by
    change M*ᵥ((2:k)⁻¹ • A' (V t))=_
    rw [mulVec_smul]
    exact congrArg ((2:k)⁻¹ • ·) (congrArg Subtype.val (LinearMap.congr_fun right (V t)))
  obtain ⟨J,D,dh,same,form⟩ := shear_mixed hom L M sym B B' T C mt model
  exact ⟨J,D,u,g,ℓ,dh,ker,gu,e.surjective.comp onto,same,form⟩

end DimensionGrowth.QuadricFourNormal
