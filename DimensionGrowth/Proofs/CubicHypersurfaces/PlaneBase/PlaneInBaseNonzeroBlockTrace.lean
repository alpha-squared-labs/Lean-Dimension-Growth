/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The original `Claim.planeInBase` block in the coordinates of its nonzero-centre sum.
The residual polynomial is the given residual cubic on the tail coordinates.
The first spatial coordinate reads the marked original hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Reindex the block from the original residue cubic, preserving the
coefficient displacement, the two endpoint tests and the full even block. -/
theorem planeBase_nonzeroBlockFrame {k : Type} [Field k] [Fintype k] (F : Poly k 8)
    (char : 3 < ringChar k) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ (m : ℕ) (C : Poly k m) (G : Mat k (6-2*m)) (Y : Dual k (Vec k 8))
      (e : Vec k 8 ≃ₗ[k] (Vec k (m+1) × Vec k ((m+1)+(6-2*m)))),
      (m=2 ∨ m=3) ∧ C.IsHomogeneous 3 ∧ Squarefree (geometric C) ∧ effective C=m ∧
      G.IsSymm ∧ IsUnit G ∧
      (∀ z, Y z = front (n:=6-2*m) (e z).2 0) ∧
      (∀ z, z ∈ baseSpace Y.ker ↔ (hessian (geometric F) z).rank ≤ 5) ∧
      (∀ z, z ∉ baseSpace Y.ker → (hessian (geometric F) z).rank = 8) ∧
      ∀ c x u, eval (e.symm (c,Fin.append x u)) F =
        dot c (x 0 • x) + x 0 / 2 * quad G u +
          eval x (linearPullback (LinearMap.funLeft k k Fin.succ) C) := by
  obtain ⟨m,C,G,T,Y,branch,hC,red,eff,sym,unit,block,marked,off⟩ :=
    planeBase_residueBlock F char hom cod shape
  let d := 6-2*m
  let pack := Fin.consLinearEquiv k (fun _ : Fin (m+1) ↦ k)
  let split := splitEndpointCoordinates k (m+1) d
  let e := T.symm.trans (pack.prodCongr ((pack.prodCongr (LinearEquiv.refl k (Vec k d))).trans split.symm))
  refine ⟨m,C,G,Y,e,branch,hC,red,eff,sym,unit,?_,marked,off,?_⟩
  · intro z
    obtain ⟨⟨a,⟨⟨y,z⟩,u⟩⟩,rfl⟩ := T.surjective z
    rw [(block a y z u).1]
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
    change y = Fin.append (Fin.cons y z) u (Fin.castAdd d 0)
    exact (Fin.append_left (Fin.cons y z) u 0).symm
  · intro c x u
    have inv : e.symm (c,Fin.append x u) = T ((c 0,Fin.tail c),(x 0,Fin.tail x),u) := by
      have h : split (Fin.append x u) = (x,u) := split.apply_symm_apply (x,u)
      change T (pack.symm c, pack.symm (split (Fin.append x u)).1, (split (Fin.append x u)).2) = _
      rw [h]; rfl
    rw [inv,(block (c 0,Fin.tail c) (x 0) (Fin.tail x) u).2,eval_linearPullback]
    have head : dot c (x 0 • x) = x 0 * (c 0 * x 0 + Fin.tail c ⬝ᵥ Fin.tail x) := by
      change c ⬝ᵥ (x 0 • x) = _
      rw [dotProduct_smul,smul_eq_mul]
      exact congrArg (x 0 * ·) (Fin.sum_univ_succ (fun i ↦ c i * x i))
    rw [head]
    change _ = _ + x 0 / 2 * (u ⬝ᵥ G *ᵥ u) + eval (Fin.tail x) C
    ring

end DimensionGrowth
