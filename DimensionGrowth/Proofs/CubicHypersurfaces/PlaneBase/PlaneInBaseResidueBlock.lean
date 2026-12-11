/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseQuadraticBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueQuadraticRank

/-! The original-field eight-variable presentation in the proof of `Claim.planeInBase`.
Both branches retain the same marked hyperplane as the Fourier mask. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In the essential quotient the residual cubic has two or three independent
variables. The remaining quadratic block is nonsingular and has dimension
two or zero respectively. The change of all eight coordinates is linear and
defined over the given finite field. -/
theorem planeBase_residueBlock {k : Type} [Field k] [Fintype k] (F : Poly k 8)
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ (m : ℕ) (C : Poly k m) (G : Mat k (6-2*m))
      (T : ((k × Vec k m) × ((k × Vec k m) × Vec k (6-2*m))) ≃ₗ[k] Vec k 8)
      (Y : Dual k (Vec k 8)),
      (m=2 ∨ m=3) ∧ C.IsHomogeneous 3 ∧ Squarefree (geometric C) ∧ effective C=m ∧
      G.IsSymm ∧ IsUnit G ∧
      (∀ a (y : k) z u, Y (T (a,(y,z),u))=y ∧
        eval (T (a,(y,z),u)) F=y*(a.1*y+a.2 ⬝ᵥ z+(2:k)⁻¹*(u ⬝ᵥ G *ᵥ u))+eval z C) ∧
      (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
      (∀ x,x∉baseSpace Y.ker → (hessian (geometric F) x).rank=8) := by
  let : NeZero (2:k) := ⟨fun zero ↦ (show 2<ringChar k by omega).not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using zero)))⟩
  obtain ⟨m,C,Y,Z,D,branch,hC,red,eff,hD,eq,sur,dim,rad,rank,trans,marked,off⟩ :=
    planeBase_residueQuadraticRank F char hom cod shape
  let V := k × Vec k m
  let N := Y.prod Z
  have dv : finrank k V=m+1 := by
    rw [show finrank k V=finrank k k+finrank k (Vec k m) from Module.finrank_prod ..,
      Module.finrank_self,finrank_fin_fun,Nat.add_comm]
  obtain ⟨J,G,sym,unit,block⟩ := planeBase_quadraticBlock (d:=6-2*m) N sur D hD (rad.trans dv.symm)
    (by change finrank k V+(6-2*m)=finrank k (Y.prod Z).ker;rw [dv];omega) trans
  let e₁ := (LinearMap.ringLmapEquivSelf k k k).symm
  let e := (e₁.prodCongr (dotProductEquiv k (Fin m))).trans (Module.dualProdDualEquivDual k k (Vec k m))
  let T := (e.prodCongr (LinearEquiv.refl k (V × Vec k (6-2*m)))).trans J
  refine ⟨m,C,G,T,Y,branch,hC,red,eff,sym,unit,?_,marked,off⟩
  intro a y z u
  obtain ⟨coord,formula⟩ := block (e a) (y,z) u
  have yread : Y (T (a,(y,z),u))=y := congrArg Prod.fst coord
  have zread : Z (T (a,(y,z),u))=z := congrArg Prod.snd coord
  refine ⟨yread,?_⟩
  rw [eq,map_add,map_mul,eval_linearPullback,eval_functionalPolynomial,zread,yread]
  change eval z C+y*eval (J (e a,(y,z),u)) D=_
  rw [formula]
  change eval z C+y*(y*a.1+a.2 ⬝ᵥ z+_)=_
  ring

end DimensionGrowth
